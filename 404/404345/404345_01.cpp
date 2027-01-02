/*
 A404345. Maximum number of edges on n vertices admitting an edge coloring
 with at most n colors in which every 4-cycle is rainbow (Erdős problem 810).
 Includes cycles with chords. No files are read at run time.

 Build on macOS/Linux with Clang and nauty 2.9.3 (Brendan McKay et al.).
 Use the source distribution, not just an installed geng executable.
 In its directory: ./configure --enable-wordsize=32 CC=cc && make geng
 Then, in the directory containing this file (Bash or zsh):

   nt=/path/to/nauty2_9_3
   (
     set -e
     tmp=$(mktemp -d)
     trap 'rm -f "$tmp/gen.o"; rmdir "$tmp"' EXIT
     cc -O3 -DWORDSIZE=32 -DMAXN=WORDSIZE -DGENG_MAIN=generate810 \
       -DPREPRUNE=early810 -DPRUNE=prune810 -DOUTPROC=extend810 \
       -DSUMMARY=summary810 -c "$nt/geng.c" -o "$tmp/gen.o"
     clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
       -isystem "$nt" -DWORDSIZE=32 -DMAXN=WORDSIZE 404345_01.cpp "$tmp/gen.o" \
       "$nt"/{gtoolsW,nautyW1,nautilW1,naugraphW1,schreierW,naurng}.o -o 404345_01
   )

   ./404345_01                 # n = 1..14, up to 8 worker processes
   ./404345_01 11 4            # n = 1..11, up to 4 worker processes
   ./404345_01 --shard 14 8 2357  # diagnostic: one upper-bound case only

 Standard output: certified terms, separated by commas. Progress on stderr.
 Each lower bound is specified by an uncolored graph. The program finds a
 coloring, checks its cycles directly, then rules out one more edge using
 geng's isomorphism-free enumeration. Any failed check stops the program.
*/
#include <algorithm>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <nauty.h>

extern "C" int generate810(int, char **);

namespace {
using Mask = std::uint64_t;
constexpr int MaxN = 14;
static_assert(WORDSIZE == 32 && sizeof(graph) == 4 && MAXN == 32);
static_assert(std::numeric_limits<int>::digits >= 31);

[[noreturn]] void fail(const char *message) {
    std::fprintf(stderr, "A404345: %s\n", message);
    std::exit(2);
}
void require(bool ok, const char *message) {
    if (!ok) fail(message);
}
int number(const char *text, int low, int high) {
    const char *end = text + std::char_traits<char>::length(text);
    int value = 0;
    const auto result = std::from_chars(text, end, value);
    require(result.ec == std::errc{} && result.ptr == end && value >= low && value <= high,
            "invalid or out-of-range argument");
    return value;
}

constexpr unsigned point(int i) { return 1u << i; }
constexpr Mask edge(int i) { return Mask{1} << i; }
int size(Mask m) { return __builtin_popcountll(m); }
int first(Mask m) { return __builtin_ctzll(m); } // only for nonempty masks

struct Graph {
    unsigned nbr[MaxN]{};
    void join(int a, int b) {
        nbr[a] |= point(b);
        nbr[b] |= point(a);
    }
};

// geng constructs a complement by adding vertices. The induced graph on
// the old vertices never changes. nauty numbers bits from the high end.
Graph original(const graph *g, int n) {
    Graph a;
    const unsigned all = point(n) - 1;
    for (int i = 0; i < n; ++i)
        a.nbr[i] = all & ~(__builtin_bitreverse32(g[i]) | point(i));
    return a;
}

// Row j encodes the neighbors of j numbered less than j. No colors given.
constexpr unsigned example[MaxN+1][MaxN] = {
    {}, {}, {}, {},
    {0x0, 0x0, 0x3, 0x7}, // n = 4
    {0x0, 0x0, 0x1, 0x3, 0xf}, // n = 5
    {0x0, 0x0, 0x1, 0x3, 0x7, 0x1f}, // n = 6
    {0x0, 0x0, 0x0, 0x3, 0xd, 0x7, 0x3f}, // n = 7
    {0x0, 0x0, 0x0, 0x1, 0x3, 0x7, 0x1e, 0x7f}, // n = 8
    {0x0, 0x0, 0x0, 0x3, 0x5, 0x1e, 0xf, 0x37, 0x5f}, // n = 9
    {0x0, 0x0, 0x1, 0x2, 0x7, 0xb, 0x1f, 0x2f, 0x7d, 0xbe}, // n = 10
    {0x0, 0x0, 0x0, 0x1, 0x2, 0xf, 0x17, 0x3b, 0x5b, 0xfd, 0x17e}, // n = 11
    {0x0, 0x1, 0x3, 0x4, 0x6, 0xd, 0x9, 0x3e, 0xce, 0xf9, 0x373, 0x359}, // n = 12
    {0x0, 0x0, 0x3, 0x4, 0x3, 0x9, 0x3a, 0x72, 0xf9, 0x18e, 0x23f, 0x6a7, 0x95d}, // n = 13
    {0x0, 0x1, 0x3, 0x7, 0xe, 0x19, 0x35, 0x56, 0xe3, 0x165, 0x39a, 0x5a3, 0xc78, 0x1a8d}, // n = 14
};

// Vertices of the conflict graph are original edges. Two conflict exactly
// when they belong to a common 4-cycle. For two opposite vertices with c>=2
// common neighbors, all 2c incident edges to these neighbors form a clique:
// any two are on a cycle obtained by choosing two of the c neighbors.
// Conversely this accounts for every cycle.
struct Coloring {
    int k, m;
    Mask conflict[64];
    int degree[64], color[64];
    unsigned banned[64];
    int id[MaxN][MaxN];

    bool build(const Graph &a, int n, int colors) {
        k = colors;
        m = 0;
        for (int j = 0; j < n; ++j) {
            for (unsigned b = a.nbr[j] & (point(j)-1); b; b &= b-1) {
                int i = first(b);
                require(m < 63, "too many edges");
                id[i][j] = id[j][i] = m;
                conflict[m++] = 0;
            }
        }
        for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
            unsigned common = a.nbr[i] & a.nbr[j];
            int c = size(common);
            if (c < 2) continue;
            if (2*c > k) return false;
            Mask clique = 0;
            for (unsigned b = common; b; b &= b-1) {
                int v = first(b);
                clique |= edge(id[i][v]) | edge(id[j][v]);
            }
            for (Mask b = clique; b; b &= b-1) {
                int e = first(b);
                conflict[e] |= clique ^ edge(e);
            }
        }
        for (int e = 0; e < m; ++e) degree[e] = size(conflict[e]);
        return true;
    }

    // Split candidates into independent groups. A clique uses at most one
    // vertex from each. On removing candidates in reverse order the bound
    // for the remaining prefix is its last group number.
    Mask seed;
    int best;
    void grow(Mask p, Mask chosen, int depth) {
        if (depth > best) { best = depth; seed = chosen; }
        if (best > k || depth + size(p) <= best) return;
        int order[64], bound[64], count = 0, groups = 0;
        for (Mask rest = p; rest;) {
            ++groups;
            for (Mask b = rest; b;) {
                int v = first(b);
                order[count] = v;
                bound[count++] = groups;
                rest ^= edge(v);
                b &= ~(edge(v) | conflict[v]);
            }
        }
        while (count) {
            --count;
            if (depth + bound[count] <= best || best > k) return;
            int v = order[count];
            p ^= edge(v);
            grow(p & conflict[v], chosen | edge(v), depth+1);
        }
    }

    // Bron-Kerbosch in the compatibility graph. A remaining maximal clique
    // contains the pivot or a nonneighbor of it, else it can be enlarged.
    // Move tried vertices from p to x to avoid duplicates. The empty
    // candidate set contributes the empty clique when x is also empty.
    static constexpr int Capacity = 4096;
    Mask sets[Capacity];
    int length;
    void maximal(Mask p, Mask x, Mask chosen) {
        if (length >= Capacity) return;
        if (!p) {
            if (!x) sets[length++] = chosen;
            return;
        }
        int v = first(p | x);
        for (Mask b = p & (edge(v) | conflict[v]); b; b &= b-1) {
            int i = first(b);
            p ^= edge(i);
            maximal(p & ~conflict[i], x & ~conflict[i], chosen | edge(i));
            x |= edge(i);
        }
    }

    // Each seeded color can cover only an independent set of the remaining
    // edges not conflicting with its seed. Each fresh color may use all
    // remaining edges as candidates. For any nonnegative weights a maximum
    // is attained by a maximal independent set. The sum of the k maxima,
    // even allowing overlap, must cover the entire weight. Only a STRICT
    // shortfall certifies failure. Weight updates are heuristic only.
    bool insufficient(Mask left) {
        int cut[MaxN+1]{}, groups = 0;
        length = 0;
        for (Mask b = seed; b; b &= b-1) {
            maximal(left & ~conflict[first(b)], 0, 0);
            cut[++groups] = length;
        }
        if (best < k) {
            maximal(left, 0, 0);
            cut[++groups] = length;
        }
        if (length >= Capacity) return false; // never use a truncated list
        int weight[64], demand = 24*size(left);
        for (Mask b = left; b; b &= b-1) weight[first(b)] = 24;
        // w <= 24 + 48*8 = 408. Even 14*63*408 fits in int.
        for (int round = 0; round < 48; ++round) {
            int hits[64]{}, supply = 0;
            for (int i = 0; i < groups; ++i) {
                int high = -1;
                Mask chosen = 0;
                for (int j = cut[i]; j < cut[i+1]; ++j) {
                    int value = 0;
                    for (Mask b = sets[j]; b; b &= b-1) value += weight[first(b)];
                    if (value > high) { high = value; chosen = sets[j]; }
                }
                require(high >= 0, "missing independent set");
                int copies = i < best ? 1 : k-best;
                supply += copies*high;
                for (Mask b = chosen; b; b &= b-1) hits[first(b)] += copies;
            }
            if (supply < demand) return true;
            int step = std::min(8, 1+(supply-demand)/16);
            demand = 0;
            for (Mask b = left; b; b &= b-1) {
                int e = first(b);
                weight[e] = std::max(0, weight[e]+step*(1-hits[e]));
                demand += weight[e];
            }
        }
        return false;
    }

    // A budget is used only for prefix filtering or a preliminary probe.
    // All modifications to banned are undone on failure or interruption.
    enum class Result { yes, no, unknown };
    int remaining;
    Result search(Mask left, int used) {
        if (!left) return Result::yes;
        if (remaining == 0) return Result::unknown;
        if (remaining > 0) --remaining;
        int v = first(left), high = -1;
        for (Mask b = left; b; b &= b-1) {
            int i = first(b), sat = size(banned[i]);
            if (sat >= k) return Result::no;
            if (sat > high || (sat == high && degree[i] > degree[v])) {
                high = sat;
                v = i;
            }
        }
        left ^= edge(v);
        // Used colors are numbered 0..used-1. All fresh colors are
        // equivalent under permutations fixing the used ones.
        unsigned choices = (point(std::min(k, used+1))-1) & ~banned[v];
        for (; choices; choices &= choices-1) {
            int c = first(choices);
            unsigned label = point(c);
            Mask changed = 0;
            for (Mask b = conflict[v] & left; b; b &= b-1) {
                int i = first(b);
                if (!(banned[i] & label)) {
                    changed |= edge(i);
                    banned[i] |= label;
                }
            }
            color[v] = c;
            Result result = search(left, used+(c==used));
            if (result == Result::yes) return result;
            for (Mask b = changed; b; b &= b-1) banned[first(b)] ^= label;
            if (result == Result::unknown) return result;
        }
        return Result::no;
    }

    bool possible(const Graph &a, int n, int colors, bool prefix = false) {
        if (!build(a,n,colors)) return false;
        Mask all = edge(m)-1;
        seed = 0;
        for (Mask p = all; p;) {
            int v = first(p), high = -1;
            for (Mask b = p; b; b &= b-1) {
                int i = first(b), deg = size(p & conflict[i]);
                if (deg > high) { high = deg; v = i; }
            }
            seed |= edge(v);
            p &= conflict[v];
        }
        best = size(seed);
        grow(all,0,0);
        if (best > k) return false;
        // Permute color names to fix a different color at each seed vertex.
        int next = 0;
        for (Mask b = seed; b; b &= b-1) color[first(b)] = next++;
        Mask left = all ^ seed;
        for (Mask b = left; b; b &= b-1) {
            int i = first(b);
            banned[i] = 0;
            for (Mask f = conflict[i] & seed; f; f &= f-1)
                banned[i] |= point(color[first(f)]);
        }
        remaining = 500;
        Result r = search(left, best);
        if (r != Result::unknown) return r == Result::yes;
        if (insufficient(left)) return false;
        remaining = prefix ? 15500 : -1;
        r = search(left, best);
        require(prefix || r != Result::unknown, "incomplete decision");
        return r != Result::no; // an undecided prefix must be retained
    }
};

// Lower bound: count the edges in the witness, find a coloring from
// scratch, and check all three possible cyclic orders on each four-set.
// For n <= 3 the complete graph has no 4-cycle and is already optimal.
int lower(int n) {
    if (n <= 3) return n*(n-1)/2;
    Graph a;
    int edges = 0;
    for (int j = 0; j < n; ++j) {
        unsigned row = example[n][j];
        require(row < point(j), "invalid witness");
        edges += size(row);
        for (; row; row &= row-1) a.join(first(row), j);
    }
    Coloring s;
    require(s.possible(a,n,n) && s.m == edges, "lower-bound coloring failed");
    for (int e = 0; e < edges; ++e)
        require(s.color[e] >= 0 && s.color[e] < n, "invalid color");
    int cycles = 0;
    auto check = [&](int i, int j, int k, int l) {
        int v[] = {i,j,k,l,i};
        unsigned colors = 0;
        for (int t = 0; t < 4; ++t) {
            int u = v[t], w = v[t+1];
            if (!(a.nbr[u] & point(w))) return;
            colors |= point(s.color[s.id[u][w]]);
        }
        require(size(colors) == 4, "non-rainbow cycle");
        ++cycles;
    };
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
        for (int k = j+1; k < n; ++k) for (int l = k+1; l < n; ++l) {
            check(i,j,k,l);
            check(i,j,l,k);
            check(i,k,j,l);
        }
    std::fprintf(stderr, "n=%d witness edges=%d cycles=%d\n", n, edges, cycles);
    return edges;
}

// If more edges were attainable, deletion would give exactly m = lower+1.
// Delete a vertex of minimum degree d <= floor(2m/n). Of the n colors on
// the remaining p=m-d edges, one occurs at most floor(p/n) times (possibly
// zero). Delete that color to get an (n-1)-colorable parent subgraph.
// Thus p-floor(p/n) <= a(n-1), using the already verified preceding term.
struct Job { int n, m, d; };
bool admissible(Job j, int previous) {
    int p = j.m-j.d;
    return j.d*j.n <= 2*j.m && p <= (j.n-1)*(j.n-2)/2 &&
           p-p/j.n <= previous;
}
int parts(int n) {
    return n == 14 ? 4096 : n == 13 ? 64 : n == 12 ? 8 : 1;
}

// Counters per degree. Even before filtering there are fewer than 8*10^13
// unlabeled parents: pad to 13 vertices with isolates and use Burnside.
// A permutation fixing i vertices fixes at most f=C(i,2)+floor((13-i)/2)
// pairs. Other pair orbits have size >=2. At most 13!/i! permutations
// have i fixed vertices, so sum 2^floor((78+f)/2)/i! for i=0..13 is an
// upper bound. Each parent yields at most C(13,6)=1716 extensions.
struct Counts { std::uint64_t parents, extensions; };
Job job{};
Counts counts{};
bool summarized = false;
Coloring filter;
} // namespace

// An induced subgraph inherits a valid coloring with the original n
// colors. A new violation of the 2c bound involves the new vertex as
// endpoint or common neighbor. Skipping early tests only costs time.
extern "C" int early810(graph *g, int order, int target) {
    require(target == job.n-1 && order <= target, "unexpected prefix");
    if (order < job.n/2+3) return 0;
    Graph a = original(g,order);
    int v = order-1;
    for (int i = 0; i < v; ++i)
        if (2*size(a.nbr[i] & a.nbr[v]) > job.n) return 1;
    for (unsigned b = a.nbr[v]; b; b &= b-1) {
        int i = first(b);
        for (unsigned c = b & (b-1); c; c &= c-1)
            if (2*size(a.nbr[i] & a.nbr[first(c)]) > job.n) return 1;
    }
    return 0;
}

extern "C" int prune810(graph *g, int order, int target) {
    require(target == job.n-1 && order <= target, "unexpected order");
    if (order < target && order < 11) return 0;
    return !filter.possible(original(g,order),order,job.n,order < target);
}

// Any parent vertex of degree d-1 must join the restored vertex. For
// each unlabeled parent try every d-set containing all those vertices.
// Relabeling a parent just permutes this list, so one copy suffices.
extern "C" void extend810(FILE *, graph *g, int order) {
    require(order == job.n-1, "wrong parent order");
    Graph parent = original(g,order);
    int sum = 0;
    unsigned mandatory = 0;
    for (int i = 0; i < order; ++i) {
        int deg = size(parent.nbr[i]);
        require(deg >= job.d-1, "wrong degree");
        if (deg == job.d-1) mandatory |= point(i);
        sum += deg;
    }
    require(sum == 2*(job.m-job.d), "wrong edge count");
    ++counts.parents;
    int need = job.d-size(mandatory);
    if (need < 0) return;
    unsigned optional = (point(order)-1) ^ mandatory;
    for (unsigned b = optional;; b = (b-1) & optional) {
        if (size(b) == need) {
            Graph a = parent;
            for (unsigned c = mandatory | b; c; c &= c-1) a.join(first(c),order);
            ++counts.extensions;
            require(!filter.possible(a,job.n,job.n), "larger coloring exists");
        }
        if (!b) break;
    }
}
extern "C" void summary810(nauty_counter total, double) {
    require(!summarized && total == counts.parents, "geng count mismatch");
    summarized = true;
}

namespace {
// In the parent of order h=n-1 every degree is >= d-1, so every
// complement degree is <= h-d. Equality nd=2m forces regularity before
// deletion, so parent degrees are then <= d. Enumerate the complement
// with exactly C(h,2)-(m-d) edges. The union of geng's residue classes
// is the complete enumeration for these fixed options and filters.
void run(Job j, int residue) {
    job = j;
    int h = j.n-1;
    int low = j.n*j.d == 2*j.m ? std::max(0,h-1-j.d) : 0;
    int high = std::min(h-1,h-j.d);
    std::string e = std::to_string(h*(h-1)/2-(j.m-j.d));
    std::string args[] = {"geng", "-q", "-d"+std::to_string(low),
        "-D"+std::to_string(high), std::to_string(h), e+":"+e,
        std::to_string(residue)+"/"+std::to_string(parts(j.n))};
    char *av[8]{};
    for (int i = 0; i < 7; ++i) av[i] = args[i].data();
    require(generate810(7,av) == 0 && summarized, "geng incomplete");
}

// Use a fresh process for each geng invocation (global generator state).
// A completed child sends a single small record. Check both its exit
// status and the record so premature termination cannot count as success.
struct Worker { pid_t pid; int fd; };
bool start(Worker &w, Job j, int residue) {
    int fds[2];
    if (pipe(fds) < 0) return false;
    pid_t pid = fork();
    if (pid == 0) {
        close(fds[0]);
        run(j,residue);
        ssize_t bytes = write(fds[1], &counts, sizeof counts);
        _exit(bytes == static_cast<ssize_t>(sizeof counts) ? 0 : 2);
    }
    close(fds[1]);
    if (pid < 0) { close(fds[0]); return false; }
    w = {pid, fds[0]};
    return true;
}

void verify(Job j, int workers, int only = -1) {
    Worker pool[8];
    Counts sum{};
    int total = only >= 0 ? 1 : parts(j.n);
    int active = 0, started = 0, done = 0;
    bool ok = true;
    while (active || (ok && started < total)) {
        while (ok && active < workers && started < total) {
            ok = start(pool[active], j, only >= 0 ? only : started);
            if (ok) { ++active; ++started; }
        }
        if (!active) break;
        int status = 0;
        pid_t pid;
        do { pid = waitpid(-1,&status,0); } while (pid < 0 && errno == EINTR);
        require(pid > 0, "waitpid failed");
        int i = 0;
        while (i < active && pool[i].pid != pid) ++i;
        require(i < active, "unexpected child");
        Counts result{};
        ssize_t bytes = read(pool[i].fd, &result, sizeof result);
        close(pool[i].fd);
        --active;
        if (i != active) pool[i] = pool[active];
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
            bytes != static_cast<ssize_t>(sizeof result)) {
            ok = false;
        } else {
            ++done;
            sum.parents += result.parents;
            sum.extensions += result.extensions;
        }
    }
    require(ok && done == total, "incomplete upper-bound search");
    std::fprintf(stderr, "n=%d d=%d completed=%d/%d parents=%llu extensions=%llu viable=0\n",
                 j.n, j.d, done, parts(j.n), static_cast<unsigned long long>(sum.parents),
                 static_cast<unsigned long long>(sum.extensions));
}
} // namespace

int main(int argc, char **argv) {
    if (argc == 5 && std::string(argv[1]) == "--shard") {
        // This diagnostic uses the preceding witness value only to select
        // a job. It does not certify the previous term or the entire row.
        int n = number(argv[2],4,MaxN);
        int d = number(argv[3],0,n-1);
        int r = number(argv[4],0,parts(n)-1);
        int prev = lower(n-1);
        Job j{n,lower(n)+1,d};
        require(admissible(j,prev), "degree outside search");
        std::fprintf(stderr, "diagnostic residue=%d\n", r);
        verify(j,1,r);
        return 0;
    }
    require(argc <= 3, "usage: 404345_01 [N [workers]] or 404345_01 --shard N d r");
    int last = argc >= 2 ? number(argv[1],1,MaxN) : MaxN;
    int workers = argc >= 3 ? number(argv[2],1,8) : 8;
    int value[MaxN+1]{};
    for (int n = 1; n <= last; ++n) {
        auto begin = std::chrono::steady_clock::now();
        int candidate = lower(n);
        if (n >= 4) {
            for (int d = 0; d < n; ++d) {
                Job j{n,candidate+1,d};
                if (admissible(j,value[n-1])) verify(j,workers);
            }
        }
        value[n] = candidate;
        std::chrono::duration<double> elapsed = std::chrono::steady_clock::now()-begin;
        std::fprintf(stderr, "a(%d) = %d verified in %.3f s\n", n, value[n], elapsed.count());
    }
    for (int n = 1; n <= last; ++n)
        require(std::printf("%d%s",value[n],n == last ? "\n" : ", ") >= 0, "output error");
    require(std::fflush(stdout) == 0 && !std::ferror(stdout), "output error");
}
