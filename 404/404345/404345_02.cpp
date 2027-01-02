/*
 A404345 (Erdos problem 810). Maximum number of edges in a simple graph
 on n vertices with an edge coloring using at most n colors such that
 every 4-cycle, including those with chords, has four different colors.

 Second verification method. It shares the uncolored witnesses, the
 minimum-degree reduction and the nauty generator with 404345_01.cpp.
 It decides conflicts pair by pair, copies the available color sets at
 each branch, and tests degrees after restoring the deleted vertex.
 There is no weighted bound, search timeout, or saved input file.

 Build with Clang and the nauty 2.9.3 source distribution on macOS/Linux.
 First, in the nauty directory: ./configure --enable-wordsize=32 CC=cc && make geng
 Then, in the directory of this file (Bash or zsh):

   nt=/path/to/nauty2_9_3
   (
     set -e
     tmp=$(mktemp -d)
     trap 'rm -f "$tmp/pair.o"; rmdir "$tmp"' EXIT
     cc -O3 -DWORDSIZE=32 -DMAXN=WORDSIZE -DGENG_MAIN=pair_geng \
       -DPREPRUNE=pair_early -DPRUNE=pair_prune -DOUTPROC=pair_extend \
       -DSUMMARY=pair_summary -c "$nt/geng.c" -o "$tmp/pair.o"
     clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
       -DWORDSIZE=32 -DMAXN=WORDSIZE -isystem "$nt" 404345_02.cpp "$tmp/pair.o" \
       "$nt"/{gtoolsW,nautyW1,nautilW1,naugraphW1,schreierW,naurng}.o -o 404345_02
   )

   ./404345_02                 # 1..14, up to 8 worker processes
   ./404345_02 12 4            # 1..12, up to 4 workers
   ./404345_02 --shard 14 7 3483  # diagnostic only: n, minimum degree, residue

 Only a complete run through the requested upper index prints terms
 (comma-separated on stdout). All progress and diagnostics go to stderr.
*/
#include <algorithm>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <nauty.h>

extern "C" int pair_geng(int, char **);

namespace {
constexpr int Limit = 14;
constexpr int Workers = 8;
using Bits = std::uint64_t;
using Set = unsigned;
static_assert(MAXN == 32 && WORDSIZE == 32 && sizeof(graph) == 4);
static_assert(std::numeric_limits<int>::digits >= 31);

void check(bool ok, const char *reason) {
    if (!ok) {
        std::fprintf(stderr,"A404345: %s\n",reason);
        std::exit(EXIT_FAILURE);
    }
}

int argument(const char *s, int low, int high) {
    int x = 0;
    const char *end = s + std::strlen(s);
    auto parsed = std::from_chars(s,end,x);
    check(parsed.ec == std::errc{} && parsed.ptr == end && x >= low && x <= high,
          "invalid argument or index outside the supported range");
    return x;
}

// Vertex and color masks need at most 14 bits. Edge masks use at most
// 63 bits so that even the one-past shift for the full mask is valid.
Set flag(int i) { return 1u << i; }
Bits mark(int i) { return Bits{1} << i; }
int pop(Bits b) { return __builtin_popcountll(b); }
int indexOf(Bits b) { return __builtin_ctzll(b); } // b != 0

struct Network {
    Set adj[Limit]{};
    bool linked(int i, int j) const { return (adj[i] & flag(j)) != 0; }
    void connect(int i, int j) {
        adj[i] |= flag(j);
        adj[j] |= flag(i);
    }
};

struct Link { int x,y; };

// Incident edges x-y and x-z lie on a 4-cycle iff y,z have a common
// neighbor other than x. Two disjoint edges would have to be opposite:
// the other two edges must form one of the two cross matchings.
// Hence a valid coloring is exactly a proper coloring of this conflict
// graph, even when additional edges join the four vertices.
bool clash(const Network &a, Link e, Link f) {
    int x=e.x, y=e.y, u=f.x, v=f.y;
    if (x == u) return (a.adj[y] & a.adj[v] & ~flag(x)) != 0;
    if (x == v) return (a.adj[y] & a.adj[u] & ~flag(x)) != 0;
    if (y == u) return (a.adj[x] & a.adj[v] & ~flag(y)) != 0;
    if (y == v) return (a.adj[x] & a.adj[u] & ~flag(y)) != 0;
    return (a.linked(x,u) && a.linked(y,v)) || (a.linked(x,v) && a.linked(y,u));
}

struct Painter {
    Link links[63];
    Bits incompatible[63];
    Set paint[63]; // one bit per assigned color, used to check witnesses
    int m, limit;
    Bits clique;
    int largest;

    // Start with a greedy clique, breaking ties by total conflict degree.
    // Each iteration keeps only common neighbors of the chosen vertices.
    void initialize(Bits p) {
        clique = 0;
        while (p) {
            int pick = indexOf(p), high = -1;
            for (Bits r=p; r; r &= r-1) {
                int i = indexOf(r);
                int score = 64*pop(incompatible[i] & p) + pop(incompatible[i]);
                if (score > high) { high = score; pick = i; }
            }
            clique |= mark(pick);
            p &= incompatible[pick];
        }
        largest = pop(clique);
    }

    // Among candidates P a clique has at most 1+maximum degree vertices.
    // A maximal clique of P contains the pivot or a nonneighbor of it,
    // since otherwise the pivot could be added. Branch on the first such
    // member, removing earlier choices from P. Only a real clique larger
    // than the palette rejects the graph here. A smaller seed would also
    // suffice for the exact coloring search.
    void strengthen(Bits p, Bits chosen, int depth) {
        if (depth > largest) { largest = depth; clique = chosen; }
        if (largest > limit || depth+pop(p) <= largest) return;
        int pivot = indexOf(p), high = -1;
        for (Bits r=p; r; r &= r-1) {
            int i=indexOf(r), degree=pop(p & incompatible[i]);
            if (degree > high) { high = degree; pivot = i; }
        }
        if (depth+high+1 <= largest) return;
        for (Bits r=p & ~incompatible[pivot]; r; r &= r-1) {
            int i = indexOf(r);
            p &= ~mark(i);
            strengthen(p & incompatible[i],chosen | mark(i),depth+1);
            if (largest > limit || depth+pop(p) <= largest) return;
        }
    }

    // Each unpainted edge admits exactly the colors not used by its
    // painted neighbors. Choose a smallest domain, breaking ties by
    // remaining degree. Both scores in this class are bounded by 64*63+63.
    // Used names form an initial segment; all unused names are equivalent
    // and available everywhere, so only the first new name need be tried.
    bool assign(Bits left, const Set *allowed, Set used) {
        if (!left) return true;
        int pick = indexOf(left), best = std::numeric_limits<int>::max();
        for (Bits r=left; r; r &= r-1) {
            int i = indexOf(r);
            if (!allowed[i]) return false;
            int cost = 64*pop(allowed[i]) - pop(incompatible[i] & left);
            if (cost < best) { best = cost; pick = i; }
        }
        left &= ~mark(pick);
        for (Set options=allowed[pick]; options; options &= options-1) {
            Set color = flag(indexOf(options));
            Set child[63];
            std::copy_n(allowed,m,child);
            for (Bits r=left & incompatible[pick]; r; r &= r-1)
                child[indexOf(r)] &= ~color;
            if (assign(left,child,used | color)) {
                paint[pick] = color;
                return true;
            }
            if (!(used & color)) break;
        }
        return false;
    }

    bool accepts(const Network &a, int order, int colors) {
        m = 0;
        limit = colors;
        for (int i=0; i<order; ++i) for (int j=i+1; j<order; ++j) {
            if (a.linked(i,j)) {
                check(m < 63,"edge mask too small");
                links[m] = {i,j};
                incompatible[m++] = 0;
            }
        }
        for (int i=0; i<m; ++i) for (int j=0; j<i; ++j) {
            if (clash(a,links[i],links[j])) {
                incompatible[i] |= mark(j);
                incompatible[j] |= mark(i);
            }
        }
        Bits all = mark(m)-1;
        initialize(all);
        strengthen(all,0,0);
        if (largest > limit) return false;

        // The clique needs distinct colors. A permutation of color names
        // fixes its colors in increasing edge order without losing solutions.
        Set allowed[63];
        std::fill_n(allowed,m,flag(colors)-1);
        Bits left = all & ~clique;
        int next = 0;
        for (Bits b=clique; b; b &= b-1) {
            int i = indexOf(b);
            paint[i] = flag(next++);
            for (Bits r=incompatible[i] & left; r; r &= r-1)
                allowed[indexOf(r)] &= ~paint[i];
        }
        return assign(left,allowed,flag(next)-1);
    }
};

// For each vertex in order a,b,... list its earlier neighbors.
// These graphs give candidates only. No colors or answers are supplied.
constexpr const char *witness[Limit+1][Limit] = {
    {}, {""}, {"","a"}, {"","a","ab"},
    {"", "", "ab", "abc"}, // 4
    {"", "", "a", "ab", "abcd"}, // 5
    {"", "", "a", "ab", "abc", "abcde"}, // 6
    {"", "", "", "ab", "acd", "abc", "abcdef"}, // 7
    {"", "", "", "a", "ab", "abc", "bcde", "abcdefg"}, // 8
    {"", "", "", "ab", "ac", "bcde", "abcd", "abcef", "abcdeg"}, // 9
    {"", "", "a", "b", "abc", "abd", "abcde", "abcdf", "acdefg", "bcdefh"}, // 10
    {"", "", "", "a", "b", "abcd", "abce", "abdef", "abdeg", "acdefgh", "bcdefgi"}, // 11
    {"", "a", "ab", "c", "bc", "acd", "ad", "bcdef", "bcdgh", "adefgh", "abefgij", "adegij"}, // 12
    {"", "", "ab", "c", "ab", "ad", "bdef", "befg", "adefgh", "bcdhi", "abcdefj", "abcfhjk", "acdegil"}, // 13
    {"", "a", "ab", "abc", "bcd", "ade", "acef", "bceg", "abfgh", "acfgi", "bdehij", "abfhik", "defgkl", "acdhjlm"}, // 14
};

// Independently walk the cycles in the colored witness. Use the least
// vertex as start and the smaller of its two cycle neighbors as second
// vertex, counting each cycle once (at most 3*C(14,4)=3003).
int lowerBound(int n) {
    Network a;
    int edges = 0;
    for (int i=0; i<n; ++i) {
        const char *row = witness[n][i];
        check(row != nullptr,"missing vertex");
        for (; *row; ++row) {
            int j = *row-'a';
            check(j >= 0 && j < i && !a.linked(i,j),"invalid witness edge");
            a.connect(i,j);
            ++edges;
        }
    }
    Painter solver;
    check(solver.accepts(a,n,n) && solver.m == edges,"invalid lower bound");
    Set label[Limit][Limit]{};
    for (int e=0; e<edges; ++e) {
        Link f = solver.links[e];
        Set c = solver.paint[e];
        check(pop(c) == 1 && c < flag(n),"color outside palette");
        label[f.x][f.y] = label[f.y][f.x] = c;
    }
    int cycles = 0;
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        if (!a.linked(i,j)) continue;
        for (int k=i+1; k<n; ++k) {
            if (!a.linked(j,k)) continue;
            for (int l=j+1; l<n; ++l) {
                if (!a.linked(k,l) || !a.linked(l,i)) continue;
                check(pop(label[i][j] | label[j][k] | label[k][l] | label[l][i]) == 4,
                      "repeated color on a 4-cycle");
                ++cycles;
            }
        }
    }
    std::fprintf(stderr,"n=%d witness edges=%d cycles=%d\n",n,edges,cycles);
    return edges;
}

int pairs(int n) { return n*(n-1)/2; }
int partitions(int n) {
    if (n == 14) return 4096;
    if (n == 13) return 64;
    if (n == 12) return 8;
    return 1;
}

// Deleting edges preserves all requirements. Thus to prove optimality
// it suffices to exclude m = witness size + 1. If the witness is complete
// (in particular n <= 3), even this many edges are impossible.
//
// In a putative solution delete a minimum-degree vertex (degree d).
// The average gives nd <= 2m. Among the remaining m-d edges some color
// occurs at most floor((m-d)/n) times, counting absent colors as well.
// Erasing that class gives a coloring with at most n-1 colors on n-1
// vertices, hence at most the previously established optimum edges.
struct Case {
    int n, m, d;
    bool needed(int previous) const {
        int edges = m-d;
        return d*n <= 2*m && edges >= 0 && edges <= pairs(n-1)
               && edges-edges/n <= previous;
    }
};

// Counters are for one fixed n,d. Padding parents by isolates to order 13
// preserves isomorphism distinctions. By Burnside, permutations with
// i fixed points (at most 13!/i! such permutations) have at most
// f=C(i,2)+floor((13-i)/2) fixed pairs. The other orbits on pairs have
// at least two members, hence at most floor((78+f)/2) orbits in total.
// Summing 2^floor((78+f)/2)/i! for i=0..13 gives <8*10^13 parents.
// At most C(13,6)=1716 extensions per parent keep both totals below 2^58.
struct Tally {
    std::uint64_t parents = 0, extensions = 0;
};
Case current{};
Tally result;
bool completed = false;
Painter test;

Network decode(const graph *g, int h) {
    Network a;
    for (int i=0; i<h; ++i) for (int j=0; j<i; ++j)
        if (!ISELEMENT(&g[i],j)) a.connect(i,j);
    return a;
}
} // namespace

// geng adds vertices to the complement. Old edges do not change, so a
// valid final coloring restricts to a valid coloring of every prefix.
// The common neighbors of i,j in the original graph are exactly those
// other vertices adjacent to neither in the complement. If there are
// c >= 2, all 2c edges from i,j to them need different colors: any pair
// is on a cycle through i,j and two of these neighbors. For n >= 4 the
// test 2c > n implies c >= 2. A prefix cannot have c > h-2.
extern "C" int pair_early(graph *g, int h, int target) {
    check(target == current.n-1 && h <= target,"wrong prefix size");
    if (2*(h-2) <= current.n) return 0;
    for (int i=1; i<h; ++i) for (int j=0; j<i; ++j) {
        graph excluded = g[i] | g[j] | BITT[i] | BITT[j];
        if (2*(h-pop(excluded)) > current.n) return 1;
    }
    return 0;
}

extern "C" int pair_prune(graph *g, int h, int target) {
    check(target == current.n-1 && h <= target,"wrong parent size");
    if (h < target && h < 11) return 0; // skipping a test only costs work
    return !test.accepts(decode(g,h),h,current.n);
}

// Each unlabeled parent needs only one representative. Relabeling its
// vertices permutes the d-subsets. Restore every possible neighborhood
// of the deleted vertex, then test the minimum degree of the result.
extern "C" void pair_extend(FILE *, graph *g, int h) {
    check(h == current.n-1,"wrong output size");
    Network a = decode(g,h);
    int d = current.m;
    for (int i=0; i<h; ++i) for (int j=0; j<i; ++j)
        if (a.linked(i,j)) --d;
    check(d == current.d,"unexpected parent edge count");
    ++result.parents;
    for (Set neighbors=0; neighbors<flag(h); ++neighbors) {
        if (pop(neighbors) != d) continue;
        Network b = a;
        for (int i=0; i<h; ++i) if (neighbors & flag(i)) b.connect(h,i);
        bool valid = true;
        for (int i=0; i<h; ++i) {
            if (pop(b.adj[i]) < d) { valid = false; break; }
        }
        if (!valid) continue;
        ++result.extensions;
        check(!test.accepts(b,h+1,h+1),"a larger feasible graph was found");
    }
}

extern "C" void pair_summary(nauty_counter count, double) {
    check(!completed && count == result.parents,"inconsistent generator count");
    completed = true;
}

namespace {
// Every parent degree is at least d-1, so the complement has maximum
// degree at most h-d, h=n-1. When nd=2m the original graph is regular;
// each parent degree is then at most d, giving a second bound.
// All residue classes together enumerate the full set of allowed
// complements up to isomorphism, using the same filters in each class.
void enumerate(Case task, int residue) {
    current = task;
    int h = task.n-1;
    int excess = 2*task.m-task.n*task.d;
    int low = excess == 0 ? std::max(0,h-1-task.d) : 0;
    int high = std::min(h-1,h-task.d);
    std::string edges = std::to_string(pairs(h)-task.m+task.d);
    std::string args[] = {"geng","-q","-d"+std::to_string(low),"-D"+std::to_string(high),
        std::to_string(h),edges+":"+edges,
        std::to_string(residue)+"/"+std::to_string(partitions(task.n))};
    char *av[8]{};
    for (int i=0; i<7; ++i) av[i] = args[i].data();
    check(pair_geng(7,av) == 0 && completed,"incomplete geng traversal");
}

// One fresh process per residue isolates geng's global state. A child
// writes only one small record to its own pipe. Require both the record
// and normal exit; a crash or interrupted search never proves a bound.
struct Child { pid_t pid; int input, residue; };
static_assert(sizeof(Tally) <= 512); // POSIX minimum PIPE_BUF

bool launch(Case task, int residue, Child &child) {
    int channel[2];
    if (pipe(channel) != 0) return false;
    pid_t pid = fork();
    if (pid == 0) {
        close(channel[0]);
        enumerate(task,residue);
        ssize_t sent = write(channel[1],&result,sizeof result);
        _exit(sent == static_cast<ssize_t>(sizeof result) ? 0 : 1);
    }
    close(channel[1]);
    if (pid < 0) { close(channel[0]); return false; }
    child = {pid,channel[0],residue};
    return true;
}

bool collect(Child &child, int status, Tally &total) {
    Tally local;
    ssize_t bytes;
    do { bytes = read(child.input,&local,sizeof local); }
    while (bytes < 0 && errno == EINTR);
    close(child.input);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
        bytes != static_cast<ssize_t>(sizeof local)) return false;
    total.parents += local.parents;
    total.extensions += local.extensions;
    return true;
}

void verify(Case task, int jobs, int single = -1) {
    int parts = partitions(task.n);
    int required = single < 0 ? parts : 1;
    Child pool[Workers];
    Tally sum;
    int active = 0, next = 0, finished = 0;
    bool ok = true;
    while (finished < required) {
        while (ok && next < required && active < jobs) {
            int residue = single < 0 ? next : single;
            if (!launch(task,residue,pool[active])) { ok = false; break; }
            ++next;
            ++active;
        }
        if (active == 0) break;
        int status = 0;
        pid_t pid;
        do { pid = waitpid(-1,&status,0); } while (pid < 0 && errno == EINTR);
        check(pid > 0,"cannot wait for worker");
        int slot = 0;
        while (slot < active && pool[slot].pid != pid) ++slot;
        check(slot < active,"unrecognized worker");
        if (collect(pool[slot],status,sum)) {
            ++finished;
            if (required > 256 && finished % 256 == 0 && finished < required)
                std::fprintf(stderr,"n=%d d=%d progress=%d/%d\n",
                             task.n,task.d,finished,required);
        } else {
            std::fprintf(stderr,"failed n=%d d=%d residue=%d\n",
                         task.n,task.d,pool[slot].residue);
            ok = false; // drain other workers before refusing the result
        }
        --active;
        if (slot < active) pool[slot] = pool[active];
    }
    check(ok && finished == required,"incomplete upper-bound search");
    std::fprintf(stderr,"n=%d d=%d completed=%d/%d parents=%llu extensions=%llu viable=0\n",
                 task.n,task.d,finished,parts,static_cast<unsigned long long>(sum.parents),
                 static_cast<unsigned long long>(sum.extensions));
}
} // namespace

int main(int argc, char **argv) {
    if (argc == 5 && std::strcmp(argv[1],"--shard") == 0) {
        // Select one diagnostic case using the preceding witness size.
        // This does not establish the previous optimum or certify a term.
        int n = argument(argv[2],4,Limit);
        int d = argument(argv[3],0,n-1);
        int r = argument(argv[4],0,partitions(n)-1);
        int previous = lowerBound(n-1);
        Case task{n,lowerBound(n)+1,d};
        check(task.needed(previous),"degree outside the enumeration");
        std::fprintf(stderr,"diagnostic residue=%d\n",r);
        verify(task,1,r);
        return 0;
    }
    check(argc <= 3,"usage: 404345_02 [N [workers]] or 404345_02 --shard N d r");
    int last = argc > 1 ? argument(argv[1],1,Limit) : Limit;
    int jobs = argc > 2 ? argument(argv[2],1,Workers) : Workers;
    int previous = 0;
    std::string terms;
    for (int n=1; n<=last; ++n) {
        auto start = std::chrono::steady_clock::now();
        int value = lowerBound(n);
        if (value < pairs(n)) {
            for (int d=0; d<n; ++d) {
                Case task{n,value+1,d};
                if (task.needed(previous)) verify(task,jobs);
            }
        }
        std::chrono::duration<double> elapsed = std::chrono::steady_clock::now()-start;
        std::fprintf(stderr,"a(%d) = %d verified in %.3f s\n",n,value,elapsed.count());
        previous = value;
        if (n > 1) terms += ", ";
        terms += std::to_string(value);
    }
    check(std::puts(terms.c_str()) >= 0 && std::fflush(stdout) == 0 && !std::ferror(stdout),
          "cannot write the sequence");
    return 0;
}
