/*
 * A403869. Maximum number of edges in a simple graph on n vertices
 * containing no 1-subdivision of K_4 as a (not necessarily induced)
 * subgraph. Erdős Problem 1021, k = 4.
 *
 * cc -O3 -std=c17 -Wall -Wextra -Wpedantic -Werror -pthread 403869_01.c -o 403869_01
 * ./403869_01 [last_n [threads]]     1..24 (default 14), 1..64 (default 1)
 * Requires Clang or GCC and POSIX threads. No input files.
 * Progress goes to stderr, the complete sequence to stdout.
 * Larger searches can take a very long time. There is no time limit.
 * Only completed searches certify maxima.
 */
#include <pthread.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 24, BASE = 9, BUCKETS = 65521 };
typedef unsigned Mask;
typedef struct {
    Mask adj[MAX_N];
    int edges;
} Graph;

/* At most 24 bits per set, 276 edges, degree 23, degree sum 552.
 * All recursion is bounded: at most 24 graph orders with at most
 * 24 subset choices on the stack per order, plus six matching steps.
 * Signatures for the isomorphism table are used only through BASE.
 * They have one four-bit field per degree plus one for the vertex. */
_Static_assert(MAX_N <= 24 && BASE == 9, "check mask and signature sizes");
_Static_assert(sizeof(Mask) >= 4, "need 32-bit unsigned int");

static Mask bit(int i)
{
    return 1u << i;
}

static int size(Mask s)
{
    return __builtin_popcount(s);
}

static int first(Mask s)   /* only for nonempty masks */
{
    return __builtin_ctz(s);
}

static void join(Graph *g, int u, int v)
{
    g->adj[u] |= bit(v);
    g->adj[v] |= bit(u);
    ++g->edges;
}

/* Assign distinct internal vertices to pairs i through 5. Start at
 * i = 0 for all six pairs, or i = 1 in conflict(), where the new
 * vertex already subdivides one pair and is outside the parent.
 * Try each option for a pair with the fewest choices. Recursive swaps
 * only permute the remaining pairs, so backtracking needs no undo. */
static bool assign(Mask options[6], int i, Mask used)
{
    if (i == 6) return true;
    int best = i;
    int count = MAX_N + 1;
    for (int j = i; j < 6; ++j) {
        int k = size(options[j] & ~used);
        if (k == 0) return false;
        if (k < count) {
            count = k;
            best = j;
        }
    }
    Mask tmp = options[best];
    options[best] = options[i];
    options[i] = tmp;
    for (Mask s = tmp & ~used; s; s &= s - 1u)
        if (assign(options, i + 1, used | bit(first(s)))) return true;
    return false;
}

/* The four original vertices have degree at least three. Each of
 * their six pairs needs a different common neighbor outside the four.
 * Extra edges, including edges within the four, are allowed. */
static bool contains_g4(const Graph *g, int n)
{
    if (n < 10) return false;
    Mask possible = 0;
    for (int i = 0; i < n; ++i)
        if (size(g->adj[i]) >= 3) possible |= bit(i);
    for (Mask a = possible; a; a &= a - 1u)
    for (Mask b = a & (a - 1u); b; b &= b - 1u)
    for (Mask c = b & (b - 1u); c; c &= c - 1u)
    for (Mask d = c & (c - 1u); d; d &= d - 1u) {
        int i = first(a), j = first(b), k = first(c), l = first(d);
        Mask outside = ~(bit(i) | bit(j) | bit(k) | bit(l));
        Mask p = g->adj[i] & outside, q = g->adj[j] & outside;
        Mask r = g->adj[k] & outside, s = g->adj[l] & outside;
        Mask opts[6] = {p & q, p & r, p & s, q & r, q & s, r & s};
        Mask all = opts[0] | opts[1] | opts[2] | opts[3] | opts[4] | opts[5];
        if (size(all) >= 6 && assign(opts, 0, 0)) return true;
    }
    return false;
}

/* G_4 has ten vertices, so K_n is optimal for n < 10. For larger n,
 * use a construction as a lower bound only after checking it is
 * G_4-free. The search must still establish optimality. */
static int lower_bound(int n)
{
    if (n < 10) return n * (n - 1) / 2;
    if (n > 17) {
        /* Consecutive cliques in the chain share one vertex and no
         * edges. For n-1 = q*step + r with 0 <= r < step, the edge
         * count is q*C(step+1,2) + C(r+1,2). */
        int bound = 0;
        for (int step = 1; step <= 8; ++step) {
            Graph g = {0};
            for (int a = 0; a < n - 1; a += step)
                for (int i = a; i < n && i <= a + step; ++i)
                    for (int j = i + 1; j < n && j <= a + step; ++j)
                        join(&g, i, j);
            if (g.edges > bound && !contains_g4(&g, n)) bound = g.edges;
        }
        /* Two K_9s meet at vertex 8. The r = n-17 remaining vertices
         * form a clique and each joins 0 and 16, giving 72+2*r+C(r,2)
         * edges. At n = 24 this candidate fails the G_4 test. Take
         * branches 0,16,17,18, use 8 for the pair {0,16}, and use
         * 19 through 23 in any order for the other five pairs. */
        Graph h = {0};
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (j <= 8 || (i >= 8 && j <= 16) ||
                    (j >= 17 && (i == 0 || i >= 16))) join(&h, i, j);
        if (h.edges > bound && !contains_g4(&h, n)) bound = h.edges;
        return bound;
    }
    /* Two cliques of orders a and b = n-a+overlap share a vertex
     * or an edge, giving C(a,2) + C(b,2) - C(overlap,2) edges. */
    int best = 0;
    for (int overlap = 1; overlap <= 2; ++overlap) {
        for (int a = overlap; a <= 9; ++a) {
            int start = a - overlap;
            if (n - start > 9) continue;
            Graph g = {0};
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (j < a || i >= start) join(&g, i, j);
            if (g.edges > best && !contains_g4(&g, n)) best = g.edges;
        }
    }
    return best;
}

/* Keep one representative per isomorphism class in each layer.
 * Buckets and vertex signatures merely narrow the comparisons. Only
 * an explicit adjacency-preserving bijection can discard a duplicate. */
typedef struct Entry {
    Graph g;
    uint64_t sig[BASE];
    struct Entry *next;
} Entry;

typedef struct {
    Entry *bucket[BUCKETS];
} Layer;

static bool isomorphic(const Entry *x, const Entry *y, int n,
                       int i, int map[MAX_N], Mask taken)
{
    if (i == n) return true;
    for (int j = 0; j < n; ++j) {
        if ((taken & bit(j)) || x->sig[i] != y->sig[j]) continue;
        int k = 0;
        while (k < i && ((x->g.adj[i] >> k) & 1u) ==
                         ((y->g.adj[j] >> map[k]) & 1u)) ++k;
        if (k != i) continue;
        map[i] = j;
        if (isomorphic(x, y, n, i + 1, map, taken | bit(j))) return true;
    }
    return false;
}

static void out_of_memory(void)
{
    fputs("Out of memory. Search incomplete.\n", stderr);
    exit(EXIT_FAILURE);
}

static void insert(Layer *layer, const Graph *g, int n)
{
    if (n < 1 || n > BASE) abort();
    Entry x = {.g = *g};
    uint64_t hash = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t sig = (uint64_t)size(g->adj[i]) << (4 * BASE);
        for (Mask s = g->adj[i]; s; s &= s - 1u)
            sig += UINT64_C(1) << (4 * size(g->adj[first(s)]));
        x.sig[i] = sig;
        uint64_t h = sig % BUCKETS;
        hash += h * h;   /* at most 9 * (BUCKETS - 1)^2 */
    }
    size_t index = hash % BUCKETS;
    int map[MAX_N];
    for (Entry *p = layer->bucket[index]; p; p = p->next)
        if (isomorphic(&x, p, n, 0, map, 0)) return;
    Entry *p = malloc(sizeof *p);
    if (!p) out_of_memory();
    x.next = layer->bucket[index];
    *p = x;
    layer->bucket[index] = p;
}

/* Add a vertex of minimum degree d in the child. Old degrees can
 * rise by at most one, and all old vertices of degree d-1 must be
 * neighbors. Trying all such sets in one representative suffices:
 * a relabeling of the parent carries its possible sets bijectively. */
static void extend(const Graph *g, int n, int need, Layer *next)
{
    if (n < 2 || n > BASE) abort();
    int delta = n - 1;
    Mask low = 0;
    for (int i = 0; i < n - 1; ++i) {
        int deg = size(g->adj[i]);
        if (deg < delta) {
            delta = deg;
            low = 0;
        }
        if (deg == delta) low |= bit(i);
    }
    for (Mask s = 0; s < bit(n - 1); ++s) {
        int d = size(s);
        if (d > delta + 1 || (d > delta && (s & low) != low)) continue;
        int e = g->edges + d;
        if (e < need) continue;
        Graph child = *g;
        for (Mask t = s; t; t &= t - 1u) join(&child, n - 1, first(t));
        insert(next, &child, n);
    }
}

/* A copy of G_4 in a child of a G_4-free parent must use the new
 * vertex v. If the parent supplies branches i,j,k,l and distinct
 * internal vertices for the five pairs other than {i,j}, joining v
 * to both i and j completes a copy. A G_4-free extension must then
 * omit at least one of those two edges. */
static bool conflict(const Graph *g, Mask branches, int i, int j)
{
    Mask rest = branches & ~(bit(i) | bit(j));
    for (Mask a = rest; a; a &= a - 1u)
    for (Mask b = a & (a - 1u); b; b &= b - 1u) {
        int k = first(a), l = first(b);
        Mask outside = ~(bit(i) | bit(j) | bit(k) | bit(l));
        Mask p = g->adj[i] & outside, q = g->adj[j] & outside;
        Mask r = g->adj[k] & outside, s = g->adj[l] & outside;
        Mask opts[6] = {0, p & r, p & s, q & r, q & s, r & s};
        if (!opts[1] || !opts[2] || !opts[3] || !opts[4] || !opts[5]) continue;
        if (size(opts[1] | opts[2] | opts[3] | opts[4] | opts[5]) >= 5 &&
            assign(opts, 1, 0)) return true;
    }
    return false;
}

/* Remaining case: the new vertex is a branch. Its three partners
 * must have degree >= 3 in the child. Their mutual edges in K_4 and
 * the three edges to v need six distinct representatives in the parent. */
static bool new_branch(const Graph *g, Mask branches, Mask neighbors)
{
    if (size(neighbors) < 3) return false;
    for (Mask a = branches; a; a &= a - 1u)
    for (Mask b = a & (a - 1u); b; b &= b - 1u)
    for (Mask c = b & (b - 1u); c; c &= c - 1u) {
        int i = first(a), j = first(b), k = first(c);
        Mask outside = ~(bit(i) | bit(j) | bit(k));
        Mask p = g->adj[i] & outside, q = g->adj[j] & outside;
        Mask r = g->adj[k] & outside;
        Mask opts[6] = {p & q, p & r, q & r, p & neighbors,
                        q & neighbors, r & neighbors};
        if (assign(opts, 0, 0)) return true;
    }
    return false;
}

typedef struct {
    int last, best[MAX_N + 1], lower[MAX_N + 1], need[MAX_N + 1];
} Search;

typedef struct {
    const Graph *g;
    int n, delta, minimum;
    Mask low, branches, degree_two;
    Mask tested[MAX_N], bad[MAX_N], twins[MAX_N];
} Step;

/* Among minimum-degree vertices, delete one minimizing the sum of
 * its neighbors' degrees (at most 23^2). Every nonempty graph has
 * such a vertex. Repeating this deletion down to BASE and reversing
 * the order gives a construction that passes the weight test, which
 * rejects only strictly larger sums and therefore allows ties. */
static int weight(const Graph *g, Mask neighbors)
{
    int sum = 0;
    for (Mask s = neighbors; s; s &= s - 1u) sum += size(g->adj[first(s)]);
    return sum;
}

static void descend(Search *search, const Graph *g, int n);

static void try_set(Search *search, const Step *step, Mask set)
{
    int n = step->n, d = size(set);
    if (d > step->delta && (set & step->low) != step->low) return;
    const Graph *g = step->g;
    int e = g->edges + d;
    if (n == search->last && e <= search->best[n]) return;

    Graph child = *g;
    for (Mask s = set; s; s &= s - 1u) join(&child, n - 1, first(s));
    if (d >= step->delta) {
        int w = weight(&child, set);
        for (int i = 0; i < n - 1; ++i)
            if (size(child.adj[i]) == d && weight(&child, child.adj[i]) < w)
                return;
    }
    if (new_branch(g, step->branches | (set & step->degree_two), set)) return;
    if (e > search->best[n]) {
        /* Recheck the whole candidate with the full test, without
         * assuming its parent was free or distinguishing the new vertex. */
        if (contains_g4(&child, n)) {
            fputs("Inconsistent forbidden-subgraph tests.\n", stderr);
            exit(EXIT_FAILURE);
        }
        search->best[n] = e;
    }
    if (n < search->last) descend(search, &child, n + 1);
}

/* Enumerate independent neighborhoods in the conflict graph. Test
 * pairs lazily, once per parent. Two old vertices with identical
 * neighbors outside the pair are interchangeable. After skipping one
 * of them we may skip all its twins in that exclusion branch. */
static void choose(Search *search, Step *step, Mask set, Mask rest)
{
    int d = size(set);
    /* At the largest possible degree all old vertices of minimum
     * degree are compulsory. Abandon the branch if any is lost. */
    if (step->minimum > step->delta && (step->low & ~(set | rest))) return;
    if (d >= step->minimum) try_set(search, step, set);
    if (d >= step->delta + 1) return;
    while (rest && d + size(rest) >= step->minimum) {
        int i = first(rest);
        rest &= rest - 1u;
        /* At d == delta the next inclusion is the final one. */
        if (d < step->delta) {
            Mask untested = rest & ~step->tested[i];
            for (Mask t = untested; t; t &= t - 1u) {
                int j = first(t);
                if (conflict(step->g, step->branches, i, j)) step->bad[i] |= bit(j);
            }
            step->tested[i] |= untested;
        }
        choose(search, step, set | bit(i), rest & ~step->bad[i]);
        if (step->minimum > step->delta && (step->low & bit(i))) break;
        rest &= ~step->twins[i];
    }
}

static void descend(Search *search, const Graph *g, int n)
{
    /* From order n-1 to m, add r = m-n+1 vertices. Each is a
     * minimum-degree vertex when added, so after the first degree d
     * the next degrees are at most d+1,...,d+r-1. Reaching goal
     * requires g->edges + r*d + C(r,2) >= goal. Take the minimum
     * required d over m, since reaching any one target is enough to
     * keep the branch. The child must also meet need[n] regardless
     * of the target. Products here are at most 24^2. */
    if (n <= BASE || n > MAX_N) abort();
    int minimum = MAX_N;
    for (int m = n; m <= search->last; ++m) {
        int r = m - n + 1;
        int goal = search->best[m] + 1;
        if (goal < search->lower[m]) goal = search->lower[m];
        int gap = goal - g->edges - r * (r - 1) / 2;
        int d = gap <= 0 ? 0 : (gap + r - 1) / r;
        if (d < minimum) minimum = d;
    }
    if (minimum < search->need[n] - g->edges) minimum = search->need[n] - g->edges;
    Step step = {.g = g, .n = n, .minimum = minimum, .delta = n - 1};
    for (int i = 0; i < n - 1; ++i) {
        int deg = size(g->adj[i]);
        if (deg < step.delta) {
            step.delta = deg;
            step.low = 0;
        }
        if (deg == step.delta) step.low |= bit(i);
        if (deg >= 3) step.branches |= bit(i);
        if (deg == 2) step.degree_two |= bit(i);
        for (int j = 0; j < i; ++j)
            if (((g->adj[i] ^ g->adj[j]) & ~(bit(i) | bit(j))) == 0)
                step.twins[j] |= bit(i);
    }
    if (minimum > step.delta + 1) return;
    if (minimum > step.delta && size(step.low) > step.delta + 1) return;
    choose(search, &step, 0, bit(n - 1) - 1u);
}

/* Each nine-vertex root is independent. A worker uses only its own
 * witnessed bounds for pruning. The maxima are combined after all
 * workers finish. The mutex assigns disjoint batches of buckets. */
enum { MAX_THREADS = 64, BATCH = 16 };
typedef struct {
    Layer *roots;
    int next;
    uint64_t total, done;
    pthread_mutex_t lock;
} Jobs;

typedef struct {
    Jobs *jobs;
    Search search;
} Worker;

static void check_thread(int rc)
{
    if (rc != 0) {
        fprintf(stderr, "Thread error %d. Search incomplete.\n", rc);
        exit(EXIT_FAILURE);
    }
}

static void *work(void *arg)
{
    Worker *worker = arg;
    Jobs *jobs = worker->jobs;
    uint64_t processed = 0;
    for (;;) {
        check_thread(pthread_mutex_lock(&jobs->lock));
        uint64_t before = jobs->done;
        jobs->done += processed;
        if (before / 10000 != jobs->done / 10000)
            fprintf(stderr, "Base graphs processed: %" PRIu64 "/%" PRIu64 "\n",
                    jobs->done, jobs->total);
        int begin = jobs->next;
        int end = begin + BATCH;
        if (end > BUCKETS) end = BUCKETS;
        jobs->next = end;
        check_thread(pthread_mutex_unlock(&jobs->lock));
        if (begin == end) return NULL;
        processed = 0;
        for (int i = begin; i < end; ++i) {
            Entry *p = jobs->roots->bucket[i];
            while (p) {
                Entry *after = p->next;
                descend(&worker->search, &p->g, BASE + 1);
                free(p);
                p = after;
                ++processed;
            }
        }
    }
}

static void solve(int last, int threads, int best[MAX_N + 1])
{
    Search search = {.last = last};
    for (int n = 1; n <= last; ++n) {
        search.need[n] = search.lower[n] = lower_bound(n);
        if (n <= BASE) best[n] = search.lower[n];
    }
    if (last <= BASE) return;
    /* Deleting a minimum-degree vertex leaves >= e - floor(2e/n)
     * edges. This is nondecreasing in e. Retain the smallest threshold
     * needed by any requested order, including equality to recover
     * lower-bound witnesses by exhaustive search. */
    for (int n = last; n >= 2; --n) {
        int parent = search.need[n] - 2 * search.need[n] / n;
        if (parent < search.need[n - 1]) search.need[n - 1] = parent;
    }
    Layer *prev = calloc(1, sizeof *prev);
    if (!prev) out_of_memory();
    Graph empty = {0};
    insert(prev, &empty, 1);
    for (int n = 2; n <= BASE; ++n) {
        Layer *next = calloc(1, sizeof *next);
        if (!next) out_of_memory();
        for (int i = 0; i < BUCKETS; ++i) {
            Entry *p = prev->bucket[i];
            while (p) {
                Entry *after = p->next;
                extend(&p->g, n, search.need[n], next);
                free(p);
                p = after;
            }
        }
        free(prev);
        prev = next;
    }

    /* No layers stored beyond order nine. Beyond BASE the search
     * tolerates duplicates, so no canonical labeling is required. */
    /* At most 2^36 labeled simple graphs on nine vertices, even
     * before isomorphism rejection. No counters for the deeper DFS. */
    Jobs jobs = {.roots = prev, .lock = PTHREAD_MUTEX_INITIALIZER};
    for (int i = 0; i < BUCKETS; ++i)
        for (Entry *p = prev->bucket[i]; p; p = p->next) ++jobs.total;
    fprintf(stderr, "Searching through n=%d from %" PRIu64 " base graphs (%d threads)\n",
            last, jobs.total, threads);
    pthread_t ids[MAX_THREADS];
    Worker workers[MAX_THREADS];
    for (int i = 0; i < threads; ++i) {
        workers[i].jobs = &jobs;
        workers[i].search = search;
    }
    for (int i = 1; i < threads; ++i)
        check_thread(pthread_create(&ids[i], NULL, work, &workers[i]));
    work(&workers[0]);
    for (int i = 1; i < threads; ++i)
        check_thread(pthread_join(ids[i], NULL));
    check_thread(pthread_mutex_destroy(&jobs.lock));
    if (jobs.done != jobs.total) {
        fputs("Incomplete root enumeration.\n", stderr);
        exit(EXIT_FAILURE);
    }
    free(prev);
    for (int n = BASE + 1; n <= last; ++n) {
        for (int i = 0; i < threads; ++i)
            if (workers[i].search.best[n] > best[n]) best[n] = workers[i].search.best[n];
        if (best[n] < search.lower[n] || best[n] == 0) {
            fprintf(stderr, "Search failed to recover a lower bound at n=%d.\n", n);
            exit(EXIT_FAILURE);
        }
        fprintf(stderr, "a(%d) = %d\n", n, best[n]);
    }
}

/* Checking after each digit bounds the next step by 649. */
static int argument(const char *s, int limit)
{
    int value = 0;
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') return 0;
        value = 10 * value + (*s - '0');
        if (value > limit) return 0;
    }
    return value;
}

int main(int argc, char **argv)
{
    int last = argc > 1 ? argument(argv[1], MAX_N) : 14;
    int threads = argc > 2 ? argument(argv[2], MAX_THREADS) : 1;
    if (argc > 3 || !last || !threads) {
        fprintf(stderr, "Usage: %s [last_n [threads]] (1..%d, 1..%d)\n",
                argv[0], MAX_N, MAX_THREADS);
        return EXIT_FAILURE;
    }
    int best[MAX_N + 1] = {0};
    solve(last, threads, best);
    for (int n = 1; n <= last; ++n)
        if (printf("%s%d", n == 1 ? "" : ", ", best[n]) < 0) return EXIT_FAILURE;
    if (putchar('\n') == EOF || fflush(stdout) == EOF) return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
