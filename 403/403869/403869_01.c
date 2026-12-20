/*
 * A403869. Maximum number of edges in a simple graph on n vertices
 * containing no 1-subdivision of K_4 as a (not necessarily induced)
 * subgraph. Erdős Problem 1021, k = 4.
 *
 * cc -O3 -std=c17 -Wall -Wextra -Wpedantic -Werror 403869_01.c -o 403869_01
 * ./403869_01 [last_n]      1 <= last_n <= 14 (default 14)
 * Requires Clang or GCC for bit operations. No input files or libraries.
 * Progress goes to stderr, the complete sequence to stdout.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 14, BUCKETS = 65521 };
typedef unsigned Mask;
typedef struct {
    Mask adj[MAX_N];
    int edges;
} Graph;

/* At most 14 bits per set, 91 edges, degree 13 and degree sum 182.
 * A vertex signature uses one 4-bit field per possible neighbor degree
 * and one more for the vertex degree. Every field is at most 13. */
_Static_assert(MAX_N <= 14, "check signature and mask sizes");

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

/* Can the six pairs be assigned distinct internal vertices? Pick a
 * remaining pair with the fewest options and try each option. Swaps
 * only permute the unassigned suffix, even on a failed recursive call. */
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

/* Below ten vertices the complete graph works. For larger orders try
 * two cliques (each of order at most nine) meeting in a vertex or an
 * edge. Test every proposed improvement against the forbidden graph. */
static int lower_bound(int n)
{
    if (n < 10) return n * (n - 1) / 2;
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
    uint64_t sig[MAX_N];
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
    Entry x = {.g = *g};
    uint64_t hash = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t sig = (uint64_t)size(g->adj[i]) << (4 * MAX_N);
        for (Mask s = g->adj[i]; s; s &= s - 1u)
            sig += UINT64_C(1) << (4 * size(g->adj[first(s)]));
        x.sig[i] = sig;
        uint64_t h = sig % BUCKETS;
        hash += h * h;   /* at most 14 * (BUCKETS - 1)^2 */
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
static void extend(const Graph *g, int n, int need, int *best, Layer *next)
{
    if (n < 2 || n > MAX_N) abort();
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
        if (e < need || (!next && e <= *best)) continue;
        Graph child = *g;
        for (Mask t = s; t; t &= t - 1u) join(&child, n - 1, first(t));
        if (contains_g4(&child, n)) continue;
        if (e > *best) *best = e;
        if (next) insert(next, &child, n);
    }
}

static void solve(int last, int best[MAX_N + 1])
{
    int lower[MAX_N + 1], need[MAX_N + 1];
    for (int n = 1; n <= last; ++n) {
        lower[n] = lower_bound(n);
        need[n] = lower[n];
        best[n] = n < 10 ? lower[n] : 0;
    }
    if (last < 10) return;

    /* Keep graphs meeting or improving a bound, along with all
     * its ancestors obtained by deleting a minimum-degree vertex.
     * For e edges this deletion leaves >= e - floor(2e/n) edges.
     * This expression is nondecreasing in e for n >= 2. Propagating
     * the smaller threshold backwards serves all requested orders.
     * Deletion cannot create a G_4, so every required parent survives. */
    for (int n = last; n >= 2; --n) {
        int parent = need[n] - 2 * need[n] / n;
        if (parent < need[n - 1]) need[n - 1] = parent;
    }

    Layer *prev = calloc(1, sizeof *prev);
    if (!prev) out_of_memory();
    Graph empty = {0};
    insert(prev, &empty, 1);
    for (int n = 2; n <= last; ++n) {
        Layer *next = NULL;
        if (n < last) {
            next = calloc(1, sizeof *next);
            if (!next) out_of_memory();
        }
        for (int i = 0; i < BUCKETS; ++i) {
            Entry *p = prev->bucket[i];
            while (p) {
                Entry *after = p->next;
                extend(&p->g, n, need[n], &best[n], next);
                free(p);
                p = after;
            }
        }
        free(prev);
        prev = next;
        if (n >= 10) {
            /* Constructions only set pruning thresholds. Require an
             * actual search witness even when the bound is sharp. */
            if (best[n] < lower[n] || best[n] == 0) {
                fprintf(stderr, "Search failed to recover a lower bound at n=%d.\n", n);
                exit(EXIT_FAILURE);
            }
            fprintf(stderr, "a(%d) = %d\n", n, best[n]);
        }
    }
}

int main(int argc, char **argv)
{
    int last = MAX_N;
    if (argc == 2) {
        /* The check after each digit bounds the next step by 149. */
        last = 0;
        for (const char *p = argv[1]; *p; ++p) {
            if (*p < '0' || *p > '9') goto usage;
            last = 10 * last + (*p - '0');
            if (last > MAX_N) goto usage;
        }
    }
    if (argc > 2 || last < 1) goto usage;
    int best[MAX_N + 1] = {0};
    solve(last, best);
    for (int n = 1; n <= last; ++n)
        if (printf("%s%d", n == 1 ? "" : ", ", best[n]) < 0) return EXIT_FAILURE;
    if (putchar('\n') == EOF || fflush(stdout) == EOF) return EXIT_FAILURE;
    return EXIT_SUCCESS;

usage:
    fprintf(stderr, "Usage: %s [last_n] (1..%d)\n", argv[0], MAX_N);
    return EXIT_FAILURE;
}
