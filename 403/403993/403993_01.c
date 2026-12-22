/*
 * A403993. Largest k such that every simple graph with n edges has
 * a subgraph with k edges and no cycle of length 4.
 * Related to Erdos problem 1008. The subgraph need not be induced.
 *
 * POSIX, C17, nauty's geng on PATH. No saved terms or graph files.
 *   cc -O3 -std=c17 -Wall -Wextra -Wpedantic 403993_01.c -o 403993_01
 *   ./403993_01 [last_n]     (1..46, default 46)
 * Progress goes to stderr, the sequence to stdout.
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMIT = 46, V = 16, BASE = 11, MAX_PAIRS = 55 };
typedef struct { unsigned adj[V]; } Graph;
typedef struct { int x, y; } Edge;

static void fail(const char *msg)
{
    fprintf(stderr, "Error: %s\n", msg);
    exit(EXIT_FAILURE);
}

static int pairs(int v) { return v * (v - 1) / 2; }
static unsigned bit(int x) { return 1u << x; }
static int count(unsigned mask) { return __builtin_popcount(mask); }

static void join(Graph *g, int x, int y)
{
    g->adj[x] |= bit(y);
    g->adj[y] |= bit(x);
}

/* Upper bounds on b(K_v), where b(G) is the maximum size of a C4-free
 * edge subset of G. Test necessary conditions for e edges and maximum
 * degree d. Deleting any vertex gives minimum degree >= e - cap[v-1].
 * Around a vertex of degree d, the neighbors induce a matching and
 * each of the r other vertices has at most one edge to the neighbors.
 */
static void clique_bounds(int cap[11])
{
    for (int v = 2; v <= 10; ++v) {
        for (int e = 1; e <= pairs(v); ++e) {
            int low = e - cap[v-1];
            for (int d = 1; d < v; ++d) {
                int r = v - 1 - d;
                if (2*e > v*d || 2*e < d + (v-1)*low) continue;
                if (e > d + d/2 + r + cap[r]) continue;
                /* Four vertices of internal minimum degree >= 2
                 * contain a C4 (their complement is a matching). */
                if (r == 4 && low >= 3) continue;
                /* In a cubic graph, if the 3 neighbors have no edge
                 * between them, they need 6 distinct edges to 6 distinct
                 * outside vertices. For r < 6 each vertex thus belongs
                 * to exactly one triangle, so 3 divides v. */
                if (d == 3 && 2*e == 3*v && r < 6 && v%3 != 0) continue;
                cap[v] = e;
                break;
            }
        }
    }
}

/* Independently count the isomorphism classes in each unfiltered
 * geng layer by Burnside's lemma. For a permutation of cycle type p,
 * invariant graphs are unions of orbits on unordered vertex pairs.
 * The coefficient of X^e in the product of (1+X^orbit_size) counts
 * fixed graphs. There are v! / product(i^m_i m_i!) permutations.
 * Here v<=9, or v=10 with e>=30, or (v,e)=(11,46). Each coefficient
 * <= 2^55. Even v! * C(v(v-1)/2,e) is < 1.26e18 in these layers.
 */
static uint64_t factorial(int n)
{
    uint64_t f = 1;
    for (int i = 2; i <= n; ++i) f *= (unsigned)i;
    return f;
}

static uint64_t fixed_sum(int v, int e, int p[], int used, int left, int least)
{
    if (left != 0) {
        uint64_t total = 0;
        for (int size = least; size <= left; ++size) {
            p[used] = size;
            total += fixed_sum(v, e, p, used+1, left-size, size);
        }
        return total;
    }
    int next[BASE] = {0}, start = 0, mult[BASE+1] = {0};
    uint64_t denom = 1;
    for (int i = 0; i < used; ++i) {
        int len = p[i];
        denom *= (unsigned)(len * ++mult[len]);
        for (int j = 0; j < len; ++j) next[start+j] = start + (j+1)%len;
        start += len;
    }
    unsigned seen[BASE] = {0};
    uint64_t poly[MAX_PAIRS+1] = {1};
    for (int y = 1; y < v; ++y) {
        for (int x = 0; x < y; ++x) {
            if (seen[x] & bit(y)) continue;
            int a = x, b = y, len = 0;
            do {
                seen[a] |= bit(b);
                seen[b] |= bit(a);
                a = next[a];
                b = next[b];
                ++len;
            } while (!(seen[a] & bit(b)));
            for (int j = e; j >= len; --j) poly[j] += poly[j-len];
        }
    }
    return (factorial(v) / denom) * poly[e];
}

/* Only base graphs use a one-word graph6 encoding. The first graph6
 * bit is stored in the low bit of mask. Cache successful lower bounds
 * and failed thresholds for the same graph during this run. */
typedef struct {
    uint64_t mask;
    int degree, lower, upper;
} Host;
typedef struct { Host *data; size_t size; } Layer;
static Layer layers[BASE+1][LIMIT+1];

static Graph decode(uint64_t mask, int v)
{
    Graph g = {{0}};
    for (int y = 1; y < v; ++y)
        for (int x = 0; x < y; ++x) {
            if (mask & 1) join(&g, x, y);
            mask >>= 1;
        }
    return g;
}

static int compare_hosts(const void *aa, const void *bb)
{
    const Host *a = aa, *b = bb;
    return (a->mask > b->mask) - (a->mask < b->mask);
}

static Layer *get_layer(int v, int e)
{
    if (v < 2 || v > BASE || e < 1 || e > LIMIT || e > pairs(v) ||
        (v == 10 && e < 30) || (v == 11 && e != 46)) fail("invalid layer");
    Layer *l = &layers[v][e];
    if (l->data) return l;
    int p[BASE];
    uint64_t sum = fixed_sum(v, e, p, 0, v, 1), f = factorial(v);
    if (sum % f || !sum || sum/f > SIZE_MAX/sizeof(Host)) fail("layer size");
    l->size = (size_t)(sum/f);
    l->data = calloc(l->size, sizeof(Host));
    if (!l->data) fail("layer allocation");

    char cmd[64], line[32];
    int len = snprintf(cmd, sizeof cmd, "geng -q %d %d:%d", v, e, e);
    if (len < 0 || (size_t)len >= sizeof cmd) fail("command length");
    FILE *pipe = popen(cmd, "r");
    if (!pipe) fail("cannot start geng");
    int nbits = pairs(v), bytes = (nbits+5)/6;
    for (size_t i = 0; i < l->size; ++i) {
        if (!fgets(line, sizeof line, pipe) || line[0] != 63+v ||
            strlen(line) != (size_t)bytes+2 || line[bytes+1] != '\n')
            fail("missing or invalid graph6 record (check geng)");
        uint64_t mask = 0;
        for (int j = 0; j < 6*bytes; ++j) {
            int c = (unsigned char)line[1+j/6] - 63;
            if (c < 0 || c > 63) fail("invalid graph6 byte");
            if (c & (32 >> (j%6))) {
                if (j >= nbits) fail("graph6 padding");
                mask |= UINT64_C(1) << j;
            }
        }
        if (__builtin_popcountll(mask) != e) fail("graph6 edge count");
        Graph g = decode(mask, v);
        int d = v;
        for (int x = 0; x < v; ++x) {
            int dx = count(g.adj[x]);
            if (dx < d) d = dx;
        }
        l->data[i] = (Host){mask, d, 0, e};
    }
    int extra = fgetc(pipe), error = ferror(pipe), status = pclose(pipe);
    if (extra != EOF || error || status != 0) fail("geng count or exit status");
    /* This checks exact duplicates. We rely on geng for nonisomorphism. */
    qsort(l->data, l->size, sizeof(Host), compare_hosts);
    for (size_t i = 1; i < l->size; ++i)
        if (l->data[i-1].mask == l->data[i].mask) fail("duplicate graph6");
    return l;
}

/* In a C4-free graph a pair has at most one common neighbor.
 * two[x] marks the vertices joined to x by a two-edge path.
 * Adding xy introduces pairs (x,z) for z in N(y) and (y,w) for w
 * in N(x). These pairs are distinct since xy has not been used.
 * They must be disjoint from the existing pairs. Hence XOR undoes
 * the update exactly on backtracking. */
typedef struct {
    Edge edge[LIMIT];
    Graph kept;
    unsigned two[V];
    int size;
} Search;

static void flip(Search *s, int x, unsigned mask)
{
    s->two[x] ^= mask;
    while (mask) {
        s->two[__builtin_ctz(mask)] ^= bit(x);
        mask &= mask - 1;
    }
}

static int extend(Search *s, int first, int need, int greedy)
{
    if (!need) return 1;
    for (int i = first; i <= s->size - need; ++i) {
        int x = s->edge[i].x, y = s->edge[i].y;
        unsigned a = s->kept.adj[x], b = s->kept.adj[y];
        if ((s->two[x] & b) || (s->two[y] & a)) continue;
        flip(s, x, b);
        flip(s, y, a);
        join(&s->kept, x, y);
        if (extend(s, i+1, need-1, greedy)) return 1;
        s->kept.adj[x] = a;
        s->kept.adj[y] = b;
        flip(s, x, b);
        flip(s, y, a);
        if (greedy) return 0;
    }
    return 0;
}

/* Validate the returned subgraph without consulting two[] or the search order. */
static void verify(const Graph *g, const Graph *h, int v, int k)
{
    int sum = 0;
    for (int x = 0; x < v; ++x) {
        if (h->adj[x] & ~g->adj[x]) fail("edge outside host");
        sum += count(h->adj[x]);
        for (int y = 0; y < x; ++y) {
            if (((h->adj[x] >> y) & 1u) != ((h->adj[y] >> x) & 1u))
                fail("asymmetric witness");
            if (count(h->adj[x] & h->adj[y]) > 1) fail("C4 in witness");
        }
    }
    if (sum != 2*k) fail("wrong witness size");
}

static int can_keep(const Graph *g, int v, int e, int k)
{
    Search s = {0};
    for (int y = 1; y < v; ++y)
        for (int x = 0; x < y; ++x)
            if (g->adj[y] & bit(x)) {
                if (s.size >= LIMIT) fail("too many edges");
                s.edge[s.size++] = (Edge){x, y};
            }
    if (s.size != e) fail("host size");
    /* Deterministic greedy attempts only find positive witnesses.
     * After all misses, enumerate all admissible k-subsets in order.
     * The product in the shuffle is below 2^47. */
    uint64_t seed = 19;
    int tries = (k >= 15 ? 96 : 12);
    for (int t = 0; t <= tries; ++t) {
        if (t) {
            for (int i = e-1; i > 0; --i) {
                seed = (seed * 48271) % 2147483647;
                int j = (int)(seed % (unsigned)(i+1));
                Edge tmp = s.edge[i];
                s.edge[i] = s.edge[j];
                s.edge[j] = tmp;
            }
        }
        if (extend(&s, 0, k, t < tries)) {
            verify(g, &s.kept, v, k);
            return 1;
        }
    }
    return 0;
}

/* For one term, memoize graphs with b(G) < k on v vertices, e edges,
 * minimum degree >= r. One representative suffices; repetitions are OK.
 * Only failed hosts need to be stored. */
typedef struct {
    Graph *data;
    size_t size, capacity;
    int ready;
} List;
static List memo[V+1][LIMIT+1][V+2][V+1];
static const List empty = {0};
static int value[LIMIT+1], current;

static void append(List *l, Graph g)
{
    if (l->size == l->capacity) {
        if (l->capacity > SIZE_MAX/sizeof(Graph)/2) fail("list too large");
        size_t cap = l->capacity ? 2*l->capacity : 8;
        Graph *new_data = realloc(l->data, cap*sizeof(Graph));
        if (!new_data) fail("candidate allocation");
        l->data = new_data;
        l->capacity = cap;
    }
    l->data[l->size++] = g;
}

static void clear_memo(void)
{
    for (int v = 0; v <= V; ++v)
        for (int e = 0; e <= LIMIT; ++e)
            for (int k = 0; k <= V+1; ++k)
                for (int r = 0; r <= V; ++r) {
                    List *l = &memo[v][e][k][r];
                    if (l->ready) {
                        free(l->data);
                        *l = (List){0};
                    }
                }
}

/* Attach vertex v-1 to the required neighbors and exactly 'need'
 * additional neighbors. Each recursive choice uses increasing indices. */
static void restore(List *l, const Graph *base, int v, int e, int k,
                    unsigned chosen, unsigned available, int need)
{
    if (need == 0) {
        Graph g = *base;
        while (chosen) {
            join(&g, v-1, __builtin_ctz(chosen));
            chosen &= chosen-1;
        }
        if (!can_keep(&g, v, e, k)) append(l, g);
        return;
    }
    while (count(available) >= need) {
        int x = __builtin_ctz(available);
        available &= available-1;
        restore(l, base, v, e, k, chosen | bit(x), available, need-1);
    }
}

static const List *bad(int v, int e, int k, int r)
{
    if (v < 0 || v > V || e < 0 || e > current || k < 0 || k > V+1 ||
        r < 1 || r > V) fail("invalid subproblem");
    if (k == 0 || e > pairs(v) || 2*e < v*r || (e < current && value[e] >= k))
        return &empty;
    if (v < 2) fail("unexpected empty host");
    int max_d = 2*e/v;
    /* Deleting a vertex of degree d and restoring one incident edge
     * as a leaf always gives b(G) >= 1 + a(e-d). */
    while (r <= max_d && value[e-r] >= k-1) ++r;
    if (r > max_d) return &empty;
    List *l = &memo[v][e][k][r];
    if (l->ready) return l;
    l->ready = 1;
    if (v <= 9 || (v == 10 && e >= 30) || (v == 11 && e == 46)) {
        Layer *layer = get_layer(v, e);
        for (size_t i = 0; i < layer->size; ++i) {
            Host *h = &layer->data[i];
            if (h->degree < r || h->lower >= k) continue;
            Graph g = decode(h->mask, v);
            if (h->upper >= k) {
                if (can_keep(&g, v, e, k)) {
                    h->lower = k;
                    continue;
                }
                h->upper = k-1;
            }
            append(l, g);
        }
        return l;
    }
    for (int d = r; d <= max_d; ++d) {
        if (value[e-d] >= k-1) continue;
        /* If deleting a leaf leaves an isolate, delete the whole K2
         * component instead. No other vertex can become isolated. */
        if (d == 1) {
            const List *smaller = bad(v-2, e-1, k-1, 1);
            for (size_t i = 0; i < smaller->size; ++i) {
                Graph g = smaller->data[i];
                join(&g, v-2, v-1);
                if (!can_keep(&g, v, e, k)) append(l, g);
            }
        }
        /* A failed host with a minimum-degree vertex removed must
         * fail at k-1. Each remaining degree dropped by at most one.
         * Every vertex now below d has to be a neighbor on restoration.
         * Trying every other choice covers all labelings up to isomorphism. */
        const List *smaller = bad(v-1, e-d, k-1, d > 1 ? d-1 : 1);
        for (size_t i = 0; i < smaller->size; ++i) {
            const Graph *base = &smaller->data[i];
            unsigned forced = 0;
            for (int x = 0; x < v-1; ++x)
                if (count(base->adj[x]) < d) forced |= bit(x);
            if (count(forced) <= d)
                restore(l, base, v, e, k, forced, (bit(v-1)-1) & ~forced,
                        d-count(forced));
        }
    }
    return l;
}

/* Deleting an edge shows monotonicity; adding a disjoint edge to
 * an optimal host shows a(m) <= a(m-1)+1. Test that larger value.
 * Isolates can be discarded and components glued at one vertex:
 * no simple cycle crosses the gluing point. Thus a connected extremal
 * host exists. Its spanning tree suffices if v > k.
 *
 * For v=k>=3 and e>2v-3, deleting vertices of degree <=2 cannot
 * exhaust the graph (the last two account for at most one edge).
 * In the remaining graph take a longest path. One endpoint has at
 * least two neighbors on it besides its predecessor, giving cycles of
 * different lengths. Extend a non-4-cycle by leaves to all v vertices.
 */
static int solve(int m, const int cap[11])
{
    int k = value[m-1] + 1;
    for (int v = 2; v <= 10; ++v) {
        /* Any m edges of K_v give a host with b <= cap[v]. */
        if (m <= pairs(v) && cap[v] < k) return k-1;
    }
    for (int v = 2; v <= k; ++v) {
        if (m > pairs(v) || (v == k && v >= 3 && m > 2*v-3)) continue;
        if (bad(v, m, k, 1)->size) return k-1;
    }
    return k;
}

int main(int argc, char **argv)
{
    int last = LIMIT;
    if (argc > 2) fail("usage: 403993_01 [1..46]");
    if (argc == 2) {
        last = 0;
        for (const char *p = argv[1]; *p; ++p) {
            if (*p < '0' || *p > '9') fail("expected a decimal integer in 1..46");
            last = 10*last + (*p-'0');
            if (last > LIMIT) fail("last index exceeds 46");
        }
        if (last == 0) fail("last index must be positive");
    }
    int cap[11] = {0};
    clique_bounds(cap);
    /* For m<=45 the K10 bound keeps k<=17. If k=17 the
     * non-4-cycle argument or the clique bound skips v=17. */
    if (cap[10] > V) fail("unexpected clique bound");
    for (current = 1; current <= last; ++current) {
        value[current] = solve(current, cap);
        clear_memo();
        fprintf(stderr, "a(%d) = %d\n", current, value[current]);
    }
    for (int v = 0; v <= BASE; ++v)
        for (int e = 0; e <= LIMIT; ++e) free(layers[v][e].data);
    for (int m = 1; m <= last; ++m)
        printf("%s%d", m == 1 ? "" : ", ", value[m]);
    putchar('\n');
    if (fflush(stdout) || ferror(stdout)) fail("output failed");
    return 0;
}
