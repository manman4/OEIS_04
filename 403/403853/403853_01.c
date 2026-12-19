/*
 * A403853. Turán numbers T(n,5,3).
 * Minimum number of triples of an n-element set such that every 5-subset
 * contains at least one of the triples.
 *
 * cc -O3 -std=c17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403853_01.c -o 403853_01
 * ./403853_01 [last_n]       5 <= last_n <= 17 (default 17)
 * Requires GCC or Clang for bit operations.
 * Standard output: the terms starting at n=5. Diagnostics go to stderr.
 *
 * Adapted from A403844 (403844_01.c). Taking all triples outside a cover
 * gives a K_5^(3)-free hypergraph, so T(n,5,3) = C(n,3) - A403844(n).
 * Here we compute T(n) = T(n,5,3) directly. All witness covers are
 * constructed and verified at run time.
 *
 * Deleting a point of degree d leaves a cover on n-1 points. Summing
 * |F|-d >= T(n-1) gives (n-3)|F| >= n T(n-1). For n <= 13 the remaining
 * gaps are closed by exhaustive search on at most 12 points.
 *
 * External input: T(14) >= 70, T(15) >= 89, T(16) >= 112, from the exact
 * values tabulated by I. Bluskov, J. de Heer and A. Sidorenko, Turan numbers
 * T(n,5,3) and graphs without induced 5-cycles, arXiv:2205.13905v3, p. 2,
 * https://doi.org/10.1002/jgt.23021. See also K. Markstrom's table:
 * http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign.html
 * Complementing each triple turns coverage of all 5-sets into coverage
 * of all (n-5)-sets by (n-3)-sets, so T(n) = C(n,n-3,n-5) in covering
 * design notation. The table and paper are not independent proofs.
 * These bounds are not reproved here. T(17) uses T(16) via deletion.
 * No conjectured values are used.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { FIRST_N = 5, MAX_N = 17, SEARCH_N = 12, OLD = SEARCH_N - 1,
       PAIRS = OLD * (OLD - 1) / 2, QUADS = OLD * (OLD - 1) * (OLD - 2) * (OLD - 3) / 24 };
_Static_assert(PAIRS < 64 && MAX_N < 32, "bit masks too narrow");

/* At most 680 triples, 120 per vertex and 15 per pair. Even n*C(n,3)
 * and the numerator of C(n,3) fit in a 16-bit signed integer.
 * In the search n <= 12, so there are at most 55 link pairs and
 * 330 four-sets. Each recursive link call adds one distinct pair.
 * Bit scans are only applied to nonzero masks. */
typedef struct {
    uint32_t third[MAX_N][MAX_N];  /* completions of each unordered pair */
    int degree[MAX_N], size;
} Family;

/* For the recursion, T(4) = 0 since there are no 5-subsets. */
static int minimum[MAX_N + 1];

static void fail(const char *why)
{
    fprintf(stderr, "error: %s\n", why);
    exit(EXIT_FAILURE);
}

static int triples(int n)
{
    return n < 3 ? 0 : n * (n - 1) * (n - 2) / 6;
}

static uint32_t vertex(int i)
{
    return UINT32_C(1) << i;
}

static bool has(const Family *f, int a, int b, int c)
{
    return (f->third[a][b] & vertex(c)) != 0;
}

static void add(Family *f, int a, int b, int c)
{
    if (a == b || b == c || a == c || has(f, a, b, c))
        fail("invalid triple");
    f->third[a][b] |= vertex(c);
    f->third[b][a] |= vertex(c);
    f->third[a][c] |= vertex(b);
    f->third[c][a] |= vertex(b);
    f->third[b][c] |= vertex(a);
    f->third[c][b] |= vertex(a);
    ++f->degree[a];
    ++f->degree[b];
    ++f->degree[c];
    ++f->size;
}

/* Independently recount the triples and test all ten choices on each
 * 5-set. This check is separate from the link search. */
static void verify(const Family *f, int n, int expected)
{
    int count = 0;
    for (int a = 0; a < n; ++a)
    for (int b = a + 1; b < n; ++b)
    for (int c = b + 1; c < n; ++c) {
        if (has(f, a, b, c)) ++count;
        for (int d = c + 1; d < n; ++d)
        for (int e = d + 1; e < n; ++e) {
            if (!(has(f,a,b,c) || has(f,a,b,d) || has(f,a,b,e) ||
                  has(f,a,c,d) || has(f,a,c,e) || has(f,a,d,e) ||
                  has(f,b,c,d) || has(f,b,c,e) || has(f,b,d,e) || has(f,c,d,e)))
                fail("uncovered 5-set");
        }
    }
    if (count != expected || f->size != expected) fail("wrong cover size");
}

/* Candidate covers only. Their validity never relies on the names of
 * these constructions. For 9,11,15,17, double the first n-9 cells of
 * the 3x3 rook graph in row-major order and take monochromatic triangles. */
static int rook_color(int n, int x, int y)
{
    const int doubled = n - 9;
    int u = x < 2 * doubled ? x / 2 : x - doubled;
    int v = y < 2 * doubled ? y / 2 : y - doubled;
    if (u == v)
        return n == 17 && (u == 2 || u == 5 || u == 6 || u == 7);
    return u / 3 == v / 3 || u % 3 == v % 3;
}

static bool in_cover(int n, int a, int b, int c)
{
    if (n == 13) {
        /* Lines of PG(2,3): translates of {0,1,3,9} modulo 13. */
        uint32_t t = vertex(a) | vertex(b) | vertex(c);
        for (int i = 0; i < 13; ++i) {
            uint32_t line = vertex(i) | vertex((i + 1) % 13) |
                            vertex((i + 3) % 13) | vertex((i + 9) % 13);
            if ((line & t) == t) return true;
        }
        return false;
    }
    if (n >= 9 && n % 2 == 1) {
        int color = rook_color(n, a, b);
        return color == rook_color(n, a, c) && color == rook_color(n, b, c);
    }
    /* Triples internal to either half, including the small odd orders. */
    return c < n / 2 || a >= n / 2;
}

/* A family is discarded only after finding an actual vertex bijection
 * preserving all triples. Degree and pair-degree tests merely prune
 * impossible partial maps. At depth i all triples on [0,i) agree. */
static bool isomorphic(const Family *f, const Family *g, int n,
                       int image[SEARCH_N], int i, uint32_t used)
{
    if (i == n) return true;
    for (int x = 0; x < n; ++x) {
        if ((used & vertex(x)) || f->degree[i] != g->degree[x]) continue;
        bool ok = true;
        for (int j = 0; j < i && ok; ++j) {
            if (__builtin_popcount(f->third[i][j]) !=
                __builtin_popcount(g->third[x][image[j]])) ok = false;
            for (int k = 0; k < j && ok; ++k)
                if (has(f,i,j,k) != has(g,x,image[j],image[k])) ok = false;
        }
        image[i] = x;
        if (ok && isomorphic(f, g, n, image, i + 1, used | vertex(x))) return true;
    }
    return false;
}

typedef struct Rep {
    Family f;
    struct Rep *next;
} Rep;

static void remember(Rep **list, const Family *f, int n)
{
    int image[SEARCH_N];
    for (Rep *p = *list; p; p = p->next)
        if (isomorphic(f, &p->f, n, image, 0, 0)) return;
    Rep *item = malloc(sizeof *item);
    if (!item) fail("cannot store representative");
    item->f = *f;
    item->next = *list;
    *list = item;
}

static void release(Rep *p)
{
    while (p) {
        Rep *next = p->next;
        free(p);
        p = next;
    }
}

/* The link of the last vertex v is a graph on v <= 11 old vertices.
 * Each uncovered old 4-set needs at least one of its six pairs in the
 * link. A saturated old vertex can no longer supply a pair. */
typedef struct {
    const Family *base;
    Rep **result;
    int v, room[OLD], u[PAIRS], w[PAIRS], constraints;
    uint64_t incident[OLD], need[QUADS];
} Link;

static uint64_t pair_bit(int i)
{
    return UINT64_C(1) << i;
}

static void extend(Link *l, int left, uint64_t chosen, uint64_t available)
{
    if (__builtin_popcountll(available) < left) return;
    uint64_t branch = 0, packed = 0;
    int best = 7, required = 0;
    for (int i = 0; i < l->constraints; ++i) {
        if (chosen & l->need[i]) continue;
        uint64_t options = available & l->need[i];
        if (!options) return;
        /* Disjoint option sets require distinct additional pairs. */
        if (!(packed & options)) {
            packed |= options;
            if (++required > left) return;
        }
        int count = __builtin_popcountll(options);
        if (count < best) {
            best = count;
            branch = options;
        }
    }
    if (left == 0) {
        Family f = *l->base;
        while (chosen) {
            int i = __builtin_ctzll(chosen);
            chosen &= ~pair_bit(i);
            add(&f, l->u[i], l->w[i], l->v);
        }
        remember(l->result, &f, l->v + 1);
        return;
    }

    /* Partition by the first selected option. If all constraints are
     * covered, fill out the link with arbitrary remaining pairs in order. */
    if (!branch) branch = available;
    while (branch) {
        int i = __builtin_ctzll(branch);
        uint64_t bit = pair_bit(i);
        branch &= ~bit;
        available &= ~bit;
        uint64_t next = available;
        int a = l->u[i], b = l->w[i];
        if (--l->room[a] == 0) next &= ~l->incident[a];
        if (--l->room[b] == 0) next &= ~l->incident[b];
        extend(l, left - 1, chosen | bit, next);
        ++l->room[b];
        ++l->room[a];
    }
}

static void add_vertex(Rep **result, const Family *base, int v, int degree)
{
    Link l = {.base = base, .result = result, .v = v};
    uint64_t pairs[OLD][OLD] = {{0}};
    uint64_t available = 0;
    int index = 0;
    for (int a = 0; a < v; ++a)
        l.room[a] = degree - base->degree[a];
    for (int a = 0; a < v; ++a)
    for (int b = a + 1; b < v; ++b) {
        if (l.room[a] <= 0 || l.room[b] <= 0) continue;
        uint64_t bit = pair_bit(index);
        l.u[index] = a;
        l.w[index] = b;
        ++index;
        pairs[a][b] = bit;
        l.incident[a] |= bit;
        l.incident[b] |= bit;
        available |= bit;
    }
    for (int a = 0; a < v; ++a)
    for (int b = a + 1; b < v; ++b)
    for (int c = b + 1; c < v; ++c)
    for (int d = c + 1; d < v; ++d) {
        if (has(base,a,b,c) || has(base,a,b,d) ||
            has(base,a,c,d) || has(base,b,c,d)) continue;
        uint64_t mask = pairs[a][b] | pairs[a][c] | pairs[a][d] |
                        pairs[b][c] | pairs[b][d] | pairs[c][d];
        if (!mask) return;
        l.need[l.constraints++] = mask;
    }
    extend(&l, degree, 0, available);
}

/* Enumerate covers of size s, maximum degree <= cap, up to isomorphism.
 * Delete a vertex of MAXIMUM degree D. Then ceil(3s/n) <= D <= s-T(n-1)
 * and all remaining degrees are <= D. Conversely every allowable link
 * on any representative of the smaller cover is tried, so relabeling
 * after deletion cannot lose a solution. The recursion uses only minima
 * established for strictly smaller orders. */
static Rep *classify(int n, int s, int cap)
{
    Rep *result = NULL;
    if (s < 0 || s > triples(n) || 3 * s > n * cap) return NULL;
    if (n == 4) {
        /* All subsets of s of the four triples are isomorphic: their
         * omitted vertices form an arbitrary s-subset of the four points. */
        Family f = {0};
        for (int i = 0; i < s; ++i)
            add(&f, (i + 1) % 4, (i + 2) % 4, (i + 3) % 4);
        for (int i = 0; i < 4; ++i)
            if (f.degree[i] > cap) return NULL;
        remember(&result, &f, n);
        return result;
    }
    for (int d = (3 * s + n - 1) / n; d <= cap && d <= s - minimum[n-1]; ++d) {
        Rep *smaller = classify(n - 1, s - d, d);
        for (Rep *p = smaller; p; p = p->next)
            add_vertex(&result, &p->f, n - 1, d);
        release(smaller);
    }
    return result;
}

static int solve(int n)
{
    Family witness = {0};
    for (int a = 0; a < n; ++a)
    for (int b = a + 1; b < n; ++b)
    for (int c = b + 1; c < n; ++c)
        if (in_cover(n, a, b, c)) add(&witness, a, b, c);

    int lower = 1;
    const char *reason = "one 5-set";
    if (n > FIRST_N) {
        lower = (n * minimum[n-1] + n - 4) / (n - 3);
        reason = n == 17 ? "deletion using published T(16)" : "deletion";
    }
    if (n >= 14 && n <= 16) {
        const int published[] = {70, 89, 112};
        int bound = published[n-14];
        if (bound > lower) lower = bound;
        reason = "published lower bound on T";
    }
    if (lower > witness.size) fail("conflicting bounds");
    if (lower < witness.size) {
        if (n > SEARCH_N) fail("gap beyond search range");
        reason = "exhaustive search";
        for (; lower < witness.size; ++lower) {
            Rep *covers = classify(n, lower, lower);
            if (covers) {
                witness = covers->f;
                release(covers);
                break;
            }
        }
    }
    verify(&witness, n, lower);
    fprintf(stderr, "n=%2d  T(n,5,3)=%3d  verified cover + %s\n",
            n, lower, reason);
    return lower;
}

static int parse_last(const char *s)
{
    int value = 0;
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') return 0;
        value = 10 * value + (*s - '0'); /* At most 10*17+9. */
        if (value > MAX_N) return 0;
    }
    return value;
}

int main(int argc, char **argv)
{
    int last = argc == 1 ? MAX_N : argc == 2 ? parse_last(argv[1]) : 0;
    if (last < FIRST_N) {
        fprintf(stderr, "Usage: ./403853_01 [last_n]  (%d..%d)\n", FIRST_N, MAX_N);
        return EXIT_FAILURE;
    }
    for (int n = FIRST_N; n <= last; ++n)
        minimum[n] = solve(n);
    for (int n = FIRST_N; n <= last; ++n)
        if (printf("%s%d", n == FIRST_N ? "" : ", ", minimum[n]) < 0)
            return EXIT_FAILURE;
    if (putchar('\n') == EOF || fflush(stdout) == EOF) return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
