/*
 * A403678, g(n) in Erdos Problem 787.
 * Minimum, over all n-element sets A of reals, of the largest size
 * of B contained in A such that x+y is outside A for distinct x,y in B.
 *
 * macOS (Homebrew CaDiCaL and the system zlib):
 *   prefix=$(brew --prefix cadical)
 *   clang -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -I"$prefix/include" 403678_01.c -L"$prefix/lib" -lcadical -lc++ -lz -pthread -o 403678_01
 * On Linux with the CaDiCaL C library and zlib installed, link with -lstdc++
 * instead of -lc++.
 *
 *   ./403678_01 [NMAX [ARCHIVE.gz [WORKERS [SECONDS]]]]
 * With no archive argument, compute and check the upper bounds, using
 * the published lower-bound lemmas, including the computer-verified
 * 22-positive-real lemma. This is the fast mode (default NMAX=59).
 * Pass the archive to repeat the SAT search for that last lemma.
 * Defaults for the search: 8 workers, 3600 seconds. Set SECONDS to 0
 * for no time limit. Output is one "n a(n)" line per established term.
 * Diagnostics go to stderr.
 *
 * The 22-positive-real lemma uses skaya's published Farkas archive, tag v1.1.1:
 * https://raw.githubusercontent.com/tokbceliwemers/erdos-787-progress/v1.1.1/data/k6_farkas_certs.jsonl.gz
 * SHA-256 b0f821b1b823df9275606bdfe6f5657636f5aa9cf028c34ac1da0ebed4bd4e82
 * Download separately for a rerun with n >= 44. Every certificate is checked
 * in integers before the SAT search. Computational review of the lemma:
 * https://erdosproblemaday.com/day/787-skaya-exact-values-of-g-to-59-checked
 * Lower bounds up to n=43 use the reviewed positive-real lemmas (7 -> 4,
 * 11 -> 5, 16 -> 6). These three lemmas are inputs, with existing proofs
 * described in the review, and are not reproved by this executable.
 * The cases 2 -> 2 and 4 -> 3 are elementary: the maximum is isolated
 * in the sum graph, and with four numbers the two smaller elements
 * cannot both be adjacent to the third, as only the maximum is above it.
 *
 * In an n-element real set there are at least floor(n/2) elements of
 * one strict sign. After reflecting if needed, the largest m positives
 * preserve the ambient sum condition for sums of their members.
 * Hence the positive-real lemma for 22 suffices for every n=44..59.
 * The upper bounds are constructions checked by exact graph search.
 * In particular for n=44..59 double the 43-element witness and add
 * n-43 of the first 16 odd integers in [-15,15]. An independent set
 * has at most one new odd, as their pairwise sums are in the even part.
 *
 * In rerun mode the conclusion for n>=44 relies on CaDiCaL's UNSAT
 * results after certifying the real-number exclusions. The time limit
 * is polled by the solver. No SAT proof logs are generated. A timeout
 * or unclosed SAT relaxation withholds terms 44 onward in that mode.
 */
#define _POSIX_C_SOURCE 200809L
#include <ccadical.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include <zlib.h>

enum {
    NMAX = 59,
    POS = 22,
    TRIPLES = 1540, /* binomial(22,3) */
    TOP_CASES = 21,
    MAX_WORKERS = 16,
    ARCHIVE_COUNT = 1645192
};

/* Witnesses through 19: published working report (Erdos Problem a Day).
   The remaining sets are independently checked integer constructions. */
static const int witness[44][43] = {
    [1] = {0},
    [2] = {0, 1},
    [3] = {-1, 0, 1},
    [4] = {-1, 0, 1, 2},
    [5] = {-2, -1, 0, 1, 2},
    [6] = {-3, -2, -1, 1, 2, 3},
    [7] = {-3, -2, -1, 0, 1, 2, 3},
    [8] = {-4, -3, -2, -1, 0, 1, 2, 3},
    [9] = {-4, -3, -2, -1, 0, 1, 2, 3, 4},
    [10] = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4},
    [11] = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5},
    [12] = {-7, -6, -5, -2, -1, 0, 1, 2, 3, 4, 5, 7},
    [13] = {-7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7},
    [14] = {-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6},
    [15] = {-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7},
    [16] = {-9, -8, -7, -6, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9},
    [17] = {-9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 9},
    [18] = {-11, -10, -9, -7, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11},
    [19] = {-11, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11},
    [20] = {-15, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15},
    [21] = {-15, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15},
    [22] = {-15, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15},
    [23] = {-15, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15},
    [24] = {-25, -19, -14, -11, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 25},
    [25] = {-25, -15, -13, -12, -10, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 14, 15},
    [26] = {-22, -20, -14, -10, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 26},
    [27] = {-27, -14, -13, -12, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 26},
    [28] = {-30, -17, -13, -12, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 30},
    [29] = {-30, -18, -16, -14, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 29},
    [30] = {-29, -19, -16, -13, -11, -10, -9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 30},
    [31] = {-30, -18, -16, -14, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 30},
    [32] = {-30, -18, -16, -14, -12, -11, -10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 30, 1000},
    [33] = {-41, -25, -23, -22, -19, -18, -16, -14, -13, -12, -11, -10, -8, -6, -5, -3, -2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 17, 19, 29, 44},
    [34] = {-39, -21, -20, -19, -18, -15, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 18, 20, 25, 38},
    [35] = {-36, -30, -24, -22, -20, -16, -14, -13, -12, -11, -8, -6, -4, -3, -2, -1, 0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    [36] = {-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 16, 17, 20, 26},
    [37] = {-31, -26, -19, -16, -15, -12, -11, -10, -9, -7, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    [38] = {-36, -21, -20, -16, -15, -13, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 26, 42},
    [39] = {-42, -26, -24, -22, -20, -18, -16, -15, -14, -12, -11, -10, -9, -8, -7, -6, -5, -4, -2, -1, 0, 1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    [40] = {-39, -23, -21, -20, -19, -18, -16, -15, -12, -11, -9, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 26, 42},
    [41] = {-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    [42] = {-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    [43] = {-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
};

static bool contains(const int *set, int n, int value)
{
    for (int i = 0; i < n; ++i)
        if (set[i] == value)
            return true;
    return false;
}

/* Enumerate compatible subsets by increasing index. With fewer than
   need remaining bits, that branch cannot give a large enough subset. */
static bool has_subset(const uint64_t *compatible, uint64_t candidates, int need)
{
    if (need == 0)
        return true;
    while (__builtin_popcountll(candidates) >= need) {
        const int i = __builtin_ctzll(candidates);
        candidates &= ~(UINT64_C(1) << i);
        if (has_subset(compatible, candidates & compatible[i], need - 1))
            return true;
    }
    return false;
}

static int witness_maximum(int n)
{
    int set[NMAX];
    if (n <= 43) {
        for (int i = 0; i < n; ++i)
            set[i] = witness[n][i];
    } else {
        for (int i = 0; i < 43; ++i)
            set[i] = 2 * witness[43][i];
        for (int i = 43; i < n; ++i)
            set[i] = -15 + 2 * (i - 43);
    }

    uint64_t compatible[NMAX] = {0};
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (set[i] == set[j])
                return 0;
            if (!contains(set, n, set[i] + set[j]))
                compatible[i] |= UINT64_C(1) << j;
        }
    }
    const uint64_t all = (UINT64_C(1) << n) - 1;
    int size = 1;
    while (size < n && has_subset(compatible, all, size + 1))
        ++size;
    return size;
}

static int lower_bound(int n)
{
    static const int positive_sizes[] = {2, 4, 7, 11, 16, 22};
    int bound = 1;
    for (size_t i = 0; i < sizeof positive_sizes / sizeof positive_sizes[0]; ++i)
        if (n / 2 >= positive_sizes[i])
            ++bound;
    return bound;
}

typedef struct {
    uint16_t *data;
    size_t count;
    size_t capacity;
} Archive;

static int equal_var[POS][POS][POS];
static int edge_var[POS][POS];

static void number_variables(void)
{
    int var = 0;
    for (int k = 2; k < POS; ++k)
        for (int j = 1; j < k; ++j)
            for (int i = 0; i < j; ++i)
                equal_var[i][j][k] = ++var;
    var = 2 * TRIPLES;  /* The intervening block is for strict comparisons. */
    for (int i = 0; i < POS - 1; ++i)
        for (int j = i + 1; j < POS - 1; ++j)
            edge_var[i][j] = ++var;
}

static bool save_clause(Archive *archive, const uint16_t *clause, size_t length)
{
    if (length + 1 > archive->capacity - archive->count) {
        const size_t next = archive->capacity ? archive->capacity * 2 : 65536;
        if (next < archive->capacity || next > SIZE_MAX / sizeof *archive->data ||
            length + 1 > next - archive->count)
            return false;
        uint16_t *const data = realloc(archive->data, next * sizeof *data);
        if (!data)
            return false;
        archive->data = data;
        archive->capacity = next;
    }
    memcpy(archive->data + archive->count, clause, length * sizeof *clause);
    archive->count += length;
    archive->data[archive->count++] = 0;
    return true;
}

static void skip_space(const char **p)
{
    while (isspace((unsigned char)**p))
        ++*p;
}

static bool token(const char **p, const char *expected)
{
    skip_space(p);
    const size_t length = strlen(expected);
    if (strncmp(*p, expected, length) != 0)
        return false;
    *p += length;
    return true;
}

static bool integer(const char **p, int lo, int hi, int *out)
{
    skip_space(p);
    if (!(**p == '-' || (**p >= '0' && **p <= '9')))
        return false;
    char *end;
    errno = 0;
    const long result = strtol(*p, &end, 10);
    if (errno != 0 || end == *p || result < lo || result > hi)
        return false;
    *out = (int)result;
    *p = end;
    return true;
}

static bool certificate(const char *p, Archive *archive)
{
    int m, k;
    if (!token(&p, "{") || !token(&p, "\"m\"") || !token(&p, ":") ||
        !integer(&p, POS, POS, &m) || !token(&p, ",") ||
        !token(&p, "\"k\"") || !token(&p, ":") || !integer(&p, 6, 6, &k) ||
        !token(&p, ",") || !token(&p, "\"triples\"") || !token(&p, ":") ||
        !token(&p, "["))
        return false;

    struct { int i, j, l; } triples[TRIPLES];
    uint16_t clause[TRIPLES];
    size_t count = 0;
    do {
        int i, j, l;
        if (count == TRIPLES || !token(&p, "[") ||
            !integer(&p, 0, POS - 3, &i) || !token(&p, ",") ||
            !integer(&p, i + 1, POS - 2, &j) || !token(&p, ",") ||
            !integer(&p, j + 1, POS - 1, &l) || !token(&p, "]"))
            return false;
        triples[count].i = i;
        triples[count].j = j;
        triples[count].l = l;
        clause[count++] = (uint16_t)equal_var[i][j][l];
    } while (token(&p, ","));
    if (!token(&p, "]") || !token(&p, ",") || !token(&p, "\"weights\"") ||
        !token(&p, ":") || !token(&p, "["))
        return false;

    /* In positive differences d[r]=x[r]-x[r-1], with x[-1]=0,
       x[i]+x[j]-x[l] = sum(d[0..i])-sum(d[j+1..l]).
       A nonzero sum of these rows with all coefficients of one sign
       contradicts d[r]>0. At most 1540 terms of magnitude <= 10^9
       are added per entry, so signed 64-bit arithmetic is sufficient. */
    int64_t combine[POS] = {0};
    for (size_t t = 0; t < count; ++t) {
        int weight;
        if ((t > 0 && !token(&p, ",")) ||
            !integer(&p, -1000000000, 1000000000, &weight))
            return false;
        for (int r = 0; r <= triples[t].i; ++r)
            combine[r] += weight;
        for (int r = triples[t].j + 1; r <= triples[t].l; ++r)
            combine[r] -= weight;
    }
    if (!token(&p, "]") || !token(&p, "}"))
        return false;
    skip_space(&p);
    if (*p)
        return false;
    bool positive = false, negative = false;
    for (int r = 0; r < POS; ++r) {
        positive |= combine[r] > 0;
        negative |= combine[r] < 0;
    }
    if (positive == negative)
        return false;
    return save_clause(archive, clause, count);
}

static bool read_archive(const char *path, Archive *archive)
{
    const int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) {
        perror(path);
        return false;
    }
    struct stat info;
    if (fstat(fd, &info) != 0 || !S_ISREG(info.st_mode)) {
        fprintf(stderr, "The certificate archive must be a regular file: %s\n", path);
        close(fd);
        return false;
    }
    gzFile file = gzdopen(fd, "rb");
    if (!file) {
        close(fd);
        fprintf(stderr, "Cannot read the certificate archive: %s\n", path);
        return false;
    }
    char line[8192];
    int rows = 0;
    bool ok = true;
    while (gzgets(file, line, (int)sizeof line)) {
        if (rows == ARCHIVE_COUNT || !strchr(line, '\n') ||
            !certificate(line, archive)) {
            fprintf(stderr, "Invalid certificate or archive at line %d.\n", rows + 1);
            ok = false;
            break;
        }
        ++rows;
    }
    if (!gzeof(file))
        ok = false;
    if (gzclose(file) != Z_OK)
        ok = false;
    if (!ok || rows != ARCHIVE_COUNT) {
        fprintf(stderr, "Archive incomplete or invalid (%d valid rows).\n", rows);
        return false;
    }
    fprintf(stderr, "Verified all %d integer certificates.\n", rows);
    return true;
}

static void clause2(CCaDiCaL *solver, int a, int b)
{
    ccadical_add(solver, a);
    ccadical_add(solver, b);
    ccadical_add(solver, 0);
}

static void add_comparison(CCaDiCaL *solver, int a, int b)
{
    /* If the first sum is >= its target, increasing an addend or
       reducing the target makes the corresponding comparison strict. */
    clause2(solver, -a, b + TRIPLES);
    clause2(solver, -a - TRIPLES, b + TRIPLES);
}

static void arithmetic_clauses(CCaDiCaL *solver)
{
    for (int i = 0; i < POS - 2; ++i) {
        for (int j = i + 1; j < POS - 1; ++j) {
            for (int l = j + 1; l < POS; ++l) {
                const int a = equal_var[i][j][l];
                clause2(solver, -a, edge_var[i][j]);
                for (int w = j + 1; w < l; ++w)
                    clause2(solver, -a, -equal_var[i][j][w]);
                clause2(solver, -a, -a - TRIPLES);
                if (l - 1 > j)
                    add_comparison(solver, a, equal_var[i][j][l - 1]);
                if (i + 1 < j)
                    add_comparison(solver, a, equal_var[i + 1][j][l]);
                if (j + 1 < l)
                    add_comparison(solver, a, equal_var[i][j + 1][l]);

                /* Componentwise comparison of different sorted pairs. */
                for (int u = i; u < l - 1; ++u)
                    for (int v = (u + 1 > j ? u + 1 : j); v < l; ++v)
                        if (u != i || v != j)
                            for (int w = v + 1; w <= l; ++w)
                                clause2(solver, -a, -equal_var[u][v][w]);
            }
            /* If the Boolean edge is true, an actual sum must witness it. */
            ccadical_add(solver, -edge_var[i][j]);
            for (int l = j + 1; l < POS; ++l)
                ccadical_add(solver, equal_var[i][j][l]);
            ccadical_add(solver, 0);
        }
    }
}

static void forbid_independent(CCaDiCaL *solver, const int *vertices, int length)
{
    for (int i = 0; i < length; ++i)
        for (int j = i + 1; j < length; ++j) {
            const int a = vertices[i], b = vertices[j];
            ccadical_add(solver, a < b ? edge_var[a][b] : edge_var[b][a]);
        }
    ccadical_add(solver, 0);
}

static void add_six_subsets(CCaDiCaL *solver, int *vertices, int depth, int start)
{
    if (depth == 6) {
        forbid_independent(solver, vertices, 6);
        return;
    }
    for (int v = start; v <= POS - 1 - (6 - depth); ++v) {
        vertices[depth] = v;
        add_six_subsets(solver, vertices, depth + 1, v + 1);
    }
}

static void independence_clauses(CCaDiCaL *solver)
{
    /* The largest positive real is isolated. If all independent sets
       have size at most six, every six of the other 21 contain an edge. */
    int vertices[6];
    add_six_subsets(solver, vertices, 0, 0);
}

static void independence_clauses_for_case(CCaDiCaL *solver, int partner)
{
    /* Start with the six-sets containing the two known nonneighbors
       20 and v. Any remaining selected vertex must also avoid the
       known neighbor of 20, if one exists. This is a subset of the
       full set of clauses, so UNSAT here already suffices. */
    const int v = partner == 19 ? 18 : 19;
    for (int a = 0; a < 20; ++a)
        for (int b = a + 1; b < 20; ++b)
            for (int c = b + 1; c < 20; ++c)
                for (int d = c + 1; d < 20; ++d)
                    if (a != v && b != v && c != v && d != v &&
                        a != partner && b != partner && c != partner && d != partner) {
                        const int vertices[] = {a, b, c, d, v, 20};
                        forbid_independent(solver, vertices, 6);
                    }
}

typedef struct {
    int partner;
    int low;
    int high;
} Task;

enum { TASK_COUNT = 4010 };

typedef struct {
    const Archive *archive;
    Task tasks[TASK_COUNT];
    int case_end[TOP_CASES + 1];
    double start;
    int seconds;
    atomic_int next;
    atomic_int done;
    atomic_bool stop;
    atomic_bool unknown;
} Search;

static double monotonic_time(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        perror("clock_gettime");
        exit(EXIT_FAILURE);
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec / 1000000000.0;
}

static int interrupted(void *context)
{
    Search *search = context;
    return atomic_load(&search->stop) ||
        (search->seconds && monotonic_time() - search->start >= search->seconds);
}

static bool make_tasks(Search *search)
{
    /* Split on the unique smaller addend for x[20]+x[i]=x[21], or
       its absence (-1). The two further targets correspond to the
       largest available vertex besides x[20] and the isolated x[21].
       For partner 19 we use vertex 18; x[i]+x[18]<x[19]+x[20]
       rules out the target x[21] for i<18 in that case.
       Any two present addends for the lower and higher targets occur
       in strictly increasing index order. We may ignore partners
       already removed by adjacency to x[20]. */
    int count = 0;
    for (int partner = 19; partner >= -1; --partner) {
        search->case_end[19 - partner] = count;
        const int vertex = partner == 19 ? 18 : 19;
        for (int low = -1; low < vertex; ++low) {
            if (low >= 0 && low == partner)
                continue;
            for (int high = -1; high < vertex; ++high) {
                if ((high >= 0 && high == partner) ||
                    (low >= 0 && high >= 0 && low >= high))
                    continue;
                if (count == TASK_COUNT)
                    return false;
                search->tasks[count++] = (Task){partner, low, high};
            }
        }
    }
    search->case_end[TOP_CASES] = count;
    return count == TASK_COUNT;
}

static void assume_sum(int *literals, int *length,
                       int i, int j, int target, int ignore)
{
    if (i >= 0) {
        literals[(*length)++] = equal_var[i][j][target];
    } else {
        for (int a = 0; a < j; ++a)
            if (a != ignore)
                literals[(*length)++] = -equal_var[a][j][target];
    }
}

static void load_case(CCaDiCaL *solver, const Archive *archive, int partner)
{
    enum { FREE, FALSE, TRUE };
    unsigned char fixed[TRIPLES + 1] = {0};
    if (partner < 0) {
        for (int i = 0; i < POS - 2; ++i)
            fixed[equal_var[i][20][21]] = FALSE;
    } else {
        /* An ordered pair componentwise below (partner,20) cannot
           have the same sum x[21]. Only pairs with second index 20
           can be componentwise above (partner,20). */
        for (int i = 0; i < POS - 2; ++i)
            for (int j = i + 1; j < POS - 1; ++j)
                if (i <= partner || j == 20)
                    fixed[equal_var[i][j][21]] = FALSE;
        fixed[equal_var[partner][20][21]] = TRUE;
    }
    for (int v = 1; v <= TRIPLES; ++v) {
        if (fixed[v] == FREE)
            continue;
        ccadical_add(solver, fixed[v] == TRUE ? v : -v);
        ccadical_add(solver, 0);
    }

    /* A forbidden pattern using a false equality is already ruled
       out. Remove the true equality from every other clause. */
    size_t start = 0;
    for (size_t end = 0; end < archive->count; ++end) {
        if (archive->data[end])
            continue;
        bool redundant = false;
        for (size_t i = start; i < end; ++i)
            if (fixed[archive->data[i]] == FALSE) {
                redundant = true;
                break;
            }
        if (!redundant) {
            for (size_t i = start; i < end; ++i)
                if (fixed[archive->data[i]] != TRUE)
                    ccadical_add(solver, -(int)archive->data[i]);
            ccadical_add(solver, 0);
        }
        start = end + 1;
    }
}

static bool solve_case(Search *search, int case_id)
{
    CCaDiCaL *solver = ccadical_init();
    if (!solver)
        return false;
    ccadical_set_option(solver, "quiet", 1);
    ccadical_set_terminate(solver, search, interrupted);
    arithmetic_clauses(solver);
    const int start = search->case_end[case_id];
    const int end = search->case_end[case_id + 1];
    load_case(solver, search->archive, search->tasks[start].partner);
    independence_clauses_for_case(solver, search->tasks[start].partner);

    for (int var = 1; var <= TRIPLES; ++var)
        ccadical_phase(solver, -var);
    for (int i = 0; i < POS - 2; ++i)
        for (int j = i + 1; j < POS - 1; ++j)
            ccadical_phase(solver, edge_var[i][j]);

    bool complete = true;
    bool full_clauses = false;
    for (int id = start; id < end; ++id) {
        if (interrupted(search)) {
            complete = false;
            break;
        }
        const Task task = search->tasks[id];
        const int v = task.partner == 19 ? 18 : 19;
        int assumptions[2 * POS];
        int count = 0;
        assume_sum(assumptions, &count, task.low, v, v + 1, task.partner);
        assume_sum(assumptions, &count, task.high, v, v + 2, task.partner);
        for (int a = 0; a < count; ++a)
            ccadical_assume(solver, assumptions[a]);
        int result = ccadical_solve(solver);
        if (result == 10 && !full_clauses) {
            independence_clauses(solver);
            full_clauses = true;
            for (int a = 0; a < count; ++a)
                ccadical_assume(solver, assumptions[a]);
            result = ccadical_solve(solver);
        }
        if (result != 20) {
            if (result == 10)
                fprintf(stderr, "SAT relaxation not closed in subcase %d.\\n", id + 1);
            complete = false;
            break;
        }

        /* The negation of the UNSAT assumption core is valid in
           subsequent solves for this fixed primary case. */
        int failed[2 * POS];
        int nfailed = 0;
        for (int a = 0; a < count; ++a)
            if (ccadical_failed(solver, assumptions[a]))
                failed[nfailed++] = -assumptions[a];
        for (int a = 0; a < nfailed; ++a)
            ccadical_add(solver, failed[a]);
        ccadical_add(solver, 0);

        const int finished = atomic_fetch_add(&search->done, 1) + 1;
        if (finished % 100 == 0)
            fprintf(stderr, "UNSAT subcases: %d/%d (%.0f s).\\n",
                    finished, TASK_COUNT, monotonic_time() - search->start);
    }
    ccadical_release(solver);
    return complete;
}

static void *solve_tasks(void *context)
{
    Search *search = context;
    while (!interrupted(search)) {
        const int case_id = atomic_fetch_add(&search->next, 1);
        if (case_id >= TOP_CASES)
            break;
        if (!solve_case(search, case_id)) {
            atomic_store(&search->unknown, true);
            atomic_store(&search->stop, true);
            break;
        }
    }
    return NULL;
}

static bool prove_positive22(const Archive *archive, int workers, int seconds)
{
    Search search = {.archive = archive, .start = monotonic_time(), .seconds = seconds};
    if (!make_tasks(&search))
        return false;
    fprintf(stderr, "Starting %d exhaustive SAT subcases with %d worker(s).\n", TASK_COUNT, workers);
    pthread_t threads[MAX_WORKERS];
    int created = 0;
    for (; created < workers; ++created) {
        const int error = pthread_create(&threads[created], NULL, solve_tasks, &search);
        if (error != 0) {
            fprintf(stderr, "Cannot start a SAT worker: %s\n", strerror(error));
            atomic_store(&search.stop, true);
            break;
        }
    }
    for (int i = 0; i < created; ++i)
        if (pthread_join(threads[i], NULL) != 0) {
            fprintf(stderr, "Cannot join a SAT worker.\n");
            exit(EXIT_FAILURE);
        }
    const int done = atomic_load(&search.done);
    fprintf(stderr, "UNSAT subcases: %d/%d (%.1f s).\n",
            done, TASK_COUNT, monotonic_time() - search.start);
    return done == TASK_COUNT && !atomic_load(&search.unknown);
}

static bool print_term(int n, int value)
{
    return printf("%d %d\n", n, value) >= 0 && fflush(stdout) == 0;
}

int main(int argc, char **argv)
{
    int nmax = NMAX, workers = 8, seconds = 3600;
    for (int i = 1; i < argc; ++i) {
        if (i == 2) continue;  /* Archive path. */
        const char *p = argv[i];
        const bool valid =
            i == 1 ? integer(&p, 1, NMAX, &nmax) :
            i == 3 ? integer(&p, 1, MAX_WORKERS, &workers) :
            i == 4 && integer(&p, 0, 86400, &seconds);
        if (!valid || *p) {
            fprintf(stderr, "Usage: %s [NMAX [ARCHIVE.gz [WORKERS [SECONDS]]]]\n", argv[0]);
            return EXIT_FAILURE;
        }
    }

    int upper[NMAX + 1] = {0};
    for (int n = 1; n <= nmax; ++n) {
        upper[n] = witness_maximum(n);
        if (upper[n] != lower_bound(n)) {
            fprintf(stderr, "Upper-bound witness check failed at n=%d.\n", n);
            return EXIT_FAILURE;
        }
        if (n <= 43 && !print_term(n, upper[n]))
            return EXIT_FAILURE;
    }
    if (nmax <= 43)
        return EXIT_SUCCESS;

    if (argc > 2) {
        number_variables();
        Archive archive = {0};
        const bool proved = read_archive(argv[2], &archive) &&
                            prove_positive22(&archive, workers, seconds);
        free(archive.data);
        if (!proved) {
            fprintf(stderr, "n=44..%d remain unresolved by this run (verified upper bound 7).\n", nmax);
            return 2;
        }
    } else {
        fprintf(stderr, "Using the published computational lower-bound lemma for 22 positive reals.\n");
    }
    for (int n = 44; n <= nmax; ++n)
        if (!print_term(n, upper[n]))
            return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
