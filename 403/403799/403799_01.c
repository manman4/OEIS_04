/*
 * A403799, the Erdős–Gyárfás function f(n,4,5) (Erdős Problem 136).
 * Minimum number of colors in an edge coloring of K_n in which every
 * four vertices have at least five distinct colors on their six edges.
 *
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic 403799_01.c -o 403799_01
 *   ./403799_01 [NMAX]                     (4..15, default 15)
 *   ./403799_01 --search N COLORS [SECONDS]
 *
 * The sequence mode verifies explicit upper bounds. For n=4..13 it
 * evaluates mathematical lower bounds. For n=14 and 15 it uses the
 * previously established exclusion of 12 and 13 colors, respectively.
 * The n=14 result follows from exhaustive search on rooted Steiner triple
 * systems of order 15, also checked by LRAT. The n=15 result follows from
 * exhaustive triangle packing and color assignment. These large exclusion
 * searches are separate from this program's sequence mode.
 *
 * The search mode independently decides whether at most COLORS suffice.
 * It uses no stored witnesses or lower bounds. N is in 4..16, COLORS is
 * in 1..16, and SECONDS is a CPU-time limit in 0..86400 (default 60).
 * A limit of zero disables timing. With timing enabled, the search
 * checks the CPU clock on entry and then every 4096 nonterminal calls.
 * UNKNOWN gives no feasibility decision and exits with status 2
 * after a successful write to stdout.
 * A status-output error causes EXIT_FAILURE. A SAT witness goes to stderr.
 *
 * Edge colors are zero-based. Witnesses below are numerical outputs from
 * the computations for this problem, stored by increasing right endpoint
 * and then increasing left endpoint. The C algorithms are independent
 * implementations. No external libraries or data files are needed.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    MAX_VERTICES = 16,
    MAX_EDGES = 120,
    MAX_FOURS = 1820,
    MAX_FOURS_PER_EDGE = 91,
    MAX_TERMS_N = 15,
    MAX_COLORS = 16,
    INFINITY_COST = 10000
};
#define REPEAT_BIT (UINT32_C(1) << MAX_COLORS)


static const uint8_t witness6[] = {
    3,
    4, 1,
    1, 0, 2,
    2, 4, 0, 3,
    0, 2, 3, 4, 1,
};

static const uint8_t witness8[] = {
    5,
    0, 3,
    1, 6, 2,
    6, 2, 4, 0,
    4, 0, 1, 5, 3,
    2, 4, 5, 3, 1, 6,
    3, 1, 6, 4, 5, 2, 0,
};

static const uint8_t witness9[] = {
    3,
    2, 5,
    5, 4, 6,
    2, 6, 0, 3,
    6, 7, 3, 1, 5,
    1, 0, 3, 2, 7, 4,
    7, 2, 1, 7, 4, 0, 6,
    4, 6, 7, 0, 1, 2, 5, 3,
};

static const uint8_t witness10[] = {
    0,
    1, 4,
    2, 3, 0,
    3, 1, 5, 7,
    4, 2, 8, 6, 0,
    5, 8, 6, 1, 4, 7,
    6, 7, 2, 5, 8, 3, 0,
    7, 5, 3, 8, 6, 1, 2, 4,
    8, 6, 7, 4, 2, 5, 3, 1, 0,
};

static const uint8_t witness11[] = {
    0,
    7, 8,
    2, 6, 0,
    5, 4, 6, 9,
    4, 9, 6, 5, 1,
    1, 5, 7, 8, 3, 2,
    8, 3, 4, 7, 0, 5, 6,
    6, 1, 3, 3, 2, 8, 4, 9,
    3, 7, 2, 1, 7, 0, 9, 2, 5,
    9, 2, 5, 4, 8, 3, 0, 1, 7, 6,
};

static const uint8_t witness13[] = {
    6,
    8, 11,
    3, 8, 2,
    5, 0, 9, 1,
    11, 1, 5, 7, 3,
    5, 1, 7, 11, 4, 10,
    7, 3, 2, 0, 6, 8, 9,
    9, 2, 10, 9, 7, 6, 8, 1,
    2, 3, 6, 4, 8, 2, 6, 10, 0,
    10, 2, 1, 6, 11, 8, 0, 4, 5, 9,
    1, 4, 11, 10, 2, 0, 3, 5, 8, 9, 7,
    0, 7, 8, 5, 10, 9, 2, 11, 4, 1, 3, 6,
};

static const uint8_t witness15[] = {
    11,
    1, 0,
    10, 3, 8,
    8, 4, 3, 7,
    12, 5, 11, 2, 10,
    9, 9, 12, 1, 6, 4,
    8, 7, 9, 5, 0, 1, 13,
    7, 1, 4, 13, 11, 0, 10, 3,
    10, 1, 13, 0, 2, 4, 8, 6, 12,
    6, 2, 1, 4, 11, 13, 5, 2, 9, 3,
    2, 13, 7, 6, 4, 7, 3, 12, 5, 9, 0,
    12, 8, 13, 11, 1, 3, 0, 4, 2, 5, 10, 6,
    5, 3, 10, 12, 1, 6, 2, 11, 6, 7, 8, 8, 9,
    4, 6, 3, 9, 5, 2, 0, 10, 8, 11, 12, 1, 7, 13,
};

/* For 0 <= i < j < n <= 16 this maps edges to indices 0..119.
 * edge_id(0, n) gives the edge count C(n,2), at most 120.
 */
static int edge_id(int i, int j)
{
    return j * (j - 1) / 2 + i;
}

static void four_edges(int a, int b, int c, int d, int ids[6])
{
    ids[0] = edge_id(a, b);
    ids[1] = edge_id(a, c);
    ids[2] = edge_id(b, c);
    ids[3] = edge_id(a, d);
    ids[4] = edge_id(b, d);
    ids[5] = edge_id(c, d);
}

static int bit_count(uint32_t bits)
{
    int count = 0;
    while (bits != 0) {
        bits &= bits - UINT32_C(1);
        ++count;
    }
    return count;
}

/* Check each four-set directly and count the number of colors in use. */
static int verify_coloring(int n, const uint8_t colors[])
{
    uint32_t used = 0;
    const int edges = edge_id(0, n);
    for (int e = 0; e < edges; ++e) {
        if (colors[e] >= MAX_COLORS)
            return -1;
        used |= UINT32_C(1) << colors[e];
    }

    for (int d = 3; d < n; ++d)
        for (int c = 2; c < d; ++c)
            for (int b = 1; b < c; ++b)
                for (int a = 0; a < b; ++a) {
                    int ids[6];
                    four_edges(a, b, c, d, ids);
                    uint32_t mask = 0;
                    for (int j = 0; j < 6; ++j)
                        mask |= UINT32_C(1) << colors[ids[j]];
                    if (bit_count(mask) < 5)
                        return -1;
                }
    return bit_count(used);
}

/* Cyclic perfect 1-factorizations for K_12 and K_14. For vertices
 * 0..p-1 use (i+j)/2 modulo the odd prime p as the color. Edge (i,p)
 * gets color i. The upper-bound check does not assume perfection.
 */
static void cyclic_coloring(int p, uint8_t colors[MAX_EDGES])
{
    const int inverse_two = (p + 1) / 2;
    for (int j = 1; j <= p; ++j)
        for (int i = 0; i < j; ++i)
            colors[edge_id(i, j)] = (uint8_t)(j == p ? i : (i + j) * inverse_two % p);
}

/*
 * A color class consists of isolated edges and paths of length two.
 * A triangle, a three-edge path, or a three-edge star violates the
 * four-set condition. If a counts isolated edges and b counts two-edge paths,
 * q = C(a+2*b,2) + (n-4)*b counts four-sets with a repeated color.
 * The b adjacent pairs each lie in n-3 four-sets. Other pairs are
 * disjoint and lie in one four-set. The structure makes these counts
 * disjoint within one color, and the condition makes them disjoint
 * across colors. An empty color is allowed in this relaxation.
 *
 * Minimize the sum over color classes with the correct total edge
 * count, dropping all cross-color constraints except the total cost.
 * All calls are for 4<=n<=8. Finite totals are at most 16*C(8,4)
 * because each color contributes at most C(n,4) such sets. Intermediate
 * sums involving the sentinel are at most 2*INFINITY_COST.
 */
static bool passes_pair_count(int n, int colors)
{
    const int edges = edge_id(0, n);
    const int n_fours = n * (n - 1) * (n - 2) * (n - 3) / 24;
    int cost[MAX_EDGES + 1];
    int dp[2][MAX_EDGES + 1];
    for (int e = 0; e <= edges; ++e) {
        cost[e] = INFINITY_COST;
        dp[0][e] = e == 0 ? 0 : INFINITY_COST;
    }

    for (int b = 0; 3 * b <= n; ++b)
        for (int a = 0; 2 * a + 3 * b <= n; ++a) {
            const int e = a + 2 * b;
            const int q = e * (e - 1) / 2 + (n - 4) * b;
            if (q < cost[e])
                cost[e] = q;
        }

    for (int k = 0; k < colors; ++k) {
        const int *prev = dp[k % 2];
        int *next = dp[(k + 1) % 2];
        for (int j = 0; j <= edges; ++j) {
            next[j] = INFINITY_COST;
            for (int e = 0; e <= j; ++e) {
                const int sum = prev[j - e] + cost[e];
                if (sum < next[j])
                    next[j] = sum;
            }
        }
    }
    return dp[colors % 2][edges] <= n_fours;
}

/*
 * With at most n-2 colors, pad the palette to n-2. For n=9..13
 * each vertex would have at least two monochromatic
 * two-edge paths centered there. Indeed
 * the number of repeated colors at a vertex exceeds the number of
 * missing colors by one. The edge joining the leaves of any such
 * path has a color missing at the center. It is also isolated in
 * that color. A repeated color therefore implies a missing color.
 *
 * Adding the leaf edge to each path gives edge-disjoint triangles
 * (two sharing an edge would give two repetitions on at most four
 * vertices). Thus C(n,2) >= 6*n, eliminating n<=12. In the equality
 * case n=13 each point misses exactly one color, and each of its
 * two paths contributes one isolated edge of that missing color.
 * For each of the 11 colors there are consequently b paths, 2*m
 * isolated edges and m missing vertices, so 3*b + 5*m = 13.
 * This requires m=2 for every color, contradicting sum(m)=13.
 */
static int lower_bound(int n)
{
    if (n <= 8) {
        int colors = 5;
        while (colors <= MAX_COLORS && !passes_pair_count(n, colors))
            ++colors;
        return colors;
    }
    if (n <= 13)
        return n - 1;

    /* Established separately by exhaustive exclusion, as above. */
    return n == 14 ? 13 : 14;
}

static int upper_bound(int n)
{
    uint8_t constructed[MAX_EDGES];
    const uint8_t *witness;
    if (n <= 6)
        witness = witness6;
    else if (n <= 8)
        witness = witness8;
    else if (n == 9)
        witness = witness9;
    else if (n == 10)
        witness = witness10;
    else if (n == 11)
        witness = witness11;
    else if (n == 13)
        witness = witness13;
    else if (n == 15)
        witness = witness15;
    else {
        cyclic_coloring(n - 1, constructed);
        witness = constructed;
    }
    return verify_coloring(n, witness);
}

enum search_result { IMPOSSIBLE, FOUND, UNKNOWN };

/* There are C(16,4) four-sets. Each edge belongs to at most C(14,2).
 * The low 16 bits of state hold the colors used in a four-set. Bit 16
 * records its first repetition. Only these 17 bits are used.
 */
static struct search_state {
    int edges;
    int palette;
    uint16_t incident[MAX_EDGES][MAX_FOURS_PER_EDGE];
    int incident_count[MAX_EDGES];
    uint32_t state[MAX_FOURS];
    uint8_t colors[MAX_EDGES];
    clock_t start;
    int seconds;
    unsigned until_clock_check;
} search;

static bool prepare_search(int n, int palette, int seconds)
{
    search.edges = edge_id(0, n);
    search.palette = palette;
    search.seconds = seconds;
    search.until_clock_check = 1;

    int q = 0;
    for (int d = 3; d < n; ++d)
        for (int c = 2; c < d; ++c)
            for (int b = 1; b < c; ++b)
                for (int a = 0; a < b; ++a, ++q) {
                    int ids[6];
                    if (q >= MAX_FOURS)
                        return false;
                    four_edges(a, b, c, d, ids);
                    for (int i = 0; i < 6; ++i) {
                        const int e = ids[i];
                        const int count_at_edge = search.incident_count[e];
                        if (count_at_edge >= MAX_FOURS_PER_EDGE)
                            return false;
                        search.incident[e][count_at_edge] = (uint16_t)q;
                        ++search.incident_count[e];
                    }
                }
    search.start = seconds == 0 ? (clock_t)0 : clock();
    return search.start != (clock_t)-1;
}

/*
 * A four-set has at most one repetition precisely when its six edges
 * have at least five distinct colors. Appending an edge cannot reduce
 * the repetition count. If it already has a repetition, every color
 * seen there is forbidden on its next edge. By renaming colors in
 * order of first use, only the first unused color needs a branch.
 *
 * Recursion depth is at most MAX_EDGES+1. Each changed four-set is
 * restored on backtracking. The timer counter is bounded by 4096.
 */
static enum search_result find_coloring(int edge, int colors_used)
{
    if (edge == search.edges)
        return FOUND;

    if (search.seconds != 0 && --search.until_clock_check == 0) {
        const clock_t now = clock();
        if (now == (clock_t)-1 || now < search.start ||
            ((double)now - (double)search.start) / (double)CLOCKS_PER_SEC >= search.seconds)
            return UNKNOWN;
        search.until_clock_check = 4096;
    }

    uint32_t prior[MAX_FOURS_PER_EDGE];
    uint32_t forbidden = 0;
    const int rows = search.incident_count[edge];
    const uint16_t *const incident = search.incident[edge];

    for (int i = 0; i < rows; ++i) {
        prior[i] = search.state[incident[i]];
        if ((prior[i] & REPEAT_BIT) != 0)
            forbidden |= prior[i];
    }

    const int limit = colors_used < search.palette ? colors_used + 1 : colors_used;
    for (int c = 0; c < limit; ++c) {
        const uint32_t bit = UINT32_C(1) << c;
        if ((forbidden & bit) != 0)
            continue;
        search.colors[edge] = (uint8_t)c;
        for (int i = 0; i < rows; ++i)
            search.state[incident[i]] = prior[i] | ((prior[i] & bit) ? REPEAT_BIT : bit);
        const enum search_result result = find_coloring(edge + 1, colors_used + (c == colors_used));
        if (result != IMPOSSIBLE)
            return result;
    }

    for (int i = 0; i < rows; ++i)
        search.state[incident[i]] = prior[i];
    return IMPOSSIBLE;
}

static bool parse_decimal(const char *arg, int min, int max, int *parsed)
{
    int value = 0;
    if (*arg == '\0')
        return false;
    for (; *arg != '\0'; ++arg) {
        const int digit = *arg - '0';
        if (digit < 0 || digit > 9 || value > max / 10 ||
            (value == max / 10 && digit > max % 10))
            return false;
        value = value * 10 + digit;
    }
    if (value < min)
        return false;
    *parsed = value;
    return true;
}

static int report_search_result(const char *status, int exit_code)
{
    if (puts(status) == EOF || fflush(stdout) == EOF)
        return EXIT_FAILURE;
    return exit_code;
}

static int run_search(int n, int palette, int seconds)
{
    if (!prepare_search(n, palette, seconds)) {
        fprintf(stderr, "Could not initialize search.\n");
        return EXIT_FAILURE;
    }

    const enum search_result result = find_coloring(0, 0);
    if (result == UNKNOWN)
        return report_search_result("UNKNOWN", 2);
    if (result == IMPOSSIBLE)
        return report_search_result("UNSAT", EXIT_SUCCESS);

    const int used = verify_coloring(n, search.colors);
    if (used < 0 || used > palette) {
        fprintf(stderr, "Search returned an invalid coloring.\n");
        return EXIT_FAILURE;
    }
    fprintf(stderr, "Witness with %d colors in increasing right-endpoint order:\n", used);
    for (int e = 0; e < search.edges; ++e)
        fprintf(stderr, "%d%c", (int)search.colors[e], e + 1 == search.edges ? '\n' : ' ');
    return report_search_result("SAT", EXIT_SUCCESS);
}

static int run_sequence(int nmax)
{
    int terms[MAX_TERMS_N - 3];
    for (int n = 4; n <= nmax; ++n) {
        const int lower = lower_bound(n);
        const int upper = upper_bound(n);
        if (lower != upper || upper < 0) {
            fprintf(stderr, "n=%d: upper and lower bounds do not certify a term (%d, %d).\n",
                    n, lower, upper);
            return EXIT_FAILURE;
        }
        terms[n - 4] = lower;
    }
    for (int n = 4; n <= nmax; ++n)
        if (printf("%s%d", n == 4 ? "" : ", ", terms[n - 4]) < 0)
            return EXIT_FAILURE;
    if (putchar('\n') == EOF || fflush(stdout) == EOF)
        return EXIT_FAILURE;
    return EXIT_SUCCESS;
}

int main(int argc, char **argv)
{
    int n = MAX_TERMS_N;
    if (argc == 1 || (argc == 2 && parse_decimal(argv[1], 4, MAX_TERMS_N, &n)))
        return run_sequence(n);

    if ((argc == 4 || argc == 5) && strcmp(argv[1], "--search") == 0) {
        int palette;
        int seconds = 60;
        if (parse_decimal(argv[2], 4, MAX_VERTICES, &n) &&
            parse_decimal(argv[3], 1, MAX_COLORS, &palette) &&
            (argc == 4 || parse_decimal(argv[4], 0, 86400, &seconds)))
            return run_search(n, palette, seconds);
    }

    fprintf(stderr, "Usage: %s [NMAX (4..15)]\n"
                    "       %s --search N (4..16) COLORS (1..16) [SECONDS (0..86400)]\n",
            argv[0], argv[0]);
    return EXIT_FAILURE;
}

