#define _POSIX_C_SOURCE 200809L

/*
 * A403799, the Erdős–Gyárfás function f(n,4,5) (Erdős Problem 136).
 * Compute the least number of edge colors so every four vertices see
 * at least five colors. Print the terms together once all are proved.
 *
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic 403799_01.c -o 403799_01
 *   ./403799_01 13
 *   ./403799_01 15 ERDOS_DIR STS15_FILE 6
 *   ./403799_01 --search 9 7
 *
 * Run from this source directory when using the packing driver.
 * ERDOS_DIR holds the research search programs for Erdős Problem 136.
 * STS15_FILE is the catalogue of Steiner triple systems used by the
 * n=14 proof. It describes incidence systems, not edge colorings.
 * All the packing cases are generated and searched during execution.
 * No sequence data or stored colorings are read.
 *
 * Sequence mode uses proven combinatorial lower bounds, computes fresh
 * upper-bound colorings and runs the packing exclusions for n=14,15.
 * It has no time limit. The temporary work budget of the tabu search
 * only controls when to switch to complete search.
 *
 * --search decides feasibility with at most the given palette by
 * complete backtracking. An optional CPU-time limit defaults to zero
 * (disabled). Positive limits are checked every 4096 nonterminal calls
 * after the initial check. UNKNOWN with exit status 2 gives no decision.
 * SAT witnesses go to stderr in increasing right-endpoint order.
 */
#include <errno.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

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

    /* With n-3 colors the same vertex argument gives at least three
     * centered paths at each vertex, hence at least 9*n edges. This
     * exceeds C(n,2) at n=14,15. Packing exclusions sharpen this bound.
     */
    return n - 2;
}

enum search_result { IMPOSSIBLE, FOUND, UNKNOWN };

/* There are C(16,4) four-sets. Each edge belongs to at most C(14,2).
 * The low 16 bits of state hold the colors used in a four-set. Bit 16
 * records its first repetition. Only these 17 bits are used.
 */
static struct search_state {
    int edges;
    int fours;
    int palette;
    uint16_t quad[MAX_FOURS][6];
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
    memset(&search, 0, sizeof(search));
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
                        search.quad[q][i] = (uint16_t)e;
                        const int count_at_edge = search.incident_count[e];
                        if (count_at_edge >= MAX_FOURS_PER_EDGE)
                            return false;
                        search.incident[e][count_at_edge] = (uint16_t)q;
                        ++search.incident_count[e];
                    }
                }
    search.fours = q;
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


/* A tabu search proposes upper bounds. Its output is always checked
 * directly. After a fixed number of moves, the caller falls back to
 * complete search with the timer disabled.
 */
static uint32_t random_state = UINT32_C(271828182);

static uint32_t random_word(void)
{
    uint32_t x = random_state;
    x ^= (x & UINT32_C(0x0007ffff)) << 13;
    x ^= x >> 17;
    x ^= (x & UINT32_C(0x07ffffff)) << 5;
    random_state = x;
    return x;
}

static int random_below(int bound)
{
    return (int)(random_word() % (uint32_t)bound);
}

static int penalty(int distinct)
{
    return distinct < 5 ? 5 - distinct : 0;
}

static bool find_upper_by_tabu(void)
{
    /* A four-set has at most six occurrences and penalty at most four.
     * Total cost is at most 4*MAX_FOURS and tabu dates at most MOVES+15.
     * There are at most MAX_EDGES*MAX_COLORS moves tied for best.
     */
    enum { MOVES = 250000, RESTARTS = 8 };
    int multiplicity[MAX_FOURS][MAX_COLORS];
    int distinct[MAX_FOURS];
    int tabu_until[MAX_EDGES][MAX_COLORS];
    const int palette = search.palette;

    for (int restart = 0; restart < RESTARTS; ++restart) {
        memset(multiplicity, 0, sizeof(multiplicity));
        memset(tabu_until, 0, sizeof(tabu_until));
        for (int e = 0; e < search.edges; ++e)
            search.colors[e] = (uint8_t)random_below(palette);
        int cost = 0;
        for (int q = 0; q < search.fours; ++q) {
            int used = 0;
            for (int j = 0; j < 6; ++j) {
                const int c = search.colors[search.quad[q][j]];
                if (++multiplicity[q][c] == 1)
                    ++used;
            }
            distinct[q] = used;
            cost += penalty(used);
        }
        int record = cost;
        for (int step = 1; step <= MOVES; ++step) {
            if (cost == 0)
                return true;

            bool consider[MAX_EDGES] = {false};
            if (cost <= 14) {
                for (int e = 0; e < search.edges; ++e)
                    consider[e] = true;
            } else {
                int bad[MAX_FOURS], count = 0;
                for (int q = 0; q < search.fours; ++q)
                    if (distinct[q] < 5)
                        bad[count++] = q;
                if (count == 0)
                    return false;
                for (int i = 0; i < 2; ++i) {
                    const int q = bad[random_below(count)];
                    for (int j = 0; j < 6; ++j)
                        consider[search.quad[q][j]] = true;
                }
            }

            int best_edge = -1, best_color = 0, best_change = MAX_FOURS;
            int ties = 0;
            for (int e = 0; e < search.edges; ++e) {
                if (!consider[e])
                    continue;
                int common = 0, extra[MAX_COLORS] = {0};
                const int old = search.colors[e];
                for (int i = 0; i < search.incident_count[e]; ++i) {
                    const int q = search.incident[e][i];
                    const int without = distinct[q] - (multiplicity[q][old] == 1);
                    const int fresh = penalty(without + 1);
                    common += fresh - penalty(distinct[q]);
                    if (penalty(without) > fresh)
                        for (int c = 0; c < palette; ++c)
                            extra[c] += multiplicity[q][c] != 0;
                }
                for (int c = 0; c < palette; ++c) {
                    const int change = common + extra[c];
                    if (c == old || (tabu_until[e][c] > step && cost + change >= record))
                        continue;
                    if (change < best_change) {
                        best_change = change;
                        ties = 1;
                        best_edge = e;
                        best_color = c;
                    } else if (change == best_change && random_below(++ties) == 0) {
                        best_edge = e;
                        best_color = c;
                    }
                }
            }
            if (best_edge < 0)
                break;
            const int old = search.colors[best_edge];
            for (int i = 0; i < search.incident_count[best_edge]; ++i) {
                const int q = search.incident[best_edge][i];
                int *const occ = multiplicity[q];
                int *const count = &distinct[q];
                const int before = penalty(*count);
                *count -= --occ[old] == 0;
                *count += ++occ[best_color] == 1;
                cost += penalty(*count) - before;
            }
            search.colors[best_edge] = (uint8_t)best_color;
            tabu_until[best_edge][old] = step + 7 + random_below(9);
            if (cost < record)
                record = cost;
        }
        if (cost == 0)
            return true;
    }
    return false;
}


/* Invoke the exact enumeration driver using argument vectors. Its
 * diagnostics go to stderr so stdout is reserved for the sequence.
 */
static bool exclude_by_packing(int n, const char *erdos_dir, const char *catalog,
                               const char *workers)
{
    char order[3];
    if (snprintf(order, sizeof(order), "%d", n) != 2)
        return false;
    char *const args[] = {
        "python3", "-B", "403799_proof.py", order,
        (char *)erdos_dir, (char *)catalog, (char *)workers, NULL
    };
    posix_spawn_file_actions_t actions;
    int error = posix_spawn_file_actions_init(&actions);
    if (error != 0) {
        fprintf(stderr, "Could not initialize proof process: %s\n", strerror(error));
        return false;
    }
    pid_t child;
    error = posix_spawn_file_actions_adddup2(&actions, STDERR_FILENO, STDOUT_FILENO);
    if (error == 0)
        error = posix_spawnp(&child, args[0], &actions, NULL, args, environ);
    posix_spawn_file_actions_destroy(&actions);
    if (error != 0) {
        fprintf(stderr, "Could not start proof process: %s\n", strerror(error));
        return false;
    }
    int status;
    pid_t waited;
    do {
        waited = waitpid(child, &status, 0);
    } while (waited < 0 && errno == EINTR);
    return waited == child && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static int run_sequence(int nmax, const char *erdos_dir, const char *catalog,
                        const char *workers)
{
    int terms[MAX_TERMS_N - 3];
    int previous = 0;
    for (int n = 4; n <= nmax; ++n) {
        int palette = lower_bound(n);
        if (previous > palette)
            palette = previous;
        if (n >= 14) {
            /* At n=14 the general bound gives 12. At n=15 monotonicity
             * supplies the previously computed term. Each proof driver
             * is for exactly the palette checked here.
             */
            if (palette != n - 2 || !exclude_by_packing(n, erdos_dir, catalog, workers)) {
                fprintf(stderr, "n=%d: packing exclusion did not complete successfully.\n", n);
                return EXIT_FAILURE;
            }
            ++palette;
        }

        int value = -1;
        if (n == 12 || n == 14) {
            uint8_t constructed[MAX_EDGES];
            cyclic_coloring(n - 1, constructed);
            if (verify_coloring(n, constructed) == palette)
                value = palette;
        }
        for (; value < 0 && palette <= MAX_COLORS; ++palette) {
            if (!prepare_search(n, palette, 0))
                return EXIT_FAILURE;
            fprintf(stderr, "n=%d: looking for a coloring with at most %d colors\n", n, palette);
            const bool found = (n >= 11 && find_upper_by_tabu()) ||
                               find_coloring(0, 0) == FOUND;
            if (found) {
                value = verify_coloring(n, search.colors);
                if (value != palette) {
                    fprintf(stderr, "n=%d: coloring disagrees with the lower bound.\n", n);
                    return EXIT_FAILURE;
                }
            }
        }
        if (value < 0) {
            fprintf(stderr, "n=%d: no coloring found within the supported palette.\n", n);
            return EXIT_FAILURE;
        }
        terms[n - 4] = value;
        previous = value;
        fprintf(stderr, "n=%d: minimum %d\n", n, value);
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
    if ((argc == 4 || argc == 5) && strcmp(argv[1], "--search") == 0) {
        int palette;
        int seconds = 0;
        if (parse_decimal(argv[2], 4, MAX_VERTICES, &n) &&
            parse_decimal(argv[3], 1, MAX_COLORS, &palette) &&
            (argc == 4 || parse_decimal(argv[4], 0, 86400, &seconds)))
            return run_search(n, palette, seconds);
    } else if (argc == 2 && parse_decimal(argv[1], 4, 13, &n)) {
        return run_sequence(n, NULL, NULL, NULL);
    } else if ((argc == 4 || argc == 5) && parse_decimal(argv[1], 14, MAX_TERMS_N, &n)) {
        int workers;
        if (argc == 4 || parse_decimal(argv[4], 1, 256, &workers))
            return run_sequence(n, argv[2], argv[3], argc == 4 ? "6" : argv[4]);
    }
    fprintf(stderr, "Usage: %s NMAX (4..13)\n"
                    "       %s NMAX (14..15) ERDOS_DIR STS15_FILE [WORKERS (1..256)]\n"
                    "       %s --search N (4..16) COLORS (1..16) [SECONDS (0..86400)]\n",
            argv[0], argv[0], argv[0]);
    return EXIT_FAILURE;
}

