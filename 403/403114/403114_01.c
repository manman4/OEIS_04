/*
 * A403114. Maximum cochromatic number of a simple graph on n vertices.
 * Independently written C implementation; no source from a SAT solver or
 * graph generator is incorporated. This file does not use an answer table.
 *
 * IMPORTANT: this is a proof-assisted computation, not a fresh enumeration
 * of all graphs on 28 vertices. Its upper-bound inputs are the previously
 * verified finite lemmas z(12)<=4 and z(20)<=6. Those lemmas are NOT
 * proved by this program. The 12/20 proofs depend on complete Ramsey graph
 * catalogues; the 20 proof also used independently checked SAT/LRAT proofs.
 * See 403114_method.md for the precise dependencies and proof of propagation.
 * Elementary Ramsey bounds R(3,3)<=6 and R(4,4)<=20 are also used.
 *
 * Runtime lower bounds: labelled graphs through order 8; all induced
 * subgraphs of Paley(17); the explicit order-21 witness below, checked by
 * exact subset DP; and C5[C5], checked by an incidence-counting argument.
 * Upper/lower equality is required before ANY sequence terms are printed.
 * --direct uses only labelled graph enumeration and accepts NMAX<=8.
 * No network, external tools, b-files, cache, or solver are used at runtime.
 *
 * Build: cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow \
 *          -Werror 403114_01.c -o 403114_01
 * Run:   ./403114_01 28
 *        ./403114_01 --direct 8
 * Stdout: one comma-separated line; progress and dependencies go to stderr.
 * Default NMAX is 28. No commit or publication is performed by this program.
 *
 * Bounds: NMAX<=28. DP order<=21; DP masks/loop ends are <=2^21.
 * Graph-enumeration counters/loop ends are <=2^28; the 25-vertex witness
 * uses masks <2^25. All shifts are <=28, hence strictly below 32.
 * There are <=2^21-1 homogeneous DP masks, grouped by their least vertex;
 * size_t offsets/counts and 32-bit group masks suffice even on 32-bit hosts.
 * Maximum allocated DP storage: 2*(2^21) bytes + 4*(2^21-1) bytes <13 MiB.
 * DP values<=21; result bounds<=28. Small enumeration has <=28 edge bits,
 * <=2^28 graphs. Degree-order symmetry retains a representative of every
 * isomorphism class; at order 8 there are 602544 retained labelled graphs.
 * Products for the 25-vertex proof are <=25*25 or 5*3.
 * No recursion or randomized/probable-prime test is used.
 */
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { LIMIT = 28, DP_LIMIT = 21 };
typedef uint32_t Mask;
_Static_assert(CHAR_BIT == 8 && sizeof(Mask) == 4 && UINT_MAX >= UINT32_MAX,
               "This program requires 8-bit bytes and at least 32-bit unsigned int.");

static Mask bit(unsigned v) { return UINT32_C(1) << v; }
static unsigned pop(Mask m) { return (unsigned)__builtin_popcount(m); }
static unsigned first(Mask m) { return (unsigned)__builtin_ctz(m); } /* m!=0 */

static int fail(const char *message)
{
    (void)fprintf(stderr, "%s\n", message);
    return 0;
}

static int parse_n(const char *text, unsigned limit, unsigned *out)
{
    if (!text[0]) return 0;
    for (const char *p = text; *p; ++p)
        if (*p < '0' || *p > '9') return 0;
    errno = 0;
    char *end = NULL;
    const unsigned long n = strtoul(text, &end, 10);
    if (errno == ERANGE || *end || n < 1 || n > limit) return 0;
    *out = (unsigned)n;
    return 1;
}

static int valid_graph(unsigned n, const Mask adj[DP_LIMIT])
{
    if (n < 1 || n > DP_LIMIT) return 0;
    const Mask end = bit(n);
    for (unsigned a = 0; a < n; ++a) {
        if (adj[a] >= end || (adj[a] & bit(a))) return 0;
        for (unsigned b = a + 1; b < n; ++b)
            if (((adj[a] >> b) & 1u) != ((adj[b] >> a) & 1u)) return 0;
    }
    return 1;
}

/* For every vertex subset, compute the exact cochromatic number and record
 * a witness lower bound for its cardinality. If H is homogeneous and contains
 * the least vertex of S, try 1+dp[S\H]. This includes the part containing
 * that vertex in EVERY partition; S\H is a strictly smaller integer mask.
 * ceil(|S|/largest) is a valid lower bound, even for an induced subgraph,
 * because 'largest' is the maximum homogeneous size in the entire graph.
 */
static int graph_dp(unsigned n, const Mask adj[DP_LIMIT],
                    unsigned lower[LIMIT + 1], unsigned *whole)
{
    if (!valid_graph(n, adj)) return fail("Invalid DP graph.");
    const Mask end = bit(n);
    const size_t states = (size_t)end;
    if (states > SIZE_MAX / sizeof(Mask)) return fail("DP size overflow.");
    unsigned char *kind = calloc(states, sizeof(*kind));
    unsigned char *dp = calloc(states, sizeof(*dp));
    if (!kind || !dp) {
        free(kind); free(dp);
        return fail("Cannot allocate DP arrays.");
    }
    size_t counts[DP_LIMIT] = {0}, offsets[DP_LIMIT + 1] = {0};
    size_t next[DP_LIMIT] = {0};
    unsigned largest = 1;
    kind[0] = 3; /* bit 0: clique, bit 1: independent */
    for (Mask m = 1; m < end; ++m) {
        const unsigned v = first(m);
        const Mask rest = m ^ bit(v);
        unsigned type = 0;
        if ((kind[rest] & 1u) && (adj[v] & rest) == rest) type |= 1u;
        if ((kind[rest] & 2u) && !(adj[v] & rest)) type |= 2u;
        kind[m] = (unsigned char)type;
        if (type) {
            ++counts[v];
            if (pop(m) > largest) largest = pop(m);
        }
    }
    for (unsigned v = 0; v < n; ++v) {
        offsets[v + 1] = offsets[v] + counts[v];
        next[v] = offsets[v];
    }
    if (!offsets[n] || offsets[n] > SIZE_MAX / sizeof(Mask)) {
        free(kind); free(dp);
        return fail("Homogeneous-set array size overflow.");
    }
    Mask *groups = malloc(offsets[n] * sizeof(*groups));
    if (!groups) {
        free(kind); free(dp);
        return fail("Cannot allocate homogeneous-set array.");
    }
    for (Mask m = 1; m < end; ++m)
        if (kind[m]) groups[next[first(m)]++] = m;
    for (Mask m = 1; m < end; ++m) {
        const unsigned v = first(m), size = pop(m);
        unsigned best = (unsigned)dp[m ^ bit(v)] + 1;
        const unsigned floor_bound = (size + largest - 1) / largest;
        if (kind[m]) best = 1;
        else {
            for (size_t j = offsets[v]; j < offsets[v + 1] && best > floor_bound; ++j) {
                const Mask g = groups[j];
                if ((m & g) == g) {
                    const unsigned candidate = (unsigned)dp[m ^ g] + 1;
                    if (candidate < best) best = candidate;
                }
            }
        }
        dp[m] = (unsigned char)best;
        if (best > lower[size]) lower[size] = best;
    }
    *whole = (unsigned)dp[end - 1];
    free(groups); free(dp); free(kind);
    return 1;
}

/* One labelled enumeration at order n also contains every smaller graph
 * among its induced subgraphs (extend a smaller graph by isolated vertices).
 */
static int small_exact(unsigned n, unsigned lower[LIMIT + 1])
{
    if (n < 1 || n > 8) return fail("Small enumeration order must be 1..8.");
    unsigned left[28], right[28], edges = 0;
    for (unsigned a = 0; a < n; ++a)
        for (unsigned b = a + 1; b < n; ++b) {
            left[edges] = a; right[edges] = b; ++edges;
        }
    const Mask total = bit(edges);
    unsigned retained = 0;
    if (n <= 6) {
        for (Mask code = 0; code < total; ++code) {
            Mask adj[DP_LIMIT] = {0};
            for (unsigned e = 0; e < edges; ++e) {
                if (code & bit(e)) {
                    adj[left[e]] |= bit(right[e]);
                    adj[right[e]] |= bit(left[e]);
                }
            }
            unsigned whole = 0;
            if (!graph_dp(n, adj, lower, &whole)) return 0;
            ++retained;
        }
    } else {
        Mask adj[DP_LIMIT] = {0};
        unsigned degree[8] = {0};
        /* Gray code G(t)=t^(t>>1) enumerates every edge assignment exactly
         * once. Its changed bit at t>0 is ctz(t). Relabelling vertices into
         * nondecreasing degree order preserves cochromatic numbers and
         * induced-subgraph isomorphism types. It therefore suffices to run
         * the DP for degree-ordered graphs, including ties in every order.
         */
        for (Mask t = 0; t < total; ++t) {
            if (t) {
                const unsigned e = first(t), u = left[e], v = right[e];
                if (adj[u] & bit(v)) {
                    if (!degree[u] || !degree[v]) return fail("Degree invariant failed.");
                    adj[u] ^= bit(v); adj[v] ^= bit(u);
                    --degree[u]; --degree[v];
                } else {
                    adj[u] |= bit(v); adj[v] |= bit(u);
                    ++degree[u]; ++degree[v];
                }
            }
            unsigned i = 0;
            while (i + 1 < n && degree[i] <= degree[i + 1]) ++i;
            if (i + 1 < n) continue;
            unsigned whole = 0;
            if (!graph_dp(n, adj, lower, &whole)) return 0;
            ++retained;
        }
    }
    (void)fprintf(stderr, "Enumerated %u edge assignments of order %u; "
                          "DP checked %u labelled representatives.\n",
                  (unsigned)total, n, retained);
    return 1;
}

static void paley17(Mask adj[DP_LIMIT])
{
    unsigned char square[17] = {0};
    for (unsigned x = 1; x < 17; ++x) square[(x * x) % 17] = 1;
    for (unsigned a = 0; a < 17; ++a)
        for (unsigned b = a + 1; b < 17; ++b)
            if (square[(b - a) % 17]) {
                adj[a] |= bit(b); adj[b] |= bit(a);
            }
}

/* Fixed mathematical witness, not a stored value of the sequence.
 * Its cochromatic number is recomputed on each applicable run.
 */
static const Mask witness21[DP_LIMIT] = {
    UINT32_C(682590), UINT32_C(1854877), UINT32_C(8187),
    UINT32_C(683607), UINT32_C(1852815), UINT32_C(123332),
    UINT32_C(1651757), UINT32_C(887350), UINT32_C(1234998),
    UINT32_C(439437), UINT32_C(682590), UINT32_C(1852815),
    UINT32_C(1508164), UINT32_C(1361513), UINT32_C(470331),
    UINT32_C(1713056), UINT32_C(938208), UINT32_C(644873),
    UINT32_C(1145490), UINT32_C(1281243), UINT32_C(833874)
};

static unsigned product_adjacent(unsigned u, unsigned v)
{
    if (u == v) return 0;
    const unsigned i = u / 5, j = v / 5, a = u % 5, b = v % 5;
    const unsigned outer = (i + 5 - j) % 5;
    const unsigned inner = (a + 5 - b) % 5;
    return (i == j && (inner == 1 || inner == 4)) || outer == 1 || outer == 4;
}

static int homogeneous25(Mask group)
{
    int type = -1;
    for (unsigned a = 0; a < 25; ++a) if (group & bit(a))
        for (unsigned b = a + 1; b < 25; ++b) if (group & bit(b)) {
            const int edge = (int)product_adjacent(a, b);
            if (type >= 0 && type != edge) return 0;
            type = edge;
        }
    return 1;
}

static int product_lower(unsigned *bound)
{
    /* Any violation of either structural restriction contains a homogeneous
     * triple: three points in one block, or points from three distinct blocks.
     * Checking all triples therefore verifies the restrictions for ALL sizes.
     */
    for (unsigned a = 0; a < 25; ++a)
        for (unsigned b = a + 1; b < 25; ++b)
            for (unsigned c = b + 1; c < 25; ++c) {
                const Mask m = bit(a) | bit(b) | bit(c);
                if (!homogeneous25(m)) continue;
                const unsigned i = a / 5, j = b / 5, k = c / 5;
                if ((i == j && j == k) || (i != j && i != k && j != k))
                    return fail("C5[C5] incidence condition failed.");
            }
    Mask parts[8] = {0};
    for (unsigned i = 0; i < 5; ++i) {
        const unsigned j = (i + 1) % 5;
        parts[i] = bit(5 * i + 2) | bit(5 * i + 3) | bit(5 * j) | bit(5 * j + 1);
    }
    parts[5] = bit(4) | bit(9);
    parts[6] = bit(14) | bit(19);
    parts[7] = bit(24);
    Mask used = 0;
    for (unsigned i = 0; i < 8; ++i) {
        if (!parts[i] || (used & parts[i]) || !homogeneous25(parts[i]))
            return fail("C5[C5] eight-part partition failed.");
        used |= parts[i];
    }
    if (used != bit(25) - 1) return fail("C5[C5] partition is incomplete.");
    /* Each of five 5-point blocks meets >=ceil(5/2)=3 parts. Each part
     * meets <=2 blocks. Thus 2*k>=5*3, so k>=ceil(15/2)=8.
     */
    *bound = (5 * ((5 + 1) / 2) + 1) / 2;
    return 1;
}

static void lower_monotone(unsigned lower[LIMIT + 1])
{
    for (unsigned n = 1; n <= LIMIT; ++n)
        if (lower[n - 1] > lower[n]) lower[n] = lower[n - 1];
}

static void upper_from_lemmas(const unsigned exact_small[LIMIT + 1],
                              unsigned upper[LIMIT + 1])
{
    upper[0] = 0;
    for (unsigned n = 1; n <= LIMIT; ++n) {
        unsigned best = upper[n - 1] + 1;
        if (n >= 2 && upper[n - 2] + 1 < best) best = upper[n - 2] + 1;
        if (n >= 6 && upper[n - 3] + 1 < best) best = upper[n - 3] + 1;
        if (n >= 20 && upper[n - 4] + 1 < best) best = upper[n - 4] + 1;
        if (n <= 8 && exact_small[n] < best) best = exact_small[n];
        /* Monotonicity permits each certified upper lemma to be used for
         * every smaller order as well. These two are proof inputs.
         */
        if (n <= 12 && best > 4) best = 4;
        if (n <= 20 && best > 6) best = 6;
        upper[n] = best;
    }
}

int main(int argc, char **argv)
{
    unsigned nmax = LIMIT;
    int direct = 0;
    if (argc == 3 && strcmp(argv[1], "--direct") == 0) {
        direct = 1;
        if (!parse_n(argv[2], 8, &nmax)) goto usage;
    } else if (argc != 1) {
        if (argc != 2 || !parse_n(argv[1], LIMIT, &nmax)) goto usage;
    }
    const clock_t start = clock();
    unsigned lower[LIMIT + 1] = {0}, upper[LIMIT + 1] = {0};
    const unsigned small = nmax < 8 ? nmax : 8;
    if (!small_exact(small, lower)) return 2;
    for (unsigned n = 0; n <= small; ++n) upper[n] = lower[n];
    if (!direct && nmax > 8) {
        (void)fprintf(stderr, "Proof inputs: z(12)<=4, z(20)<=6; "
                              "not re-proved in this run.\n");
        if (nmax > 8) {
            Mask adj[DP_LIMIT] = {0};
            unsigned whole = 0;
            paley17(adj);
            if (!graph_dp(17, adj, lower, &whole)) return 2;
            (void)fprintf(stderr, "Paley(17): exact cochromatic number %u.\n", whole);
        }
        if (nmax > 20) {
            unsigned whole = 0;
            if (!graph_dp(21, witness21, lower, &whole)) return 2;
            (void)fprintf(stderr, "Order-21 witness: exact cochromatic number %u.\n", whole);
        }
        if (nmax >= 25) {
            unsigned bound = 0;
            if (!product_lower(&bound)) return 2;
            lower[25] = bound;
            (void)fprintf(stderr, "C5[C5]: incidence lower bound %u; "
                                  "eight-part partition checked.\n", bound);
        }
        /* This must precede propagating lower bounds: entries <=8 currently
         * equal the exact small enumeration, not merely inherited bounds.
         */
        upper_from_lemmas(lower, upper);
    }
    lower_monotone(lower);
    for (unsigned n = 1; n <= nmax; ++n) {
        if (lower[n] != upper[n]) {
            (void)fprintf(stderr, "Unresolved at n=%u: %u..%u. "
                                  "No sequence output.\n", n, lower[n], upper[n]);
            return 3;
        }
    }
    for (unsigned n = 1; n <= nmax; ++n)
        if (printf(n == 1 ? "%u" : ", %u", lower[n]) < 0) return 2;
    if (putchar('\n') == EOF || fflush(stdout) != 0) return 2;
    if (start != (clock_t)-1) {
        const clock_t finish = clock();
        if (finish != (clock_t)-1 && finish >= start)
            (void)fprintf(stderr, "CPU time: %.3fs.\n",
                          ((double)finish - (double)start) / (double)CLOCKS_PER_SEC);
    }
    return 0;
usage:
    (void)fprintf(stderr, "Usage: %s [NMAX(1..28)]\n"
                          "       %s --direct NMAX(1..8)\n", argv[0], argv[0]);
    return 2;
}
