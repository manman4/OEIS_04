/*
 * A401830 / Erdos Problem 788.
 * f(n)=min_B (|B|+max |C|), B subset (2n,4n), C subset (n,2n),
 * with x+y outside B for distinct x,y in C. Intervals are OPEN.
 * Independently written implementation of exact constraint generation.
 * No source from an external solver or generator is incorporated.
 *
 * Put m=n-1 and number the potential elements of C by i=0,...,m-1.
 * Sum label s=i+j-1 (i<j) represents the actual integer 2n+3+s.
 * For m>=2, exactly 2m-3 labels can matter; for m<=1, none can.
 * Other elements of B can be deleted without changing C, reducing the cost.
 * Thus restricting B to these sums preserves the minimum. C is an independent
 * set of the graph with edge ij iff the sum label i+j-1 is selected.
 *
 * For a target K<m, try every feasible budget 1<=b<K: B empty costs m,
 * and b>=K cannot work because alpha>=1 for m>0. It suffices to
 * find <=b labels making the independence number <=r=K-b. An independent
 * (r+1)-set supplies a necessary clause: at least one of its pair sums
 * must be chosen. Branch on that clause. Earlier alternatives are excluded
 * in later branches, partitioning all extensions without omissions.
 * Cached clauses are necessary for EVERY solution of this fixed r. A
 * collection of disjoint unhit clauses needs at least as many new labels.
 * Clauses are only cached as an acceleration; a full cache loses no branch.
 *
 * Stronger necessary bounds use arithmetic progressions X of q vertices.
 * Their induced graph is again a sum graph after translation and scaling.
 * If its selected-label count is t and alpha(G)<=r, then t>=f(q+1)-r.
 * Previously computed exact terms, and elementary lower bounds otherwise,
 * therefore give at-least constraints on B intersect sums(X).
 * For q<=14, all B and C are additionally enumerated by a subset transform
 * to compute the exact least t with alpha<=r. No numerical terms are embedded.
 * Sum-label residue classes modulo d are disjoint. Their remaining demands
 * can be added; vertex classes mapping to the same sum class contribute their
 * maximum demand, never their sum. If all remaining choices must lie in a
 * mask, restrict to it; if every available label is required, force it.
 * Forced labels are undone on every return, including interruption.
 * These are necessary bounds only; final existence uses the exact oracle.
 *
 * Independent-set decisions are clique decisions in the complement. Greedy
 * proper coloring bounds clique size; reverse-order branching is exhaustive.
 * The greedy coloring groups cliques of the original graph. Returned sets
 * are also checked using direct pair sums before a clause is accepted.
 *
 * Degree is <=b, hence alpha>=ceil(m/(b+1)) by greedy coloring with b+1
 * colors. For b=1 or 2, alpha>=ceil(m/2): each sum is a matching; two
 * distinct sum matchings form paths. An alternating cycle would compose
 * two reflections to a nonzero translation and cannot return to its start.
 * These are lower bounds, never conjectured values or stored OEIS terms.
 * Empty B and one maximum matching give witnessed upper bounds. Increasing
 * m by one cannot decrease the minimum: restrict any B to the old sums and
 * any graph to the old vertices. A preceding exact term is a lower bound.
 * Conversely its attaining B embeds in the next graph, adding one vertex,
 * so f(n)<=f(n-1)+1; its retained B witnesses this upper bound.
 *
 * Build in this directory (C11, GCC or Clang, no libraries):
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 401830_01.c -o 401830_01
 * Run: ./401830_01 [NMAX]       default 23, prints a comma-separated line
 *      ./401830_01 --range FIRST LAST   prints each completed n f(n) line
 * Optional --seconds S limits EACH term (0, the default, is unlimited).
 * Ctrl-C / SIGTERM stop with nonzero status. The unfinished term is shown
 * only as a proved interval on stderr; no unproved term is output on stdout.
 * Default mode prints its completed prefix at completion or interruption.
 * Progress and attaining sets B go to stderr. No result file is written.
 *
 * Supported n=1..65 (m<=64), at most 125 sum labels. This is a representation
 * bound, not a guarantee of practical runtime: the search is exponential.
 * Mask shifts are 0..63, vertex recursion <=64, outer recursion <=64.
 * Pair indices <=124, arrays are statically bounded, r/K/b <=64. Matching
 * sizes <=32, graph degree <=63, actual sums <=257. No allocation is used.
 * Static workspace includes a 2^25-byte subset table and <=8192 cardinality
 * bounds. Small-table masks/indices are <=2^25-1; transform endpoints <=2^25.
 * AP arithmetic uses valid vertices <=63, sum labels <=124. Residue arrays
 * have 65 entries, and their summed demands are <=64*125=8000.
 * Missing cache/card entries only weaken pruning. Exact-term reuse is local
 * to this process, never imported from an unverified saved table.
 * Progress counters saturate at UINT64_MAX and do not affect search logic.
 * All logical operations are integer-exact. Timing alone uses floating point.
 * Source: https://www.erdosproblems.com/788 (definition only).
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXV 64
#define MAXSUM 125
#define CACHE 2048
#define CARD_CAP 8192

typedef struct { uint64_t lo, hi; } Labels;
static const Labels empty_labels = {0, 0};
static int m, nsums, weights[MAXSUM];
static uint64_t adj[MAXV], vertices;
static Labels selected, answer, clauses[CACHE];
static int clause_count, budget, target;
static uint64_t search_nodes, independent_nodes;
static unsigned ticks;
static volatile sig_atomic_t interrupted;
static bool timed_out;
static unsigned seconds_limit;
/* certified[n] stores f(n)+1; zero means no exact value computed here. */
static int certified[MAXV + 2];
typedef struct { Labels mask; int need; } Card;
static Card cards[CARD_CAP];
static int card_count;
static int simple_alpha_bound(int b);
#define SMALL 14
#define SMALL_MASKS (1u << (2 * SMALL - 3))
static unsigned char small_best[SMALL_MASKS];
static int small_cost[SMALL + 1][SMALL + 1];
static int small_done;
static int residue_begin[MAXV + 1], residue_end[MAXV + 1];
static struct timespec started;

static int pc(uint64_t x) { return __builtin_popcountll(x); }
static int first(uint64_t x) {
    if (x == 0) { fputs("Internal error: empty bit mask.\n", stderr); exit(2); }
    return __builtin_ctzll(x);
}
static uint64_t bit(int x) {
    if (x < 0 || x >= 64) { fputs("Internal error: bit index.\n", stderr); exit(2); }
    return UINT64_C(1) << x;
}
static Labels intersection(Labels a, Labels b) {
    Labels c = {a.lo & b.lo, a.hi & b.hi}; return c;
}
static bool nonempty(Labels a) { return (a.lo | a.hi) != 0; }
static int label_count(Labels a) { return pc(a.lo) + pc(a.hi); }
static bool contains(Labels a, int s) {
    return s < 64 ? (a.lo & bit(s)) != 0 : (a.hi & bit(s - 64)) != 0;
}
static void insert(Labels *a, int s) {
    if (s < 64) a->lo |= bit(s); else a->hi |= bit(s - 64);
}
static void remove_label(Labels *a, int s) {
    if (s < 64) a->lo &= ~bit(s); else a->hi &= ~bit(s - 64);
}
static int pop_label(Labels *a) {
    const int s = a->lo ? first(a->lo) : 64 + first(a->hi);
    remove_label(a, s); return s;
}
static void count_node(uint64_t *x) { if (*x != UINT64_MAX) ++*x; }
static void on_signal(int sig) { (void)sig; interrupted = 1; }
static double elapsed(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return -1.0;
    return (double)(now.tv_sec - started.tv_sec)
         + (double)(now.tv_nsec - started.tv_nsec) / 1000000000.0;
}
static bool deadline_reached(void) {
    if (seconds_limit != 0 && !timed_out) {
        const double t = elapsed();
        if (t < 0 || t >= (double)seconds_limit) timed_out = true;
    }
    return timed_out;
}
static bool stopped(void) {
    if (interrupted || timed_out) return true;
    ticks = (ticks + 1u) & 1023u;
    return ticks == 0 ? deadline_reached() : false;
}
static void toggle_edges(int s) {
    for (int i = 0; i < m; ++i) {
        const int j = s + 1 - i;
        if (j > i && j < m) { adj[i] ^= bit(j); adj[j] ^= bit(i); }
    }
}
/* Return 1 for existence, 0 for exhaustive nonexistence, -1 for interruption. */
static int independent_search(uint64_t p, int need, uint64_t chosen, uint64_t *out) {
    count_node(&independent_nodes);
    if (stopped()) return -1;
    if (need == 0) { *out = chosen; return 1; }
    if (pc(p) < need) return 0;
    int order[MAXV], bound[MAXV], length = 0, colors = 0;
    uint64_t uncolored = p;
    while (uncolored) {
        ++colors;
        uint64_t group = uncolored;
        while (group) {
            const int v = first(group);
            order[length] = v; bound[length] = colors; ++length;
            uncolored &= ~bit(v);
            group &= adj[v] & uncolored;
        }
    }
    for (int i = length - 1; i >= 0; --i) {
        if (bound[i] < need) return 0;
        const int v = order[i];
        const int result = independent_search(p & ~adj[v] & ~bit(v), need - 1,
                                              chosen | bit(v), out);
        if (result != 0) return result;
        p &= ~bit(v);
    }
    return 0;
}
static int independent_set(int need, uint64_t *out) {
    /* A cheap witness first; exact coloring search handles the remaining cases. */
    uint64_t p = vertices, chosen = 0;
    while (p && pc(chosen) < need) {
        int v = first(p), degree = m;
        for (uint64_t q = p; q; q &= q - 1) {
            const int u = first(q), d = pc(adj[u] & p);
            if (d < degree) { v = u; degree = d; }
        }
        chosen |= bit(v); p &= ~adj[v] & ~bit(v);
    }
    if (pc(chosen) >= need) { *out = chosen; return 1; }
    return independent_search(vertices, need, 0, out);
}
static Labels sum_clause(uint64_t c) {
    Labels result = empty_labels;
    for (uint64_t a = c; a; a &= a - 1) {
        const int i = first(a);
        for (uint64_t b = a & ~bit(i); b; b &= b - 1) {
            const int j = first(b), s = i + j - 1;
            if (contains(selected, s)) {
                fputs("Internal error: invalid independent-set witness.\n", stderr);
                exit(2);
            }
            insert(&result, s);
        }
    }
    return result;
}
static int edge_count(int s) {
    int count = 0;
    for (int i = 0; i < m; ++i) {
        const int j = s + 1 - i;
        if (j > i && j < m) ++count;
    }
    return count;
}
static int label_search(Labels allowed, int used);
static int label_body(Labels allowed, int used) {
    Labels choice = empty_labels, packed = empty_labels;
    int smallest = MAXSUM + 1, packing = 0;
    for (int i = 0; i < clause_count; ++i) {
        if (nonempty(intersection(clauses[i], selected))) continue;
        const Labels free_clause = intersection(clauses[i], allowed);
        const int count = label_count(free_clause);
        if (count == 0) return 0;
        if (!nonempty(intersection(free_clause, packed))) {
            ++packing;
            if (packing > budget - used) return 0;
            packed.lo |= free_clause.lo; packed.hi |= free_clause.hi;
        }
        if (count < smallest) { smallest = count; choice = free_clause; }
    }
    if (!nonempty(choice)) {
        uint64_t c = 0;
        const int result = independent_set(target + 1, &c);
        if (result < 0) return -1;
        if (result == 0) { answer = selected; return 1; }
        const Labels clause = sum_clause(c);
        if (clause_count < CACHE) clauses[clause_count++] = clause;
        choice = intersection(clause, allowed);
        if (!nonempty(choice)) return 0;
    }
    if (used == budget) return 0;
    while (nonempty(choice)) {
        /* Central sums create the most edges and tend to shorten the proof. */
        int s = -1, score = -1;
        for (Labels q = choice; nonempty(q);) {
            const int v = pop_label(&q), d = weights[v];
            if (d > score) { score = d; s = v; }
        }
        remove_label(&choice, s); remove_label(&allowed, s);
        insert(&selected, s); toggle_edges(s);
        const int result = label_search(allowed, used + 1);
        toggle_edges(s); remove_label(&selected, s);
        if (result != 0) return result;
    }
    return 0;
}
/* Every arithmetic progression X with q vertices induces the same type of
 * sum graph. Thus |B intersect sums(X)| + alpha(G[X]) >= f(q+1).
 * If alpha(G)<=target, this gives a necessary cardinality constraint.
 * Only exact values computed in this run, or proved elementary lower bounds,
 * are used. Restricting an extension to a mask, or forcing its last possible
 * labels, preserves ALL feasible extensions. The local trail restores edges.
 */
static int label_search(Labels allowed, int used) {
    count_node(&search_nodes);
    if (stopped()) return -1;
    Labels forced = empty_labels;
    int result = 0;
    bool changed;
    do {
        changed = false;
        for (int d = 2; d <= m; ++d) {
            int needed = 0;
            for (int i = residue_begin[d]; i < residue_end[d]; ++i) {
                const int deficit = cards[i].need
                    - label_count(intersection(cards[i].mask, selected));
                if (deficit > 0) needed += deficit;
            }
            if (needed > budget - used) goto done;
        }
        for (int i = 0; i < card_count; ++i) {
            const int deficit = cards[i].need
                              - label_count(intersection(cards[i].mask, selected));
            if (deficit <= 0) continue;
            const int remaining = budget - used;
            if (deficit > remaining) goto done;
            const Labels free_labels = intersection(cards[i].mask, allowed);
            const int count = label_count(free_labels);
            if (count < deficit) goto done;
            if (deficit == remaining && label_count(allowed) != count) {
                allowed = free_labels; changed = true;
            }
            if (count == deficit) {
                for (Labels q = free_labels; nonempty(q);) {
                    const int v = pop_label(&q);
                    insert(&selected, v); insert(&forced, v);
                    remove_label(&allowed, v); toggle_edges(v); ++used;
                }
                changed = true;
            }
        }
    } while (changed);
    result = label_body(allowed, used);
done:
    for (Labels q = forced; nonempty(q);) {
        const int v = pop_label(&q); toggle_edges(v); remove_label(&selected, v);
    }
    return result;
}
static int lower_for_vertices(int q) {
    if (certified[q + 1]) return certified[q + 1] - 1;
    /* Same degree and two-matching bounds as simple_alpha_bound, for q. */
    int lower = q;
    for (int b = 1; b < q; ++b) {
        const int alpha = b <= 2 ? (q + 1) / 2 : (q + b) / (b + 1);
        if (b + alpha < lower) lower = b + alpha;
    }
    return lower;
}
/* Exhaustive subset transform for all sum graphs on <=14 vertices.
 * best[S] is the largest |C| whose pair-sum labels are contained in S.
 * For B, alpha=best[all_labels minus B]. This table is computed, not stored
 * numerical sequence data. At most 2^25 bytes and 25-bit unsigned masks.
 */
static int prepare_small(void) {
    const int limit = m < SMALL ? m : SMALL;
    for (int q = small_done + 1; q <= limit; ++q) {
        const int sums = q >= 2 ? 2 * q - 3 : 0;
        const unsigned length = 1u << sums;
        memset(small_best, 0, length);
        for (unsigned c = 0; c < (1u << q); ++c) {
            unsigned mask = 0;
            for (int i = 0; i < q; ++i) if (c & (1u << i))
                for (int j = i + 1; j < q; ++j) if (c & (1u << j)) mask |= 1u << (i + j - 1);
            const int size = __builtin_popcount(c);
            if (size > small_best[mask]) small_best[mask] = (unsigned char)size;
        }
        for (unsigned step = 1; step < length; step <<= 1) {
            if (interrupted || deadline_reached()) return -1;
            for (unsigned base = 0; base < length; base += 2u * step)
                for (unsigned offset = 0; offset < step; ++offset) {
                    const unsigned lo = base + offset, hi = lo + step;
                    if (small_best[lo] > small_best[hi]) small_best[hi] = small_best[lo];
                }
        }
        for (int r = 0; r <= q; ++r) small_cost[q][r] = sums + 1;
        for (unsigned bset = 0; bset < length; ++bset) {
            if ((bset & 65535u) == 0 && (interrupted || deadline_reached())) return -1;
            const int alpha = small_best[(length - 1u) ^ bset];
            const int count = __builtin_popcount(bset);
            if (count < small_cost[q][alpha]) small_cost[q][alpha] = count;
        }
        for (int r = 1; r <= q; ++r)
            if (small_cost[q][r - 1] < small_cost[q][r]) small_cost[q][r] = small_cost[q][r - 1];
        small_done = q;
    }
    return 0;
}
static int required_labels(int q) {
    if (target >= q) return 0;
    if (q <= small_done) return small_cost[q][target];
    const int value = lower_for_vertices(q) - target;
    return value > 0 ? value : 0;
}
static void add_card(Labels mask, int need) {
    if (need > 0 && card_count < CARD_CAP) {
        cards[card_count].mask = mask; cards[card_count++].need = need;
    }
}
static void build_cards(void) {
    card_count = 0;
    /* Each group partitions ALL sum labels by residue modulo d, so its
     * outstanding requirements can be added without double-counting labels.
     * Two vertex classes can map to the same sum class (when d is even);
     * use their maximum requirement, never their sum.
     */
    for (int d = 2; d <= m; ++d) {
        int need[MAXV] = {0};
        for (int a = 0; a < d && a < m; ++a) {
            const int q = 1 + (m - 1 - a) / d;
            const int residue = (2 * a + d - 1) % d;
            const int value = required_labels(q);
            if (value > need[residue]) need[residue] = value;
        }
        residue_begin[d] = card_count;
        for (int r = 0; r < d; ++r) if (need[r] > 0) {
            Labels mask = empty_labels;
            for (int v = r; v < nsums; v += d) insert(&mask, v);
            add_card(mask, need[r]);
        }
        residue_end[d] = card_count;
    }
    for (int q = 2; q < m; ++q) {
        const int need = required_labels(q);
        if (need == 0 || (q > 2 && need == required_labels(q - 1))) continue;
        for (int d = 1; d * (q - 1) < m; ++d) {
            for (int a = 0; a + d * (q - 1) < m; ++a) {
                Labels mask = empty_labels;
                for (int k = 1; k <= 2 * q - 3; ++k) insert(&mask, 2 * a + d * k - 1);
                add_card(mask, need);
            }
        }
    }
}
static int simple_alpha_bound(int b) {
    if (b == 0) return m;
    if (b <= 2) return (m + 1) / 2;
    return (m + b) / (b + 1);
}
static int decision(int k) {
    Labels all = empty_labels;
    for (int s = 0; s < nsums; ++s) insert(&all, s);
    for (budget = 1; budget < k && budget <= nsums; ++budget) {
        if (budget + simple_alpha_bound(budget) > k) continue;
        target = k - budget; build_cards(); clause_count = 0; selected = empty_labels;
        memset(adj, 0, sizeof(adj));
        fprintf(stderr, "  target=%d, sum budget=%d\n", k, budget);
        const int result = label_search(all, 0);
        if (result != 0) return result;
    }
    return stopped() ? -1 : 0;
}
static int term(int n, int previous, int *lower, int *upper) {
    m = n - 1; nsums = m >= 2 ? 2 * m - 3 : 0;
    vertices = m == 64 ? UINT64_MAX : bit(m) - 1;
    const Labels preceding_answer = answer;
    answer = empty_labels; selected = empty_labels;
    search_nodes = 0; independent_nodes = 0; ticks = 0; timed_out = false;
    if (clock_gettime(CLOCK_MONOTONIC, &started) != 0) return -2;
    for (int s = 0; s < nsums; ++s) weights[s] = edge_count(s);
    *upper = m;
    for (int s = 0; s < nsums; ++s) {
        const int value = 1 + m - edge_count(s);
        if (value < *upper) { *upper = value; answer = empty_labels; insert(&answer, s); }
    }
    /* The preceding witnessed sum graph embeds as an induced subgraph.
     * Adding one vertex increases alpha by at most one, so f(n)<=f(n-1)+1.
     */
    if (previous >= 0 && previous + 1 < *upper) {
        *upper = previous + 1; answer = preceding_answer;
    }
    *lower = *upper;
    for (int b = 0; b < *upper && b <= nsums; ++b) {
        const int bound = b + simple_alpha_bound(b);
        if (bound < *lower) *lower = bound;
    }
    if (previous > *lower) *lower = previous;
    if (prepare_small() < 0) return -1;
    while (*lower < *upper) {
        const int result = decision(*lower);
        if (result < 0) return -1;
        if (result > 0) *upper = *lower;
        else ++*lower;
    }
    /* Recheck the retained B against the exact independent-set oracle. */
    memset(adj, 0, sizeof(adj)); selected = answer;
    for (Labels q = answer; nonempty(q);) toggle_edges(pop_label(&q));
    uint64_t c = 0;
    const int result = independent_set(*upper - label_count(answer) + 1, &c);
    if (result < 0) return -1;
    if (result > 0) return -2;
    return 0;
}
static bool parse_number(const char *s, unsigned maximum, unsigned *out) {
    if (!*s) return false;
    unsigned value = 0;
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') return false;
        const unsigned digit = (unsigned)(*s - '0');
        if (digit > maximum || value > (maximum - digit) / 10u) return false;
        value = value * 10u + digit;
    }
    *out = value; return true;
}
static void usage(const char *name) {
    fprintf(stderr, "Usage: %s [NMAX] [--seconds S]\n       %s --range FIRST LAST [--seconds S]\nN in 1..65; S in 0..4294967295, 0 means unlimited.\n", name, name);
}
int main(int argc, char **argv) {
    unsigned begin = 1, end = 23, positional[2] = {0, 0};
    int count = 0;
    bool range = false, seen_seconds = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--help") == 0 && argc == 2) { usage(argv[0]); return 0; }
        if (strcmp(argv[i], "--range") == 0 && !range && count == 0) range = true;
        else if (strcmp(argv[i], "--seconds") == 0 && !seen_seconds && i + 1 < argc) {
            seen_seconds = true;
            if (!parse_number(argv[++i], UINT32_MAX, &seconds_limit)) { usage(argv[0]); return 1; }
        } else if (count < 2 && parse_number(argv[i], 65, &positional[count]) && positional[count] >= 1) ++count;
        else { usage(argv[0]); return 1; }
    }
    if ((range && count != 2) || (!range && count > 1)) { usage(argv[0]); return 1; }
    if (range) { begin = positional[0]; end = positional[1]; }
    else if (count == 1) end = positional[0];
    if (begin > end) { usage(argv[0]); return 1; }
    if (signal(SIGINT, on_signal) == SIG_ERR || signal(SIGTERM, on_signal) == SIG_ERR) {
        fputs("Cannot install signal handlers.\n", stderr); return 2;
    }
    int values[65], completed = 0, status = 0, previous = -1;
    for (unsigned n = begin; n <= end; ++n) {
        if (interrupted) { status = 130; break; }
        int lower = 0, upper = 0;
        fprintf(stderr, "n=%u: computing\n", n);
        const int result = term((int)n, previous, &lower, &upper);
        if (result != 0) {
            if (result == -2) { fputs("Internal verification or clock error.\n", stderr); status = 2; }
            else { fprintf(stderr, "n=%u unfinished: %d..%d\n", n, lower, upper); status = interrupted ? 130 : 3; }
            break;
        }
        values[completed++] = lower; previous = lower; certified[n] = lower + 1;
        fprintf(stderr, "n=%u: f(n)=%d, nodes=%" PRIu64 ", independent nodes=%" PRIu64 ", %.3fs; B={", n, lower, search_nodes, independent_nodes, elapsed());
        for (Labels q = answer; nonempty(q);) {
            const int s = pop_label(&q);
            fprintf(stderr, "%s%d", label_count(q) == label_count(answer) - 1 ? "" : ",", 2 * (int)n + 3 + s);
        }
        fputs("}\n", stderr);
        if (range && (printf("%u %d\n", n, lower) < 0 || fflush(stdout) != 0)) { status = 2; break; }
    }
    if (!range && completed) {
        for (int i = 0; i < completed; ++i) if (printf(i ? ", %d" : "%d", values[i]) < 0) status = 2;
        if (putchar('\n') == EOF) status = 2;
    }
    if (fflush(stdout) != 0) status = 2;
    return status;
}
