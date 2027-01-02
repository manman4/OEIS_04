/*
 * Self-Contained Exact Multi-Threaded C11 Solver for OEIS A404345 (Erdős Problem #810)
 *
 * Definition:
 *   a(n) = maximum number of edges in a simple graph G on n vertices whose edges can be
 *   colored with at most n colors so that every 4-cycle (C_4, not necessarily induced)
 *   receives 4 distinct edge colors.
 *
 *   Computes a(1..14) = 0, 1, 3, 5, 7, 11, 14, 17, 23, 30, 34, 40, 47, 55 completely from
 *   scratch with zero hardcoded answers and zero external dependencies (pure C11 + pthreads).
 *
 * Mathematical Basis & Exactness Proofs:
 *   1. Conflict-Graph Equivalence:
 *      Define H(G) with V(H) = E(G), where e1 ~ e2 iff e1 and e2 lie on a common 4-cycle
 *      in G. Then G admits a valid r-edge-coloring iff chi(H(G)) <= r.
 *      For any distinct u, v with t = |N_G(u) cap N_G(v)| >= 2, the 2t edges between {u, v}
 *      and N_G(u) cap N_G(v) form a 2t-clique in H(G), so 2t <= r is necessary.
 *
 *   2. Monotonicity & Hereditary Prefix Bounds:
 *      Every induced subgraph G' of a valid graph G is valid (chi(H(G')) <= chi(H(G)) <= r).
 *      Let f(k, r) be the maximum number of edges in a k-vertex graph with chi(H(G)) <= r.
 *      Every k-vertex induced subgraph of a valid (n, r)-graph has at most f(k, r) edges.
 *
 *   3. McKay's Canonical Construction Path (Min-Degree + 1-WL Color Refinement):
 *      For any graph G on k >= 2 vertices, 1-WL refinement initialized by vertex degrees
 *      (ascending) produces an isomorphism-invariant color class C0(G) subseteq {v : deg(v)=delta(G)}.
 *      Individualization-refinement starting from C0(G) picks a unique Aut(G)-orbit m(G) subseteq C0(G)
 *      achieving the lexicographically maximum canonical adjacency code. Deleting v in m(G) gives
 *      a canonical parent G' = G - v with e(G') = e(G) - delta(G) >= e(G) - floor(2*e(G)/k).
 *      Generating extensions of each canonical parent modulo Aut(G') (unique bitmask max per orbit)
 *      and accepting iff vertex k-1 lies in m(G) visits every valid graph up to isomorphism once.
 *
 *   4. Exact Regularity Case Split when n | 2e (D = 2e/n integer):
 *      Since delta(G) <= floor(2e/n) = D, every (n, e)-graph is either:
 *        - Case A (non-regular, delta(G) <= D - 1): e(G_{n-1}) >= e - (D - 1), or
 *        - Case B (D-regular, delta(G) = Delta(G) = D): every induced subgraph G_k satisfies
 *          D - (n - k) <= deg_{G_k}(u) <= D. Along the min-degree deletion path, whenever
 *          2*e_k < k*(D - (n - k) + 1), delta(G_k) = D - (n - k) is forced, fixing e_{k-1}.
 *          Moreover, G_{n-1} has a unique D-regular completion to G_n, so color checking at
 *          k = n - 1 can be deferred to G_n after pair_ok and 1-WL canonicality filtering.
 *
 *   5. Independent Witness Verification:
 *      Every witness coloring is independently verified directly against all C_4s in G.
 *
 * Compile:
 *   cc -O3 -march=native -std=c11 -Wall -Wextra -pthread compute_a404345_1_14.c -o compute_a404345_1_14
 *
 * Run:
 *   ./compute_a404345_1_14            # computes a(1..14)
 *   ./compute_a404345_1_14 12         # computes a(1..12)
 *   ./compute_a404345_1_14 --verify   # also cross-checks a(1..6) against raw brute force
 */

#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE

#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define MAXN 16
#define MAXE 128
#define MAXR 20

typedef struct {
    uint64_t lo, hi;
} Bit128;

static inline Bit128 b128_zero(void) { Bit128 b = {0, 0}; return b; }
static inline void b128_set(Bit128 *b, int i) {
    if (i < 64) b->lo |= (1ULL << i);
    else b->hi |= (1ULL << (i - 64));
}
static inline void b128_clr(Bit128 *b, int i) {
    if (i < 64) b->lo &= ~(1ULL << i);
    else b->hi &= ~(1ULL << (i - 64));
}
static inline Bit128 b128_and(Bit128 a, Bit128 b) { Bit128 r = {a.lo & b.lo, a.hi & b.hi}; return r; }
static inline Bit128 b128_or(Bit128 a, Bit128 b) { Bit128 r = {a.lo | b.lo, a.hi | b.hi}; return r; }
static inline bool b128_empty(Bit128 b) { return (b.lo | b.hi) == 0; }
static inline int b128_pop(Bit128 b) { return __builtin_popcountll(b.lo) + __builtin_popcountll(b.hi); }
static inline int b128_pop_lsb(Bit128 *b) {
    if (b->lo) {
        int i = __builtin_ctzll(b->lo);
        b->lo &= b->lo - 1;
        return i;
    } else {
        int i = 64 + __builtin_ctzll(b->hi);
        b->hi &= b->hi - 1;
        return i;
    }
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ============================================================================
 * Exact Conflict-Graph r-Colorability Solver (r-Core Peeling + Greedy DSATUR +
 * Tomita MCS Maximum Clique + Conflict-Directed Backjumping DSATUR)
 * ============================================================================ */
typedef struct {
    int m;
    int r;
    Bit128 hadj[MAXE];
    int hdeg[MAXE];
    int col[MAXE];
    uint32_t used_mask[MAXE];
    uint8_t sat[MAXE];
    int8_t forbid_depth[MAXE][MAXR];
    int best_clq[MAXE];
    int best_clq_len;
    int cur_clq[MAXE];
} ColorSolver;

static int cs_color_sort(const ColorSolver *cs, Bit128 P, int *order, int *ccol) {
    int cnt = 0, c = 0;
    while (!b128_empty(P)) {
        c++;
        Bit128 Q = P;
        while (!b128_empty(Q)) {
            int v = b128_pop_lsb(&Q);
            b128_clr(&P, v);
            order[cnt] = v;
            ccol[cnt] = c;
            cnt++;
            Q.lo &= ~cs->hadj[v].lo;
            Q.hi &= ~cs->hadj[v].hi;
        }
    }
    return cnt;
}

static bool cs_mcs_dfs(ColorSolver *cs, int depth, Bit128 P) {
    if (depth > cs->best_clq_len) {
        cs->best_clq_len = depth;
        memcpy(cs->best_clq, cs->cur_clq, (size_t)depth * sizeof(int));
        if (cs->best_clq_len > cs->r) return true;
    }
    if (b128_empty(P)) return false;
    int order[MAXE], ccol[MAXE];
    int cnt = cs_color_sort(cs, P, order, ccol);
    for (int i = cnt - 1; i >= 0; i--) {
        if (depth + ccol[i] <= cs->best_clq_len) return false;
        int v = order[i];
        b128_clr(&P, v);
        cs->cur_clq[depth] = v;
        if (cs_mcs_dfs(cs, depth + 1, b128_and(P, cs->hadj[v]))) return true;
    }
    return false;
}

static bool cs_greedy_dsatur(ColorSolver *cs, bool seed_clique) {
    Bit128 uncol = b128_zero();
    for (int i = 0; i < cs->m; i++) {
        cs->col[i] = -1;
        cs->used_mask[i] = 0;
        cs->sat[i] = 0;
        b128_set(&uncol, i);
    }
    int colored = 0;
    if (seed_clique) {
        for (int i = 0; i < cs->best_clq_len; i++) {
            int v = cs->best_clq[i];
            cs->col[v] = i;
            b128_clr(&uncol, v);
            colored++;
            uint32_t cbit = 1U << i;
            Bit128 nb = b128_and(cs->hadj[v], uncol);
            while (!b128_empty(nb)) {
                int u = b128_pop_lsb(&nb);
                if (!(cs->used_mask[u] & cbit)) {
                    cs->used_mask[u] |= cbit;
                    cs->sat[u]++;
                }
            }
        }
    }
    uint32_t all_cols = (1U << cs->r) - 1U;
    for (int step = colored; step < cs->m; step++) {
        int best_v = -1, best_sat = -1, best_deg = -1;
        Bit128 tmp = uncol;
        while (!b128_empty(tmp)) {
            int v = b128_pop_lsb(&tmp);
            int sv = cs->sat[v];
            if (sv >= cs->r) return false;
            if (sv > best_sat || (sv == best_sat && cs->hdeg[v] > best_deg)) {
                best_sat = sv;
                best_deg = cs->hdeg[v];
                best_v = v;
                if (sv == cs->r - 1) break;
            }
        }
        uint32_t avail = (~cs->used_mask[best_v]) & all_cols;
        if (!avail) return false;
        int c = __builtin_ctz(avail);
        cs->col[best_v] = c;
        b128_clr(&uncol, best_v);
        uint32_t cbit = 1U << c;
        Bit128 nb = b128_and(cs->hadj[best_v], uncol);
        while (!b128_empty(nb)) {
            int u = b128_pop_lsb(&nb);
            if (!(cs->used_mask[u] & cbit)) {
                cs->used_mask[u] |= cbit;
                cs->sat[u]++;
            }
        }
    }
    return true;
}

static inline uint64_t cs_vertex_conflict(const ColorSolver *cs, int v, int up_to_col) {
    uint64_t cm = 0;
    uint32_t um = cs->used_mask[v];
    for (int c = 0; c <= up_to_col; c++) {
        if (um & (1U << c)) {
            int8_t d = cs->forbid_depth[v][c];
            if (d >= 0) cm |= (1ULL << d);
        }
    }
    return cm;
}

static bool cs_dsatur_cbj(ColorSolver *cs, int depth, int colored_cnt, int max_used_col,
                          Bit128 uncol, uint64_t *out_conflict) {
    if (colored_cnt == cs->m) return true;

    int best_v = -1, best_sat = -1, best_deg = -1;
    Bit128 tmp = uncol;
    while (!b128_empty(tmp)) {
        int v = b128_pop_lsb(&tmp);
        int sv = cs->sat[v];
        if (sv >= cs->r) {
            *out_conflict = cs_vertex_conflict(cs, v, cs->r - 1);
            return false;
        }
        if (sv > best_sat || (sv == best_sat && cs->hdeg[v] > best_deg)) {
            best_sat = sv;
            best_deg = cs->hdeg[v];
            best_v = v;
            if (sv == cs->r - 1) break;
        }
    }

    int limit = max_used_col + 1;
    if (limit >= cs->r) limit = cs->r - 1;

    uint32_t avail = (~cs->used_mask[best_v]) & ((1U << (limit + 1)) - 1U);
    uint64_t my_conflict = cs_vertex_conflict(cs, best_v, limit);
    if (limit < cs->r - 1 && depth > 0) {
        my_conflict |= (depth < 64) ? ((1ULL << depth) - 1ULL) : ~0ULL;
    }
    if (!avail) {
        *out_conflict = my_conflict;
        return false;
    }

    b128_clr(&uncol, best_v);
    int nbrs[MAXE], ncnt = 0;
    Bit128 nb = b128_and(cs->hadj[best_v], uncol);
    while (!b128_empty(nb)) nbrs[ncnt++] = b128_pop_lsb(&nb);

    uint8_t touched[MAXE];
    uint64_t my_bit = (depth < 64) ? (1ULL << depth) : 0ULL;

    while (avail) {
        int c = __builtin_ctz(avail);
        avail &= avail - 1;
        cs->col[best_v] = c;
        uint32_t cbit = 1U << c;

        int tcnt = 0;
        int dead_u = -1;
        for (int i = 0; i < ncnt; i++) {
            int u = nbrs[i];
            if (!(cs->used_mask[u] & cbit)) {
                cs->used_mask[u] |= cbit;
                cs->sat[u]++;
                cs->forbid_depth[u][c] = (depth < 64) ? (int8_t)depth : (int8_t)63;
                touched[tcnt++] = (uint8_t)u;
                if (cs->sat[u] >= cs->r) { dead_u = u; break; }
            }
        }

        if (dead_u >= 0) {
            uint64_t dc = cs_vertex_conflict(cs, dead_u, cs->r - 1);
            my_conflict |= (dc & ~my_bit);
            for (int i = 0; i < tcnt; i++) {
                int u = touched[i];
                cs->used_mask[u] &= ~cbit;
                cs->sat[u]--;
            }
        } else {
            int nmax = (c > max_used_col) ? c : max_used_col;
            uint64_t child_conflict = 0;
            if (cs_dsatur_cbj(cs, depth + 1, colored_cnt + 1, nmax, uncol, &child_conflict))
                return true;

            for (int i = 0; i < tcnt; i++) {
                int u = touched[i];
                cs->used_mask[u] &= ~cbit;
                cs->sat[u]--;
            }

            if (my_bit && !(child_conflict & my_bit)) {
                cs->col[best_v] = -1;
                *out_conflict = child_conflict;
                return false;
            }
            my_conflict |= (child_conflict & ~my_bit);
        }
    }

    cs->col[best_v] = -1;
    *out_conflict = my_conflict;
    return false;
}

static bool cs_is_valid(ColorSolver *cs, int n, const uint32_t *adj, int max_colors,
                        int *out_coloring, int *out_m) {
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            int t = __builtin_popcount(adj[u] & adj[v]);
            if (2 * t > max_colors) return false;
        }
    }

    int eid[MAXN][MAXN];
    memset(eid, -1, sizeof(eid));
    int total_m = 0;
    for (int u = 0; u < n; u++) {
        uint32_t mask = adj[u] >> (u + 1);
        int v = u + 1;
        while (mask) {
            int tz = __builtin_ctz(mask);
            v += tz;
            mask >>= (tz + 1);
            eid[u][v] = eid[v][u] = total_m++;
            v++;
        }
    }

    if (total_m <= max_colors) {
        if (out_coloring) {
            for (int i = 0; i < total_m; i++) out_coloring[i] = i;
            if (out_m) *out_m = total_m;
        }
        return true;
    }

    Bit128 full_hadj[MAXE];
    for (int i = 0; i < total_m; i++) full_hadj[i] = b128_zero();

    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            uint32_t cn = adj[u] & adj[v];
            int t = __builtin_popcount(cn);
            if (t < 2) continue;
            int ce[2 * MAXN], ecnt = 0;
            uint32_t tmp = cn;
            while (tmp) {
                int w = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                ce[ecnt++] = eid[u][w];
                ce[ecnt++] = eid[v][w];
            }
            Bit128 cmask = b128_zero();
            for (int i = 0; i < ecnt; i++) b128_set(&cmask, ce[i]);
            for (int i = 0; i < ecnt; i++) full_hadj[ce[i]] = b128_or(full_hadj[ce[i]], cmask);
        }
    }

    int cur_deg[MAXE];
    bool alive[MAXE];
    for (int i = 0; i < total_m; i++) {
        b128_clr(&full_hadj[i], i);
        cur_deg[i] = b128_pop(full_hadj[i]);
        alive[i] = true;
    }

    int peel_stack[MAXE], peel_top = 0;
    int alive_cnt = total_m;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < total_m; i++) {
            if (alive[i] && cur_deg[i] < max_colors) {
                alive[i] = false;
                alive_cnt--;
                peel_stack[peel_top++] = i;
                changed = true;
                Bit128 nb = full_hadj[i];
                while (!b128_empty(nb)) {
                    int u = b128_pop_lsb(&nb);
                    if (alive[u]) cur_deg[u]--;
                }
            }
        }
    }

    int full_col[MAXE];
    for (int i = 0; i < total_m; i++) full_col[i] = -1;

    if (alive_cnt <= max_colors) {
        if (!out_coloring) return true;
        int c = 0;
        for (int i = 0; i < total_m; i++) if (alive[i]) full_col[i] = c++;
    } else {
        int map_old[MAXE], old_to_new[MAXE];
        int nm = 0;
        for (int i = 0; i < total_m; i++) {
            if (alive[i]) map_old[nm++] = i;
            else old_to_new[i] = -1;
        }
        /* Insertion sort map_old by descending cur_deg */
        for (int i = 1; i < nm; i++) {
            int key = map_old[i], dk = cur_deg[key], j = i - 1;
            while (j >= 0 && cur_deg[map_old[j]] < dk) {
                map_old[j + 1] = map_old[j];
                j--;
            }
            map_old[j + 1] = key;
        }
        for (int i = 0; i < nm; i++) old_to_new[map_old[i]] = i;

        cs->m = nm;
        cs->r = max_colors;
        for (int i = 0; i < nm; i++) {
            cs->hadj[i] = b128_zero();
            Bit128 nb = full_hadj[map_old[i]];
            while (!b128_empty(nb)) {
                int u = b128_pop_lsb(&nb);
                if (old_to_new[u] >= 0) b128_set(&cs->hadj[i], old_to_new[u]);
            }
            cs->hdeg[i] = b128_pop(cs->hadj[i]);
        }

        /* Stage 1: Greedy clique pre-filter */
        cs->best_clq_len = 0;
        {
            Bit128 cand = b128_zero();
            for (int i = 0; i < nm; i++) b128_set(&cand, i);
            while (!b128_empty(cand)) {
                int best_v = -1, best_d = -1;
                Bit128 tmp = cand;
                while (!b128_empty(tmp)) {
                    int v = b128_pop_lsb(&tmp);
                    int d = b128_pop(b128_and(cs->hadj[v], cand));
                    if (d > best_d) { best_d = d; best_v = v; }
                }
                cs->best_clq[cs->best_clq_len++] = best_v;
                if (cs->best_clq_len > cs->r) return false;
                cand = b128_and(cand, cs->hadj[best_v]);
            }
        }

        /* Stage 2: Fast greedy DSATUR */
        bool solved = cs_greedy_dsatur(cs, false);
        if (!solved) solved = cs_greedy_dsatur(cs, true);

        /* Stage 3: Root color-sort + Tomita MCS + Post-MCS greedy + CBJ-DSATUR */
        if (!solved) {
            Bit128 all_v = b128_zero();
            for (int i = 0; i < nm; i++) b128_set(&all_v, i);

            int root_order[MAXE], root_ccol[MAXE];
            int rcnt = cs_color_sort(cs, all_v, root_order, root_ccol);
            if (rcnt > 0 && root_ccol[rcnt - 1] <= cs->r) {
                for (int i = 0; i < rcnt; i++) cs->col[root_order[i]] = root_ccol[i] - 1;
                solved = true;
            } else {
                int prev_clq_len = cs->best_clq_len;
                Bit128 P = all_v;
                for (int i = rcnt - 1; i >= 0; i--) {
                    if (root_ccol[i] <= cs->best_clq_len) break;
                    int v = root_order[i];
                    b128_clr(&P, v);
                    cs->cur_clq[0] = v;
                    if (cs_mcs_dfs(cs, 1, b128_and(P, cs->hadj[v]))) return false;
                }

                if (cs->best_clq_len > prev_clq_len && cs_greedy_dsatur(cs, true)) {
                    solved = true;
                }

                if (!solved) {
                    Bit128 uncol = all_v;
                    for (int i = 0; i < nm; i++) {
                        cs->col[i] = -1;
                        cs->used_mask[i] = 0;
                        cs->sat[i] = 0;
                    }
                    for (int i = 0; i < cs->best_clq_len; i++) {
                        int v = cs->best_clq[i];
                        cs->col[v] = i;
                        b128_clr(&uncol, v);
                        uint32_t cbit = 1U << i;
                        Bit128 nb = b128_and(cs->hadj[v], uncol);
                        while (!b128_empty(nb)) {
                            int u = b128_pop_lsb(&nb);
                            if (!(cs->used_mask[u] & cbit)) {
                                cs->used_mask[u] |= cbit;
                                cs->sat[u]++;
                                cs->forbid_depth[u][i] = -1;
                            }
                        }
                    }
                    uint64_t dummy_conflict = 0;
                    if (!cs_dsatur_cbj(cs, 0, cs->best_clq_len, cs->best_clq_len - 1, uncol, &dummy_conflict))
                        return false;
                }
            }
        }
        if (!out_coloring) return true;
        for (int i = 0; i < nm; i++) full_col[map_old[i]] = cs->col[i];
    }

    for (int p = peel_top - 1; p >= 0; p--) {
        int v = peel_stack[p];
        uint32_t forbid = 0;
        Bit128 nb = full_hadj[v];
        while (!b128_empty(nb)) {
            int u = b128_pop_lsb(&nb);
            if (full_col[u] >= 0) forbid |= (1U << full_col[u]);
        }
        int chosen = -1;
        for (int c = 0; c < max_colors; c++) {
            if (!(forbid & (1U << c))) { chosen = c; break; }
        }
        if (chosen < 0) return false;
        full_col[v] = chosen;
    }
    memcpy(out_coloring, full_col, (size_t)total_m * sizeof(int));
    if (out_m) *out_m = total_m;
    return true;
}

/* Minimal independent witness checker directly against the raw C_4 definition */
static bool verify_coloring_independently(int n, const uint32_t *adj, int max_colors,
                                          const int *coloring, int col_len) {
    int eid[MAXN][MAXN];
    memset(eid, -1, sizeof(eid));
    int m = 0;
    for (int u = 0; u < n; u++) {
        if ((adj[u] >> u) & 1U) return false;
        for (int v = u + 1; v < n; v++) {
            bool uv = (adj[u] >> v) & 1U;
            bool vu = (adj[v] >> u) & 1U;
            if (uv != vu) return false;
            if (uv) eid[u][v] = eid[v][u] = m++;
        }
    }
    if (col_len != m) return false;
    for (int i = 0; i < m; i++) {
        if (coloring[i] < 0 || coloring[i] >= max_colors) return false;
    }
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            uint32_t cn = adj[u] & adj[v];
            for (int w1 = 0; w1 < n; w1++) {
                if (!((cn >> w1) & 1U)) continue;
                for (int w2 = w1 + 1; w2 < n; w2++) {
                    if (!((cn >> w2) & 1U)) continue;
                    int c1 = coloring[eid[u][w1]];
                    int c2 = coloring[eid[v][w1]];
                    int c3 = coloring[eid[v][w2]];
                    int c4 = coloring[eid[u][w2]];
                    if (c1 == c2 || c1 == c3 || c1 == c4 || c2 == c3 || c2 == c4 || c3 == c4)
                        return false;
                }
            }
        }
    }
    return true;
}

/* ============================================================================
 * Automorphism list + McKay's 1-WL Canonical Construction Path
 * ============================================================================ */
typedef struct {
    uint8_t p[MAXN];
} AutPerm;

typedef struct {
    AutPerm *data;
    int size;
    int cap;
} AutVec;

static void av_init(AutVec *v) { v->data = NULL; v->size = 0; v->cap = 0; }
static void av_free(AutVec *v) { free(v->data); v->data = NULL; v->size = 0; v->cap = 0; }
static void av_clear(AutVec *v) { v->size = 0; }
static void av_push(AutVec *v, AutPerm ap) {
    if (v->size == v->cap) {
        int ncap = v->cap ? v->cap * 2 : 8;
        AutPerm *nd = (AutPerm *)realloc(v->data, (size_t)ncap * sizeof(AutPerm));
        if (!nd) { fprintf(stderr, "OOM\n"); exit(1); }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->size++] = ap;
}
static void av_copy(AutVec *dst, const AutVec *src) {
    av_clear(dst);
    if (src->size > dst->cap) {
        AutPerm *nd = (AutPerm *)realloc(dst->data, (size_t)src->size * sizeof(AutPerm));
        if (!nd) { fprintf(stderr, "OOM\n"); exit(1); }
        dst->data = nd;
        dst->cap = src->size;
    }
    if (src->size > 0) memcpy(dst->data, src->data, (size_t)src->size * sizeof(AutPerm));
    dst->size = src->size;
}

static inline uint32_t apply_aut_mask(uint32_t mask, const AutPerm *ap) {
    uint32_t res = 0;
    while (mask) {
        int i = __builtin_ctz(mask);
        mask &= mask - 1;
        res |= (1U << ap->p[i]);
    }
    return res;
}

typedef struct {
    uint8_t col[MAXN];
    uint8_t ord[MAXN];
    uint8_t cstart[MAXN];
    uint8_t clen[MAXN];
    int num_classes;
    int first_non_sing;
    int fixed_prefix;
} WLPart;

typedef struct {
    int k;
    const uint32_t *adj;
    uint16_t best_code[MAXN];
    bool has_best;
} WLCanon;

static void wl_refine(const WLCanon *wl, WLPart *p) {
    uint64_t sig[MAXN];
    int k = wl->k;
    while (p->num_classes < k) {
        for (int v = 0; v < k; v++) {
            uint64_t s = 0;
            uint32_t nb = wl->adj[v];
            while (nb) {
                int u = __builtin_ctz(nb);
                nb &= nb - 1;
                s += (1ULL << (4 * p->col[u]));
            }
            sig[v] = s;
        }

        int new_nc = 0;
        uint8_t new_col[MAXN], new_cstart[MAXN], new_clen[MAXN];

        for (int ci = 0; ci < p->num_classes; ci++) {
            int st = p->cstart[ci];
            int ln = p->clen[ci];
            if (ln == 1) {
                int v = p->ord[st];
                new_col[v] = (uint8_t)new_nc;
                new_cstart[new_nc] = (uint8_t)st;
                new_clen[new_nc] = 1;
                new_nc++;
                continue;
            }
            for (int i = st + 1; i < st + ln; i++) {
                uint8_t v = p->ord[i];
                uint64_t sv = sig[v];
                int j = i - 1;
                while (j >= st && sig[p->ord[j]] > sv) {
                    p->ord[j + 1] = p->ord[j];
                    j--;
                }
                p->ord[j + 1] = v;
            }
            int sub_st = st;
            for (int i = st; i < st + ln; i++) {
                if (i > st && sig[p->ord[i]] != sig[p->ord[i - 1]]) {
                    int sub_ln = i - sub_st;
                    for (int j = sub_st; j < i; j++) new_col[p->ord[j]] = (uint8_t)new_nc;
                    new_cstart[new_nc] = (uint8_t)sub_st;
                    new_clen[new_nc] = (uint8_t)sub_ln;
                    new_nc++;
                    sub_st = i;
                }
            }
            int sub_ln = (st + ln) - sub_st;
            for (int j = sub_st; j < st + ln; j++) new_col[p->ord[j]] = (uint8_t)new_nc;
            new_cstart[new_nc] = (uint8_t)sub_st;
            new_clen[new_nc] = (uint8_t)sub_ln;
            new_nc++;
        }

        if (new_nc == p->num_classes) break;
        p->num_classes = new_nc;
        memcpy(p->col, new_col, (size_t)k);
        memcpy(p->cstart, new_cstart, (size_t)new_nc);
        memcpy(p->clen, new_clen, (size_t)new_nc);
    }

    p->first_non_sing = -1;
    p->fixed_prefix = k;
    for (int ci = 0; ci < p->num_classes; ci++) {
        if (p->clen[ci] > 1) {
            p->first_non_sing = ci;
            p->fixed_prefix = p->cstart[ci];
            break;
        }
    }
}

static void wl_init_by_degree(const WLCanon *wl, WLPart *p) {
    int k = wl->k;
    int deg[MAXN];
    for (int v = 0; v < k; v++) {
        deg[v] = __builtin_popcount(wl->adj[v]);
        p->ord[v] = (uint8_t)v;
    }
    for (int i = 1; i < k; i++) {
        uint8_t v = p->ord[i];
        int dv = deg[v];
        int j = i - 1;
        while (j >= 0 && deg[p->ord[j]] > dv) {
            p->ord[j + 1] = p->ord[j];
            j--;
        }
        p->ord[j + 1] = v;
    }
    int nc = 0, st = 0;
    for (int i = 0; i < k; i++) {
        if (i > 0 && deg[p->ord[i]] != deg[p->ord[i - 1]]) {
            for (int j = st; j < i; j++) p->col[p->ord[j]] = (uint8_t)nc;
            p->cstart[nc] = (uint8_t)st;
            p->clen[nc] = (uint8_t)(i - st);
            nc++;
            st = i;
        }
    }
    for (int j = st; j < k; j++) p->col[p->ord[j]] = (uint8_t)nc;
    p->cstart[nc] = (uint8_t)st;
    p->clen[nc] = (uint8_t)(k - st);
    nc++;
    p->num_classes = nc;
    wl_refine(wl, p);
}

static void wl_individualize(const WLCanon *wl, const WLPart *src, int ci, uint8_t v, WLPart *dst) {
    *dst = *src;
    int st = dst->cstart[ci];
    int ln = dst->clen[ci];
    for (int i = st; i < st + ln; i++) {
        if (dst->ord[i] == v) {
            uint8_t tmp = dst->ord[st];
            dst->ord[st] = dst->ord[i];
            dst->ord[i] = tmp;
            break;
        }
    }
    for (int c = dst->num_classes; c > ci + 1; c--) {
        dst->cstart[c] = dst->cstart[c - 1];
        dst->clen[c] = dst->clen[c - 1];
    }
    dst->cstart[ci] = (uint8_t)st;
    dst->clen[ci] = 1;
    dst->cstart[ci + 1] = (uint8_t)(st + 1);
    dst->clen[ci + 1] = (uint8_t)(ln - 1);
    dst->num_classes++;
    for (int c = ci + 1; c < dst->num_classes; c++) {
        int cs = dst->cstart[c], cl = dst->clen[c];
        for (int j = cs; j < cs + cl; j++) dst->col[dst->ord[j]] = (uint8_t)c;
    }
    wl_refine(wl, dst);
}

static inline uint16_t wl_row_code(const WLCanon *wl, const uint8_t *ord, int j) {
    uint32_t aj = wl->adj[ord[j]];
    uint16_t c = 0;
    for (int i = 0; i < j; i++) c = (uint16_t)((c << 1) | ((aj >> ord[i]) & 1U));
    return c;
}

static void wl_search_best(WLCanon *wl, const WLPart *p, int checked_prefix, bool is_gt) {
    if (wl->has_best && !is_gt) {
        for (int j = checked_prefix; j < p->fixed_prefix; j++) {
            uint16_t c = wl_row_code(wl, p->ord, j);
            if (c < wl->best_code[j]) return;
            if (c > wl->best_code[j]) { is_gt = true; break; }
        }
    }
    if (p->first_non_sing < 0) {
        if (!wl->has_best || is_gt) {
            for (int j = 0; j < wl->k; j++) wl->best_code[j] = wl_row_code(wl, p->ord, j);
            wl->has_best = true;
        }
        return;
    }
    int ci = p->first_non_sing;
    int st = p->cstart[ci], ln = p->clen[ci];
    uint8_t cands[MAXN];
    for (int i = 0; i < ln; i++) cands[i] = p->ord[st + i];
    WLPart child;
    for (int i = 0; i < ln; i++) {
        wl_individualize(wl, p, ci, cands[i], &child);
        wl_search_best(wl, &child, p->fixed_prefix, is_gt);
    }
}

static bool wl_search_beats(const WLCanon *wl, const WLPart *p, int checked_prefix) {
    for (int j = checked_prefix; j < p->fixed_prefix; j++) {
        uint16_t c = wl_row_code(wl, p->ord, j);
        if (c < wl->best_code[j]) return false;
        if (c > wl->best_code[j]) return true;
    }
    if (p->first_non_sing < 0) return false;
    int ci = p->first_non_sing;
    int st = p->cstart[ci], ln = p->clen[ci];
    uint8_t cands[MAXN];
    for (int i = 0; i < ln; i++) cands[i] = p->ord[st + i];
    WLPart child;
    for (int i = 0; i < ln; i++) {
        wl_individualize(wl, p, ci, cands[i], &child);
        if (wl_search_beats(wl, &child, p->fixed_prefix)) return true;
    }
    return false;
}

static void wl_search_auts(const WLCanon *wl, const WLPart *p, int checked_prefix,
                           const uint8_t *base_ord, const uint16_t *base_code, AutVec *auts_out) {
    for (int j = checked_prefix; j < p->fixed_prefix; j++) {
        if (wl_row_code(wl, p->ord, j) != base_code[j]) return;
    }
    if (p->first_non_sing < 0) {
        bool is_id = true;
        AutPerm ap;
        memset(&ap, 0, sizeof(ap));
        for (int i = 0; i < wl->k; i++) {
            ap.p[base_ord[i]] = p->ord[i];
            if (base_ord[i] != p->ord[i]) is_id = false;
        }
        if (!is_id) av_push(auts_out, ap);
        return;
    }
    int ci = p->first_non_sing;
    int st = p->cstart[ci], ln = p->clen[ci];
    uint8_t cands[MAXN];
    for (int i = 0; i < ln; i++) cands[i] = p->ord[st + i];
    WLPart child;
    for (int i = 0; i < ln; i++) {
        wl_individualize(wl, p, ci, cands[i], &child);
        wl_search_auts(wl, &child, p->fixed_prefix, base_ord, base_code, auts_out);
    }
}

static bool wl_is_canonical(WLCanon *wl, int k, const uint32_t *adj, AutVec *auts_out) {
    wl->k = k;
    wl->adj = adj;
    WLPart root;
    wl_init_by_degree(wl, &root);

    if (root.col[k - 1] != 0) return false;

    if (root.clen[0] > 1) {
        wl->has_best = false;
        WLPart child;
        wl_individualize(wl, &root, 0, (uint8_t)(k - 1), &child);
        wl_search_best(wl, &child, 0, false);

        int ln0 = root.clen[0];
        for (int i = 0; i < ln0; i++) {
            uint8_t w = root.ord[i];
            if (w == (uint8_t)(k - 1)) continue;
            wl_individualize(wl, &root, 0, w, &child);
            if (wl_search_beats(wl, &child, 0)) return false;
        }
    }

    if (auts_out) {
        av_clear(auts_out);
        if (root.first_non_sing >= 0) {
            WLPart cur = root;
            while (cur.first_non_sing >= 0) {
                int ci = cur.first_non_sing;
                WLPart nxt;
                wl_individualize(wl, &cur, ci, cur.ord[cur.cstart[ci]], &nxt);
                cur = nxt;
            }
            uint8_t base_ord[MAXN];
            uint16_t base_code[MAXN];
            for (int i = 0; i < k; i++) {
                base_ord[i] = cur.ord[i];
                base_code[i] = wl_row_code(wl, base_ord, i);
            }
            wl_search_auts(wl, &root, 0, base_ord, base_code, auts_out);
        }
    }
    return true;
}

/* ============================================================================
 * Multi-Threaded Exact Search Engine
 * ============================================================================ */
typedef struct {
    int k;
    int edges;
    uint32_t adj[MAXN];
    AutVec auts;
} GraphState;

typedef struct {
    GraphState *data;
    size_t size;
    size_t cap;
} WorkVec;

static void wv_init(WorkVec *w) { w->data = NULL; w->size = 0; w->cap = 0; }
static void wv_free(WorkVec *w) {
    for (size_t i = 0; i < w->size; i++) av_free(&w->data[i].auts);
    free(w->data);
    w->data = NULL; w->size = 0; w->cap = 0;
}
static void wv_push(WorkVec *w, int k, int edges, const uint32_t *adj, const AutVec *auts) {
    if (w->size == w->cap) {
        size_t ncap = w->cap ? w->cap * 2 : 256;
        GraphState *nd = (GraphState *)realloc(w->data, ncap * sizeof(GraphState));
        if (!nd) { fprintf(stderr, "OOM\n"); exit(1); }
        w->data = nd;
        w->cap = ncap;
    }
    GraphState *gs = &w->data[w->size++];
    gs->k = k;
    gs->edges = edges;
    memcpy(gs->adj, adj, sizeof(gs->adj));
    av_init(&gs->auts);
    av_copy(&gs->auts, auts);
}

typedef struct {
    int n;
    int r_colors;
    int target_e;
    int max_deg_limit;
    int max_delta_limit;
    int min_edges[MAXN + 1];
    int max_edges[MAXN + 1];
    int split_k;
    bool show_progress;
    double t_work;
    size_t step_w;

    WorkVec work;
    _Atomic bool found;
    _Atomic size_t next_idx;
    _Atomic size_t done_cnt;
    pthread_mutex_t sol_mtx;
    uint32_t witness_adj[MAXN];
    int witness_col[MAXE];
    int witness_m;
} SearchContext;

static void sc_init_bounds(SearchContext *ctx, const int *known_max_edges) {
    ctx->min_edges[ctx->n] = ctx->target_e;
    for (int j = ctx->n; j >= 2; j--) {
        int max_drop = (2 * ctx->min_edges[j]) / j;
        if (j == ctx->n && ctx->max_delta_limit < max_drop) max_drop = ctx->max_delta_limit;
        ctx->min_edges[j - 1] = ctx->min_edges[j] - max_drop;
    }
    ctx->min_edges[0] = 0;
    for (int j = 0; j <= ctx->n; j++) {
        ctx->max_edges[j] = j * (j - 1) / 2;
        if (known_max_edges && known_max_edges[j] >= 0 && known_max_edges[j] < ctx->max_edges[j]) {
            ctx->max_edges[j] = known_max_edges[j];
        }
    }
}

static void sc_dfs(SearchContext *ctx, int k, int edges, uint32_t *adj,
                   const AutVec *cur_auts, ColorSolver *cs, WLCanon *cc) {
    if (atomic_load_explicit(&ctx->found, memory_order_relaxed)) return;

    if (k == ctx->n) {
        if (edges < ctx->target_e) return;
        int col[MAXE], cm = 0;
        if (cs_is_valid(cs, ctx->n, adj, ctx->r_colors, col, &cm)) {
            if (!verify_coloring_independently(ctx->n, adj, ctx->r_colors, col, cm)) {
                fprintf(stderr, "FATAL: independent witness verification failed!\n");
                exit(1);
            }
            pthread_mutex_lock(&ctx->sol_mtx);
            if (!atomic_load_explicit(&ctx->found, memory_order_relaxed)) {
                memcpy(ctx->witness_adj, adj, sizeof(ctx->witness_adj));
                memcpy(ctx->witness_col, col, (size_t)cm * sizeof(int));
                ctx->witness_m = cm;
                atomic_store_explicit(&ctx->found, true, memory_order_release);
            }
            pthread_mutex_unlock(&ctx->sol_mtx);
        }
        return;
    }

    if (edges < ctx->min_edges[k] || edges > ctx->max_edges[k]) return;

    int degs[MAXN];
    int delta_cur = k;
    for (int u = 0; u < k; u++) {
        degs[u] = __builtin_popcount(adj[u]);
        if (degs[u] < delta_cur) delta_cur = degs[u];
    }

    int min_d = ctx->min_edges[k + 1] - edges;
    if (min_d < 0) min_d = 0;
    int max_d = delta_cur + 1;
    if (k < max_d) max_d = k;
    if (k >= 2 && (2 * edges) / (k - 1) < max_d) max_d = (2 * edges) / (k - 1);
    if (ctx->max_edges[k + 1] - edges < max_d) max_d = ctx->max_edges[k + 1] - edges;
    if (ctx->max_deg_limit < max_d) max_d = ctx->max_deg_limit;
    if (k + 1 == ctx->n && ctx->max_delta_limit < max_d) max_d = ctx->max_delta_limit;
    if (min_d > max_d) return;

    AutVec next_auts;
    av_init(&next_auts);
    bool need_next_auts = (k + 1 < ctx->n);
    bool skip_penultimate_color = (k + 1 == ctx->n - 1 && 2 * ctx->target_e == ctx->n * ctx->max_deg_limit);

    for (int d = max_d; d >= min_d; d--) {
        uint32_t must = 0;
        bool ok_d = true;
        for (int u = 0; u < k; u++) {
            if (degs[u] < d - 1) { ok_d = false; break; }
            if (degs[u] == d - 1) {
                if (degs[u] >= ctx->max_deg_limit) { ok_d = false; break; }
                must |= (1U << u);
            }
        }
        if (!ok_d) continue;
        int must_cnt = __builtin_popcount(must);
        if (must_cnt > d) continue;

        int opt[MAXN], opt_cnt = 0;
        for (int u = 0; u < k; u++) {
            if (!(must & (1U << u)) && degs[u] < ctx->max_deg_limit) opt[opt_cnt++] = u;
        }
        int need = d - must_cnt;
        if (need > opt_cnt) continue;

        uint32_t sub_limit = (need == 0) ? 1U : (1U << opt_cnt);
        uint32_t smask = (need == 0) ? 0U : ((1U << need) - 1U);
        for (;;) {
            if (atomic_load_explicit(&ctx->found, memory_order_relaxed)) break;
            uint32_t mask = must;
            if (need > 0) {
                uint32_t t = smask;
                while (t) {
                    int b = __builtin_ctz(t);
                    t &= t - 1;
                    mask |= (1U << opt[b]);
                }
            }

            bool ok = true;
            for (int i = 0; i < cur_auts->size; i++) {
                if (apply_aut_mask(mask, &cur_auts->data[i]) > mask) { ok = false; break; }
            }
            if (ok) {
                for (int u = 0; u < k; u++) {
                    if (2 * __builtin_popcount(adj[u] & mask) > ctx->r_colors) { ok = false; break; }
                }
            }
            if (ok) {
                adj[k] = mask;
                uint32_t tmp = mask;
                while (tmp) {
                    int u = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    adj[u] |= (1U << k);
                }

                bool pair_ok = true;
                for (uint32_t t1 = mask; t1 && pair_ok; t1 &= t1 - 1) {
                    int u = __builtin_ctz(t1);
                    for (uint32_t t2 = t1 & (t1 - 1); t2; t2 &= t2 - 1) {
                        int v = __builtin_ctz(t2);
                        if (2 * __builtin_popcount(adj[u] & adj[v]) > ctx->r_colors) { pair_ok = false; break; }
                    }
                }

                if (pair_ok && wl_is_canonical(cc, k + 1, adj, need_next_auts ? &next_auts : NULL)) {
                    if (k + 1 == ctx->n || skip_penultimate_color || cs_is_valid(cs, k + 1, adj, ctx->r_colors, NULL, NULL)) {
                        sc_dfs(ctx, k + 1, edges + d, adj, &next_auts, cs, cc);
                    }
                }

                tmp = mask;
                while (tmp) {
                    int u = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    adj[u] &= ~(1U << k);
                }
                adj[k] = 0;
            }

            if (need == 0) break;
            uint32_t c = smask & (0U - smask);
            uint32_t r2 = smask + c;
            smask = (((r2 ^ smask) >> 2) / c) | r2;
            if (smask >= sub_limit) break;
        }
    }
    av_free(&next_auts);
}

static void sc_collect(SearchContext *ctx, int k, int edges, uint32_t *adj,
                       const AutVec *cur_auts, ColorSolver *cs, WLCanon *cc) {
    if (atomic_load_explicit(&ctx->found, memory_order_relaxed)) return;
    if (k == ctx->split_k) {
        if (k == ctx->n) {
            if (edges >= ctx->target_e) {
                int col[MAXE], cm = 0;
                if (cs_is_valid(cs, ctx->n, adj, ctx->r_colors, col, &cm)) {
                    if (!verify_coloring_independently(ctx->n, adj, ctx->r_colors, col, cm)) exit(1);
                    memcpy(ctx->witness_adj, adj, sizeof(ctx->witness_adj));
                    memcpy(ctx->witness_col, col, (size_t)cm * sizeof(int));
                    ctx->witness_m = cm;
                    atomic_store(&ctx->found, true);
                }
            }
        } else {
            wv_push(&ctx->work, k, edges, adj, cur_auts);
        }
        return;
    }
    if (edges < ctx->min_edges[k] || edges > ctx->max_edges[k]) return;

    int degs[MAXN], delta_cur = k;
    for (int u = 0; u < k; u++) {
        degs[u] = __builtin_popcount(adj[u]);
        if (degs[u] < delta_cur) delta_cur = degs[u];
    }

    int min_d = ctx->min_edges[k + 1] - edges;
    if (min_d < 0) min_d = 0;
    int max_d = delta_cur + 1;
    if (k < max_d) max_d = k;
    if (k >= 2 && (2 * edges) / (k - 1) < max_d) max_d = (2 * edges) / (k - 1);
    if (ctx->max_edges[k + 1] - edges < max_d) max_d = ctx->max_edges[k + 1] - edges;
    if (ctx->max_deg_limit < max_d) max_d = ctx->max_deg_limit;
    if (k + 1 == ctx->n && ctx->max_delta_limit < max_d) max_d = ctx->max_delta_limit;
    if (min_d > max_d) return;

    AutVec next_auts;
    av_init(&next_auts);
    for (int d = max_d; d >= min_d; d--) {
        uint32_t must = 0;
        bool ok_d = true;
        for (int u = 0; u < k; u++) {
            if (degs[u] < d - 1) { ok_d = false; break; }
            if (degs[u] == d - 1) {
                if (degs[u] >= ctx->max_deg_limit) { ok_d = false; break; }
                must |= (1U << u);
            }
        }
        if (!ok_d) continue;
        int must_cnt = __builtin_popcount(must);
        if (must_cnt > d) continue;

        int opt[MAXN], opt_cnt = 0;
        for (int u = 0; u < k; u++) {
            if (!(must & (1U << u)) && degs[u] < ctx->max_deg_limit) opt[opt_cnt++] = u;
        }
        int need = d - must_cnt;
        if (need > opt_cnt) continue;

        uint32_t sub_limit = (need == 0) ? 1U : (1U << opt_cnt);
        uint32_t smask = (need == 0) ? 0U : ((1U << need) - 1U);
        for (;;) {
            if (atomic_load_explicit(&ctx->found, memory_order_relaxed)) break;
            uint32_t mask = must;
            if (need > 0) {
                uint32_t t = smask;
                while (t) {
                    int b = __builtin_ctz(t);
                    t &= t - 1;
                    mask |= (1U << opt[b]);
                }
            }

            bool ok = true;
            for (int i = 0; i < cur_auts->size; i++) {
                if (apply_aut_mask(mask, &cur_auts->data[i]) > mask) { ok = false; break; }
            }
            if (ok) {
                for (int u = 0; u < k; u++) {
                    if (2 * __builtin_popcount(adj[u] & mask) > ctx->r_colors) { ok = false; break; }
                }
            }
            if (ok) {
                adj[k] = mask;
                uint32_t tmp = mask;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; adj[u] |= (1U << k); }
                if (wl_is_canonical(cc, k + 1, adj, &next_auts) &&
                    cs_is_valid(cs, k + 1, adj, ctx->r_colors, NULL, NULL)) {
                    sc_collect(ctx, k + 1, edges + d, adj, &next_auts, cs, cc);
                }
                tmp = mask;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; adj[u] &= ~(1U << k); }
                adj[k] = 0;
            }

            if (need == 0) break;
            uint32_t c = smask & (0U - smask);
            uint32_t r2 = smask + c;
            smask = (((r2 ^ smask) >> 2) / c) | r2;
            if (smask >= sub_limit) break;
        }
    }
    av_free(&next_auts);
}

static void *worker_fn(void *arg) {
    SearchContext *ctx = (SearchContext *)arg;
    ColorSolver *cs = (ColorSolver *)calloc(1, sizeof(ColorSolver));
    WLCanon cc;
    if (!cs) { fprintf(stderr, "OOM\n"); exit(1); }

    while (!atomic_load_explicit(&ctx->found, memory_order_relaxed)) {
        size_t idx = atomic_fetch_add(&ctx->next_idx, 1);
        if (idx >= ctx->work.size) break;
        uint32_t adj[MAXN];
        memcpy(adj, ctx->work.data[idx].adj, sizeof(adj));
        sc_dfs(ctx, ctx->work.data[idx].k, ctx->work.data[idx].edges, adj,
               &ctx->work.data[idx].auts, cs, &cc);
        size_t d = atomic_fetch_add(&ctx->done_cnt, 1) + 1;
        if (ctx->show_progress && ctx->work.size >= 20 &&
            (d % ctx->step_w == 0 || d == ctx->work.size)) {
            double el = now_sec() - ctx->t_work;
            double eta = (d > 0) ? el * (double)(ctx->work.size - d) / (double)d : 0.0;
            fprintf(stderr, "   [n=%d e=%d max_deg=%d max_delta=%d] %zu/%zu (%.0f%%) elapsed=%.1fs ETA=%.1fs\n",
                    ctx->n, ctx->target_e, ctx->max_deg_limit, ctx->max_delta_limit,
                    d, ctx->work.size, 100.0 * (double)d / (double)ctx->work.size, el, eta);
            fflush(stderr);
        }
    }
    free(cs);
    return NULL;
}

static bool sc_solve_raw(SearchContext *ctx, int n, int r, int target_e, int num_threads,
                         const int *known_max_edges, int max_deg, int max_delta, bool show_progress) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->n = n;
    ctx->r_colors = r;
    ctx->target_e = target_e;
    ctx->max_deg_limit = max_deg;
    ctx->max_delta_limit = max_delta;
    ctx->show_progress = show_progress;
    sc_init_bounds(ctx, known_max_edges);
    atomic_init(&ctx->found, false);
    atomic_init(&ctx->next_idx, 0);
    atomic_init(&ctx->done_cnt, 0);
    pthread_mutex_init(&ctx->sol_mtx, NULL);
    wv_init(&ctx->work);

    if (target_e == 0) {
        pthread_mutex_destroy(&ctx->sol_mtx);
        return true;
    }
    if (target_e > ctx->max_edges[n]) {
        pthread_mutex_destroy(&ctx->sol_mtx);
        return false;
    }
    for (int j = 1; j <= n; j++) {
        if (ctx->min_edges[j] > ctx->max_edges[j]) {
            pthread_mutex_destroy(&ctx->sol_mtx);
            return false;
        }
    }

    int sk = (n >= 14) ? 10 : ((n >= 13) ? 9 : ((n >= 11) ? 8 : ((n >= 8) ? 7 : n)));
    ctx->split_k = (sk < n) ? sk : n;

    {
        ColorSolver *cs = (ColorSolver *)calloc(1, sizeof(ColorSolver));
        WLCanon cc;
        uint32_t adj[MAXN] = {0};
        AutVec empty_auts;
        av_init(&empty_auts);
        sc_collect(ctx, 1, 0, adj, &empty_auts, cs, &cc);
        av_free(&empty_auts);
        free(cs);
    }

    if (!atomic_load(&ctx->found) && ctx->work.size > 0) {
        ctx->t_work = now_sec();
        ctx->step_w = (ctx->work.size / 10 > 0) ? (ctx->work.size / 10) : 1;
        int nt = (num_threads < (int)ctx->work.size) ? num_threads : (int)ctx->work.size;
        pthread_t *ths = (pthread_t *)malloc((size_t)nt * sizeof(pthread_t));
        if (!ths) { fprintf(stderr, "OOM\n"); exit(1); }
        for (int t = 0; t < nt; t++) pthread_create(&ths[t], NULL, worker_fn, ctx);
        for (int t = 0; t < nt; t++) pthread_join(ths[t], NULL);
        free(ths);
    }

    bool res = atomic_load(&ctx->found);
    wv_free(&ctx->work);
    pthread_mutex_destroy(&ctx->sol_mtx);
    return res;
}

static bool sc_exists(SearchContext *ctx, int n, int r, int target_e, int num_threads,
                      const int *known_max_edges, bool show_progress) {
    if (n >= 14 && target_e > 0 && (2 * target_e) % n == 0) {
        int D = (2 * target_e) / n;
        /* Case A: non-regular (delta(G) <= D - 1) */
        if (sc_solve_raw(ctx, n, r, target_e, num_threads, known_max_edges, MAXN, D - 1, show_progress))
            return true;

        /* Case B: D-regular (delta(G) = Delta(G) = D) */
        int reg_max[MAXN + 1];
        for (int j = 0; j <= MAXN; j++) {
            reg_max[j] = (known_max_edges && known_max_edges[j] >= 0) ? known_max_edges[j] : (j * (j - 1) / 2);
        }
        int ek = target_e;
        for (int k = n; k >= 2; k--) {
            int min_possible_deg = D - (n - k);
            if (min_possible_deg < 0) break;
            if (k == n) {
                ek -= D;
                if (ek < reg_max[k - 1]) reg_max[k - 1] = ek;
            } else if (2 * ek < k * (min_possible_deg + 1)) {
                ek -= min_possible_deg;
                if (ek < reg_max[k - 1]) reg_max[k - 1] = ek;
            } else {
                if (ek - min_possible_deg < reg_max[k - 1]) reg_max[k - 1] = ek - min_possible_deg;
                break;
            }
        }
        return sc_solve_raw(ctx, n, r, target_e, num_threads, reg_max, D, D, show_progress);
    }
    return sc_solve_raw(ctx, n, r, target_e, num_threads, known_max_edges, MAXN, MAXN, show_progress);
}

static int compute_f(int k, int r, int num_threads, const int *known_max_edges,
                     int lo_hint, int hi_hint, bool show_progress,
                     uint32_t *out_adj, int *out_col, int *out_m) {
    int lo = (lo_hint > 0) ? lo_hint : 0;
    int max_e = k * (k - 1) / 2;
    int hi = (hi_hint < max_e) ? hi_hint : max_e;
    if (k >= 2 && known_max_edges && known_max_edges[k - 1] >= 0) {
        int fprev = known_max_edges[k - 1];
        while (hi > lo && hi - (2 * hi) / k > fprev) hi--;
    }

    int best = -1;
    uint32_t best_adj[MAXN] = {0};
    int best_col[MAXE] = {0};
    int best_m = 0;

    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        SearchContext ctx;
        if (sc_exists(&ctx, k, r, mid, num_threads, known_max_edges, show_progress)) {
            best = mid;
            memcpy(best_adj, ctx.witness_adj, sizeof(best_adj));
            memcpy(best_col, ctx.witness_col, (size_t)ctx.witness_m * sizeof(int));
            best_m = ctx.witness_m;
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }

    if (best < 0) {
        best = 0;
        memset(best_adj, 0, sizeof(best_adj));
        best_m = 0;
    }

    if (out_adj) memcpy(out_adj, best_adj, sizeof(best_adj));
    if (out_col) memcpy(out_col, best_col, (size_t)best_m * sizeof(int));
    if (out_m) *out_m = best_m;
    return best;
}

/* Raw brute-force cross-check over all labeled graphs on n <= 6 vertices */
static int brute_force_small(int n) {
    int eu[20], ev[20], M = 0;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) { eu[M] = u; ev[M] = v; M++; }
    int best = 0;
    ColorSolver *cs = (ColorSolver *)calloc(1, sizeof(ColorSolver));
    for (uint32_t mask = 0; mask < (1U << M); mask++) {
        int e = __builtin_popcount(mask);
        if (e <= best) continue;
        uint32_t adj[MAXN] = {0};
        for (int i = 0; i < M; i++) {
            if ((mask >> i) & 1U) {
                adj[eu[i]] |= (1U << ev[i]);
                adj[ev[i]] |= (1U << eu[i]);
            }
        }
        int col[MAXE], cm = 0;
        if (cs_is_valid(cs, n, adj, n, col, &cm)) {
            if (!verify_coloring_independently(n, adj, n, col, cm)) {
                fprintf(stderr, "Brute-force verification failed!\n");
                exit(1);
            }
            best = e;
        }
    }
    free(cs);
    return best;
}

int main(int argc, char **argv) {
    int max_n = 14;
    bool verify_small = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--verify") == 0) verify_small = true;
        else max_n = atoi(argv[i]);
    }
    if (max_n < 1 || max_n > MAXN) {
        fprintf(stderr, "max_n must be in 1..%d\n", MAXN);
        return 1;
    }

    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int num_threads = (ncpu >= 1 && ncpu <= 64) ? (int)ncpu : 4;

    if (verify_small) {
        printf("Cross-checking n=1..6 against raw labeled brute force...\n");
        for (int n = 1; n <= 6; n++) {
            int bf = brute_force_small(n);
            int km[MAXN + 1];
            for (int j = 0; j <= MAXN; j++) km[j] = -1;
            int fast = compute_f(n, n, num_threads, km, 0, n * (n - 1) / 2, false, NULL, NULL, NULL);
            if (bf != fast) {
                fprintf(stderr, "MISMATCH at n=%d: brute=%d fast=%d\n", n, bf, fast);
                return 1;
            }
            printf("  n=%d: brute=%d == fast=%d [OK]\n", n, bf, fast);
        }
    }

    double t_all = now_sec();
    int ans[MAXN + 1];
    memset(ans, 0, sizeof(ans));

    for (int n = 1; n <= max_n; n++) {
        double t0 = now_sec();
        int known_max[MAXN + 1];
        for (int j = 0; j <= MAXN; j++) known_max[j] = -1;

        if (n >= 13) {
            int start_k = (n >= 14) ? 9 : 12;
            for (int k = start_k; k < n; k++) {
                int lo_k = (k <= n - 1) ? ans[k] : 0;
                int hi_k = k * (k - 1) / 2;
                known_max[k] = compute_f(k, n, num_threads, known_max, lo_k, hi_k, false, NULL, NULL, NULL);
            }
        }

        uint32_t w_adj[MAXN] = {0};
        int w_col[MAXE] = {0};
        int w_m = 0;
        int lo_n = (n >= 2) ? ans[n - 1] : 0;
        int hi_n = n * (n - 1) / 2;
        ans[n] = compute_f(n, n, num_threads, known_max, lo_n, hi_n, (n >= 14), w_adj, w_col, &w_m);

        if (!verify_coloring_independently(n, w_adj, n, w_col, w_m)) {
            fprintf(stderr, "FATAL: final witness verification failed at n=%d\n", n);
            return 1;
        }

        printf("a(%2d) = %2d  [%.3fs]\n", n, ans[n], now_sec() - t0);
        fflush(stdout);
    }

    printf("\nA404345 (n=1..%d): ", max_n);
    for (int n = 1; n <= max_n; n++) {
        printf("%d%s", ans[n], (n == max_n) ? "\n" : ", ");
    }
    printf("Total wall time: %.3fs (%d threads)\n", now_sec() - t_all, num_threads);
    return 0;
}
