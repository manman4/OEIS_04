/*
 * 403580_01.c — OEIS A403580 (Erdős Problem 792) 厳密計算・上下界検証プログラム
 *
 * OEIS A403580: https://oeis.org/A403580
 *   Largest k such that every n-element set of integers contains a sum-free
 *   k-element subset.
 *   (Erdős Problem 792: https://www.erdosproblems.com/792)
 *
 * 定義:
 *   集合 S が sum-free であるとは、x + y = z を満たす x, y, z ∈ S
 *   (x = y の場合も含む) が存在しないことをいう。
 *   特に 0 + 0 = 0 より 0 は sum-free 部分集合に含まれないため、非零整数版の
 *   関数 F*(m) と a(n) = F*(n - 1) (n >= 1) の関係にある。
 *
 * 計算方針:
 *   - 上界: 独立の全探索で厳密検算した基本ブロック (A1, A2, A4, A7, A10) の
 *           直和構成により、任意の n に対して具体的な整数集合と厳密上界を構成・検算。
 *   - 下界:
 *       (1) 自前 CDCL(T) ソルバ (全符号パターン並列 + 1-UIP + 単調性伝播 +
 *           __int128 厳密 Farkas 証明書 / 線形含意証明書) により、
 *           n = 1..14 のジャンプ点 (n = 4, 6, 9, 12, 14) を外部定理なしで完全自力証明。
 *       (2) 査読済み定理 Bourgain (1997), Israel J. Math. 97, 71-92:
 *           F*(m) >= ceil((m + 2) / 3) (m >= 3)、すなわち
 *           a(n) >= ceil((n + 1) / 3) (n >= 4) を併用することで、
 *           n = 15, 18, 21 を即座に確定。
 *       (3) 現実的な時間で自力証明できない n (n = 16, 17, 19, 20, n >= 22 等) は、
 *           確定している不等式と処理時間見込みを出力。
 *
 * コンパイル:
 *   cc -std=c11 -Wall -Wextra -O3 -pthread 403580_01.c -lm -o 403580_01
 *
 * 実行例:
 *   ./403580_01           # デフォルト: n = 1..21 (n = 14 の自力証明を含む: 約数分)
 *   ./403580_01 --fast    # 重い n = 14 の自力証明を省略して即座に実行 (< 1 秒)
 *   ./403580_01 25        # n = 1..25 まで出力
 */

#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_M 16
#define MAX_VARS 512
#define MAX_VERIFY_N 32

/* ==================== 共通ユーティリティ ==================== */

static inline __int128 i128_abs(__int128 x) { return x < 0 ? -x : x; }

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static __int128 i128_gcd(__int128 a, __int128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    if (a <= UINT64_MAX && b <= UINT64_MAX) {
        return (__int128)u64_gcd((uint64_t)a, (uint64_t)b);
    }
    while (b != 0) {
        __int128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ==================== 独立の厳密 alpha(A) 検算器 (n <= 32) ==================== */

typedef struct {
    int n;
    uint32_t pair_forbid[MAX_VERIFY_N];
    uint32_t triple_forbid[MAX_VERIFY_N][MAX_VERIFY_N];
    int best_size;
} AlphaVerifier;

static void verify_dfs(AlphaVerifier *V, int idx, int cur,
                       uint32_t chosen, uint32_t allowed) {
    if (cur > V->best_size) V->best_size = cur;
    if (idx >= V->n) return;

    uint32_t rem = allowed & (~0u << idx);
    if (cur + __builtin_popcount(rem) <= V->best_size) return;

    while (rem) {
        int i = __builtin_ctz(rem);
        rem &= rem - 1u;
        if (cur + 1 + __builtin_popcount(rem) <= V->best_size) break;

        uint32_t na = allowed & ~V->pair_forbid[i];
        for (uint32_t c = chosen; c; c &= c - 1u) {
            na &= ~V->triple_forbid[__builtin_ctz(c)][i];
        }
        verify_dfs(V, i + 1, cur + 1, chosen | (1u << i), na);
    }
}

static int exact_alpha_set(const long long *a, int n) {
    assert(n >= 0 && n <= MAX_VERIFY_N);
    if (n == 0) return 0;

    AlphaVerifier V;
    memset(&V, 0, sizeof(V));
    V.n = n;
    uint32_t allowed = (n == 32) ? ~0u : ((1u << n) - 1u);

    for (int i = 0; i < n; i++) {
        if (a[i] == 0) allowed &= ~(1u << i);
        for (int j = i + 1; j < n; j++) assert(a[i] != a[j]);
    }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            if (i != j && (2 * a[i] == a[j] || 2 * a[j] == a[i])) {
                V.pair_forbid[i] |= (1u << j);
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            for (int k = 0; k < n; k++) {
                if (k == i || k == j) continue;
                if (a[i] + a[j] == a[k] ||
                    a[i] + a[k] == a[j] ||
                    a[j] + a[k] == a[i]) {
                    V.triple_forbid[i][j] |= (1u << k);
                    V.triple_forbid[j][i] |= (1u << k);
                }
            }
        }
    }
    verify_dfs(&V, 0, 0, 0, allowed);
    return V.best_size;
}

/* ==================== 上界構成（厳密検算済みブロックの直和 DP） ==================== */

typedef struct {
    int size;
    int alpha;
    long long elems[10];
    const char *name;
} Block;

static const Block g_blocks[5] = {
    { 1, 1, {1},                               "A1"  },
    { 2, 1, {1, 2},                            "A2"  },
    { 4, 2, {1, 2, 3, 4},                      "A4"  },
    { 7, 3, {1, 2, 3, 4, 5, 6, 8},             "A7"  },
    {10, 4, {1, 2, 3, 4, 5, 6, 8, 9, 10, 18},  "A10" }
};

static void verify_all_blocks(void) {
    for (int i = 0; i < 5; i++) {
        int a = exact_alpha_set(g_blocks[i].elems, g_blocks[i].size);
        assert(a == g_blocks[i].alpha);
    }
}

/* m = n - 1 個の非零要素に対する最良直和上界とブロック分解を計算 */
static int compute_block_ub(int m, int *block_seq, int *seq_len) {
    int *dp = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int *prev = (int *)malloc((size_t)(m + 1) * sizeof(int));
    dp[0] = 0;
    prev[0] = -1;
    for (int s = 1; s <= m; s++) {
        dp[s] = 1000000000;
        prev[s] = -1;
        for (int b = 0; b < 5; b++) {
            int sz = g_blocks[b].size;
            if (sz <= s && dp[s - sz] + g_blocks[b].alpha < dp[s]) {
                dp[s] = dp[s - sz] + g_blocks[b].alpha;
                prev[s] = b;
            }
        }
    }
    int ans = dp[m];
    int len = 0;
    for (int cur = m; cur > 0; cur -= g_blocks[prev[cur]].size) {
        block_seq[len++] = prev[cur];
    }
    *seq_len = len;
    free(dp);
    free(prev);
    return ans;
}

/* n <= 21 では実際に整数集合 A_n (0 を含む) を構成し、exact_alpha_set で直接検算する */
static void verify_explicit_union_witness(int n, const int *block_seq, int seq_len, int expected_ub) {
    if (n > 21) return;
    long long setA[MAX_VERIFY_N];
    int idx = 0;
    setA[idx++] = 0;
    long long scale = 1;
    for (int i = 0; i < seq_len; i++) {
        const Block *B = &g_blocks[block_seq[i]];
        for (int j = 0; j < B->size; j++) {
            setA[idx++] = B->elems[j] * scale;
        }
        scale *= 100; /* max(elems) <= 18 なので 100 倍ずつ離せばブロック間は干渉しない */
    }
    assert(idx == n);
    int actual = exact_alpha_set(setA, n);
    assert(actual == expected_ub);
}

/* 査読済み定理: Bourgain (1997), Israel J. Math. 97, pp. 71-92
 * 任意の非零 m 元集合 (m >= 3) で F*(m) >= ceil((m+2)/3)。
 * よって A403580 の a(n) = F*(n-1) >= ceil((n+1)/3) (n >= 4)。 */
static int bourgain_lb_a(int n) {
    if (n <= 1) return 0;
    if (n <= 3) return 1;
    return (n + 3) / 3;
}

/* ==================== 厳密 __int128 Farkas 証明書付き CDCL(T) ソルバ ==================== */

typedef uint16_t Lit;
static inline Lit mk_lit(int v, int neg) { return (Lit)((v << 1) | neg); }
static inline int lit_var(Lit l) { return l >> 1; }
static inline int lit_neg(Lit l) { return l & 1; }
static inline Lit lit_not(Lit l) { return (Lit)(l ^ 1); }

typedef struct {
    int8_t type;
    int8_t a, b, c;
    int8_t row[MAX_M];
} Rel;

typedef struct {
    int off;
    int len;
    int lbd;
    uint8_t is_learned;
    uint8_t deleted;
} Clause;

typedef struct {
    int m, q, k;
    _Atomic int *stop_flag;
    int verbose;

    int nvars;
    Rel rels[MAX_VARS];
    int16_t rid_double[MAX_M][MAX_M];
    int16_t rid_sum[MAX_M][MAX_M][MAX_M];
    int8_t M0[MAX_M][MAX_M];

    Clause *clauses;
    int nclauses;
    int k_nclauses;
    int orig_nclauses;
    int cap_clauses;
    int n_learned_active;
    Lit *lit_pool;
    int pool_len;
    int cap_pool;

    int *watches[2 * MAX_VARS];
    int w_len[2 * MAX_VARS];
    int w_cap[2 * MAX_VARS];

    int8_t val[MAX_VARS];
    int level[MAX_VARS];
    int reason[MAX_VARS];
    int trail[MAX_VARS];
    int trail_len;
    int trail_lim[MAX_VARS + 2];
    int dec_level;
    int qhead;
    int th_checked_true_cnt;
    int true_cnt;

    double activity[MAX_VARS];
    double var_inc;
    int8_t seen[MAX_VARS];
    int lbd_mark[MAX_VARS + 2];
    int lbd_stamp;

    uint64_t conflicts;
    uint64_t th_farkas;
    uint64_t th_imply_conf;
    uint64_t th_props;
    int sat;
    double wall_secs;
} Solver;

static uint64_t luby(uint64_t i) {
    uint64_t size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i %= size;
    }
    return 1ULL << seq;
}

static inline int lit_val(const Solver *S, Lit l) {
    int v = S->val[lit_var(l)];
    return lit_neg(l) ? -v : v;
}

static void watch_add(Solver *S, Lit l, int cid) {
    if (S->w_len[l] == S->w_cap[l]) {
        int nc = S->w_cap[l] ? S->w_cap[l] * 2 : 16;
        S->watches[l] = (int *)realloc(S->watches[l], (size_t)nc * sizeof(int));
        S->w_cap[l] = nc;
    }
    S->watches[l][S->w_len[l]++] = cid;
}

static int add_clause(Solver *S, const Lit *lits, int len, int is_learned, int lbd) {
    if (S->nclauses >= S->cap_clauses) {
        S->cap_clauses *= 2;
        S->clauses = (Clause *)realloc(S->clauses, (size_t)S->cap_clauses * sizeof(Clause));
    }
    if (S->pool_len + len >= S->cap_pool) {
        S->cap_pool = (S->cap_pool + len) * 2;
        S->lit_pool = (Lit *)realloc(S->lit_pool, (size_t)S->cap_pool * sizeof(Lit));
    }
    int cid = S->nclauses++;
    int off = S->pool_len;
    memcpy(S->lit_pool + off, lits, (size_t)len * sizeof(Lit));
    S->pool_len += len;
    S->clauses[cid].off = off;
    S->clauses[cid].len = len;
    S->clauses[cid].lbd = lbd;
    S->clauses[cid].is_learned = (uint8_t)is_learned;
    S->clauses[cid].deleted = 0;
    if (is_learned) S->n_learned_active++;
    if (len >= 2) {
        watch_add(S, lit_not(lits[0]), cid);
        watch_add(S, lit_not(lits[1]), cid);
    }
    return cid;
}

static int enqueue(Solver *S, Lit l, int reason_cid) {
    int v = lit_var(l);
    int want = lit_neg(l) ? -1 : 1;
    if (S->val[v] != 0) return (S->val[v] == want);
    S->val[v] = (int8_t)want;
    S->level[v] = S->dec_level;
    S->reason[v] = reason_cid;
    S->trail[S->trail_len++] = v;
    if (want == 1) S->true_cnt++;
    return 1;
}

static void backtrack(Solver *S, int target_level) {
    if (S->dec_level <= target_level) return;
    int lim = S->trail_lim[target_level];
    for (int i = S->trail_len - 1; i >= lim; i--) {
        int v = S->trail[i];
        if (S->val[v] == 1) S->true_cnt--;
        S->val[v] = 0;
        S->reason[v] = -1;
    }
    S->trail_len = lim;
    S->qhead = lim;
    S->dec_level = target_level;
    S->th_checked_true_cnt = -1;
}

static void bump_var(Solver *S, int v) {
    S->activity[v] += S->var_inc;
    if (S->activity[v] > 1e100) {
        for (int i = 0; i < S->nvars; i++) S->activity[i] *= 1e-100;
        S->var_inc *= 1e-100;
    }
}

static void reduce_db(Solver *S) {
    uint8_t *locked = (uint8_t *)calloc((size_t)S->nclauses, 1);
    for (int i = 0; i < S->trail_len; i++) {
        int r = S->reason[S->trail[i]];
        if (r >= 0) locked[r] = 1;
    }
    int deleted = 0;
    for (int cid = S->orig_nclauses; cid < S->nclauses; cid++) {
        Clause *cl = &S->clauses[cid];
        if (cl->deleted || locked[cid]) continue;
        if (cl->len > 4 && cl->lbd > 4) {
            cl->deleted = 1;
            S->n_learned_active--;
            deleted++;
        }
    }
    free(locked);
    if (deleted > 0) {
        for (int l = 0; l < 2 * S->nvars; l++) {
            int *ws = S->watches[l];
            int n = S->w_len[l], j = 0;
            for (int i = 0; i < n; i++) {
                if (!S->clauses[ws[i]].deleted) ws[j++] = ws[i];
            }
            S->w_len[l] = j;
        }
    }
}

static int propagate(Solver *S) {
    while (S->qhead < S->trail_len) {
        int v = S->trail[S->qhead++];
        Lit p = mk_lit(v, S->val[v] < 0);
        int *ws = S->watches[p];
        int n = S->w_len[p], j = 0;
        for (int i = 0; i < n; i++) {
            int cid = ws[i];
            Clause *cl = &S->clauses[cid];
            if (cl->deleted) continue;
            Lit *lits = S->lit_pool + cl->off;
            Lit false_lit = lit_not(p);
            if (lits[0] == false_lit) { lits[0] = lits[1]; lits[1] = false_lit; }
            if (lit_val(S, lits[0]) == 1) { ws[j++] = cid; continue; }
            int found_new = 0;
            for (int k = 2; k < cl->len; k++) {
                if (lit_val(S, lits[k]) != -1) {
                    Lit tmp = lits[1]; lits[1] = lits[k]; lits[k] = tmp;
                    watch_add(S, lit_not(lits[1]), cid);
                    found_new = 1;
                    break;
                }
            }
            if (found_new) continue;
            ws[j++] = cid;
            if (lit_val(S, lits[0]) == -1) {
                while (++i < n) ws[j++] = ws[i];
                S->w_len[p] = j;
                S->qhead = S->trail_len;
                return cid;
            } else {
                enqueue(S, lits[0], cid);
            }
        }
        S->w_len[p] = j;
    }
    return -1;
}

static int solve_exact_comb(int m, int r, const int8_t E[MAX_M][MAX_M],
                            const __int128 rhs[MAX_M],
                            __int128 *out_L, __int128 out_lam[MAX_M]) {
    if (r == 0) {
        for (int c = 0; c < m; c++) if (rhs[c] != 0) return 0;
        *out_L = 1;
        return 1;
    }
    __int128 A[MAX_M][MAX_M + 1];
    for (int c = 0; c < m; c++) {
        for (int i = 0; i < r; i++) A[c][i] = E[i][c];
        A[c][r] = rhs[c];
    }
    int piv_row = 0;
    for (int col = 0; col < r; col++) {
        int p = -1;
        for (int row = piv_row; row < m; row++) {
            if (A[row][col] != 0 && (p == -1 || i128_abs(A[row][col]) < i128_abs(A[p][col]))) p = row;
        }
        if (p == -1) return 0;
        if (p != piv_row) {
            for (int k = col; k <= r; k++) { __int128 t = A[piv_row][k]; A[piv_row][k] = A[p][k]; A[p][k] = t; }
        }
        __int128 piv = A[piv_row][col];
        for (int row = 0; row < m; row++) {
            if (row == piv_row || A[row][col] == 0) continue;
            __int128 f = A[row][col], g = i128_gcd(piv, f);
            __int128 pm = piv / g, fm = f / g, rg = 0;
            for (int k = 0; k <= r; k++) {
                A[row][k] = A[row][k] * pm - A[piv_row][k] * fm;
                if (rg != 1 && A[row][k] != 0) rg = i128_gcd(rg, A[row][k]);
            }
            if (rg > 1) for (int k = 0; k <= r; k++) A[row][k] /= rg;
        }
        piv_row++;
    }
    for (int row = r; row < m; row++) if (A[row][r] != 0) return 0;

    __int128 L = 1;
    for (int i = 0; i < r; i++) {
        __int128 diag = i128_abs(A[i][i]), g = i128_gcd(L, diag);
        if (L / g > (__int128)1000000000000000000LL / diag) return 0;
        L = (L / g) * diag;
    }
    for (int i = 0; i < r; i++) {
        __int128 diag = A[i][i], rv = A[i][r];
        out_lam[i] = (L / i128_abs(diag)) * (diag < 0 ? -rv : rv);
    }
    __int128 g = L;
    for (int i = 0; i < r; i++) g = i128_gcd(g, out_lam[i]);
    if (g > 1) { L /= g; for (int i = 0; i < r; i++) out_lam[i] /= g; }

    for (int c = 0; c < m; c++) {
        __int128 s = 0;
        for (int i = 0; i < r; i++) s += out_lam[i] * E[i][c];
        if (s != L * rhs[c]) return 0;
    }
    *out_L = L;
    return 1;
}

static int build_farkas_clause(Solver *S, int r, const int *basis_vars,
                               const int8_t E_basis[MAX_M][MAX_M],
                               const __int128 y[MAX_M], Lit *out_lits) {
    int m = S->m;
    __int128 neg_w[MAX_M];
    for (int c = 0; c < m; c++) {
        __int128 s = 0;
        for (int j = 0; j < m; j++) s += y[j] * S->M0[j][c];
        neg_w[c] = -s;
    }
    __int128 L = 1, lam[MAX_M];
    if (!solve_exact_comb(m, r, E_basis, neg_w, &L, lam)) return -1;

    __int128 sum_y = 0;
    for (int j = 0; j < m; j++) { if (y[j] < 0) return -1; sum_y += y[j]; }
    if (sum_y <= 0 || L <= 0) return -1;
    for (int c = 0; c < m; c++) {
        __int128 tot = 0;
        for (int j = 0; j < m; j++) tot += L * y[j] * S->M0[j][c];
        for (int i = 0; i < r; i++) tot += lam[i] * E_basis[i][c];
        if (tot != 0) return -1;
    }

    int len = 0;
    for (int i = 0; i < r; i++) {
        if (lam[i] != 0) out_lits[len++] = mk_lit(basis_vars[i], 1);
    }
    return len;
}

static int find_exact_farkas_y(const __int128 M[MAX_M][MAX_M], int m, int d,
                               __int128 out_y[MAX_M]) {
    for (int i = 0; i < m; i++) out_y[i] = 0;

    for (int r = 0; r < m; r++) {
        int z = 1;
        for (int j = 0; j < d; j++) if (M[r][j] != 0) { z = 0; break; }
        if (z) { out_y[r] = 1; return 1; }
    }
    if (d == 0) { out_y[0] = 1; return 1; }
    if (d == 1) {
        int pos = -1, neg = -1;
        for (int r = 0; r < m; r++) {
            if (M[r][0] > 0) pos = r;
            else if (M[r][0] < 0) neg = r;
        }
        if (pos != -1 && neg != -1) {
            __int128 g = i128_gcd(M[pos][0], -M[neg][0]);
            out_y[pos] = (-M[neg][0]) / g;
            out_y[neg] = M[pos][0] / g;
            return 1;
        }
        return 0;
    }

    int R = d + 1, N = m + R;
    double T[MAX_M + 2][2 * MAX_M + 3];
    int basis[MAX_M + 1];
    memset(T, 0, sizeof(T));

    for (int j = 0; j < d; j++) {
        double mx = 0.0;
        for (int r = 0; r < m; r++) { double v = fabs((double)M[r][j]); if (v > mx) mx = v; }
        double inv = (mx > 0.0) ? (1.0 / mx) : 1.0;
        for (int r = 0; r < m; r++) T[j][r] = (double)M[r][j] * inv;
        T[j][m + j] = 1.0;
        basis[j] = m + j;
    }
    for (int r = 0; r < m; r++) T[d][r] = 1.0;
    T[d][m + d] = 1.0;
    T[d][N] = 1.0;
    basis[d] = m + d;

    for (int c = 0; c <= N; c++) {
        double s = 0.0;
        for (int r = 0; r < R; r++) s += T[r][c];
        T[R][c] = -s;
    }
    for (int r = 0; r < R; r++) T[R][m + r] = 0.0;

    for (int iter = 0; iter < 100; iter++) {
        int enter = -1;
        double best = -1e-9;
        for (int c = 0; c < N; c++) {
            if (T[R][c] < best) { best = T[R][c]; enter = c; }
        }
        if (enter == -1) break;

        int leave = -1;
        double min_ratio = 1e300;
        for (int r = 0; r < R; r++) {
            if (T[r][enter] > 1e-11) {
                double ratio = T[r][N] / T[r][enter];
                if (ratio < min_ratio - 1e-12 ||
                    (fabs(ratio - min_ratio) <= 1e-12 && basis[r] < basis[leave])) {
                    min_ratio = ratio; leave = r;
                }
            }
        }
        if (leave == -1) break;

        double piv = T[leave][enter];
        for (int c = 0; c <= N; c++) T[leave][c] /= piv;
        for (int r = 0; r <= R; r++) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (fabs(f) < 1e-15) continue;
            for (int c = 0; c <= N; c++) T[r][c] -= f * T[leave][c];
        }
        basis[leave] = enter;
    }

    if (fabs(T[R][N]) >= 1e-7) return 0;

    int b_rows[MAX_M + 1], nb = 0;
    for (int r = 0; r < R; r++) {
        if (basis[r] < m && T[r][N] > 1e-9) b_rows[nb++] = basis[r];
    }
    if (nb <= 0 || nb > d + 1) return 0;

    int C = nb;
    __int128 A[MAX_M + 1][MAX_M + 2];
    for (int j = 0; j < d; j++) {
        for (int c = 0; c < C; c++) A[j][c] = M[b_rows[c]][j];
        A[j][C] = 0;
    }
    for (int c = 0; c < C; c++) A[d][c] = 1;
    A[d][C] = 1;

    int piv_col[MAX_M + 1], rank = 0;
    for (int c = 0; c < C && rank < R; c++) {
        int p = -1;
        for (int r = rank; r < R; r++) {
            if (A[r][c] != 0 && (p == -1 || i128_abs(A[r][c]) < i128_abs(A[p][c]))) p = r;
        }
        if (p == -1) continue;
        if (p != rank) {
            for (int k = c; k <= C; k++) { __int128 t = A[rank][k]; A[rank][k] = A[p][k]; A[p][k] = t; }
        }
        __int128 piv = A[rank][c];
        for (int r = 0; r < R; r++) {
            if (r == rank || A[r][c] == 0) continue;
            __int128 f = A[r][c], g = i128_gcd(piv, f);
            __int128 pm = piv / g, fm = f / g, rg = 0;
            for (int k = 0; k <= C; k++) {
                A[r][k] = A[r][k] * pm - A[rank][k] * fm;
                if (rg != 1 && A[r][k] != 0) rg = i128_gcd(rg, A[r][k]);
            }
            if (rg > 1) for (int k = 0; k <= C; k++) A[r][k] /= rg;
        }
        piv_col[rank++] = c;
    }
    if (rank != C) return 0;
    for (int r = rank; r < R; r++) if (A[r][C] != 0) return 0;

    __int128 L = 1;
    for (int r = 0; r < C; r++) {
        __int128 diag = i128_abs(A[r][piv_col[r]]), g = i128_gcd(L, diag);
        if (L / g > (__int128)1000000000000000000LL / diag) return 0;
        L = (L / g) * diag;
    }

    __int128 sum_y = 0, gy = 0;
    for (int r = 0; r < C; r++) {
        __int128 diag = A[r][piv_col[r]], rhs = A[r][C];
        __int128 yi = (L / i128_abs(diag)) * (diag < 0 ? -rhs : rhs);
        if (yi < 0) return 0;
        out_y[b_rows[piv_col[r]]] = yi;
        sum_y += yi;
        gy = i128_gcd(gy, yi);
    }
    if (sum_y <= 0) return 0;
    if (gy > 1) for (int i = 0; i < m; i++) out_y[i] /= gy;

    for (int j = 0; j < d; j++) {
        __int128 dot = 0;
        for (int i = 0; i < m; i++) dot += out_y[i] * M[i][j];
        if (dot != 0) return 0;
    }
    return 1;
}

static int check_theory(Solver *S, int *did_propagate) {
    *did_propagate = 0;
    if (S->true_cnt == S->th_checked_true_cnt) return -1;
    int m = S->m;

    __int128 V[MAX_M][MAX_M];
    memset(V, 0, sizeof(V));
    int d = m;
    for (int i = 0; i < m; i++) V[i][i] = 1;

    int basis_vars[MAX_M];
    int8_t E_basis[MAX_M][MAX_M];
    int r = 0;

    for (int ti = 0; ti < S->trail_len; ti++) {
        int v = S->trail[ti];
        if (S->val[v] != 1) continue;

        __int128 coeff[MAX_M];
        int p = -1;
        const Rel *rel = &S->rels[v];
        for (int j = 0; j < d; j++) {
            coeff[j] = (rel->type == 0)
                ? (2 * V[rel->a][j] - V[rel->b][j])
                : (V[rel->a][j] + V[rel->b][j] - V[rel->c][j]);
            if (coeff[j] != 0 && (p == -1 || i128_abs(coeff[j]) < i128_abs(coeff[p]))) p = j;
        }
        if (p == -1) continue;

        basis_vars[r] = v;
        memcpy(E_basis[r], rel->row, (size_t)m);
        r++;

        if (d == 1) {
            __int128 y[MAX_M] = {0};
            y[0] = 1;
            Lit cl[MAX_M];
            int clen = build_farkas_clause(S, r, basis_vars, E_basis, y, cl);
            assert(clen > 0);
            S->th_farkas++;
            return add_clause(S, cl, clen, 1, clen);
        }

        __int128 cg = 0;
        for (int j = 0; j < d; j++) if (coeff[j] != 0) { cg = i128_gcd(cg, coeff[j]); if (cg == 1) break; }
        if (cg > 1) for (int j = 0; j < d; j++) coeff[j] /= cg;

        __int128 cp = coeff[p];
        int new_d = d - 1;
        __int128 tmpV[MAX_M][MAX_M], all_g = 0;
        for (int i = 0; i < m; i++) {
            __int128 vip = V[i][p];
            int col = 0;
            for (int j = 0; j < d; j++) {
                if (j == p) continue;
                __int128 val = cp * V[i][j] - coeff[j] * vip;
                tmpV[i][col++] = val;
                if (all_g != 1 && val != 0) all_g = i128_gcd(all_g, val);
            }
        }
        d = new_d;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < d; j++)
                V[i][j] = (all_g > 1) ? (tmpV[i][j] / all_g) : tmpV[i][j];
    }

    if (r == 0) {
        S->th_checked_true_cnt = S->true_cnt;
        return -1;
    }

    __int128 M[MAX_M][MAX_M];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < d; j++) {
            __int128 s = 0;
            for (int c = 0; c < m; c++) if (S->M0[i][c] != 0) s += S->M0[i][c] * V[c][j];
            M[i][j] = s;
        }
    }

    __int128 y[MAX_M];
    if (find_exact_farkas_y(M, m, d, y)) {
        Lit cl[MAX_M];
        int clen = build_farkas_clause(S, r, basis_vars, E_basis, y, cl);
        if (clen > 0) {
            S->th_farkas++;
            return add_clause(S, cl, clen, 1, clen <= 4 ? 2 : clen);
        }
    }

    for (int v = 0; v < S->nvars; v++) {
        if (S->val[v] == 1) continue;
        const Rel *rel = &S->rels[v];
        int holds = 1;
        if (rel->type == 0) {
            for (int j = 0; j < d; j++) if (2 * V[rel->a][j] != V[rel->b][j]) { holds = 0; break; }
        } else {
            for (int j = 0; j < d; j++) if (V[rel->a][j] + V[rel->b][j] != V[rel->c][j]) { holds = 0; break; }
        }
        if (!holds) continue;

        __int128 rhs[MAX_M];
        for (int c = 0; c < m; c++) rhs[c] = rel->row[c];
        __int128 L = 1, lam[MAX_M];
        if (!solve_exact_comb(m, r, E_basis, rhs, &L, lam)) continue;

        Lit cl[MAX_M + 1];
        int clen = 0;
        cl[clen++] = mk_lit(v, 0);
        for (int i = 0; i < r; i++) if (lam[i] != 0) cl[clen++] = mk_lit(basis_vars[i], 1);

        if (S->val[v] == -1) {
            S->th_imply_conf++;
            return add_clause(S, cl, clen, 1, clen <= 4 ? 2 : clen);
        } else {
            int best_i = 1;
            for (int i = 2; i < clen; i++) {
                if (S->level[lit_var(cl[i])] > S->level[lit_var(cl[best_i])]) best_i = i;
            }
            if (best_i != 1) { Lit tmp = cl[1]; cl[1] = cl[best_i]; cl[best_i] = tmp; }
            int cid = add_clause(S, cl, clen, 1, clen <= 4 ? 2 : clen);
            enqueue(S, mk_lit(v, 0), cid);
            S->th_props++;
            *did_propagate = 1;
        }
    }

    S->th_checked_true_cnt = S->true_cnt;
    return -1;
}

static int lit_redundant(Solver *S, int v) {
    int r = S->reason[v];
    if (r < 0) return 0;
    Clause *cl = &S->clauses[r];
    Lit *lits = S->lit_pool + cl->off;
    for (int i = 1; i < cl->len; i++) {
        int u = lit_var(lits[i]);
        if (S->level[u] > 0 && !S->seen[u]) return 0;
    }
    return 1;
}

static void analyze(Solver *S, int confl_cid, Lit *out_learnt, int *out_len,
                    int *out_bt_level, int *out_lbd) {
    int pathC = 0;
    Lit p = 0xFFFF;
    int len = 1;
    int idx = S->trail_len - 1;

    int cur_cid = confl_cid;
    do {
        Clause *cl = &S->clauses[cur_cid];
        Lit *lits = S->lit_pool + cl->off;
        int start = (p == 0xFFFF) ? 0 : 1;
        for (int j = start; j < cl->len; j++) {
            Lit q = lits[j];
            int v = lit_var(q);
            if (!S->seen[v] && S->level[v] > 0) {
                bump_var(S, v);
                S->seen[v] = 1;
                if (S->level[v] >= S->dec_level) pathC++;
                else out_learnt[len++] = q;
            }
        }
        while (!S->seen[S->trail[idx]]) idx--;
        int v = S->trail[idx--];
        p = mk_lit(v, S->val[v] < 0);
        S->seen[v] = 0;
        pathC--;
        cur_cid = S->reason[v];
    } while (pathC > 0);

    out_learnt[0] = lit_not(p);

    int orig_vars[MAX_VARS];
    for (int i = 1; i < len; i++) orig_vars[i] = lit_var(out_learnt[i]);
    int w = 1;
    for (int i = 1; i < len; i++) {
        if (!lit_redundant(S, orig_vars[i])) out_learnt[w++] = out_learnt[i];
    }
    for (int i = 1; i < len; i++) S->seen[orig_vars[i]] = 0;
    len = w;

    S->lbd_stamp++;
    int lbd = 1, bt_level = 0;
    if (len > 1) {
        int max_i = 1;
        for (int i = 1; i < len; i++) {
            int lv = S->level[lit_var(out_learnt[i])];
            if (S->lbd_mark[lv] != S->lbd_stamp) { S->lbd_mark[lv] = S->lbd_stamp; lbd++; }
            if (lv > S->level[lit_var(out_learnt[max_i])]) max_i = i;
        }
        Lit tmp = out_learnt[1]; out_learnt[1] = out_learnt[max_i]; out_learnt[max_i] = tmp;
        bt_level = S->level[lit_var(out_learnt[1])];
    }

    S->var_inc *= (1.0 / 0.95);
    *out_len = len;
    *out_bt_level = bt_level;
    *out_lbd = lbd;
}

static int pick_decision(Solver *S, Lit *out_lit) {
    int best_var = -1, best_clause_len = 999999;
    double best_act = -1.0;

    for (int cid = 0; cid < S->k_nclauses; cid++) {
        Clause *cl = &S->clauses[cid];
        Lit *lits = S->lit_pool + cl->off;
        int sat = 0, unass = 0, top_v = -1;
        double top_a = -1.0;
        for (int i = 0; i < cl->len; i++) {
            int lv = lit_val(S, lits[i]);
            if (lv == 1) { sat = 1; break; }
            if (lv == 0) {
                unass++;
                int v = lit_var(lits[i]);
                if (S->activity[v] > top_a) { top_a = S->activity[v]; top_v = v; }
            }
        }
        if (sat) continue;
        if (unass < best_clause_len || (unass == best_clause_len && top_a > best_act)) {
            best_clause_len = unass;
            best_act = top_a;
            best_var = top_v;
        }
    }
    if (best_var == -1) return 0;
    *out_lit = mk_lit(best_var, 0);
    return 1;
}

static void add_k_subset_clauses(Solver *S, int idx, int sz, int *elems) {
    if (sz == S->k) {
        Lit lits[64];
        int nl = 0;
        for (int ia = 0; ia < sz; ia++)
            for (int ib = 0; ib < sz; ib++)
                if (ia != ib && S->rid_double[elems[ia]][elems[ib]] >= 0)
                    lits[nl++] = mk_lit(S->rid_double[elems[ia]][elems[ib]], 0);
        for (int ia = 0; ia < sz; ia++)
            for (int ib = ia + 1; ib < sz; ib++)
                for (int ic = 0; ic < sz; ic++)
                    if (ic != ia && ic != ib && S->rid_sum[elems[ia]][elems[ib]][elems[ic]] >= 0)
                        lits[nl++] = mk_lit(S->rid_sum[elems[ia]][elems[ib]][elems[ic]], 0);
        if (nl == 0) add_clause(S, lits, 0, 0, 0);
        else if (nl == 1) enqueue(S, lits[0], -1);
        else add_clause(S, lits, nl, 0, nl);
        return;
    }
    if (idx >= S->m || sz + (S->m - idx) < S->k) return;
    elems[sz] = idx;
    add_k_subset_clauses(S, idx + 1, sz + 1, elems);
    add_k_subset_clauses(S, idx + 1, sz, elems);
}

static void init_solver(Solver *S, int m, int q, int k, _Atomic int *stop_flag) {
    memset(S, 0, sizeof(*S));
    S->m = m; S->q = q; S->k = k; S->stop_flag = stop_flag;
    S->var_inc = 1.0;
    S->th_checked_true_cnt = -1;
    S->cap_clauses = 16384;
    S->clauses = (Clause *)malloc((size_t)S->cap_clauses * sizeof(Clause));
    S->cap_pool = 131072;
    S->lit_pool = (Lit *)malloc((size_t)S->cap_pool * sizeof(Lit));
    memset(S->rid_double, -1, sizeof(S->rid_double));
    memset(S->rid_sum, -1, sizeof(S->rid_sum));

    int row = 0;
    for (int i = 0; i < q - 1; i++) { S->M0[row][i + 1] = 1; S->M0[row][i] = -1; row++; }
    if (q > 0) { S->M0[row][q - 1] = -1; row++; }
    if (q < m) { S->M0[row][q] = 1; row++; }
    for (int i = q + 1; i < m; i++) { S->M0[row][i] = 1; S->M0[row][i - 1] = -1; row++; }
    assert(row == m);

    for (int a = 0; a < m; a++) {
        for (int b = 0; b < m; b++) {
            if (a == b) continue;
            int na = (a < q), nb = (b < q);
            if (na != nb) continue;
            if (!na && !(a < b)) continue;
            if (na && !(b < a)) continue;
            Rel r; memset(&r, 0, sizeof(r));
            r.type = 0; r.a = (int8_t)a; r.b = (int8_t)b; r.c = -1;
            r.row[a] = 2; r.row[b] = -1;
            S->rid_double[a][b] = (int16_t)S->nvars;
            S->rels[S->nvars++] = r;
        }
    }
    for (int a = 0; a < m; a++) {
        for (int b = a + 1; b < m; b++) {
            for (int c = 0; c < m; c++) {
                if (c == a || c == b) continue;
                int na = (a < q), nb = (b < q), nc = (c < q);
                if (!na && !nb) { if (nc || !(b < c)) continue; }
                else if (na && nb) { if (!nc || !(c < a)) continue; }
                else { if (!(a < c && c < b)) continue; }
                Rel r; memset(&r, 0, sizeof(r));
                r.type = 1; r.a = (int8_t)a; r.b = (int8_t)b; r.c = (int8_t)c;
                r.row[a] = 1; r.row[b] = 1; r.row[c] = -1;
                S->rid_sum[a][b][c] = (int16_t)S->nvars;
                S->rels[S->nvars++] = r;
            }
        }
    }
    assert(S->nvars <= MAX_VARS);
    for (int i = 0; i < S->nvars; i++) S->reason[i] = -1;

    int elems[MAX_M];
    add_k_subset_clauses(S, 0, 0, elems);
    S->k_nclauses = S->nclauses;

    for (int i = 0; i < S->nvars; i++) {
        int a1 = S->rels[i].a;
        int b1 = (S->rels[i].type == 0) ? S->rels[i].a : S->rels[i].b;
        int c1 = (S->rels[i].type == 0) ? S->rels[i].b : S->rels[i].c;
        for (int j = i + 1; j < S->nvars; j++) {
            int a2 = S->rels[j].a;
            int b2 = (S->rels[j].type == 0) ? S->rels[j].a : S->rels[j].b;
            int c2 = (S->rels[j].type == 0) ? S->rels[j].b : S->rels[j].c;
            if ((a2 >= a1 && b2 >= b1 && c2 <= c1) ||
                (a2 <= a1 && b2 <= b1 && c2 >= c1)) {
                Lit pair[2] = { mk_lit(i, 1), mk_lit(j, 1) };
                add_clause(S, pair, 2, 0, 2);
            }
        }
    }
    S->orig_nclauses = S->nclauses;
}

static void free_solver(Solver *S) {
    free(S->clauses);
    free(S->lit_pool);
    for (int l = 0; l < 2 * S->nvars; l++) free(S->watches[l]);
}

static int solve_cdclt(Solver *S) {
    for (int cid = 0; cid < S->orig_nclauses; cid++) {
        if (S->clauses[cid].len == 0) return 0;
    }

    uint64_t luby_idx = 0;
    uint64_t next_restart = 100 * luby(luby_idx);
    int next_reduce = 8000;

    while (1) {
        if (S->stop_flag && atomic_load_explicit(S->stop_flag, memory_order_relaxed)) return 0;

        int confl = propagate(S);
        if (confl == -1) {
            int did_prop = 0;
            confl = check_theory(S, &did_prop);
            if (confl == -1 && did_prop) continue;
        }

        if (confl != -1) {
            S->conflicts++;
            int max_lvl = 0;
            {
                Clause *ccl = &S->clauses[confl];
                Lit *clits = S->lit_pool + ccl->off;
                for (int i = 0; i < ccl->len; i++) {
                    int lv = S->level[lit_var(clits[i])];
                    if (lv > max_lvl) max_lvl = lv;
                }
            }
            if (max_lvl == 0) return 0;
            if (max_lvl < S->dec_level) backtrack(S, max_lvl);

            Lit learnt[MAX_VARS];
            int llen = 0, bt_level = 0, lbd = 0;
            analyze(S, confl, learnt, &llen, &bt_level, &lbd);
            backtrack(S, bt_level);
            if (llen == 1) {
                if (!enqueue(S, learnt[0], -1)) return 0;
            } else {
                int lcid = add_clause(S, learnt, llen, 1, lbd);
                enqueue(S, learnt[0], lcid);
            }
            if (S->n_learned_active >= next_reduce) {
                reduce_db(S);
                next_reduce = S->n_learned_active + 6000;
            }
            if (S->conflicts >= next_restart) {
                luby_idx++;
                next_restart = S->conflicts + 100 * luby(luby_idx);
                backtrack(S, 0);
            }
        } else {
            Lit dec;
            if (!pick_decision(S, &dec)) {
                S->sat = 1;
                if (S->stop_flag) atomic_store_explicit(S->stop_flag, 1, memory_order_relaxed);
                return 1;
            }
            S->trail_lim[S->dec_level] = S->trail_len;
            S->dec_level++;
            enqueue(S, dec, -1);
        }
    }
}

static void *cdclt_thread(void *arg) {
    Solver *S = (Solver *)arg;
    double t0 = now_sec();
    solve_cdclt(S);
    S->wall_secs = now_sec() - t0;
    if (S->verbose) {
        fprintf(stderr, "    [n=%d, q=%d/%d] %s (confl=%llu, farkas=%llu, %.2fs)\n",
                S->m + 1, S->q, S->m / 2, S->sat ? "SAT" : "UNSAT",
                (unsigned long long)S->conflicts, (unsigned long long)S->th_farkas,
                S->wall_secs);
        fflush(stderr);
    }
    return NULL;
}

/* F*(m) >= k を全符号パターン q=0..m/2 で並列証明。UNSAT なら 1、反例ありなら 0。 */
static int prove_fstar_ge(int m, int k, int verbose,
                          uint64_t *out_confl, uint64_t *out_farkas, double *out_secs) {
    int nq = m / 2 + 1;
    Solver *solvers = (Solver *)calloc((size_t)nq, sizeof(Solver));
    pthread_t threads[MAX_M];
    _Atomic int stop_flag = 0;
    double t0 = now_sec();

    for (int q = 0; q < nq; q++) {
        init_solver(&solvers[q], m, q, k, &stop_flag);
        solvers[q].verbose = verbose;
        pthread_create(&threads[q], NULL, cdclt_thread, &solvers[q]);
    }

    int any_sat = 0;
    uint64_t tot_confl = 0, tot_farkas = 0;
    for (int q = 0; q < nq; q++) {
        pthread_join(threads[q], NULL);
        if (solvers[q].sat) any_sat = 1;
        tot_confl += solvers[q].conflicts;
        tot_farkas += solvers[q].th_farkas;
        free_solver(&solvers[q]);
    }
    free(solvers);

    if (out_confl) *out_confl = tot_confl;
    if (out_farkas) *out_farkas = tot_farkas;
    if (out_secs) *out_secs = now_sec() - t0;
    return !any_sat;
}

/* ==================== メイン処理 ==================== */

static const char *estimate_time_note(int n) {
    if (n == 14) return "見込み: 約数分 (マルチスレッド並列, 全7符号パターン)";
    if (n == 16) return "見込み: 数十〜百時間以上 (n=14 の約数百倍)";
    if (n == 17) return "見込み: a(16)=7 が確定すれば単調性より即 7 (単独証明は百時間超)";
    if (n == 19) return "見込み: 数百〜数千時間以上";
    if (n == 20) return "見込み: 数千時間以上";
    return "見込み: 現実的時間での自力証明は極めて困難 (指数的増大)";
}

static void format_block_desc(const int *seq, int len, char *buf, size_t bufsz) {
    if (len == 0) {
        snprintf(buf, bufsz, "{0}");
        return;
    }
    size_t pos = (size_t)snprintf(buf, bufsz, "{0}");
    for (int i = 0; i < len && pos + 8 < bufsz; i++) {
        pos += (size_t)snprintf(buf + pos, bufsz - pos, "+%s", g_blocks[seq[i]].name);
    }
}

int main(int argc, char **argv) {
    int max_n = 21;
    int fast_mode = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--fast") == 0) {
            fast_mode = 1;
        } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            printf("Usage: %s [--fast] [max_n]\n"
                   "  --fast : 重い n=14 (約数分) の自力証明をスキップし不等式のみ表示\n"
                   "  max_n  : 計算上限 (デフォルト 21)\n", argv[0]);
            return 0;
        } else {
            int v = atoi(argv[i]);
            if (v >= 1 && v <= 100) max_n = v;
        }
    }

    /* まず上界用の基本ブロックを独立全探索で厳密検算 */
    verify_all_blocks();

    printf("=========================================================================\n");
    printf(" OEIS A403580 (Erdős Problem 792): a(n) 厳密値および既知不等式\n");
    printf("   ・n <= 13: 自前 CDCL(T) (__int128 Farkas 証明書) で完全自力証明\n");
    printf("   ・n = 14 : %s\n",
           fast_mode ? "--fast 指定のため自力証明スキップ (不等式＋見込み表示)"
                     : "自前 CDCL(T) で完全自力証明 (見込み: 約数分)");
    printf("   ・n = 15, 18, 21: Bourgain (1997) 下界 + 検算済み上界構成で即確定\n");
    printf("   ・その他未確定 n : 確定している不等式 + 自力証明の処理時間見込み\n");
    printf("=========================================================================\n\n");

    int *lb = (int *)calloc((size_t)(max_n + 2), sizeof(int));
    int *ub = (int *)calloc((size_t)(max_n + 2), sizeof(int));
    char **method = (char **)calloc((size_t)(max_n + 2), sizeof(char *));
    char **wit_desc = (char **)calloc((size_t)(max_n + 2), sizeof(char *));

    /* まず全 n について上界と Bourgain 下界を計算 */
    for (int n = 1; n <= max_n; n++) {
        int seq[64], seq_len = 0;
        ub[n] = compute_block_ub(n - 1, seq, &seq_len);
        verify_explicit_union_witness(n, seq, seq_len, ub[n]);

        wit_desc[n] = (char *)malloc(128);
        format_block_desc(seq, seq_len, wit_desc[n], 128);
        method[n] = (char *)malloc(256);

        int b_lb = bourgain_lb_a(n);
        lb[n] = (n == 1) ? 0 : (lb[n - 1] > b_lb ? lb[n - 1] : b_lb);
    }

    /* ステップ 1: n <= 13 の自前 CDCL(T) 下界証明 (ジャンプ点 n = 4, 6, 9, 12) */
    int self_lb = 0;
    for (int n = 1; n <= max_n; n++) {
        if (n == 1) {
            snprintf(method[n], 256, "自明 (S={0})");
            continue;
        }
        if (n <= 13) {
            if (ub[n] > self_lb) {
                uint64_t confl = 0, farkas = 0;
                double secs = 0.0;
                int ok = prove_fstar_ge(n - 1, self_lb + 1, 0, &confl, &farkas, &secs);
                if (ok) {
                    self_lb++;
                    if (self_lb > lb[n]) lb[n] = self_lb;
                    snprintf(method[n], 256, "自力 CDCL(T) 証明 (confl=%llu, %.3fs)",
                             (unsigned long long)confl, secs);
                } else {
                    snprintf(method[n], 256, "単調性 + 上界検算");
                }
            } else {
                snprintf(method[n], 256, "単調性 + 上界検算");
            }
            if (self_lb > lb[n]) lb[n] = self_lb;
        } else if (n == 14) {
            if (!fast_mode) {
                fprintf(stderr, "[*] n = 14 (a(14) = F*(13) >= 6) の自力 CDCL(T) 証明を開始します...\n");
                fprintf(stderr, "    %s\n", estimate_time_note(14));
                fflush(stderr);
                uint64_t confl = 0, farkas = 0;
                double secs = 0.0;
                int ok = prove_fstar_ge(13, 6, 1, &confl, &farkas, &secs);
                if (ok) {
                    lb[14] = 6;
                    snprintf(method[14], 256,
                             "自力 CDCL(T) 証明 (confl=%llu, Farkas=%llu, %.1fs)",
                             (unsigned long long)confl, (unsigned long long)farkas, secs);
                } else {
                    snprintf(method[14], 256, "反例発見 (想定外)");
                }
            } else {
                snprintf(method[14], 256, "未実行 (--fast) / %s", estimate_time_note(14));
            }
        } else {
            /* 単調性を伝播 */
            if (lb[n - 1] > lb[n]) lb[n] = lb[n - 1];
            if (lb[n] == ub[n]) {
                if (n == 15 && lb[14] == 6) {
                    snprintf(method[n], 256, "単調性 (および Bourgain 下界) + 直和上界で確定");
                } else {
                    snprintf(method[n], 256, "Bourgain (1997) 下界 + 直和上界で即確定");
                }
            } else {
                snprintf(method[n], 256, "未確定 / %s", estimate_time_note(n));
            }
        }
    }

    /* 結果一覧表の出力 */
    printf(" n | 結果 / 既知不等式  | 上界構成 (検算済)    | 根拠 / 処理時間見込み\n");
    printf("---+--------------------+----------------------+------------------------------------------------\n");
    for (int n = 1; n <= max_n; n++) {
        char res[32];
        if (lb[n] == ub[n]) {
            snprintf(res, sizeof(res), "a(%2d) = %d", n, lb[n]);
        } else {
            snprintf(res, sizeof(res), "%d <= a(%2d) <= %d", lb[n], n, ub[n]);
        }
        printf("%2d | %-18s | %-20s | %s\n", n, res, wit_desc[n], method[n]);
    }

    printf("\n確定した値の一覧 (A403580): ");
    int first = 1;
    for (int n = 1; n <= max_n; n++) {
        if (lb[n] == ub[n]) {
            printf("%sa(%d)=%d", first ? "" : ", ", n, lb[n]);
            first = 0;
        }
    }
    printf("\n");

    for (int n = 1; n <= max_n; n++) {
        free(method[n]);
        free(wit_desc[n]);
    }
    free(lb);
    free(ub);
    free(method);
    free(wit_desc);
    return 0;
}
