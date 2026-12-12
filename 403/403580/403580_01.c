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
 * 計算・検証方針:
 *   - 上界:
 *       独立の全探索関数 exact_alpha_set で実行時に厳密検算した基本ブロック
 *       (A1, A2, A4, A7, A10) の直和構成により上界を計算する。
 *       ・n <= 21: 具体的な n 元整数集合 A_n を組み立てて exact_alpha_set で直接検算。
 *       ・n >= 22: 検算済み基本ブロックの直和不等式 alpha(S1 ⊔ S2) <= alpha(S1) + alpha(S2)
 *                  による構成的上界 (全体集合の直接全探索は未実行)。
 *   - 下界:
 *       (1) n <= 14 のジャンプ点 (n = 2, 4, 6, 9, 12, 14):
 *           自前 CDCL(T) ソルバ (全符号パターン並列 + 1-UIP + 単調性伝播 +
 *           オーバーフロー検査付き __int128 厳密 Farkas 証明書 / 線形含意証明書)
 *           により、外部定理を使わずに下界の証明を試みる。
 *           全符号パターンで矛盾を導出できた場合に限り、その下界を採用する。
 *           また、反例 (SAT) を返す場合は具体的な整数集合を構成し、exact_alpha_set で
 *           独立検算できた場合のみ反例確定とする。
 *       (2) 理論下界 (符号付き非零整数全体 Z\{0} に対する拡張版 Bourgain 下界):
 *           F*(m) >= ceil((m + 2) / 3) (m >= 3)、すなわち
 *           a(n) >= ceil((n + 1) / 3) (n >= 4)。
 *           Bourgain (1997), Israel J. Math. 97, 71-92 は正整数に対してこれを示し、
 *           絶対値をとって重複度高々 2 の正整数多重集合とみなすことで、円周区間 (1/3, 2/3)
 *           と余弦多項式による証明 (Shakan, arXiv:2207.14210, Sections 2-4 の多重集合版)
 *           が符号付き非零整数全体へ拡張される。これにより n = 15 (6), n = 18 (7),
 *           n = 21 (8) が確定する。
 *           (なお n = 15 は n = 14 の自力証明 a(14) = 6 の単調性からも確定する。)
 *
 * コンパイル:
 *   cc -std=c11 -Wall -Wextra -O3 -pthread 403580_01.c -lm -o 403580_01
 *
 * 実行例:
 *   ./403580_01            # デフォルト: n = 1..21 (n = 14 の自力証明を含む)
 *   ./403580_01 --fast     # 重い n = 14 の自力証明をスキップして即座に実行
 *   ./403580_01 --fast 25  # n = 1..25 まで出力
 */

#include <errno.h>
#include <limits.h>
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

/* ==================== オーバーフロー検査付き __int128 演算 ==================== */

static const __int128 I128_MAX = (const __int128)((~(unsigned __int128)0) >> 1);
static const __int128 I128_MIN = -((const __int128)((~(unsigned __int128)0) >> 1)) - 1;

static inline int i128_abs_checked(__int128 x, __int128 *out) {
    if (x == I128_MIN) return 0;
    *out = (x < 0) ? -x : x;
    return 1;
}

static inline int i128_neg_checked(__int128 x, __int128 *out) {
    if (x == I128_MIN) return 0;
    *out = -x;
    return 1;
}

static inline int i128_add_checked(__int128 a, __int128 b, __int128 *out) {
    if ((b > 0 && a > I128_MAX - b) || (b < 0 && a < I128_MIN - b)) return 0;
    *out = a + b;
    return 1;
}

static inline int i128_sub_checked(__int128 a, __int128 b, __int128 *out) {
    if ((b < 0 && a > I128_MAX + b) || (b > 0 && a < I128_MIN + b)) return 0;
    *out = a - b;
    return 1;
}

static inline int i128_mul_checked(__int128 a, __int128 b, __int128 *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return 1;
    }
    if (a == I128_MIN || b == I128_MIN) {
        if (a == 1) { *out = b; return 1; }
        if (b == 1) { *out = a; return 1; }
        return 0;
    }
    __int128 aa = (a < 0) ? -a : a;
    __int128 bb = (b < 0) ? -b : b;
    if (aa > I128_MAX / bb) return 0;
    *out = a * b;
    return 1;
}

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int i128_gcd_checked(__int128 a, __int128 b, __int128 *out) {
    __int128 aa, bb;
    if (!i128_abs_checked(a, &aa) || !i128_abs_checked(b, &bb)) return 0;
    if (aa <= UINT64_MAX && bb <= UINT64_MAX) {
        *out = (__int128)u64_gcd((uint64_t)aa, (uint64_t)bb);
        return 1;
    }
    while (bb != 0) {
        __int128 t = aa % bb;
        aa = bb;
        bb = t;
    }
    *out = aa;
    return 1;
}

/* 計時に失敗した場合は -1.0 を返す。証明の判定には時刻を使わない。 */
static double now_sec(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return -1.0;
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double elapsed_since(double start_sec) {
    if (start_sec < 0.0) return -1.0;
    double end_sec = now_sec();
    return end_sec < start_sec ? -1.0 : end_sec - start_sec;
}

static void format_elapsed(char *buf, size_t size, double secs, int precision) {
    if (secs < 0.0) {
        snprintf(buf, size, "計時不能");
    } else {
        snprintf(buf, size, "%.*fs", precision, secs);
    }
}

/* ==================== 独立の厳密 alpha(A) 検算器 (n <= 32) ==================== */

typedef struct {
    int n;
    uint32_t pair_forbid[MAX_VERIFY_N];
    uint32_t triple_forbid[MAX_VERIFY_N][MAX_VERIFY_N];
    int best_size;
} AlphaVerifier;

/* idx..31 ビットが 1 のマスク (unsigned-shift-base 回避のため ~((1u<<idx)-1u) を使用) */
static inline uint32_t mask_from_bit(int idx) {
    return ~((1u << idx) - 1u);
}

static void verify_dfs(AlphaVerifier *V, int idx, int cur,
                       uint32_t chosen, uint32_t allowed) {
    if (cur > V->best_size) V->best_size = cur;
    if (idx >= V->n) return;

    uint32_t rem = allowed & mask_from_bit(idx);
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

/* 失敗時 (範囲外または重複要素) は -1 を返す (assert に依存しない) */
static int exact_alpha_set(const long long *a, int n) {
    if (n < 0 || n > MAX_VERIFY_N) return -1;
    if (n == 0) return 0;

    AlphaVerifier V;
    memset(&V, 0, sizeof(V));
    V.n = n;
    uint32_t allowed = (n == 32) ? ~0u : ((1u << n) - 1u);

    for (int i = 0; i < n; i++) {
        if (a[i] == 0) allowed &= ~(1u << i);
        for (int j = i + 1; j < n; j++) {
            if (a[i] == a[j]) return -1;
        }
    }
    for (int i = 0; i < n; i++) {
        __int128 ai2 = 2 * (__int128)a[i];
        for (int j = 0; j < n; j++) {
            if (i != j && (ai2 == (__int128)a[j] || 2 * (__int128)a[j] == (__int128)a[i])) {
                V.pair_forbid[i] |= (1u << j);
            }
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            __int128 sum_ij = (__int128)a[i] + (__int128)a[j];
            for (int k = 0; k < n; k++) {
                if (k == i || k == j) continue;
                if (sum_ij == (__int128)a[k] ||
                    (__int128)a[i] + (__int128)a[k] == (__int128)a[j] ||
                    (__int128)a[j] + (__int128)a[k] == (__int128)a[i]) {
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

/* 全基本ブロックを独立全探索で検算。失敗時は 0 を返す */
static int verify_all_blocks(void) {
    for (int i = 0; i < 5; i++) {
        int a = exact_alpha_set(g_blocks[i].elems, g_blocks[i].size);
        if (a != g_blocks[i].alpha) {
            fprintf(stderr, "内部エラー: 基本ブロック %s の検算に失敗 (got=%d, expected=%d)\n",
                    g_blocks[i].name, a, g_blocks[i].alpha);
            return 0;
        }
    }
    return 1;
}

/* m = n - 1 個の非零要素に対する最良直和上界とブロック分解を計算。失敗時は -1 */
static int compute_block_ub(int m, int *block_seq, int max_seq, int *seq_len) {
    int *dp = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int *prev = (int *)malloc((size_t)(m + 1) * sizeof(int));
    if (!dp || !prev) {
        free(dp);
        free(prev);
        return -1;
    }
    dp[0] = 0;
    prev[0] = -1;
    for (int s = 1; s <= m; s++) {
        dp[s] = INT_MAX / 2;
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
        if (prev[cur] < 0 || len >= max_seq) {
            free(dp);
            free(prev);
            return -1;
        }
        block_seq[len++] = prev[cur];
    }
    *seq_len = len;
    free(dp);
    free(prev);
    return ans;
}

/* n <= 21 では実際に整数集合 A_n (0 を含む) を構成し、exact_alpha_set で直接検算する。
 * 1: 直接検算 OK、0: 範囲外 (n > 21 のため未直接検算)、-1: 検算不一致/エラー */
static int verify_explicit_union_witness(int n, const int *block_seq, int seq_len, int expected_ub) {
    if (n > 21) return 0;
    long long setA[MAX_VERIFY_N];
    int idx = 0;
    setA[idx++] = 0;
    __int128 scale = 1;
    for (int i = 0; i < seq_len; i++) {
        const Block *B = &g_blocks[block_seq[i]];
        for (int j = 0; j < B->size; j++) {
            __int128 val;
            if (!i128_mul_checked((__int128)B->elems[j], scale, &val) ||
                val > LLONG_MAX || val < LLONG_MIN || idx >= MAX_VERIFY_N) {
                return -1;
            }
            setA[idx++] = (long long)val;
        }
        if (i + 1 < seq_len) {
            if (!i128_mul_checked(scale, 100, &scale)) return -1;
        }
    }
    if (idx != n) return -1;
    int actual = exact_alpha_set(setA, n);
    if (actual != expected_ub) {
        fprintf(stderr, "内部エラー: n=%d の上界集合直接検算に失敗 (got=%d, expected=%d)\n",
                n, actual, expected_ub);
        return -1;
    }
    return 1;
}

/* 符号付き拡張版 Bourgain 下界:
 *   Bourgain (1997), Israel J. Math. 97, 71-92 の正整数版下界を、
 *   絶対値による重複度高々 2 の多重集合版 (Shakan, arXiv:2207.14210, Sections 2-4 の拡張)
 *   として符号付き非零整数全体 Z\{0} へ拡張したもの:
 *     F*(m) >= ceil((m + 2) / 3) (m >= 3)  =>  a(n) >= ceil((n + 1) / 3) (n >= 4)。
 *   なお n = 1 では a(1) = 0、n = 2, 3 では Alon & Kleitman (1990) より a(n) >= ceil(n / 3) = 1 (n >= 2)。 */
static int signed_bourgain_lb_a(int n) {
    if (n <= 1) return 0;
    if (n <= 3) return 1;
    return (n + 3) / 3;
}

/* ==================== 厳密 __int128 Farkas 証明書付き CDCL(T) ソルバ ==================== */

typedef enum {
    W_NOT_STARTED    = 0,
    W_UNSAT          = 1, /* 探索を完走しレベル 0 矛盾を導出 */
    W_SAT_VERIFIED   = 2, /* 具体的な整数反例を構成し exact_alpha_set < k を独立検算済み */
    W_SAT_UNVERIFIED = 3, /* 全節充足だが具体整数反例の抽出・検算に失敗 (未確定) */
    W_ABORTED        = 4, /* 他スレッドからの停止要求による中断 */
    W_ERROR          = 5  /* メモリ確保失敗・算術オーバーフロー・内部エラー */
} WorkerStatus;

typedef enum {
    PROOF_UNSAT_VERIFIED = 0,
    PROOF_SAT_VERIFIED   = 1,
    PROOF_INCONCLUSIVE   = 2,
    PROOF_ERROR          = 3
} ProofStatus;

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
    int err;
    WorkerStatus status;
    long long witness[MAX_M];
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

static int watch_add(Solver *S, Lit l, int cid) {
    if (S->w_len[l] == S->w_cap[l]) {
        if (S->w_cap[l] > INT_MAX / 2) { S->err = 1; return 0; }
        int nc = S->w_cap[l] ? S->w_cap[l] * 2 : 16;
        int *nw = (int *)realloc(S->watches[l], (size_t)nc * sizeof(int));
        if (!nw) { S->err = 1; return 0; }
        S->watches[l] = nw;
        S->w_cap[l] = nc;
    }
    S->watches[l][S->w_len[l]++] = cid;
    return 1;
}

/* 失敗時 (メモリ不足) は -1 を返す */
static int add_clause(Solver *S, const Lit *lits, int len, int is_learned, int lbd) {
    if (S->err) return -1;
    if (S->nclauses >= S->cap_clauses) {
        if (S->cap_clauses > INT_MAX / 2) { S->err = 1; return -1; }
        int nc = S->cap_clauses * 2;
        Clause *ncl = (Clause *)realloc(S->clauses, (size_t)nc * sizeof(Clause));
        if (!ncl) { S->err = 1; return -1; }
        S->clauses = ncl;
        S->cap_clauses = nc;
    }
    if (S->pool_len > INT_MAX - len) { S->err = 1; return -1; }
    if (S->pool_len + len >= S->cap_pool) {
        if ((S->cap_pool + len) > INT_MAX / 2) { S->err = 1; return -1; }
        int np = (S->cap_pool + len) * 2;
        Lit *nl = (Lit *)realloc(S->lit_pool, (size_t)np * sizeof(Lit));
        if (!nl) { S->err = 1; return -1; }
        S->lit_pool = nl;
        S->cap_pool = np;
    }
    int cid = S->nclauses;
    int off = S->pool_len;
    if (len > 0) memcpy(S->lit_pool + off, lits, (size_t)len * sizeof(Lit));
    S->clauses[cid].off = off;
    S->clauses[cid].len = len;
    S->clauses[cid].lbd = lbd;
    S->clauses[cid].is_learned = (uint8_t)is_learned;
    S->clauses[cid].deleted = 0;

    if (len >= 2) {
        if (!watch_add(S, lit_not(lits[0]), cid)) return -1;
        if (!watch_add(S, lit_not(lits[1]), cid)) {
            S->w_len[lit_not(lits[0])]--;
            return -1;
        }
    }
    S->nclauses++;
    S->pool_len += len;
    if (is_learned) S->n_learned_active++;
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
    if (!locked) { S->err = 1; return; }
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
                    if (!watch_add(S, lit_not(lits[1]), cid)) {
                        /* 元に戻して安全にエラー終了 */
                        lits[k] = lits[1]; lits[1] = tmp;
                        while (i < n) ws[j++] = ws[i++];
                        S->w_len[p] = j;
                        return -1;
                    }
                    ws = S->watches[p]; /* watch_add が同リストを再確保した可能性に備える */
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

/* オーバーフロー検査付き __int128 線形結合ソルバ */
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
        __int128 best_abs = 0;
        for (int row = piv_row; row < m; row++) {
            if (A[row][col] != 0) {
                __int128 ab;
                if (!i128_abs_checked(A[row][col], &ab)) return 0;
                if (p == -1 || ab < best_abs) { p = row; best_abs = ab; }
            }
        }
        if (p == -1) return 0;
        if (p != piv_row) {
            for (int k = col; k <= r; k++) {
                __int128 t = A[piv_row][k]; A[piv_row][k] = A[p][k]; A[p][k] = t;
            }
        }
        __int128 piv = A[piv_row][col];
        for (int row = 0; row < m; row++) {
            if (row == piv_row || A[row][col] == 0) continue;
            __int128 f = A[row][col], g;
            if (!i128_gcd_checked(piv, f, &g) || g == 0) return 0;
            __int128 pm = piv / g, fm = f / g, rg = 0;
            for (int k = 0; k <= r; k++) {
                __int128 t1, t2, diff;
                if (!i128_mul_checked(A[row][k], pm, &t1) ||
                    !i128_mul_checked(A[piv_row][k], fm, &t2) ||
                    !i128_sub_checked(t1, t2, &diff)) {
                    return 0;
                }
                A[row][k] = diff;
                if (rg != 1 && diff != 0) {
                    if (!i128_gcd_checked(rg, diff, &rg)) return 0;
                }
            }
            if (rg > 1) for (int k = 0; k <= r; k++) A[row][k] /= rg;
        }
        piv_row++;
    }
    for (int row = r; row < m; row++) if (A[row][r] != 0) return 0;

    __int128 L = 1;
    for (int i = 0; i < r; i++) {
        __int128 diag, g;
        if (!i128_abs_checked(A[i][i], &diag) || diag == 0) return 0;
        if (!i128_gcd_checked(L, diag, &g) || g == 0) return 0;
        if (!i128_mul_checked(L / g, diag, &L)) return 0;
    }
    for (int i = 0; i < r; i++) {
        __int128 diag = A[i][i], ad, rv = A[i][r], sv, prod;
        if (!i128_abs_checked(diag, &ad) || ad == 0) return 0;
        if (diag < 0) {
            if (!i128_neg_checked(rv, &sv)) return 0;
        } else {
            sv = rv;
        }
        if (!i128_mul_checked(L / ad, sv, &prod)) return 0;
        out_lam[i] = prod;
    }
    __int128 g = L;
    for (int i = 0; i < r; i++) {
        if (!i128_gcd_checked(g, out_lam[i], &g)) return 0;
    }
    if (g > 1) {
        L /= g;
        for (int i = 0; i < r; i++) out_lam[i] /= g;
    }

    /* オーバーフロー検査付きの独立検算 */
    for (int c = 0; c < m; c++) {
        __int128 s = 0, target;
        for (int i = 0; i < r; i++) {
            __int128 term;
            if (!i128_mul_checked(out_lam[i], (__int128)E[i][c], &term) ||
                !i128_add_checked(s, term, &s)) return 0;
        }
        if (!i128_mul_checked(L, rhs[c], &target)) return 0;
        if (s != target) return 0;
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
        for (int j = 0; j < m; j++) {
            __int128 term;
            if (!i128_mul_checked(y[j], (__int128)S->M0[j][c], &term) ||
                !i128_add_checked(s, term, &s)) return -1;
        }
        if (!i128_neg_checked(s, &neg_w[c])) return -1;
    }
    __int128 L = 1, lam[MAX_M];
    if (!solve_exact_comb(m, r, E_basis, neg_w, &L, lam)) return -1;

    __int128 sum_y = 0;
    for (int j = 0; j < m; j++) {
        if (y[j] < 0) return -1;
        if (!i128_add_checked(sum_y, y[j], &sum_y)) return -1;
    }
    if (sum_y <= 0 || L <= 0) return -1;

    /* 最終の独立厳密検算: L * (y^T M0) + sum(lam_i * e_i) == 0 */
    for (int c = 0; c < m; c++) {
        __int128 tot = 0;
        for (int j = 0; j < m; j++) {
            __int128 ly, term;
            if (!i128_mul_checked(L, y[j], &ly) ||
                !i128_mul_checked(ly, (__int128)S->M0[j][c], &term) ||
                !i128_add_checked(tot, term, &tot)) return -1;
        }
        for (int i = 0; i < r; i++) {
            __int128 term;
            if (!i128_mul_checked(lam[i], (__int128)E_basis[i][c], &term) ||
                !i128_add_checked(tot, term, &tot)) return -1;
        }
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
            __int128 nval, g;
            if (!i128_neg_checked(M[neg][0], &nval) ||
                !i128_gcd_checked(M[pos][0], nval, &g) || g == 0) return 0;
            out_y[pos] = nval / g;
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
                if (leave == -1 || ratio < min_ratio - 1e-12 ||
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
        __int128 best_abs = 0;
        for (int r = rank; r < R; r++) {
            if (A[r][c] != 0) {
                __int128 ab;
                if (!i128_abs_checked(A[r][c], &ab)) return 0;
                if (p == -1 || ab < best_abs) { p = r; best_abs = ab; }
            }
        }
        if (p == -1) continue;
        if (p != rank) {
            for (int k = c; k <= C; k++) { __int128 t = A[rank][k]; A[rank][k] = A[p][k]; A[p][k] = t; }
        }
        __int128 piv = A[rank][c];
        for (int r = 0; r < R; r++) {
            if (r == rank || A[r][c] == 0) continue;
            __int128 f = A[r][c], g;
            if (!i128_gcd_checked(piv, f, &g) || g == 0) return 0;
            __int128 pm = piv / g, fm = f / g, rg = 0;
            for (int k = 0; k <= C; k++) {
                __int128 t1, t2, diff;
                if (!i128_mul_checked(A[r][k], pm, &t1) ||
                    !i128_mul_checked(A[rank][k], fm, &t2) ||
                    !i128_sub_checked(t1, t2, &diff)) return 0;
                A[r][k] = diff;
                if (rg != 1 && diff != 0) {
                    if (!i128_gcd_checked(rg, diff, &rg)) return 0;
                }
            }
            if (rg > 1) for (int k = 0; k <= C; k++) A[r][k] /= rg;
        }
        piv_col[rank++] = c;
    }
    if (rank != C) return 0;
    for (int r = rank; r < R; r++) if (A[r][C] != 0) return 0;

    __int128 L = 1;
    for (int r = 0; r < C; r++) {
        __int128 diag, g;
        if (!i128_abs_checked(A[r][piv_col[r]], &diag) || diag == 0) return 0;
        if (!i128_gcd_checked(L, diag, &g) || g == 0) return 0;
        if (!i128_mul_checked(L / g, diag, &L)) return 0;
    }

    __int128 sum_y = 0, gy = 0;
    for (int r = 0; r < C; r++) {
        __int128 diag = A[r][piv_col[r]], ad, rhs = A[r][C], srhs, yi;
        if (!i128_abs_checked(diag, &ad) || ad == 0) return 0;
        if (diag < 0) {
            if (!i128_neg_checked(rhs, &srhs)) return 0;
        } else {
            srhs = rhs;
        }
        if (!i128_mul_checked(L / ad, srhs, &yi) || yi < 0) return 0;
        out_y[b_rows[piv_col[r]]] = yi;
        if (!i128_add_checked(sum_y, yi, &sum_y) || !i128_gcd_checked(gy, yi, &gy)) return 0;
    }
    if (sum_y <= 0) return 0;
    if (gy > 1) for (int i = 0; i < m; i++) out_y[i] /= gy;

    for (int j = 0; j < d; j++) {
        __int128 dot = 0;
        for (int i = 0; i < m; i++) {
            __int128 term;
            if (!i128_mul_checked(out_y[i], M[i][j], &term) ||
                !i128_add_checked(dot, term, &dot)) return 0;
        }
        if (dot != 0) return 0;
    }
    return 1;
}

/* 現在の TRUE 変数集合 E の零空間 V (m x d) をオーバーフロー検査付きで構築。
 * 返り値: 1=成功, 0=次元が 0 に到達 (basis_vars[0..r-1] で矛盾), -1=算術オーバーフロー */
static int build_nullspace(const Solver *S, __int128 V[MAX_M][MAX_M], int *out_d,
                           int basis_vars[MAX_M], int8_t E_basis[MAX_M][MAX_M], int *out_r) {
    int m = S->m, d = m, r = 0;
    memset(V, 0, sizeof(__int128) * MAX_M * MAX_M);
    for (int i = 0; i < m; i++) V[i][i] = 1;

    for (int ti = 0; ti < S->trail_len; ti++) {
        int v = S->trail[ti];
        if (S->val[v] != 1) continue;

        __int128 coeff[MAX_M];
        int p = -1;
        __int128 best_abs = 0;
        const Rel *rel = &S->rels[v];
        for (int j = 0; j < d; j++) {
            __int128 cval;
            if (rel->type == 0) {
                __int128 t2;
                if (!i128_mul_checked(2, V[rel->a][j], &t2) ||
                    !i128_sub_checked(t2, V[rel->b][j], &cval)) return -1;
            } else {
                __int128 s;
                if (!i128_add_checked(V[rel->a][j], V[rel->b][j], &s) ||
                    !i128_sub_checked(s, V[rel->c][j], &cval)) return -1;
            }
            coeff[j] = cval;
            if (cval != 0) {
                __int128 ab;
                if (!i128_abs_checked(cval, &ab)) return -1;
                if (p == -1 || ab < best_abs) { p = j; best_abs = ab; }
            }
        }
        if (p == -1) continue;

        basis_vars[r] = v;
        memcpy(E_basis[r], rel->row, (size_t)m);
        r++;

        if (d == 1) {
            *out_d = 0;
            *out_r = r;
            return 0;
        }

        __int128 cg = 0;
        for (int j = 0; j < d; j++) {
            if (coeff[j] != 0) {
                if (!i128_gcd_checked(cg, coeff[j], &cg)) return -1;
                if (cg == 1) break;
            }
        }
        if (cg > 1) for (int j = 0; j < d; j++) coeff[j] /= cg;

        __int128 cp = coeff[p];
        int new_d = d - 1;
        __int128 tmpV[MAX_M][MAX_M], all_g = 0;
        for (int i = 0; i < m; i++) {
            __int128 vip = V[i][p];
            int col = 0;
            for (int j = 0; j < d; j++) {
                if (j == p) continue;
                __int128 t1, t2, val;
                if (!i128_mul_checked(cp, V[i][j], &t1) ||
                    !i128_mul_checked(coeff[j], vip, &t2) ||
                    !i128_sub_checked(t1, t2, &val)) return -1;
                tmpV[i][col++] = val;
                if (all_g != 1 && val != 0) {
                    if (!i128_gcd_checked(all_g, val, &all_g)) return -1;
                }
            }
        }
        d = new_d;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < d; j++)
                V[i][j] = (all_g > 1) ? (tmpV[i][j] / all_g) : tmpV[i][j];
    }

    *out_d = d;
    *out_r = r;
    return 1;
}

/* 具体的な整数反例 x ∈ (Z\{0})^m を構成し、順序条件と exact_alpha_set(x, m) < k を独立検算する */
static int verify_and_store_witness_from_u(Solver *S, const __int128 V[MAX_M][MAX_M], int d,
                                           const __int128 u[MAX_M]) {
    int m = S->m, q = S->q;
    if (m <= 0 || m > MAX_M || q < 0 || q > m || d <= 0 || d > m) return 0;
    __int128 x[MAX_M] = {0}, g = 0;
    for (int i = 0; i < m; i++) {
        __int128 s = 0;
        for (int j = 0; j < d; j++) {
            __int128 term;
            if (!i128_mul_checked(V[i][j], u[j], &term) ||
                !i128_add_checked(s, term, &s)) return 0;
        }
        x[i] = s;
        if (!i128_gcd_checked(g, s, &g)) return 0;
    }
    if (g > 1) for (int i = 0; i < m; i++) x[i] /= g;

    /* 順序条件 x_0 < ... < x_{q-1} < 0 < x_q < ... < x_{m-1} を厳密確認 */
    for (int i = 0; i < q - 1; i++) if (!(x[i] < x[i + 1])) return 0;
    if (q > 0 && !(x[q - 1] < 0)) return 0;
    if (q < m && !(x[q] > 0)) return 0;
    for (int i = q + 1; i < m; i++) if (!(x[i - 1] < x[i])) return 0;

    long long xll[MAX_M];
    for (int i = 0; i < m; i++) {
        if (x[i] > LLONG_MAX || x[i] < LLONG_MIN || x[i] == 0) return 0;
        xll[i] = (long long)x[i];
    }
    int alpha = exact_alpha_set(xll, m);
    if (alpha < 0 || alpha >= S->k) return 0;

    memcpy(S->witness, xll, (size_t)m * sizeof(long long));
    return 1;
}

static int extract_verified_witness(Solver *S) {
    int m = S->m;
    if (m <= 0 || m > MAX_M) return 0;
    __int128 V[MAX_M][MAX_M];
    int d = 0, r = 0, basis_vars[MAX_M];
    int8_t E_basis[MAX_M][MAX_M];

    int ns = build_nullspace(S, V, &d, basis_vars, E_basis, &r);
    if (ns != 1 || d <= 0) return 0;

    __int128 M[MAX_M][MAX_M];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < d; j++) {
            __int128 s = 0;
            for (int c = 0; c < m; c++) {
                if (S->M0[i][c] != 0) {
                    __int128 term;
                    if (!i128_mul_checked((__int128)S->M0[i][c], V[c][j], &term) ||
                        !i128_add_checked(s, term, &s)) return 0;
                }
            }
            M[i][j] = s;
        }
    }

    if (d == 1) {
        __int128 u[MAX_M] = {0};
        u[0] = 1;
        if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
        u[0] = -1;
        if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
        return 0;
    }

    if (d == 2) {
        __int128 u[MAX_M] = {0};
        u[0] = 0; u[1] = 1;
        if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
        u[0] = 0; u[1] = -1;
        if (verify_and_store_witness_from_u(S, V, d, u)) return 1;

        for (int sgn = 1; sgn >= -1; sgn -= 2) {
            int has_lb = 0, has_ub = 0, ok = 1;
            __int128 lb_n = 0, lb_d = 1, ub_n = 0, ub_d = 1;
            for (int row = 0; row < m; row++) {
                __int128 a, b = M[row][1];
                if (!i128_mul_checked(sgn, M[row][0], &a)) { ok = 0; break; }
                if (b == 0) {
                    if (a <= 0) { ok = 0; break; }
                } else if (b > 0) {
                    __int128 n;
                    if (!i128_neg_checked(a, &n)) { ok = 0; break; }
                    __int128 lhs, rhs;
                    if (!has_lb) { lb_n = n; lb_d = b; has_lb = 1; }
                    else if (i128_mul_checked(n, lb_d, &lhs) && i128_mul_checked(lb_n, b, &rhs)) {
                        if (lhs > rhs) { lb_n = n; lb_d = b; }
                    } else { ok = 0; break; }
                } else {
                    __int128 den;
                    if (!i128_neg_checked(b, &den)) { ok = 0; break; }
                    __int128 lhs, rhs;
                    if (!has_ub) { ub_n = a; ub_d = den; has_ub = 1; }
                    else if (i128_mul_checked(a, ub_d, &lhs) && i128_mul_checked(ub_n, den, &rhs)) {
                        if (lhs < rhs) { ub_n = a; ub_d = den; }
                    } else { ok = 0; break; }
                }
            }
            if (!ok) continue;
            if (has_lb && has_ub) {
                __int128 t1, t2, num, den, u0;
                if (i128_mul_checked(lb_n, ub_d, &t1) &&
                    i128_mul_checked(ub_n, lb_d, &t2) && t1 < t2 &&
                    i128_add_checked(t1, t2, &num) &&
                    i128_mul_checked(lb_d, ub_d, &den) &&
                    i128_mul_checked(2 * sgn, den, &u0)) {
                    u[0] = u0; u[1] = num;
                    if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
                }
            } else if (has_lb) {
                u[0] = sgn; u[1] = lb_n / lb_d + 2;
                if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
            } else if (has_ub) {
                u[0] = sgn; u[1] = ub_n / ub_d - 2;
                if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
            } else {
                u[0] = sgn; u[1] = 0;
                if (verify_and_store_witness_from_u(S, V, d, u)) return 1;
            }
        }
        return 0;
    }

    /* d >= 3: パーセプトロン緩和で M * u > 0 の内点を探し、整数丸め後に完全検算 */
    double Md[MAX_M][MAX_M] = {{0}};
    for (int i = 0; i < m; i++) {
        double norm = 0.0;
        for (int j = 0; j < d; j++) { Md[i][j] = (double)M[i][j]; norm += Md[i][j] * Md[i][j]; }
        norm = sqrt(norm);
        if (norm == 0.0) return 0;
        for (int j = 0; j < d; j++) Md[i][j] /= norm;
    }

    double uf[MAX_M] = {0};
    int converged = 0;
    for (int step = 0; step < 50000; step++) {
        int worst = -1;
        double min_dot = 1e300;
        for (int i = 0; i < m; i++) {
            double dot = 0.0;
            for (int j = 0; j < d; j++) dot += Md[i][j] * uf[j];
            if (dot < min_dot) { min_dot = dot; worst = i; }
        }
        if (min_dot > 1e-6) { converged = 1; break; }
        if (worst < 0) return 0;
        double unorm = 0.0;
        for (int j = 0; j < d; j++) {
            uf[j] += Md[worst][j];
            unorm += uf[j] * uf[j];
        }
        unorm = sqrt(unorm);
        if (unorm > 1e-12) for (int j = 0; j < d; j++) uf[j] /= unorm;
    }
    if (!converged) return 0;

    static const double scales[6] = {10.0, 100.0, 1000.0, 10000.0, 100000.0, 1000000.0};
    for (int si = 0; si < 6; si++) {
        __int128 ui[MAX_M];
        for (int j = 0; j < d; j++) ui[j] = (__int128)llround(uf[j] * scales[si]);
        if (verify_and_store_witness_from_u(S, V, d, ui)) return 1;
    }
    return 0;
}

static int check_theory(Solver *S, int *did_propagate) {
    *did_propagate = 0;
    if (S->err) return -1;
    if (S->true_cnt == S->th_checked_true_cnt) return -1;
    int m = S->m;

    __int128 V[MAX_M][MAX_M];
    int d = 0, r = 0, basis_vars[MAX_M];
    int8_t E_basis[MAX_M][MAX_M];

    int ns = build_nullspace(S, V, &d, basis_vars, E_basis, &r);
    if (ns == -1) {
        S->err = 1; /* 中間 __int128 演算がオーバーフロー -> エラー扱い */
        return -1;
    }
    if (ns == 0) {
        __int128 y[MAX_M] = {0};
        y[0] = 1;
        Lit cl[MAX_M];
        int clen = build_farkas_clause(S, r, basis_vars, E_basis, y, cl);
        if (clen <= 0) { S->err = 1; return -1; }
        S->th_farkas++;
        return add_clause(S, cl, clen, 1, clen);
    }

    if (r == 0) {
        S->th_checked_true_cnt = S->true_cnt;
        return -1;
    }

    __int128 M[MAX_M][MAX_M];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < d; j++) {
            __int128 s = 0;
            for (int c = 0; c < m; c++) {
                if (S->M0[i][c] != 0) {
                    __int128 term;
                    if (!i128_mul_checked((__int128)S->M0[i][c], V[c][j], &term) ||
                        !i128_add_checked(s, term, &s)) {
                        S->err = 1;
                        return -1;
                    }
                }
            }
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
            for (int j = 0; j < d; j++) {
                __int128 t2;
                if (!i128_mul_checked(2, V[rel->a][j], &t2)) { S->err = 1; return -1; }
                if (t2 != V[rel->b][j]) { holds = 0; break; }
            }
        } else {
            for (int j = 0; j < d; j++) {
                __int128 s;
                if (!i128_add_checked(V[rel->a][j], V[rel->b][j], &s)) { S->err = 1; return -1; }
                if (s != V[rel->c][j]) { holds = 0; break; }
            }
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
            if (cid < 0) return -1;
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
    if (S->err) return;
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
        if (nl == 0) { (void)add_clause(S, lits, 0, 0, 0); }
        else if (nl == 1) { enqueue(S, lits[0], -1); }
        else { (void)add_clause(S, lits, nl, 0, nl); }
        return;
    }
    if (idx >= S->m || sz + (S->m - idx) < S->k) return;
    elems[sz] = idx;
    add_k_subset_clauses(S, idx + 1, sz + 1, elems);
    add_k_subset_clauses(S, idx + 1, sz, elems);
}

static int init_solver(Solver *S, int m, int q, int k, _Atomic int *stop_flag) {
    memset(S, 0, sizeof(*S));
    S->m = m; S->q = q; S->k = k; S->stop_flag = stop_flag;
    S->status = W_NOT_STARTED;
    S->var_inc = 1.0;
    S->th_checked_true_cnt = -1;
    S->cap_clauses = 16384;
    S->clauses = (Clause *)malloc((size_t)S->cap_clauses * sizeof(Clause));
    S->cap_pool = 131072;
    S->lit_pool = (Lit *)malloc((size_t)S->cap_pool * sizeof(Lit));
    if (!S->clauses || !S->lit_pool) {
        S->err = 1;
        S->status = W_ERROR;
        return 0;
    }
    memset(S->rid_double, -1, sizeof(S->rid_double));
    memset(S->rid_sum, -1, sizeof(S->rid_sum));

    int row = 0;
    for (int i = 0; i < q - 1; i++) { S->M0[row][i + 1] = 1; S->M0[row][i] = -1; row++; }
    if (q > 0) { S->M0[row][q - 1] = -1; row++; }
    if (q < m) { S->M0[row][q] = 1; row++; }
    for (int i = q + 1; i < m; i++) { S->M0[row][i] = 1; S->M0[row][i - 1] = -1; row++; }
    if (row != m) { S->err = 1; S->status = W_ERROR; return 0; }

    for (int a = 0; a < m; a++) {
        for (int b = 0; b < m; b++) {
            if (a == b) continue;
            int na = (a < q), nb = (b < q);
            if (na != nb) continue;
            if (!na && !(a < b)) continue;
            if (na && !(b < a)) continue;
            if (S->nvars >= MAX_VARS) { S->err = 1; S->status = W_ERROR; return 0; }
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
                if (S->nvars >= MAX_VARS) { S->err = 1; S->status = W_ERROR; return 0; }
                Rel r; memset(&r, 0, sizeof(r));
                r.type = 1; r.a = (int8_t)a; r.b = (int8_t)b; r.c = (int8_t)c;
                r.row[a] = 1; r.row[b] = 1; r.row[c] = -1;
                S->rid_sum[a][b][c] = (int16_t)S->nvars;
                S->rels[S->nvars++] = r;
            }
        }
    }
    for (int i = 0; i < S->nvars; i++) S->reason[i] = -1;

    int elems[MAX_M];
    add_k_subset_clauses(S, 0, 0, elems);
    S->k_nclauses = S->nclauses;

    for (int i = 0; i < S->nvars && !S->err; i++) {
        int a1 = S->rels[i].a;
        int b1 = (S->rels[i].type == 0) ? S->rels[i].a : S->rels[i].b;
        int c1 = (S->rels[i].type == 0) ? S->rels[i].b : S->rels[i].c;
        for (int j = i + 1; j < S->nvars && !S->err; j++) {
            int a2 = S->rels[j].a;
            int b2 = (S->rels[j].type == 0) ? S->rels[j].a : S->rels[j].b;
            int c2 = (S->rels[j].type == 0) ? S->rels[j].b : S->rels[j].c;
            if ((a2 >= a1 && b2 >= b1 && c2 <= c1) ||
                (a2 <= a1 && b2 <= b1 && c2 >= c1)) {
                Lit pair[2] = { mk_lit(i, 1), mk_lit(j, 1) };
                if (add_clause(S, pair, 2, 0, 2) < 0) break;
            }
        }
    }
    if (S->err) { S->status = W_ERROR; return 0; }
    S->orig_nclauses = S->nclauses;
    return 1;
}

static void free_solver(Solver *S) {
    free(S->clauses);
    S->clauses = NULL;
    free(S->lit_pool);
    S->lit_pool = NULL;
    for (int l = 0; l < 2 * S->nvars; l++) {
        free(S->watches[l]);
        S->watches[l] = NULL;
    }
}

static WorkerStatus solve_cdclt(Solver *S) {
    if (S->err) return W_ERROR;
    for (int cid = 0; cid < S->orig_nclauses; cid++) {
        if (S->clauses[cid].len == 0) return W_UNSAT;
    }

    uint64_t luby_idx = 0;
    uint64_t next_restart = 100 * luby(luby_idx);
    int next_reduce = 8000;

    while (1) {
        if (S->err) return W_ERROR;
        if (S->stop_flag && atomic_load_explicit(S->stop_flag, memory_order_relaxed)) {
            return W_ABORTED;
        }

        int confl = propagate(S);
        if (S->err) return W_ERROR;
        if (confl == -1) {
            int did_prop = 0;
            confl = check_theory(S, &did_prop);
            if (S->err) return W_ERROR;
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
            if (max_lvl == 0) return W_UNSAT;
            if (max_lvl < S->dec_level) backtrack(S, max_lvl);

            Lit learnt[MAX_VARS];
            int llen = 0, bt_level = 0, lbd = 0;
            analyze(S, confl, learnt, &llen, &bt_level, &lbd);
            backtrack(S, bt_level);
            if (llen == 1) {
                if (!enqueue(S, learnt[0], -1)) return W_UNSAT;
            } else {
                int lcid = add_clause(S, learnt, llen, 1, lbd);
                if (lcid < 0) return W_ERROR;
                enqueue(S, learnt[0], lcid);
            }
            if (S->n_learned_active >= next_reduce) {
                reduce_db(S);
                if (S->err) return W_ERROR;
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
                /* 全 k-部分集合節が充足。具体的な整数反例を構成・独立検算する */
                if (extract_verified_witness(S)) {
                    if (S->stop_flag) atomic_store_explicit(S->stop_flag, 1, memory_order_relaxed);
                    return W_SAT_VERIFIED;
                }
                if (S->stop_flag) atomic_store_explicit(S->stop_flag, 1, memory_order_relaxed);
                return W_SAT_UNVERIFIED;
            }
            S->trail_lim[S->dec_level] = S->trail_len;
            S->dec_level++;
            enqueue(S, dec, -1);
        }
    }
}

static const char *worker_status_str(WorkerStatus st) {
    switch (st) {
        case W_UNSAT:          return "UNSAT";
        case W_SAT_VERIFIED:   return "SAT(検算済)";
        case W_SAT_UNVERIFIED: return "INCONCLUSIVE(反例未検算)";
        case W_ABORTED:        return "ABORTED";
        case W_ERROR:          return "ERROR";
        default:               return "NOT_STARTED";
    }
}

static void *cdclt_thread(void *arg) {
    Solver *S = (Solver *)arg;
    double t0 = now_sec();
    S->status = solve_cdclt(S);
    S->wall_secs = elapsed_since(t0);
    if (S->verbose) {
        char timing[64];
        format_elapsed(timing, sizeof(timing), S->wall_secs, 2);
        fprintf(stderr, "    [n=%d, q=%d/%d] %s (confl=%llu, farkas=%llu, %s)\n",
                S->m + 1, S->q, S->m / 2, worker_status_str(S->status),
                (unsigned long long)S->conflicts, (unsigned long long)S->th_farkas, timing);
        fflush(stderr);
    }
    return NULL;
}

/* F*(m) >= k を全符号パターン q=0..m/2 で並列検証する。
 * 全スレッドが正常起動・正常終了し、かつ全 q が W_UNSAT の場合のみ PROOF_UNSAT_VERIFIED を返す。
 * pthread_join に失敗したスレッドがある場合は、未終了スレッドのメモリ参照を防ぐため
 * 当該 Solver および共有 stop_flag を読み出さず解放もせず安全側でエラー終了する。 */
static ProofStatus prove_fstar_ge(int m, int k, int verbose,
                                  uint64_t *out_confl, uint64_t *out_farkas, double *out_secs) {
    if (m <= 0 || m > MAX_M) return PROOF_ERROR;
    int nq = m / 2 + 1;

    _Atomic int *stop_flag = (_Atomic int *)calloc(1, sizeof(_Atomic int));
    if (!stop_flag) return PROOF_ERROR;
    atomic_init(stop_flag, 0);

    Solver *solvers[MAX_M] = {0};
    pthread_t threads[MAX_M];
    int created[MAX_M] = {0};
    int any_sys_err = 0;
    int any_unjoined = 0;
    double t0 = now_sec();

    for (int q = 0; q < nq; q++) {
        solvers[q] = (Solver *)calloc(1, sizeof(Solver));
        if (!solvers[q] || !init_solver(solvers[q], m, q, k, stop_flag)) {
            any_sys_err = 1;
            atomic_store_explicit(stop_flag, 1, memory_order_relaxed);
            break;
        }
        solvers[q]->verbose = verbose;
        int rc = pthread_create(&threads[q], NULL, cdclt_thread, solvers[q]);
        if (rc != 0) {
            fprintf(stderr, "エラー: pthread_create 失敗 (q=%d, errno=%d)\n", q, rc);
            solvers[q]->status = W_ERROR;
            any_sys_err = 1;
            atomic_store_explicit(stop_flag, 1, memory_order_relaxed);
            break;
        }
        created[q] = 1;
    }

    int all_unsat = !any_sys_err;
    int any_sat_verified = 0;
    int any_inconclusive = 0;
    uint64_t tot_confl = 0, tot_farkas = 0;

    for (int q = 0; q < nq; q++) {
        if (created[q]) {
            int jrc = pthread_join(threads[q], NULL);
            if (jrc != 0) {
                fprintf(stderr, "エラー: pthread_join 失敗 (q=%d, errno=%d)\n", q, jrc);
                atomic_store_explicit(stop_flag, 1, memory_order_relaxed);
                any_sys_err = 1;
                any_unjoined = 1;
                all_unsat = 0;
                /* 未終了の可能性があるため solvers[q] の読み出し・解放は行わない */
                continue;
            }
            tot_confl += solvers[q]->conflicts;
            tot_farkas += solvers[q]->th_farkas;

            if (solvers[q]->status == W_ERROR) {
                any_sys_err = 1;
                all_unsat = 0;
            } else if (solvers[q]->status == W_SAT_VERIFIED) {
                any_sat_verified = 1;
                all_unsat = 0;
            } else if (solvers[q]->status != W_UNSAT) {
                /* W_SAT_UNVERIFIED / W_ABORTED / W_NOT_STARTED */
                any_inconclusive = 1;
                all_unsat = 0;
            }
            free_solver(solvers[q]);
            free(solvers[q]);
            solvers[q] = NULL;
        } else {
            any_sys_err = 1;
            all_unsat = 0;
            if (solvers[q]) {
                free_solver(solvers[q]);
                free(solvers[q]);
                solvers[q] = NULL;
            }
        }
    }

    if (!any_unjoined) {
        free(stop_flag);
    }

    if (out_confl) *out_confl = tot_confl;
    if (out_farkas) *out_farkas = tot_farkas;
    if (out_secs) *out_secs = elapsed_since(t0);

    if (any_sys_err) return PROOF_ERROR;
    if (any_sat_verified) return PROOF_SAT_VERIFIED;
    if (all_unsat) return PROOF_UNSAT_VERIFIED;
    if (any_inconclusive) return PROOF_INCONCLUSIVE;
    return PROOF_INCONCLUSIVE;
}

/* ==================== 引数パーサ・出力補助 ==================== */

static int parse_positive_int(const char *s, int min_v, int max_v, int *out) {
    if (!s || s[0] == '\0' || s[0] == '+' || s[0] == '-' ||
        (unsigned char)s[0] <= ' ') return 0;
    errno = 0;
    char *end = NULL;
    long val = strtol(s, &end, 10);
    if (errno == ERANGE || end == s || *end != '\0') return 0;
    if (val < min_v || val > max_v) return 0;
    *out = (int)val;
    return 1;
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

static void print_usage(FILE *fp, const char *prog) {
    fprintf(fp,
            "Usage: %s [--fast] [max_n]\n"
            "  --fast : 重い n=14 の自力証明をスキップし既知不等式を表示\n"
            "  max_n  : 計算上限 (1..100, デフォルト 21)\n",
            prog);
}

int main(int argc, char **argv) {
    int max_n = 21;
    int max_n_set = 0;
    int fast_mode = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--fast") == 0) {
            fast_mode = 1;
        } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_usage(stdout, argv[0]);
            if (fflush(stdout) != 0 || ferror(stdout)) return 1;
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "エラー: 不明なオプション '%s'\n", argv[i]);
            print_usage(stderr, argv[0]);
            return 2;
        } else {
            if (max_n_set) {
                fprintf(stderr, "エラー: max_n は 1 つだけ指定してください ('%s')\n", argv[i]);
                print_usage(stderr, argv[0]);
                return 2;
            }
            if (!parse_positive_int(argv[i], 1, 100, &max_n)) {
                fprintf(stderr, "エラー: 不正な max_n '%s' (1..100 の整数を指定してください)\n", argv[i]);
                print_usage(stderr, argv[0]);
                return 2;
            }
            max_n_set = 1;
        }
    }

    if (!verify_all_blocks()) return 1;

    printf("===========================================================================\n");
    printf(" OEIS A403580 (Erdős Problem 792): a(n) 厳密値および既知不等式\n");
    printf("   ・上界   : 基本ブロック (A1,A2,A4,A7,A10) 検算済; n<=21 は全体集合も直接検算\n");
    printf("   ・下界(1): n<=13 の必要な下界は自前 CDCL(T) (検査付き __int128 証明書) で証明を試みる\n");
    printf("   ・下界(2): n=14 は %s\n",
           fast_mode ? "--fast 指定のため未実行" : "自前 CDCL(T) で下界の証明を試みる");
    printf("   ・下界(3): 理論下界 a(n) >= ceil((n+1)/3) (n>=4; 符号付き拡張版 Bourgain 下界)\n");
    printf("===========================================================================\n\n");

    int *lb = (int *)calloc((size_t)(max_n + 2), sizeof(int));
    int *ub = (int *)calloc((size_t)(max_n + 2), sizeof(int));
    int *ub_direct = (int *)calloc((size_t)(max_n + 2), sizeof(int));
    char **method = (char **)calloc((size_t)(max_n + 2), sizeof(char *));
    char **wit_desc = (char **)calloc((size_t)(max_n + 2), sizeof(char *));
    if (!lb || !ub || !ub_direct || !method || !wit_desc) {
        fprintf(stderr, "エラー: メモリ確保に失敗しました\n");
        free(lb); free(ub); free(ub_direct); free(method); free(wit_desc);
        return 1;
    }

    int fatal_err = 0;
    for (int n = 1; n <= max_n; n++) {
        int seq[64], seq_len = 0;
        ub[n] = compute_block_ub(n - 1, seq, 64, &seq_len);
        if (ub[n] < 0) { fatal_err = 1; break; }
        int vd = verify_explicit_union_witness(n, seq, seq_len, ub[n]);
        if (vd < 0) { fatal_err = 1; break; }
        ub_direct[n] = vd;

        wit_desc[n] = (char *)malloc(128);
        method[n] = (char *)malloc(320);
        if (!wit_desc[n] || !method[n]) { fatal_err = 1; break; }
        format_block_desc(seq, seq_len, wit_desc[n], 128);

        if (n >= 14) {
            int th_lb = signed_bourgain_lb_a(n);
            lb[n] = (lb[n - 1] > th_lb) ? lb[n - 1] : th_lb;
        }
    }

    double measured_t12 = -1.0;
    double measured_t14 = -1.0;
    int self_lb = 0;

    for (int n = 1; n <= max_n && !fatal_err; n++) {
        if (n == 1) {
            lb[1] = 0;
            snprintf(method[n], 320, "自明 (S={0})");
            continue;
        }
        if (n <= 13) {
            if (ub[n] > self_lb) {
                uint64_t confl = 0, farkas = 0;
                double secs = 0.0;
                ProofStatus ps = prove_fstar_ge(n - 1, self_lb + 1, 0, &confl, &farkas, &secs);
                if (ps == PROOF_UNSAT_VERIFIED) {
                    self_lb++;
                    if (n == 12) measured_t12 = secs;
                    char timing[64];
                    format_elapsed(timing, sizeof(timing), secs, 3);
                    snprintf(method[n], 320, "自力 CDCL(T) 証明 (confl=%llu, %s)",
                             (unsigned long long)confl, timing);
                } else if (ps == PROOF_SAT_VERIFIED) {
                    snprintf(method[n], 320, "反例検算済 + 単調性");
                } else if (ps == PROOF_INCONCLUSIVE) {
                    snprintf(method[n], 320, "未確定 (探索中断/未検算)");
                } else {
                    fprintf(stderr, "エラー: n=%d の自力証明実行中にエラーが発生しました\n", n);
                    fatal_err = 1;
                    break;
                }
            } else {
                snprintf(method[n], 320, "単調性 + 上界直接検算");
            }
            lb[n] = self_lb;
        } else if (n == 14) {
            if (lb[n - 1] > lb[n]) lb[n] = lb[n - 1];
            if (!fast_mode) {
                fprintf(stderr, "[*] n = 14 (a(14) = F*(13) >= 6) の自力 CDCL(T) 証明を開始します...\n");
                if (measured_t12 >= 0.0) {
                    fprintf(stderr, "    (参考: 本実行での n=12 実測は %.3fs; n=14 の所要時間は未計測です)\n",
                            measured_t12);
                }
                fflush(stderr);
                uint64_t confl = 0, farkas = 0;
                double secs = 0.0;
                ProofStatus ps = prove_fstar_ge(13, 6, 1, &confl, &farkas, &secs);
                if (ps == PROOF_UNSAT_VERIFIED) {
                    lb[14] = 6;
                    measured_t14 = secs;
                    char timing[64];
                    format_elapsed(timing, sizeof(timing), secs, 1);
                    snprintf(method[14], 320,
                             "自力 CDCL(T) 証明 (confl=%llu, Farkas=%llu, %s)",
                             (unsigned long long)confl, (unsigned long long)farkas, timing);
                } else if (ps == PROOF_SAT_VERIFIED) {
                    snprintf(method[14], 320, "反例検算済 (a(14) <= 5)");
                } else if (ps == PROOF_INCONCLUSIVE) {
                    snprintf(method[14], 320, "未確定 (探索中断/未検算)");
                } else {
                    fprintf(stderr, "エラー: n=14 の自力証明実行中にエラーが発生しました\n");
                    fatal_err = 1;
                    break;
                }
            } else {
                if (measured_t12 >= 0.0) {
                    snprintf(method[14], 320,
                             "未実行 (--fast / 本実行では未計測; 参考: n=12 実測 %.3fs)",
                             measured_t12);
                } else {
                    snprintf(method[14], 320, "未実行 (--fast / 本実行では未計測)");
                }
            }
        } else {
            if (lb[n - 1] > lb[n]) lb[n] = lb[n - 1];
            if (lb[n] == ub[n]) {
                if (n == 15 && lb[14] == 6) {
                    snprintf(method[n], 320, "単調性 (a(14)=6) + 符号付き Bourgain 下界 + 上界直接検算で確定");
                } else {
                    snprintf(method[n], 320, "符号付き Bourgain 下界 + 上界%sで確定",
                             ub_direct[n] ? "直接検算" : "直和構成");
                }
            } else {
                if (measured_t14 >= 0.0) {
                    snprintf(method[n], 320,
                             "未探索 (所要時間は未計測; 参考: 本実行の n=14 実測 %.1fs)",
                             measured_t14);
                } else {
                    snprintf(method[n], 320,
                             "未探索 (自力証明の所要時間は未計測)");
                }
            }
        }
    }

    if (!fatal_err) {
        printf(" n | 結果 / 既知不等式  | 上界構成 (検算区分)        | 根拠 / 注記\n");
        printf("---+--------------------+----------------------------+--------------------------------------------------\n");
        for (int n = 1; n <= max_n; n++) {
            char res[32], wbuf[64];
            if (lb[n] == ub[n]) {
                snprintf(res, sizeof(res), "a(%2d) = %d", n, lb[n]);
            } else {
                snprintf(res, sizeof(res), "%d <= a(%2d) <= %d", lb[n], n, ub[n]);
            }
            snprintf(wbuf, sizeof(wbuf), "%s [%s]",
                     wit_desc[n], ub_direct[n] ? "直接" : "直和");
            printf("%2d | %-18s | %-26s | %s\n", n, res, wbuf, method[n]);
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

        if (fflush(stdout) != 0 || ferror(stdout)) {
            fprintf(stderr, "エラー: 標準出力への書き込みに失敗しました\n");
            fatal_err = 1;
        }
    }

    for (int n = 1; n <= max_n; n++) {
        free(method[n]);
        free(wit_desc[n]);
    }
    free(lb);
    free(ub);
    free(ub_direct);
    free(method);
    free(wit_desc);
    return fatal_err ? 1 : 0;
}
