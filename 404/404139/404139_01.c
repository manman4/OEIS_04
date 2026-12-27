/*
 * ============================================================================
 * Erdős Problem #813: h(1)..h(24) の厳密計算・証明プログラム
 * ============================================================================
 *
 * 【定義】
 *   n >= 1 に対し、
 *     h(n) = min { omega(G) : |V(G)| = n, alpha_tri(G) <= 6 }
 *   と定める。対象は有限単純無向グラフ。omega(G) は G の最大クリークサイズ、alpha_tri(G) は
 *   G の三角形 (K_3) を含まない誘導部分グラフの最大頂点数である。
 *   すなわち「任意の 7 頂点部分集合が K_3 を含む n 頂点グラフ」の
 *   クリーク数の最小値が h(n) である。
 *   また各 k >= 1 に対し、閾値関数を
 *     f(k) = max { n : |V(G)| = n, omega(G) <= k, alpha_tri(G) <= 6 なる G が存在 }
 *   と定める。
 *
 *   f_5(k) は上式の 6 を 5 に替えたもの。いずれも 1 頂点で実現でき、
 *   十分大きなグラフは Ramsey の定理により K_{k+1} または独立な 7 点を
 *   含むので有限である。以下の具体的な上界には一般の Ramsey 数は不要。
 *
 * 【数学的な帰着と有限検査の根拠】
 *   計算機援用証明。非存在の結論には全対象の列挙と CaDiCaL の UNSAT 判定を
 *   用いる。SAT ソルバーの証明書を別途検証する機能はない。
 *
 * ----------------------------------------------------------------------------
 * [命題 1] 単調性: 任意の n >= 1 に対し h(n) <= h(n + 1).
 * ----------------------------------------------------------------------------
 * (証明)
 *   |V(G)| = n + 1, alpha_tri(G) <= 6, omega(G) = h(n + 1) を満たすグラフ G をとる。
 *   任意の 1 頂点 v を削除した誘導部分グラフ G' = G - v は n 頂点である。
 *   G' の任意の 7 頂点部分集合 S は G の 7 頂点部分集合でもあるので K_3 を含む。
 *   よって alpha_tri(G') <= 6 であり、また部分グラフなので omega(G') <= omega(G)。
 *   したがって h(n) <= omega(G') <= omega(G) = h(n + 1)。                 (Q.E.D.)
 *
 * ----------------------------------------------------------------------------
 * [命題 2] 基底値: h(1) = h(2) = h(3) = h(4) = h(5) = h(6) = 1, かつ h(7) >= 3.
 * ----------------------------------------------------------------------------
 * (証明)
 *   1 <= n <= 6 のとき、n 頂点グラフには 7 頂点部分集合が存在しないため、
 *   「任意の 7 頂点部分集合が K_3 を含む」は空虚に真である。
 *   辺のない空グラフ \overline{K_n} は omega(\overline{K_n}) = 1 を満たすため h(n) <= 1。
 *   一方で n >= 1 頂点グラフは少なくとも 1 頂点 (= K_1) を持つので omega(G) >= 1。
 *   よって 1 <= n <= 6 で h(n) = 1。
 *   n = 7 のとき、G の頂点集合 V(G) 自身が 7 頂点部分集合なので、alpha_tri(G) <= 6
 *   より G は必ず K_3 を含む。ゆえに omega(G) >= 3、すなわち h(7) >= 3。     (Q.E.D.)
 *
 * ----------------------------------------------------------------------------
 * [補題 3] Ramsey 数の初等的上界: R(3,3) <= 6, R(3,4) <= 9, R(3,5) <= 14.
 *   (ここで R(s,t) は「任意の n 頂点グラフが K_s またはサイズ t の独立集合 I_t を
 *    必ず含む最小の n」を表す。)
 * ----------------------------------------------------------------------------
 * (証明)
 *   (1) R(3,3) <= 6:
 *       6 頂点グラフ G の任意の 1 頂点 v をとる。残り 5 頂点は N(v) と非近傍に
 *       分かれるので、鳩の巣原理より |N(v)| >= 3 または |非近傍| >= 3。
 *       |N(v)| >= 3 のとき、N(v) 内に辺があれば v と合わせて K_3、なければ N(v) が I_3 を含む。
 *       |非近傍| >= 3 のとき、非近傍内に非辺があれば v と合わせて I_3、なければ非近傍が K_3 を含む。
 *   (2) R(3,4) <= 9:
 *       9 頂点グラフ G が K_3-free かつ I_4-free と仮定する。
 *       任意の頂点 v に対し、N(v) は辺を含まない（含むと K_3）ので独立集合であり、
 *       I_4-free より deg(v) = |N(v)| <= 3。
 *       また非近傍 U = V \ ({v} U N(v)) は K_3-free かつ I_3-free（U に I_3 があると
 *       v を加えて I_4 になるため）なので、(1) より |U| <= R(3,3) - 1 <= 5。
 *       よって deg(v) = 8 - |U| >= 3。したがって全頂点が次数 3（3-正則）となるが、
 *       次数和 9 * 3 = 27 は奇数であり、握手補題 \sum deg(v) = 2|E| に矛盾する。
 *   (3) R(3,5) <= 14:
 *       14 頂点グラフ G が K_3-free かつ I_5-free と仮定する。
 *       任意の頂点 v に対し、N(v) は独立集合なので I_5-free より deg(v) <= 4。
 *       非近傍 U は K_3-free かつ I_4-free（v を加えて I_5 を防ぐ）なので、(2) より
 *       |U| <= R(3,4) - 1 <= 8。よって deg(v) = 13 - |U| >= 5。
 *       5 <= deg(v) <= 4 となり矛盾。                                       (Q.E.D.)
 *
 * ----------------------------------------------------------------------------
 * [命題 4] f(3) <= 12 (すなわち h(13) >= 4) の近傍分解への還元
 * ----------------------------------------------------------------------------
 * (証明)
 *   (4a) まず f_5(3) <= 9（n = 10, K_4-free, alpha_tri(G) <= 5 のグラフは非存在）を示す。
 *        そのようなグラフ G が存在すると仮定する。G は K_4-free なので、任意の頂点 v の
 *        近傍 N(v) に三角形があれば v と合わせて K_4 となり矛盾する。
 *        よって N(v) は K_3-free であり、alpha_tri(G) <= 5 より deg(v) = |N(v)| <= 5。
 *        最小次数 d_0 = delta(G) in {0, 1, 2, 3, 4, 5} をとる頂点 0 を固定すると、
 *        G[N(0)] は d_0 頂点の K_3-free グラフであり、全頂点 u について d_0 <= deg(u) <= 5。
 *        d_0 = 0..5 の K_3-free グラフの全同型類（28 類）に対し SAT (CaDiCaL) で
 *        UNSAT を示せば f_5(3) <= 9 が従う。
 *        三角形なしの条件は頂点削除で保たれる。小さい代表に対し新頂点の
 *        隣接先として全独立集合を試せば、頂点を 1 個削った操作の逆を尽くせる。
 *   (4b) 次に n = 13, K_4-free, alpha_tri(G) <= 6 のグラフ G が存在すると仮定する。
 *        任意の頂点 v の近傍 N(v) は K_3-free なので alpha_tri(G) <= 6 より deg(v) <= 6。
 *        また非近傍 U = V \ ({v} U N(v)) は K_4-free かつ alpha_tri(G[U]) <= 5 である
 *        （もし U に 6 頂点の三角形なし誘導部分グラフ S があれば、v は S と辺を持たないため
 *         S U {v} は 7 頂点の三角形なし誘導部分グラフとなり矛盾）。
 *        (4a) より |U| <= 9 なので deg(v) = 12 - |U| >= 3。
 *        よって最小次数頂点 0 の次数は d_0 in {3, 4, 5, 6}、G[N(0)] は K_3-free（全 62 類）、
 *        全頂点 u で d_0 <= deg(u) <= 6。これら 62 類すべてが UNSAT なら f(3) <= 12。 (Q.E.D.)
 *
 * ----------------------------------------------------------------------------
 * [命題 5] f(4) <= 17 (すなわち h(18) >= 5) の近傍分解への還元
 * ----------------------------------------------------------------------------
 * (証明)
 *   n = 18, K_5-free, alpha_tri(G) <= 6 を満たすグラフ G が存在すると仮定する。
 *   (5a) 補題: alpha(G) <= 3（サイズ 4 の独立集合 I_4 を含まない）。
 *        背理法でサイズ 4 の独立集合 I が存在すると仮定する。
 *        残り R = V \ I は |R| = 14 頂点である。もし G[R] がサイズ 3 の独立集合 J を
 *        持てば、I U J（7 頂点）の辺は I と J の間にしか存在しないため 2 部グラフとなり、
 *        三角形を含まない 7 頂点集合が生じて alpha_tri(G) <= 6 に矛盾する。
 *        よって G[R] は K_5-free かつ I_3-free である。
 *        補グラフ \overline{G[R]} は K_3-free かつ I_5-free な 14 頂点グラフとなるが、
 *        これは補題 3 の R(3,5) <= 14 に矛盾する。ゆえに alpha(G) <= 3。
 *   (5b) 最大次数頂点 0（次数 d = Delta(G)）による近傍分解:
 *        H = G[N(0)]（d 頂点）および R = V \ ({0} U N(0))（17 - d 頂点）とおく。
 *        - H は K_4-free（H に K_4 があると 0 を加えて K_5 になるため）、
 *          I_4-free（(5a) より alpha(H) <= alpha(G) <= 3）、
 *          alpha_tri(H) <= 6（誘導部分グラフなので遺伝）を満たす。
 *          特に命題 4（f(3) <= 12）より d <= 12。
 *        - R は K_5-free かつ I_3-free（R に I_3 があると 0 を加えて I_4 となり (5a) に矛盾）。
 *          よって補グラフに補題 3（R(3,5) <= 14）を適用すると |R| = 17 - d <= 13、
 *          すなわち d >= 4。
 *        - H の 3 条件（K_4-free, I_4-free, alpha_tri <= 6）はすべて誘導部分グラフに
 *          遺伝するため、d = 1 から 1 頂点拡張＋nauty 正準化を繰り返すことで
 *          d = 4..12 の全同型類（20,151 類）を漏れなく列挙できる。
 *          実際、最後の頂点を削ったグラフを前段の代表に写し、その写像で
 *          隣接先も移せる。全ての隣接先を試し、新頂点を含む違反だけを除けばよい。
 *        - 対称性除去の健全性: 頂点 0 および H = {1..d} の辺を固定したとき、
 *          R = {d+1..17} の任意の頂点置換は 0 との非隣接および H 内部の辺を保つ。
 *          よって各 w in R の H への隣接ベクトル (e(w,1), ..., e(w,d)) が辞書式降順に
 *          並ぶように番号付けを制限しても一般性を失わない。
 *        - SAT + CEGAR の健全性: グラフに課す条件（K_5-free, I_4-free, 最大次数 <= d,
 *          H 内の三角形なし 6 集合 S_6 と w in R の組 S_6 U {w} が三角形を含む条件、
 *          および反例モデルから抽出した三角形なし 7 集合に三角形を要求する遅延節）は
 *          すべて必要条件であり、対称性の条件を満たすように頂点を並べ替えられる。
 *          補助変数への拡張は各符号化のコメントに示す。全 20,151 類が UNSAT ならば
 *          n = 18 のグラフは存在せず、f(4) <= 17 すなわち h(18) >= 5 が従う。     (Q.E.D.)
 *
 * ----------------------------------------------------------------------------
 * [命題 6] 構成的証人による上界: h(12) <= 3, h(17) <= 4, h(24) <= 5.
 * ----------------------------------------------------------------------------
 * (証明)
 *   - W_12 (12 頂点, 33 辺): 全 C(12,4)=495 組に K_4 なし、全 C(12,7)=792 組に K_3 あり。
 *   - W_17 (17 頂点, 84 辺): 全 C(17,5)=6188 組に K_5 なし、全 C(17,7)=19448 組に K_3 あり。
 *   - W_24 (24 頂点, 192 辺, 16-正則の代数的構成):
 *       通常頂点 A_i, B_i, C_i, D_i (i in Z/5Z) を 2 側 {A,B}, {C,D} に分け、
 *       特殊頂点 a, b, c, d を加える。辺規則は:
 *         ・同文字の通常頂点間: 添字差が +-1 (mod 5)
 *         ・同側異文字の通常頂点間: 添字差が 0, +-2 (mod 5)
 *         ・異側の通常頂点間: 添字が異なる (i != j)
 *         ・特殊頂点 x と通常頂点 Y_i: 大文字化した文字が異なる (upper(x) != Y)
 *         ・特殊頂点同士: ab, cd の 2 辺のみ
 *       全 C(24,6)=134596 組に K_6 なし、全 C(24,7)=346104 組に K_3 あり。
 *       各通常点の次数は同文字 2、同側異文字 3、異側 8、特殊点 3 の計 16。
 *       各特殊点の次数も 15 + 1 = 16 なので、辺は 24 * 16 / 2 = 192 本。
 *   全ての (k+1) 点集合と 7 点集合を直接検査する。より大きなクリークも
 *   K_{k+1} を含むので、K_{k+1} がなければ omega <= k である。
 *
 * ----------------------------------------------------------------------------
 * [結論] 命題 1, 2, 4, 5, 6 より:
 *   h(1..6)   = 1
 *   h(7..12)  = 3  (3 <= h(7) <= ... <= h(12) <= 3)
 *   h(13..17) = 4  (4 <= h(13) <= ... <= h(17) <= 4)
 *   h(18..24) = 5  (5 <= h(18) <= ... <= h(24) <= 5)
 * ============================================================================
 *
 * 【コンパイル方法 (macOS / Homebrew の nauty & CaDiCaL を使用)】
 *   /usr/bin/xcrun --sdk macosx clang -std=c17 -O3 -Wall -Wextra -Wpedantic \
 *     -Wconversion -Wshadow -Werror -isystem /opt/homebrew/include 404139_01.c \
 *     /opt/homebrew/lib/libnautyTL1.a /opt/homebrew/lib/libcadical.a \
 *     -lc++ -pthread -lm -o 404139_01
 *
 * 【実行方法】threads は 1..32 の整数（省略時 8）。
 *   ./404139_01 [threads]          全検査が成功した場合のみ h(1)..h(24) を出力。
 *   ./404139_01 --quick [threads]  上界と h(1)..h(17) を検証。18 頂点のうち
 *       d=8..11 の SAT 判定を省くため、18..24 は上下界だけを表示する。
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>
#include <errno.h>
#include <limits.h>

#define MAXN 16
#include <nauty/nauty.h>
#include <ccadical.h>

#define MAX_V 28
#define MAX_THREADS 32
#define MAX_H 12
#define MAX_H_EDGES (MAX_H * (MAX_H - 1) / 2)

_Static_assert(UINT_MAX >= 0xffffffffu, "need at least 32-bit unsigned int");
_Static_assert(MAX_H + 1 <= MAXN && MAXN <= 16, "neighborhood mask size");

/* 異常時は証明未完了。特に join 失敗時は実行中のワーカーが共有領域を
 * 参照し得るので、呼出元に戻ったりメモリを解放したりせずプロセスを終了する。 */
static _Noreturn void fail(const char *message) {
    fprintf(stderr, "ERROR: %s\n", message);
    fflush(stderr);
    _Exit(EXIT_FAILURE);
}

static void *checked_calloc(size_t count, size_t width) {
    if (!width || !count || count > SIZE_MAX / width) fail("invalid allocation size");
    void *p = calloc(count, width);
    if (!p) fail("calloc failed");
    return p;
}

static size_t doubled(size_t n) {
    if (!n || n > SIZE_MAX / 2) fail("capacity overflow");
    return 2 * n;
}

static void run_workers(int nt, void *(*worker)(void *), void *shared) {
    if (nt < 1 || nt > MAX_THREADS) fail("invalid worker count");
    pthread_t th[MAX_THREADS];
    for (int i = 0; i < nt; ++i)
        if (pthread_create(&th[i], NULL, worker, shared) != 0)
            fail("pthread_create failed");
    for (int i = 0; i < nt; ++i) {
        void *result = NULL;
        if (pthread_join(th[i], &result) != 0 || result != NULL)
            fail("worker did not finish normally");
    }
}

static double now_sec(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) fail("clock_gettime failed");
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ============================================================================
 * 1. 証人グラフ W_12, W_17, W_24 の全数総当たり検証 (命題 6)
 * ============================================================================ */

static bool brute_verify_witness(int n, const uint32_t *adj, int k_max,
                                 long long *out_edges, long long *out_kclique,
                                 long long *out_kplus1, long long *out_tf7,
                                 long long *out_total7) {
    if (n < 7 || n > 24 || k_max < 1 || k_max > 5) fail("witness range");
    long long edges = 0;
    for (int i = 0; i < n; i++) {
        if ((adj[i] >> n) || (adj[i] & (1u << i))) fail("invalid adjacency mask");
        for (int j = 0; j < i; ++j)
            if (((adj[i] >> j) & 1u) != ((adj[j] >> i) & 1u)) fail("asymmetric edge");
        edges += __builtin_popcount(adj[i]);
    }
    edges /= 2;

    /* 全 (k_max+1)-部分集合および k_max-部分集合のクリーク数を総当たり計測 */
    long long ck = 0, ck1 = 0;
    int comb[8];
    /* 増加列の右端から繰り上げ可能な位置を探し、後続を最小に戻す。
     * これで全 r-部分集合を辞書順に 1 回ずつ列挙する。r <= 7、各個数は
     * 高々 C(24,7) = 346104。三角形は最小の 2 頂点と共通近傍で検出できる。 */
    /* r = k_max + 1 */
    {
        int r = k_max + 1;
        for (int i = 0; i < r; i++) comb[i] = i;
        while (1) {
            uint32_t mask = 0;
            for (int i = 0; i < r; i++) mask |= (1u << comb[i]);
            bool is_clq = true;
            for (int i = 0; i < r; i++) {
                if (((adj[comb[i]] | (1u << comb[i])) & mask) != mask) {
                    is_clq = false;
                    break;
                }
            }
            if (is_clq) ck1++;
            int pos = r - 1;
            while (pos >= 0 && comb[pos] == n - r + pos) pos--;
            if (pos < 0) break;
            comb[pos]++;
            for (int i = pos + 1; i < r; i++) comb[i] = comb[i - 1] + 1;
        }
    }
    /* r = k_max */
    {
        int r = k_max;
        for (int i = 0; i < r; i++) comb[i] = i;
        while (1) {
            uint32_t mask = 0;
            for (int i = 0; i < r; i++) mask |= (1u << comb[i]);
            bool is_clq = true;
            for (int i = 0; i < r; i++) {
                if (((adj[comb[i]] | (1u << comb[i])) & mask) != mask) {
                    is_clq = false;
                    break;
                }
            }
            if (is_clq) ck++;
            int pos = r - 1;
            while (pos >= 0 && comb[pos] == n - r + pos) pos--;
            if (pos < 0) break;
            comb[pos]++;
            for (int i = pos + 1; i < r; i++) comb[i] = comb[i - 1] + 1;
        }
    }

    /* 全 C(n, 7) 個の 7 頂点部分集合について K_3 の有無を総当たり検証 */
    long long tf7 = 0, total7 = 0;
    if (n >= 7) {
        for (int i = 0; i < 7; i++) comb[i] = i;
        while (1) {
            total7++;
            uint32_t mask = 0;
            for (int i = 0; i < 7; i++) mask |= (1u << comb[i]);
            bool has_tri = false;
            for (int i = 0; i < 5 && !has_tri; i++) {
                int u = comb[i];
                uint32_t nu = adj[u] & mask;
                if (__builtin_popcount(nu) < 2) continue;
                for (int j = i + 1; j < 6; j++) {
                    int v = comb[j];
                    if (((nu >> v) & 1u) && (nu & adj[v])) {
                        has_tri = true;
                        break;
                    }
                }
            }
            if (!has_tri) tf7++;
            int pos = 6;
            while (pos >= 0 && comb[pos] == n - 7 + pos) pos--;
            if (pos < 0) break;
            comb[pos]++;
            for (int i = pos + 1; i < 7; i++) comb[i] = comb[i - 1] + 1;
        }
    }

    *out_edges = edges;
    *out_kclique = ck;
    *out_kplus1 = ck1;
    *out_tf7 = tf7;
    *out_total7 = total7;
    return (ck1 == 0 && tf7 == 0);
}

static bool verify_all_witnesses(void) {
    printf("[Step 1] 証人グラフ W_12, W_17, W_24 の全数総当たり検証 (命題 6)\n");
    double t0 = now_sec();

    /* W_12: 12 頂点, 33 辺 (omega <= 3, alpha_tri <= 6) */
    static const int e12[][2] = {
        {0,1},{0,2},{0,3},{0,4},{0,5},{1,3},{1,4},{1,6},{1,10},{1,11},
        {2,4},{2,5},{2,8},{2,10},{2,11},{3,5},{3,7},{3,11},{4,6},{4,7},
        {4,8},{5,7},{5,10},{6,8},{6,9},{6,11},{7,9},{7,10},{7,11},{8,9},
        {8,10},{9,10},{9,11}
    };
    uint32_t adj12[MAX_V] = {0};
    for (size_t i = 0; i < sizeof(e12) / sizeof(e12[0]); i++) {
        int u = e12[i][0], v = e12[i][1];
        adj12[u] |= (1u << v);
        adj12[v] |= (1u << u);
    }
    long long e, ck, ck1, tf7, tot7;
    if (!brute_verify_witness(12, adj12, 3, &e, &ck, &ck1, &tf7, &tot7) ||
        e != 33 || ck == 0 || tot7 != 792) {
        fprintf(stderr, "ERROR: W_12 verification failed!\n");
        return false;
    }
    printf("  W_12: n=12, |E|=%lld, K_3=%lld, K_4=%lld, tf7=%lld/%lld  -> OK (h(12) <= 3)\n",
           e, ck, ck1, tf7, tot7);

    /* W_17: 17 頂点, 84 辺 (omega <= 4, alpha_tri <= 6) */
    static const int e17[][2] = {
        {0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{0,9},{0,11},{0,14},
        {1,4},{1,5},{1,6},{1,8},{1,9},{1,10},{1,11},{1,12},{1,14},
        {2,3},{2,4},{2,5},{2,7},{2,10},{2,11},{2,12},{2,14},{2,16},
        {3,4},{3,6},{3,8},{3,9},{3,10},{3,11},{3,13},{3,14},{3,16},
        {4,5},{4,7},{4,8},{4,9},{4,12},{4,16},
        {5,7},{5,8},{5,11},{5,13},{5,14},
        {6,8},{6,9},{6,10},{6,12},{6,13},{6,14},{6,15},
        {7,8},{7,10},{7,11},{7,14},{7,15},{7,16},
        {8,11},{8,12},{8,14},{8,15},{8,16},
        {9,11},{9,12},{9,13},{9,16},
        {10,11},{10,13},{10,14},{10,15},{10,16},
        {11,12},{11,13},{11,15},
        {12,13},{12,15},{12,16},
        {13,15},{13,16},
        {14,15},{15,16}
    };
    uint32_t adj17[MAX_V] = {0};
    for (size_t i = 0; i < sizeof(e17) / sizeof(e17[0]); i++) {
        int u = e17[i][0], v = e17[i][1];
        adj17[u] |= (1u << v);
        adj17[v] |= (1u << u);
    }
    if (!brute_verify_witness(17, adj17, 4, &e, &ck, &ck1, &tf7, &tot7) ||
        e != 84 || ck == 0 || tot7 != 19448) {
        fprintf(stderr, "ERROR: W_17 verification failed!\n");
        return false;
    }
    printf("  W_17: n=17, |E|=%lld, K_4=%lld, K_5=%lld, tf7=%lld/%lld  -> OK (h(17) <= 4)\n",
           e, ck, ck1, tf7, tot7);

    /* W_24: 24 頂点, 192 辺, 16-正則の代数的構成 (omega <= 5, alpha_tri <= 6)
     * 頂点番号:
     *   0..4: A_0..A_4,  5..9: B_0..B_4  (側 0)
     *  10..14: C_0..C_4, 15..19: D_0..D_4 (側 1)
     *  20: a, 21: b, 22: c, 23: d (特殊頂点)
     */
    uint32_t adj24[MAX_V] = {0};
    for (int u = 0; u < 24; u++) {
        for (int v = u + 1; v < 24; v++) {
            bool edge = false;
            if (u < 20 && v < 20) {
                int lu = u / 5, iu = u % 5, su = lu / 2;
                int lv = v / 5, iv = v % 5, sv = lv / 2;
                int diff = (iu - iv + 5) % 5;
                if (lu == lv) {
                    edge = (diff == 1 || diff == 4);
                } else if (su == sv) {
                    edge = (diff == 0 || diff == 2 || diff == 3);
                } else {
                    edge = (iu != iv);
                }
            } else if (u < 20 && v >= 20) {
                int lu = u / 5;
                int lv = v - 20;
                edge = (lu != lv);
            } else {
                /* 特殊頂点同士: {a,b} = (20,21) と {c,d} = (22,23) の 2 辺のみ */
                edge = ((u == 20 && v == 21) || (u == 22 && v == 23));
            }
            if (edge) {
                adj24[u] |= (1u << v);
                adj24[v] |= (1u << u);
            }
        }
    }
    for (int u = 0; u < 24; ++u)
        if (__builtin_popcount(adj24[u]) != 16) fail("W_24 degree mismatch");
    if (!brute_verify_witness(24, adj24, 5, &e, &ck, &ck1, &tf7, &tot7) ||
        e != 192 || ck == 0 || tot7 != 346104) {
        fprintf(stderr, "ERROR: W_24 verification failed!\n");
        return false;
    }
    printf("  W_24: n=24, |E|=%lld, K_5=%lld, K_6=%lld, tf7=%lld/%lld  -> OK (h(24) <= 5) [%.3fs]\n\n",
           e, ck, ck1, tf7, tot7, now_sec() - t0);
    fflush(stdout);
    return true;
}

/* ============================================================================
 * 2. nauty による遺伝的グラフ族の同型類全列挙
 *    - 命題 4 用: K_3-free グラフ (d = 0..6)
 *    - 命題 5 用: K_4-free, I_4-free, alpha_tri <= 6 グラフ (d = 4..13)
 * ============================================================================ */

typedef struct {
    int n;
    uint16_t adj[16];
} SmallGraph;

static void grow_graphs(SmallGraph **array, size_t *cap) {
    size_t larger = doubled(*cap);
    if (larger > SIZE_MAX / sizeof(SmallGraph)) fail("graph array too large");
    SmallGraph *p = realloc(*array, larger * sizeof(SmallGraph));
    if (!p) fail("realloc failed");
    *array = p;
    *cap = larger;
}

typedef struct {
    uint64_t lo;
    uint64_t hi;
} CanonKey;

static CanonKey canonical_key(int n, const uint16_t *adj, uint16_t *canon_adj_out) {
    if (n < 1 || n > MAX_H + 1) fail("canonical graph range");
    int m = SETWORDSNEEDED(n);
    graph g[MAXN * MAXM];
    graph cg[MAXN * MAXM];
    int lab[MAXN], ptn[MAXN], orbits[MAXN];
    DEFAULTOPTIONS_GRAPH(options);
    statsblk stats = {0};
    options.getcanon = TRUE;

    EMPTYGRAPH(g, m, n);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((adj[i] >> j) & 1u) ADDONEEDGE(g, i, j, m);
        }
    }
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);

    if (stats.errstatus != 0) fail("nauty canonicalization failed");
    /* 同じ頂点数の中で比較する。上三角は高々 C(13,2)=78 ビットで、
     * 2 語に全て保存し、ハッシュが一致しても必ず両方の語を比較する。 */
    uint16_t cadj[16] = {0};
    CanonKey k = {0, 0};
    int bpos = 0;
    for (int i = 0; i < n; i++) {
        set *row = GRAPHROW(cg, i, m);
        for (int j = i + 1; j < n; j++) {
            if (ISELEMENT(row, j)) {
                cadj[i] |= (1u << j);
                cadj[j] |= (1u << i);
                if (bpos < 64) k.lo |= (1ULL << bpos);
                else k.hi |= (1ULL << (bpos - 64));
            }
            bpos++;
        }
    }
    if (canon_adj_out) memcpy(canon_adj_out, cadj, sizeof(cadj));
    return k;
}

typedef struct {
    CanonKey *keys;
    bool *used;
    size_t cap;
    size_t size;
} KeySet;

static uint64_t hash_key(CanonKey k) {
    /* 32 ビットに折り畳んでから 64 ビットで乗算し、各積の下位 32 ビットを使う。
     * 各因子は 2^32 未満なので乗算はオーバーフローしない。 */
    uint64_t h = (k.lo ^ (k.lo >> 32) ^ k.hi) & UINT32_MAX;
    h = ((h ^ (h >> 16)) * UINT64_C(0x7feb352d)) & UINT32_MAX;
    h = ((h ^ (h >> 15)) * UINT64_C(0x846ca68b)) & UINT32_MAX;
    h ^= h >> 16;
    return h;
}

static void ks_init(KeySet *ks, size_t cap) {
    ks->cap = cap;
    ks->size = 0;
    ks->keys = checked_calloc(cap, sizeof(CanonKey));
    ks->used = checked_calloc(cap, sizeof(bool));
}

static void ks_free(KeySet *ks) {
    free(ks->keys);
    free(ks->used);
}

static bool ks_insert(KeySet *ks, CanonKey k) {
    if (ks->size >= ks->cap / 2) {
        size_t ncap = doubled(ks->cap);
        CanonKey *nkeys = checked_calloc(ncap, sizeof(CanonKey));
        bool *nused = checked_calloc(ncap, sizeof(bool));
        for (size_t i = 0; i < ks->cap; i++) {
            if (ks->used[i]) {
                size_t idx = hash_key(ks->keys[i]) & (ncap - 1);
                while (nused[idx]) idx = (idx + 1) & (ncap - 1);
                nused[idx] = true;
                nkeys[idx] = ks->keys[i];
            }
        }
        free(ks->keys);
        free(ks->used);
        ks->keys = nkeys;
        ks->used = nused;
        ks->cap = ncap;
    }
    size_t idx = hash_key(k) & (ks->cap - 1);
    while (ks->used[idx]) {
        if (ks->keys[idx].lo == k.lo && ks->keys[idx].hi == k.hi) return false;
        idx = (idx + 1) & (ks->cap - 1);
    }
    ks->used[idx] = true;
    ks->keys[idx] = k;
    ks->size++;
    return true;
}

static bool has_edge_in_mask(const uint16_t *adj, uint16_t mask) {
    uint16_t m = mask;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        if (adj[a] & m) return true;
    }
    return false;
}

static bool has_triangle_u16(const uint16_t *adj, uint16_t mask) {
    uint16_t m = mask;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        uint16_t nb = adj[a] & m;
        while (nb) {
            int b = __builtin_ctz(nb);
            nb &= nb - 1;
            if (adj[b] & nb) return true;
        }
    }
    return false;
}

static bool has_i3_u16(const uint16_t *adj, uint16_t mask) {
    uint16_t m = mask;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        uint16_t non_nb = m & ~adj[a];
        while (non_nb) {
            int b = __builtin_ctz(non_nb);
            non_nb &= non_nb - 1;
            if (non_nb & ~adj[b]) return true;
        }
    }
    return false;
}

/* 三角形なしの選択済み集合 cur_mask に単独で加えられる点を cand とする。
 * x を加えたとき新たに除くのは、x と隣接し、かつ x と cur_mask に共通の
 * 隣接先を持つ点だけ。残りを昇順に選ぶので漏れも重複もない。
 * collect_tf6_H_rec と collect_tf7_rec も同じ更新を使う。 */
static bool has_tf7_with_v_rec(const uint16_t *adj, uint16_t cur_mask, uint16_t cand, int need) {
    if (need == 1) return cand != 0;
    if (__builtin_popcount(cand) < need) return false;
    while (cand) {
        int x = __builtin_ctz(cand);
        cand &= cand - 1;
        uint16_t nb = adj[x] & cur_mask;
        uint16_t kill = 0;
        while (nb) {
            int z = __builtin_ctz(nb);
            nb &= nb - 1;
            kill |= adj[z];
        }
        uint16_t next_cand = cand & ~(adj[x] & kill);
        if (has_tf7_with_v_rec(adj, (uint16_t)(cur_mask | (1u << x)), next_cand, need - 1)) return true;
    }
    return false;
}

static bool has_tf7_with_v(int n, const uint16_t *adj, int v) {
    if (n < 7) return false;
    uint16_t cur_mask = (uint16_t)(1u << v);
    uint16_t cand = ((1u << n) - 1u) & ~cur_mask;
    return has_tf7_with_v_rec(adj, cur_mask, cand, 6);
}

/* K_3-free グラフを min_d..max_d で列挙 (命題 4 用) */
static SmallGraph *enumerate_triangle_free(int min_d, int max_d, size_t *out_cnt) {
    if (min_d < 0 || min_d > max_d || max_d > 6) fail("triangle-free range");
    size_t res_cap = 256, res_cnt = 0;
    SmallGraph *res = checked_calloc(res_cap, sizeof(SmallGraph));

    if (min_d == 0) {
        SmallGraph g;
        memset(&g, 0, sizeof(g));
        g.n = 0;
        res[res_cnt++] = g;
    }

    SmallGraph *cur = checked_calloc(1, sizeof(SmallGraph));
    cur[0].n = 1;
    size_t cur_cnt = 1;
    if (min_d <= 1 && max_d >= 1) {
        res[res_cnt++] = cur[0];
    }

    for (int d = 2; d <= max_d; d++) {
        KeySet ks;
        ks_init(&ks, 1 << 10);
        size_t nxt_cap = 256, nxt_cnt = 0;
        SmallGraph *nxt = checked_calloc(nxt_cap, sizeof(SmallGraph));
        int prev_n = d - 1;
        uint16_t full_prev = (uint16_t)((1u << prev_n) - 1u);

        for (size_t gi = 0; gi < cur_cnt; gi++) {
            for (uint16_t S = 0; S <= full_prev; S++) {
                /* K_3-free <=> 新頂点の近傍 S が独立集合（辺を含まない） */
                if (has_edge_in_mask(cur[gi].adj, S)) continue;
                uint16_t nadj[16];
                memcpy(nadj, cur[gi].adj, sizeof(nadj));
                nadj[prev_n] = S;
                uint16_t m = S;
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    nadj[u] |= (1u << prev_n);
                }
                uint16_t cadj[16];
                CanonKey key = canonical_key(d, nadj, cadj);
                if (ks_insert(&ks, key)) {
                    if (nxt_cnt == nxt_cap) grow_graphs(&nxt, &nxt_cap);
                    nxt[nxt_cnt].n = d;
                    memcpy(nxt[nxt_cnt].adj, cadj, sizeof(cadj));
                    nxt_cnt++;
                }
            }
        }
        if (d >= min_d) {
            while (nxt_cnt > res_cap - res_cnt) grow_graphs(&res, &res_cap);
            memcpy(res + res_cnt, nxt, nxt_cnt * sizeof(SmallGraph));
            res_cnt += nxt_cnt;
        }
        ks_free(&ks);
        free(cur);
        cur = nxt;
        cur_cnt = nxt_cnt;
    }
    free(cur);
    *out_cnt = res_cnt;
    return res;
}

/* K_4-free, I_4-free, alpha_tri <= 6 グラフを d = 4..12 で列挙し、d = 13 が 0 件であることを確認 (命題 5 用) */
static SmallGraph *enumerate_n18_nbhds(size_t *out_cnt, size_t counts_by_d[16]) {
    memset(counts_by_d, 0, 16 * sizeof(size_t));
    size_t res_cap = 25000, res_cnt = 0;
    SmallGraph *res = checked_calloc(res_cap, sizeof(SmallGraph));

    SmallGraph *cur = checked_calloc(1, sizeof(SmallGraph));
    cur[0].n = 1;
    size_t cur_cnt = 1;

    for (int d = 2; d <= 13; d++) {
        KeySet ks;
        ks_init(&ks, 1 << 14);
        size_t nxt_cap = 1024, nxt_cnt = 0;
        SmallGraph *nxt = checked_calloc(nxt_cap, sizeof(SmallGraph));
        int prev_n = d - 1;
        uint16_t full_prev = (uint16_t)((1u << prev_n) - 1u);

        for (size_t gi = 0; gi < cur_cnt; gi++) {
            const SmallGraph *g = &cur[gi];
            for (uint16_t S = 0; S <= full_prev; S++) {
                if (has_triangle_u16(g->adj, S)) continue;          /* K_4-free */
                if (has_i3_u16(g->adj, full_prev ^ S)) continue;    /* I_4-free */
                uint16_t nadj[16];
                memcpy(nadj, g->adj, sizeof(nadj));
                nadj[prev_n] = S;
                uint16_t m = S;
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    nadj[u] |= (1u << prev_n);
                }
                if (has_tf7_with_v(d, nadj, prev_n)) continue;      /* alpha_tri <= 6 */

                uint16_t cadj[16];
                CanonKey key = canonical_key(d, nadj, cadj);
                if (ks_insert(&ks, key)) {
                    if (nxt_cnt == nxt_cap) grow_graphs(&nxt, &nxt_cap);
                    nxt[nxt_cnt].n = d;
                    memcpy(nxt[nxt_cnt].adj, cadj, sizeof(cadj));
                    nxt_cnt++;
                }
            }
        }
        counts_by_d[d] = nxt_cnt;
        if (d >= 4 && d <= 12) {
            while (nxt_cnt > res_cap - res_cnt) grow_graphs(&res, &res_cap);
            memcpy(res + res_cnt, nxt, nxt_cnt * sizeof(SmallGraph));
            res_cnt += nxt_cnt;
        }
        ks_free(&ks);
        free(cur);
        cur = nxt;
        cur_cnt = nxt_cnt;
    }
    free(cur);
    *out_cnt = res_cnt;
    return res;
}

/* ============================================================================
 * 3. SAT 補助関数 (CaDiCaL)
 * ============================================================================ */

/* SAT の頂点は最大 18 個。変数は辺 153、三角形 816、各頂点の次数用に
 * 高々 2*17*17 個ずつ、pvar は 13*66 個、辞書順用に 13*12 個を
 * 見込んでも合計 13000 未満で int に収まる。遅延節の件数は 1 類あたり
 * 18 点で高々 C(18,7)=31824、13 点以下では 2^13 以下。合計も long long に収まる。 */
static CCaDiCaL *new_solver(void) {
    CCaDiCaL *s = ccadical_init();
    if (!s) fail("CaDiCaL initialization failed");
    return s;
}

/* UNKNOWN (0) や想定外の応答ではモデルを読まずに停止する。 */
static bool is_unsat(CCaDiCaL *s) {
    int result = ccadical_solve(s);
    if (result == 20) return true;
    if (result == 10) return false;
    fail(result == 0 ? "CaDiCaL returned UNKNOWN" : "invalid CaDiCaL result");
}

static bool edge_value(CCaDiCaL *s, int var) {
    int value = ccadical_val(s, var);
    if (value != var && value != -var) fail("invalid edge assignment");
    return value > 0;
}

static inline void add1(CCaDiCaL *s, int a) {
    ccadical_add(s, a); ccadical_add(s, 0);
}
static inline void add2(CCaDiCaL *s, int a, int b) {
    ccadical_add(s, a); ccadical_add(s, b); ccadical_add(s, 0);
}
static inline void add3(CCaDiCaL *s, int a, int b, int c) {
    ccadical_add(s, a); ccadical_add(s, b); ccadical_add(s, c); ccadical_add(s, 0);
}

/* 真のリテラル数を cap 以下にする。cap=0 は全否定、1 は全対の同時成立を禁止。
 * cap>=2 では Sinz の逐次カウンタを使う。先頭 i+1 個に真が j+1 個以上あれば
 * sv[i][j] が強制される。直前の個数の引き継ぎと、今回の真による 1 増加から
 * 帰納的に従う。直前までに cap 個あれば次の真を禁止するので超過できない。
 * 逆に cap 以下なら、各 sv をこの個数条件の真偽通りにすれば全節を満たす。
 * 負のリテラルを数えれば次数の下限も同様に表せる。 */
static void add_at_most_k(CCaDiCaL *s, const int *lits, int m, int cap, int *next_var) {
    if (cap >= m) return;
    if (cap < 0) { ccadical_add(s, 0); return; }
    if (cap == 0) {
        for (int i = 0; i < m; i++) add1(s, -lits[i]);
        return;
    }
    if (cap == 1) {
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                add2(s, -lits[i], -lits[j]);
        return;
    }
    int sv[MAX_V][MAX_V];
    for (int i = 0; i < m - 1; i++)
        for (int j = 0; j < cap; j++)
            sv[i][j] = (*next_var)++;
    add2(s, -lits[0], sv[0][0]);
    for (int j = 1; j < cap; j++) add1(s, -sv[0][j]);
    for (int i = 1; i < m - 1; i++) {
        add2(s, -lits[i], sv[i][0]);
        add2(s, -sv[i - 1][0], sv[i][0]);
        for (int j = 1; j < cap; j++) {
            add3(s, -lits[i], -sv[i - 1][j - 1], sv[i][j]);
            add2(s, -sv[i - 1][j], sv[i][j]);
        }
        add2(s, -lits[i], -sv[i - 1][cap - 1]);
    }
    add2(s, -lits[m - 1], -sv[m - 2][cap - 1]);
}

/* 辞書式降順 a >= b。先頭から等しい間は節が cur_eq を真に強制する。
 * よって最初の相違が (0,1) なら拒否される。逆に a >= b なら cur_eq を
 * そこまでの接頭辞が等しいときだけ真にすれば全節を満たす。同じ行も許す。 */
static void add_lex_geq(CCaDiCaL *s, const int *a, const int *b, int len, int *next_var) {
    if (len <= 0) return;
    int prev_eq = 0;
    for (int i = 0; i < len; i++) {
        if (prev_eq == 0) add2(s, a[i], -b[i]);
        else add3(s, -prev_eq, a[i], -b[i]);
        if (i + 1 < len) {
            int cur_eq = (*next_var)++;
            if (prev_eq == 0) {
                add3(s, -a[i], -b[i], cur_eq);
                add3(s,  a[i],  b[i], cur_eq);
            } else {
                ccadical_add(s, -prev_eq); ccadical_add(s, -a[i]); ccadical_add(s, -b[i]); ccadical_add(s, cur_eq); ccadical_add(s, 0);
                ccadical_add(s, -prev_eq); ccadical_add(s,  a[i]); ccadical_add(s,  b[i]); ccadical_add(s, cur_eq); ccadical_add(s, 0);
            }
            prev_eq = cur_eq;
        }
    }
}

/* ============================================================================
 * 4. 命題 4 の証明: f_5(3) <= 9 (n=10, no tf-6) および f(3) <= 12 (n=13, no tf-7)
 * ============================================================================ */

/* 遅延節の妥当性（両方の SAT 探索に共通）。
 * 三角形変数 t には t => 3 辺が存在、という片方向だけを課す。
 * 対象集合の t の論理和が真なら実際に三角形がある。逆に条件を満たすグラフは
 * 各 t を三角形の有無通りに設定できる。従って逆向きの節は不要。
 * 違反集合への追加節は現在の辺配置を排除し、正しいグラフは一つも除かない。
 * 同じ違反集合は再び選ばれず、対象集合は有限なのでこの反復は有限である。
 * find_tf_dfs は既選択点の中で新点の隣接先が辺を持たないときだけ追加する。
 * 三角形のない集合はどの部分集合も三角形がないので、昇順の探索で全てを網羅する。 */
static bool find_tf_dfs(int n, const uint32_t *adj, int start, int target,
                        int *cur, int cur_len, uint32_t cur_mask) {
    if (cur_len == target) return true;
    if (cur_len + (n - start) < target) return false;
    for (int v = start; v < n; v++) {
        uint32_t nb = adj[v] & cur_mask;
        bool bad = false;
        uint32_t m = nb;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (adj[u] & m) { bad = true; break; }
        }
        if (!bad) {
            cur[cur_len] = v;
            if (find_tf_dfs(n, adj, v + 1, target, cur, cur_len + 1, cur_mask | (1u << v)))
                return true;
        }
    }
    return false;
}

typedef struct {
    int n, tf_forbid, max_deg;
    const SmallGraph *cases;
    size_t num_cases;
    atomic_size_t next_idx;
    atomic_size_t done;
    atomic_int sat_found;
    atomic_llong total_cuts;
} F3Shared;

static int solve_f3_case(int n, int tf, int max_deg, const SmallGraph *H, long long *out_cuts) {
    int d0 = H->n;
    int evar[MAX_V][MAX_V];
    int tvar[MAX_V][MAX_V][MAX_V];
    memset(evar, 0, sizeof(evar));
    memset(tvar, 0, sizeof(tvar));
    int nv = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            evar[i][j] = evar[j][i] = ++nv;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                tvar[a][b][c] = ++nv;

    CCaDiCaL *s = new_solver();
    int next_var = nv + 1;

    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++) {
                int t = tvar[a][b][c];
                add2(s, -t, evar[a][b]);
                add2(s, -t, evar[b][c]);
                add2(s, -t, evar[a][c]);
            }

    for (int v = 1; v < n; v++) add1(s, (v <= d0) ? evar[0][v] : -evar[0][v]);
    for (int i = 0; i < d0; i++)
        for (int j = i + 1; j < d0; j++)
            add1(s, ((H->adj[i] >> j) & 1u) ? evar[i + 1][j + 1] : -evar[i + 1][j + 1]);

    /* K_4-free */
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                for (int d = c + 1; d < n; d++) {
                    ccadical_add(s, -evar[a][b]); ccadical_add(s, -evar[a][c]);
                    ccadical_add(s, -evar[a][d]); ccadical_add(s, -evar[b][c]);
                    ccadical_add(s, -evar[b][d]); ccadical_add(s, -evar[c][d]);
                    ccadical_add(s, 0);
                }

    /* 最小次数 d0 <= deg(u) <= max_deg */
    for (int u = 1; u < n; u++) {
        int pos[MAX_V], neg[MAX_V], m = 0;
        for (int v = 0; v < n; v++) if (u != v) {
            pos[m] = evar[u][v];
            neg[m] = -evar[u][v];
            m++;
        }
        add_at_most_k(s, pos, m, max_deg, &next_var);
        add_at_most_k(s, neg, m, m - d0, &next_var);
    }

    long long cuts = 0;
    while (1) {
        if (is_unsat(s)) {
            ccadical_release(s);
            *out_cuts = cuts;
            return 0; /* UNSAT */
        }
        uint32_t adj[MAX_V] = {0};
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (edge_value(s, evar[i][j])) {
                    adj[i] |= (1u << j);
                    adj[j] |= (1u << i);
                }
        int sub[MAX_V];
        /* 非近傍 U = {d0+1..n-1} 内の三角形なし (tf-1)-集合は頂点 0 を加えると tf-集合になる */
        if (find_tf_dfs(n, adj, d0 + 1, tf - 1, sub, 0, 0)) {
            for (int i = 0; i < tf - 1; i++)
                for (int j = i + 1; j < tf - 1; j++)
                    for (int l = j + 1; l < tf - 1; l++)
                        ccadical_add(s, tvar[sub[i]][sub[j]][sub[l]]);
            ccadical_add(s, 0);
            cuts++;
            continue;
        }
        if (find_tf_dfs(n, adj, 0, tf, sub, 0, 0)) {
            for (int i = 0; i < tf; i++)
                for (int j = i + 1; j < tf; j++)
                    for (int l = j + 1; l < tf; l++)
                        ccadical_add(s, tvar[sub[i]][sub[j]][sub[l]]);
            ccadical_add(s, 0);
            cuts++;
            continue;
        }
        ccadical_release(s);
        *out_cuts = cuts;
        return 1; /* SAT */
    }
}

static void *f3_worker(void *arg) {
    F3Shared *sh = (F3Shared *)arg;
    while (!atomic_load(&sh->sat_found)) {
        size_t idx = atomic_fetch_add(&sh->next_idx, 1);
        if (idx >= sh->num_cases) break;
        long long cuts = 0;
        if (solve_f3_case(sh->n, sh->tf_forbid, sh->max_deg, &sh->cases[idx], &cuts) == 1) {
            atomic_store(&sh->sat_found, 1);
            break;
        }
        atomic_fetch_add(&sh->total_cuts, cuts);
        atomic_fetch_add(&sh->done, 1);
    }
    return NULL;
}

static bool prove_k4_free_unsat(int n, int tf_forbid, int min_d0, int threads) {
    double t0 = now_sec();
    size_t num_cases = 0;
    SmallGraph *cases = enumerate_triangle_free(min_d0, tf_forbid - 1, &num_cases);

    /* 件数は列挙漏れを検知するための照合値。判定は全代表について実行する。 */
    if (!((n == 10 && tf_forbid == 6 && min_d0 == 0 && num_cases == 28) ||
          (n == 13 && tf_forbid == 7 && min_d0 == 3 && num_cases == 62)))
        fail("unexpected triangle-free neighborhood count");
    F3Shared sh = {
        .n = n, .tf_forbid = tf_forbid, .max_deg = tf_forbid - 1,
        .cases = cases, .num_cases = num_cases,
        .next_idx = 0, .done = 0, .sat_found = 0, .total_cuts = 0
    };
    int nt = threads < (int)num_cases ? threads : (int)num_cases;
    run_workers(nt, f3_worker, &sh);
    bool ok = atomic_load(&sh.sat_found) == 0;
    if (ok && atomic_load(&sh.done) != num_cases) fail("incomplete K4-free search");
    printf("  n=%d, K_4-free, alpha_tri<=%d (d0=%d..%d, %zu 類): %s (cuts=%lld, %.2fs)\n",
           n, tf_forbid - 1, min_d0, tf_forbid - 1, num_cases,
           ok ? "全件 UNSAT" : "SAT (反例発見!)",
           (long long)atomic_load(&sh.total_cuts), now_sec() - t0);
    fflush(stdout);
    free(cases);
    return ok;
}

/* ============================================================================
 * 5. 命題 5 の証明: f(4) <= 17 (n=18, K_5-free, alpha_tri <= 6, 全 20,151 類 UNSAT)
 * ============================================================================ */

static void collect_tf6_H_rec(const uint16_t *adj, uint16_t cur_mask, uint16_t cand,
                              int need, uint16_t *out, int *cnt, int max_out) {
    if (*cnt >= max_out) return;
    if (need == 1) {
        while (cand && *cnt < max_out) {
            int x = __builtin_ctz(cand);
            cand &= cand - 1;
            out[(*cnt)++] = (uint16_t)(cur_mask | (1u << x));
        }
        return;
    }
    if (__builtin_popcount(cand) < need) return;
    while (cand && *cnt < max_out) {
        int x = __builtin_ctz(cand);
        cand &= cand - 1;
        uint16_t nb = adj[x] & cur_mask;
        uint16_t kill = 0;
        while (nb) {
            int z = __builtin_ctz(nb);
            nb &= nb - 1;
            kill |= adj[z];
        }
        collect_tf6_H_rec(adj, (uint16_t)(cur_mask | (1u << x)), cand & ~(adj[x] & kill), need - 1, out, cnt, max_out);
    }
}

static void collect_tf7_rec(const uint32_t *adj, uint32_t cur_mask, uint32_t cand,
                            int need, int *cur, int depth, int out[][7], int *cnt, int max_out) {
    if (*cnt >= max_out) return;
    if (need == 1) {
        while (cand && *cnt < max_out) {
            int x = __builtin_ctz(cand);
            cand &= cand - 1;
            cur[depth] = x;
            memcpy(out[*cnt], cur, 7 * sizeof(int));
            (*cnt)++;
        }
        return;
    }
    if (__builtin_popcount(cand) < need) return;
    while (cand && *cnt < max_out) {
        int x = __builtin_ctz(cand);
        cand &= cand - 1;
        cur[depth] = x;
        uint32_t nb = adj[x] & cur_mask;
        uint32_t kill = 0;
        while (nb) {
            int z = __builtin_ctz(nb);
            nb &= nb - 1;
            kill |= adj[z];
        }
        collect_tf7_rec(adj, cur_mask | (1u << x), cand & ~(adj[x] & kill), need - 1, cur, depth + 1, out, cnt, max_out);
    }
}

static int solve_n18_case(int n, const SmallGraph *H, long long *out_cuts) {
    int d = H->n;
    if ((n != 17 && n != 18) || d < 4 || d > MAX_H) fail("neighborhood size");
    int r = n - 1 - d;

    int evar[MAX_V][MAX_V];
    memset(evar, 0, sizeof(evar));
    int nv = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            evar[i][j] = evar[j][i] = ++nv;

    CCaDiCaL *s = new_solver();
    int next_var = nv + 1;

    /* 頂点 0 の近傍 H = {1..d}、非近傍 R = {d+1..n-1} を固定 */
    for (int u = 1; u <= d; u++) add1(s, evar[0][u]);
    for (int w = d + 1; w < n; w++) add1(s, -evar[0][w]);

    int hedg_u[MAX_H_EDGES], hedg_v[MAX_H_EDGES], n_hedg = 0;
    for (int i = 0; i < d; i++) {
        for (int j = i + 1; j < d; j++) {
            if ((H->adj[i] >> j) & 1u) {
                add1(s, evar[i + 1][j + 1]);
                hedg_u[n_hedg] = i;
                hedg_v[n_hedg] = j;
                n_hedg++;
            } else {
                add1(s, -evar[i + 1][j + 1]);
            }
        }
    }

    /* R 内部は I_3-free (頂点 0 と合わせて I_4 を防ぐ) */
    for (int a = d + 1; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                add3(s, evar[a][b], evar[a][c], evar[b][c]);

    /* I_4-free: (H 内の I_3, w in R) */
    for (int a = 0; a < d; a++)
        for (int b = a + 1; b < d; b++) if (!((H->adj[a] >> b) & 1u))
            for (int c = b + 1; c < d; c++) if (!((H->adj[a] >> c) & 1u) && !((H->adj[b] >> c) & 1u))
                for (int w = d + 1; w < n; w++)
                    add3(s, evar[a + 1][w], evar[b + 1][w], evar[c + 1][w]);

    /* I_4-free: (H 内の非辺, R 内の 2 頂点) */
    for (int a = 0; a < d; a++)
        for (int b = a + 1; b < d; b++) if (!((H->adj[a] >> b) & 1u))
            for (int w1 = d + 1; w1 < n; w1++)
                for (int w2 = w1 + 1; w2 < n; w2++) {
                    ccadical_add(s, evar[a + 1][w1]); ccadical_add(s, evar[a + 1][w2]);
                    ccadical_add(s, evar[b + 1][w1]); ccadical_add(s, evar[b + 1][w2]);
                    ccadical_add(s, evar[w1][w2]);    ccadical_add(s, 0);
                }

    /* H は K_4-free なので K_5 は中心を含めず、H からは高々 3 点。
     * H と R からの個数 (3+2, 2+3, 1+4, 0+5) ごとに全辺の同時成立を禁じる。 */
    for (int a = 0; a < d; a++)
        for (int b = a + 1; b < d; b++) if ((H->adj[a] >> b) & 1u)
            for (int c = b + 1; c < d; c++) if (((H->adj[a] >> c) & 1u) && ((H->adj[b] >> c) & 1u))
                for (int w1 = d + 1; w1 < n; w1++)
                    for (int w2 = w1 + 1; w2 < n; w2++) {
                        ccadical_add(s, -evar[w1][w2]);
                        ccadical_add(s, -evar[a + 1][w1]); ccadical_add(s, -evar[b + 1][w1]); ccadical_add(s, -evar[c + 1][w1]);
                        ccadical_add(s, -evar[a + 1][w2]); ccadical_add(s, -evar[b + 1][w2]); ccadical_add(s, -evar[c + 1][w2]);
                        ccadical_add(s, 0);
                    }
    for (int e = 0; e < n_hedg; e++) {
        int a = hedg_u[e] + 1, b = hedg_v[e] + 1;
        for (int w1 = d + 1; w1 < n; w1++)
            for (int w2 = w1 + 1; w2 < n; w2++)
                for (int w3 = w2 + 1; w3 < n; w3++) {
                    ccadical_add(s, -evar[w1][w2]); ccadical_add(s, -evar[w1][w3]); ccadical_add(s, -evar[w2][w3]);
                    ccadical_add(s, -evar[a][w1]);  ccadical_add(s, -evar[a][w2]);  ccadical_add(s, -evar[a][w3]);
                    ccadical_add(s, -evar[b][w1]);  ccadical_add(s, -evar[b][w2]);  ccadical_add(s, -evar[b][w3]);
                    ccadical_add(s, 0);
                }
    }
    for (int a = 1; a <= d; a++)
        for (int w1 = d + 1; w1 < n; w1++)
            for (int w2 = w1 + 1; w2 < n; w2++)
                for (int w3 = w2 + 1; w3 < n; w3++)
                    for (int w4 = w3 + 1; w4 < n; w4++) {
                        ccadical_add(s, -evar[a][w1]);  ccadical_add(s, -evar[a][w2]);
                        ccadical_add(s, -evar[a][w3]);  ccadical_add(s, -evar[a][w4]);
                        ccadical_add(s, -evar[w1][w2]); ccadical_add(s, -evar[w1][w3]); ccadical_add(s, -evar[w1][w4]);
                        ccadical_add(s, -evar[w2][w3]); ccadical_add(s, -evar[w2][w4]); ccadical_add(s, -evar[w3][w4]);
                        ccadical_add(s, 0);
                    }
    for (int w1 = d + 1; w1 < n; w1++)
        for (int w2 = w1 + 1; w2 < n; w2++)
            for (int w3 = w2 + 1; w3 < n; w3++)
                for (int w4 = w3 + 1; w4 < n; w4++)
                    for (int w5 = w4 + 1; w5 < n; w5++) {
                        int v5[5] = {w1, w2, w3, w4, w5};
                        for (int p = 0; p < 5; p++)
                            for (int q = p + 1; q < 5; q++)
                                ccadical_add(s, -evar[v5[p]][v5[q]]);
                        ccadical_add(s, 0);
                    }

    /* H 内の三角形なし 6 点 S と w in R が三角形を持つには、S 内のある辺の
     * 両端を w が見ることが必要十分。pvar はその 2 辺を要求する片方向の
     * 含意で十分（t と同じ理由）。S は高々 C(12,6)=924 個、辺は各々高々 15 本。 */
    if (d >= 6) {
        uint16_t tf6s[1024];
        int n_tf6 = 0;
        collect_tf6_H_rec(H->adj, 0, (uint16_t)((1u << d) - 1u), 6, tf6s, &n_tf6, 1024);
        if (n_tf6 > 0) {
            int pvar[16][MAX_H_EDGES];
            for (int wi = 0; wi < r; wi++) {
                int w = d + 1 + wi;
                for (int e = 0; e < n_hedg; e++) {
                    int pv = next_var++;
                    pvar[wi][e] = pv;
                    add2(s, -pv, evar[w][hedg_u[e] + 1]);
                    add2(s, -pv, evar[w][hedg_v[e] + 1]);
                }
            }
            for (int ti = 0; ti < n_tf6; ti++) {
                uint16_t mask = tf6s[ti];
                int eids[20], ne = 0;
                for (int e = 0; e < n_hedg; e++) {
                    if (((mask >> hedg_u[e]) & 1u) && ((mask >> hedg_v[e]) & 1u)) eids[ne++] = e;
                }
                for (int wi = 0; wi < r; wi++) {
                    for (int j = 0; j < ne; j++) ccadical_add(s, pvar[wi][eids[j]]);
                    ccadical_add(s, 0);
                }
            }
        }
    }

    /* 最大次数制約: 頂点 0 が最大次数 d なので全頂点 u >= 1 で deg(u) <= d */
    for (int i = 0; i < d; i++) {
        int u = i + 1;
        int cap = d - (1 + __builtin_popcount(H->adj[i]));
        int lits[MAX_V], m = 0;
        for (int w = d + 1; w < n; w++) lits[m++] = evar[u][w];
        add_at_most_k(s, lits, m, cap, &next_var);
    }
    for (int w = d + 1; w < n; w++) {
        int lits[MAX_V], m = 0;
        for (int u = 1; u < n; u++) if (u != w) lits[m++] = evar[w][u];
        add_at_most_k(s, lits, m, d, &next_var);
    }

    /* R 上の辞書式対称性除去 */
    for (int w = d + 1; w < n - 1; w++) {
        int va[MAX_V], vb[MAX_V];
        for (int u = 0; u < d; u++) {
            va[u] = evar[w][u + 1];
            vb[u] = evar[w + 1][u + 1];
        }
        add_lex_geq(s, va, vb, d, &next_var);
    }

    int tvar[MAX_V][MAX_V][MAX_V];
    memset(tvar, 0, sizeof(tvar));
    long long cuts = 0;

    while (1) {
        if (is_unsat(s)) {
            ccadical_release(s);
            *out_cuts = cuts;
            return 0; /* UNSAT */
        }
        uint32_t adj[MAX_V] = {0};
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (edge_value(s, evar[i][j])) {
                    adj[i] |= (1u << j);
                    adj[j] |= (1u << i);
                }
        /* 16 は 1 回に追加する件数の上限。違反が 1 件でもあれば再度解く。
         * 0 件のときだけ全探索が終わり、最初の 16 件で検証を打ち切ることはない。 */
        int tfs[16][7], cur[7], ntf = 0;
        collect_tf7_rec(adj, 0, (1u << n) - 1u, 7, cur, 0, tfs, &ntf, 16);
        if (ntf > 0) {
            for (int idx = 0; idx < ntf; idx++) {
                int *tf = tfs[idx];
                for (int p = 0; p < 7; p++)
                    for (int q = p + 1; q < 7; q++)
                        if (tf[p] > tf[q]) { int tmp = tf[p]; tf[p] = tf[q]; tf[q] = tmp; }
                int tlits[35], nt = 0;
                for (int p = 0; p < 7; p++)
                    for (int q = p + 1; q < 7; q++)
                        for (int l = q + 1; l < 7; l++) {
                            int a = tf[p], b = tf[q], c = tf[l];
                            int tv = tvar[a][b][c];
                            if (!tv) {
                                tv = next_var++;
                                tvar[a][b][c] = tv;
                                add2(s, -tv, evar[a][b]);
                                add2(s, -tv, evar[b][c]);
                                add2(s, -tv, evar[a][c]);
                            }
                            tlits[nt++] = tv;
                        }
                for (int p = 0; p < nt; p++) ccadical_add(s, tlits[p]);
                ccadical_add(s, 0);
            }
            cuts += ntf;
            continue;
        }
        ccadical_release(s);
        *out_cuts = cuts;
        return 1; /* SAT */
    }
}

typedef struct {
    int n;
    const SmallGraph *tasks;
    size_t num_tasks;
    atomic_size_t next_idx;
    atomic_size_t done;
    atomic_int sat_found;
    atomic_llong total_cuts;
    double t0;
} N18Shared;

static void *n18_worker(void *arg) {
    N18Shared *sh = (N18Shared *)arg;
    while (!atomic_load(&sh->sat_found)) {
        size_t idx = atomic_fetch_add(&sh->next_idx, 1);
        if (idx >= sh->num_tasks) break;
        long long cuts = 0;
        if (solve_n18_case(sh->n, &sh->tasks[idx], &cuts) == 1) {
            atomic_store(&sh->sat_found, 1);
            break;
        }
        atomic_fetch_add(&sh->total_cuts, cuts);
        size_t done = atomic_fetch_add(&sh->done, 1) + 1;
        if (done % 1000 == 0 || done == sh->num_tasks) {
            printf("  n=%d 進捗: %zu / %zu UNSAT (cuts=%lld, %.2fs)\n",
                   sh->n, done, sh->num_tasks, (long long)atomic_load(&sh->total_cuts), now_sec() - sh->t0);
            fflush(stdout);
        }
    }
    return NULL;
}

static bool prove_f4_n18(int threads, bool quick_mode) {
    printf("[Step 3] n=18 の近傍別 SAT 検査（命題 5、%s）\n",
           quick_mode ? "部分検査" : "全件検査");
    double t0 = now_sec();
    size_t total_nbhds = 0;
    size_t counts[16];
    SmallGraph *nbhds = enumerate_n18_nbhds(&total_nbhds, counts);
    printf("  nauty 近傍列挙完了 (%.2fs): 合計 %zu 類 (d=13: %zu 類)\n   ",
           now_sec() - t0, total_nbhds, counts[13]);
    for (int d = 4; d <= 12; d++) printf(" d=%d:%zu", d, counts[d]);
    printf("\n");
    fflush(stdout);

    /* 別実装で照合した各次数の件数を実行時にも確認する。
     * この表は結果の代用には使わず、実際の列挙との不一致を検出する。 */
    static const size_t expected[] = {9, 24, 84, 353, 1829, 8753, 8688, 403, 8, 0};
    for (int d = 4; d <= 13; ++d)
        if (counts[d] != expected[d - 4]) fail("unexpected neighborhood count by degree");
    if (total_nbhds != 20151) fail("incomplete neighborhood enumeration");

    SmallGraph *run_list = nbhds;
    size_t run_cnt = total_nbhds;
    SmallGraph *subset = NULL;
    if (quick_mode) {
        /* --quick 時は d=4..7 (470類) と d=12 (8類) のみ実行して動作検証 */
        subset = checked_calloc(total_nbhds, sizeof(SmallGraph));
        run_cnt = 0;
        for (size_t i = 0; i < total_nbhds; i++) {
            if (nbhds[i].n <= 7 || nbhds[i].n == 12) subset[run_cnt++] = nbhds[i];
        }
        if (run_cnt != 478) fail("unexpected quick sample size");
        run_list = subset;
        printf("  [--quick モード] d=4..7 および d=12 (%zu 類) のみ検証します\n", run_cnt);
        fflush(stdout);
    }

    N18Shared sh = {
        .n = 18, .tasks = run_list, .num_tasks = run_cnt,
        .next_idx = 0, .done = 0, .sat_found = 0, .total_cuts = 0,
        .t0 = now_sec()
    };
    run_workers(threads, n18_worker, &sh);
    bool ok = atomic_load(&sh.sat_found) == 0;
    size_t done = atomic_load(&sh.done);
    if (ok && done != run_cnt) fail("incomplete n=18 search");
    const char *status;
    if (!ok) status = "SAT (反例発見!)";
    else if (quick_mode) status = "部分検査のみ。h(18) の下界 5 は未検証";
    else status = "全件 UNSAT -> f(4) <= 17 (h(18) >= 5)";
    printf("  結果: %s (%zu / %zu 類 UNSAT, total_cuts=%lld, %.2fs)\n\n",
           status, done, total_nbhds, (long long)atomic_load(&sh.total_cuts), now_sec() - sh.t0);
    fflush(stdout);
    free(subset);
    free(nbhds);
    return ok;
}

/* ============================================================================
 * 6. メイン関数: 検証できた範囲に限り確定値を出力
 * ============================================================================ */

static int parse_threads(const char *s) {
    if (!*s || strspn(s, "0123456789") != strlen(s)) return 0;
    char *end;
    errno = 0;
    long value = strtol(s, &end, 10);
    if (errno || *end || value < 1 || value > MAX_THREADS) return 0;
    return (int)value;
}

int main(int argc, char **argv) {
    bool quick_mode = false, have_threads = false;
    int threads = 8;
    for (int i = 1; i < argc; i++) {
        if (!quick_mode && strcmp(argv[i], "--quick") == 0) {
            quick_mode = true;
        } else if (!have_threads && (threads = parse_threads(argv[i])) != 0) {
            have_threads = true;
        } else {
            fprintf(stderr, "Usage: %s [--quick] [threads: 1..%d]\n", argv[0], MAX_THREADS);
            return EXIT_FAILURE;
        }
    }
    nauty_check(WORDSIZE, SETWORDSNEEDED(MAX_H + 1), MAX_H + 1, NAUTYVERSIONID);
    double t_all = now_sec();

    printf("================================================================\n");
    printf("Erdős Problem #813: %s (threads=%d)\n",
           quick_mode ? "--quick 部分検査" : "h(1)..h(24) 厳密計算", threads);
    printf("================================================================\n\n");

    /* Step 1: 証人 W_12, W_17, W_24 の全数総当たり検証 (命題 6) */
    if (!verify_all_witnesses()) return 1;

    /* Step 2: f_5(3) <= 9 および f(3) <= 12 の SAT 証明 (命題 4) */
    printf("[Step 2] f(3) <= 12 (n=13, K_4-free, alpha_tri<=6 の非存在証明: 命題 4)\n");
    if (!prove_k4_free_unsat(10, 6, 0, threads)) return 1;
    if (!prove_k4_free_unsat(13, 7, 3, threads)) return 1;
    printf("  -> f(3) = 12 (h(13) >= 4) 確定\n\n");

    /* Step 3: 全件モードのみ f(4) <= 17 を証明 (命題 5) */
    if (!prove_f4_n18(threads, quick_mode)) return 1;

    /* 単調性で区間の左端の下界と右端の上界を伝播する。
     * 部分検査では命題 5 の結論を一切使用しない。 */
    const int last = quick_mode ? 17 : 24;
    int h[25] = {0};
    for (int n = 1; n <= last; ++n) {
        int lo = n >= 18 ? 5 : n >= 13 ? 4 : n >= 7 ? 3 : 1;
        int hi = n <= 6 ? 1 : n <= 12 ? 3 : n <= 17 ? 4 : 5;
        if (lo != hi) fail("bounds do not agree");
        h[n] = lo;
    }

    printf("================================================================\n");
    printf("確定結果 h(1)..h(%d) (総所要時間 %.2fs)\n", last, now_sec() - t_all);
    for (int n = 1; n <= last; n++) printf("  h(%2d) = %d\n", n, h[n]);
    if (quick_mode) {
        printf("18 <= n <= 24 では 4 <= h(n) <= 5（d=8..11 の SAT 検査を省略）\n");
    } else {
        printf("\nOEIS DATA (n=1..24):\n");
        for (int n = 1; n <= last; n++) printf("%d%s", h[n], n == last ? "\n" : ", ");
    }
    printf("================================================================\n");
    if (fflush(stdout) != 0 || ferror(stdout)) fail("output failed");
    return 0;
}
