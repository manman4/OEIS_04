/*
 * A404254: Erdős–Rogers 関数 a(n) = f_{3,5}(n) を n = 1..21 について求め、
 *          b404254_01.txt に "n a(n)" の形で保存する（標準出力にも出す）。経過は標準エラーに出す。
 *          既存ファイルは上書きしない。全 21 行の出力とバイト単位で一致する場合だけ正常終了する。
 *
 * 定義: a(n) = K_5 を含まない n 頂点グラフ G 全体についての τ(G) の最小値。
 *       τ(G) = 三角形を含まない誘導部分グラフの最大頂点数。
 *
 * 記法: 「(t, k) 良い」グラフ = K_t を含まず τ <= k のグラフ（どの k+1 頂点にも三角形がある）。
 *       N_k = (5, k) 良いグラフの最大頂点数、D_k = (4, k) 良いグラフの最大頂点数（N_0 = D_0 = 0）。
 *       α(G) = 独立集合の最大の大きさ。N(v) = v の近傍、N[v] = N(v) ∪ {v}。
 *
 * 結果の根拠（使う値は、すべて同じ実行の中で計算するか、素朴な方法で確かめたもの）:
 *   n <= 13      : 第 1 部の全探索で D_1..D_6 と N_1..N_5 を求める（N_1..N_5 = 1, 4, 5, 9, 13）。
 *   14 <= n <= 17: N_5 = 13 と、17 頂点の (5, 6) 良いグラフ W6（第 3 部）より a(n) = 6。
 *   n = 18       : 18 頂点の (5, 6) 良いグラフがないことを第 4 部で示す（N_6 = 17）。よって a(18) >= 7。
 *   18 <= n <= 21: 21 頂点の (5, 7) 良いグラフ W7（第 3 部）より a(n) <= 7。
 *
 * ---------------- 第 0 部: 基本的な事実 ----------------
 *  (1) a(n) = min{k : N_k >= n}。(t, k) 良いことは誘導部分グラフに引き継がれる（頂点を除いても K_t は
 *      できず、三角形を含まない集合は大きくならない）ので、「m 頂点の (t, k) 良いグラフがある」は m に
 *      ついて単調。
 *  (2) (t, a) 良い G1 と (t, b) 良い G2 の互いに素な和は (t, a+b) 良い（K_t も三角形も連結成分の中にしかなく、τ は
 *      足し算）。よって N_k >= N_a + N_b（a+b = k）。孤立点を足して N_k >= N_{k-1} + 1。
 *      t = 4 では同じ不等式が D について成り立つ。
 *  (3) (t, k) 良い n 頂点グラフ G の次数 d の頂点 v について:
 *      ・N(v) は K_{t-1} を含まず（含めば v と K_t）、N(v) の三角形を含まない集合は G でもそうなので、
 *        G[N(v)] は (t-1, k) 良い。t = 5 なら d <= D_k。t = 4 なら N(v) 自身が三角形を含まない（含めば K_4）
 *        ので d = τ(G[N(v)]) <= k。
 *      ・G - N[v] の三角形を含まない集合に v を足しても三角形を含まないので、G - N[v] は (t, k-1) 良い。
 *        よって n - 1 - d <= (t, k-1) 良いグラフの最大頂点数。
 *  (4) 三角形を含まない 6 頂点のグラフは独立な 3 点を含む（R(3,3) = 6）: 頂点 u の次数が 3 以上なら、u の
 *      隣接点のうち 3 個は、どの 2 個が隣接しても u と三角形になるので独立。次数が 2 以下なら u の非隣接点が
 *      3 個以上あり、そのうち 2 個が非隣接なら u と合わせて独立な 3 点、どの 2 個も隣接なら三角形で矛盾。
 *      よって α <= 2 のグラフの三角形を含まない集合は 5 点以下で、α <= 2 で K_5 を含まないグラフは (5, 5) 良い。
 *
 * ---------------- 第 1 部: 全探索で D_k（k <= 6）と N_k（k <= 5）を求める ----------------
 *  (5) (t, k) 良いグラフの最大頂点数を B_k と書く（t = 4 なら D_k、t = 5 なら N_k）。
 *      B_k の求め方: 下界 L（(2) と見つけたグラフ）から m = L+1, L+2, ... の順に「m 頂点の (t, k) 良い
 *      グラフがあるか」を調べ、最初になかった m の 1 つ前が B_k（(1) の単調性）。(3) より
 *      B_k <= B_{k-1} + (次数の上限) + 1 なので、そこまでで必ず止まる。
 *      t = 4 では次数の上限は k、t = 5 では D_k（先に t = 4 で求める）。
 *  (6) 生成（McKay の canonical augmentation）: グラフの親を「標準的な最小次数の頂点を除いたグラフ」とする
 *      （標準的な頂点は、最小次数の頂点のうち不変量 (inv1, 色) が最大のもの、その中で nauty の標準ラベルが
 *      最大のもの）。親に頂点 v を足して子を作り、v がその軌道に入るときだけ受け入れる。同じ親からの同型な
 *      子は、子の標準形、または親の自己同型群の軌道で除く（(7)）。性質が誘導部分グラフに引き継がれるので、
 *      その性質をもつグラフはこの木にちょうど 1 回ずつ現れる。
 *  (7) nauty を省ける場合: v より (inv1, 色) が大きい最小次数の頂点があれば棄却。v が唯一の最大なら v が
 *      標準的な頂点で、同じ親から同型な子ができるのは近傍 S, S' が親の自己同型群 Aut(P) の同じ軌道に
 *      あるときだけ（子の同型写像は v を v に移し、P の自己同型を引き起こす）。Aut(P) の生成元を nauty で
 *      1 回求め、S が軌道の中で最小のときだけ受け入れる（群の位数が 5000 を超える親では子の標準形で除く）。
 *      色（color refinement）と inv1 は同型で保たれる量だけで決まるので、これらで比べても同型不変。
 *  (8) 足す頂点 v の近傍 S（|S| = d）の条件（親 P は (t, k) 良い）:
 *      ・K_t ができない ⇔ S が K_{t-1} を含まない。S は頂点を 1 個ずつ足して作り、u を足すときに
 *        「u と、S の K_{t-3} と、w が K_{t-1} をなす」点 w を以後の候補から除く（ban_add）。K_{t-1} ができるとすれば、
 *        その最後の頂点は、最後から 2 番目の頂点を足した時点で候補から除かれるので矛盾。
 *      ・新しくできる三角形を含まない (k+1) 点集合は v を含み、その残りは P の三角形を含まない k 点集合 T で、
 *        v が三角形を作らない ⇔ S∩T に辺がない。よって「τ <= k のまま」⇔ P の三角形を含まない k 点集合
 *        T のどれについても S∩T が辺を含む。
 *      ・(3) の次数の上限: 次数が上限に達した頂点は S に入れない。|S| も上限以下。
 *      ・v は子の最小次数の頂点: 親での次数が d-1 の頂点は S に必ず入り、d-2 以下の頂点があれば不可能。
 *  (9) 最小次数による枝刈り: 目標 m の探索で、最後の m 頂点のグラフの最小次数は δ = m - 1 - B_{k-1} 以上
 *      （(3)）。親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は高々 1 減るので、途中の
 *      j 頂点のグラフの最小次数は δ - (m-j) 以上。これに満たないグラフや子は除く。最後の段では同型判定を
 *      せず、見つかった時点で打ち切る。
 *  (10) 証拠のグラフ: 各 k について (t, k) 良い B_k 頂点のグラフを保存し（(2) の和か探索で見つけたもの）、
 *      生成とは別の素朴な判定（K_t の有無、三角形を含まない最大集合の分枝限定）で確かめる。
 *
 * ---------------- 第 2 部: (4, 6) 良く α <= 3 のグラフの同型類をすべて作る ----------------
 *  (11) この性質も誘導部分グラフに引き継がれるので、(6)〜(8) と同じ生成（t = 4, k = 6、(9) と次数の上限は
 *      使わない）に「α <= 3」の条件を足して、すべての同型類を 1 回ずつ作る。新しくできる独立な 4 点は v を
 *      含み、残りは P - S の独立な 3 点なので、「P - S が独立な 3 点を含まない」を条件にする。
 *      (4, 6) 良いので D_6 の定義より頂点数は D_6 以下。D_6 + 1 頂点まで作って 0 個であることも確かめる。
 *      各頂点数の個数は、nauty の geng に同じ条件の枝刈り関数を付けて数えた表（9, 24, 84, 353, 1829, 8753,
 *      8688, 403, 8, 0（4..13 頂点））と照合し、違えば止まる。
 *
 * ---------------- 第 3 部: 証拠のグラフ ----------------
 *  (12) W6（17 頂点）: 16 頂点のグラフに、頂点 0..11 と隣接する頂点 16 を足したもの（隣接ビットマスクを
 *      埋め込む）。W7（21 頂点、12 正則）: 頂点 A_i = i, B_i = 7+i, C_i = 14+i（i ∈ Z/7）で、
 *      A 内は円周距離 1, 2、B 内は 3、C 内は 1, 3、A_i-B_j は (j-i) mod 7 ∈ {0,1,2,3,4}、
 *      A_i-C_j は {0,1,3}、B_i-C_j は {1,3,4,5,6} のとき隣接。どちらも素朴な判定で、K_5 を含まないことと
 *      τ を確かめる（τ(W6) = 6、τ(W7) = 7）。上界の証拠としてだけ使う。
 *
 * ---------------- 第 4 部: 18 頂点の (5, 6) 良いグラフはない ----------------
 *  G を 18 頂点の (5, 6) 良いグラフと仮定する。
 *  (13) α(G) <= 3: 独立な 4 点 I があれば、G - I は 14 頂点で K_5 を含まない。α(G - I) <= 2 なら (4) より
 *      G - I は (5, 5) 良いが、第 1 部で求めた N_5 = 13 < 14 に反する。よって G - I は独立な 3 点 J を含み、
 *      I ∪ J は辺がすべて I と J の間にある 7 点なので三角形を含まず、τ(G) <= 6 に反する。
 *  (14) v を最大次数 d の頂点とし、H = N(v)、M = V - N[v]（|M| = 17 - d）とする。G のどの頂点の次数も d 以下。
 *      H は K_4 を含まず（含めば v と K_5）、H の 7 点は G の 7 点なので三角形を含み、α(H) <= α(G) <= 3。
 *      よって H は第 2 部の同型類のどれか（頂点の番号の付け方は自由なので、その表のグラフそのものとしてよい）。
 *      (3) より d <= D_6、|M| = 17 - d <= N_5（よって d >= 17 - N_5）。
 *  (15) x ∈ M の H 内の隣接先 X（x の「型」）の条件:
 *      ・X は K_4 を含まない（含めば x と K_5）。
 *      ・H - X は独立な 3 点を含まない（x は v とも H - X とも隣接しないので、含めば x と独立な 4 点）。
 *      ・H の三角形を含まない 6 点集合 T はどれも X∩T に辺をもつ（なければ T ∪ {x} は三角形を含まない 7 点）。
 *      ・x の M 内の非隣接点は互いに隣接する（非隣接な y, z があれば {v, x, y, z} が独立）。K_5 がないので
 *        それは 4 点以下。よって x は M 内の |M|-5 点以上と隣接し、次数 <= d より |X| <= d - max(0, |M|-5)。
 *  (16) 型 X, Y の 2 点 x, y ∈ M（同じ型も含む）:
 *      ・非隣接なら、H - X - Y の 2 点は隣接（非隣接な a, b があれば {x, y, a, b} が独立）。
 *      ・隣接なら、X∩Y は三角形を含まない（含めば x, y と K_5）。
 *      ・H の三角形を含まない 5 点集合 S で S∩X, S∩Y がともに辺をもたないもの: S ∪ {x, y} の三角形は、
 *        x か y の一方だけを含むなら S∩X か S∩Y の辺が要り、両方を含むなら x と y の辺と S∩X∩Y の点が要る。
 *        よって x, y が非隣接なら、また隣接でも S∩X∩Y が空なら、S ∪ {x, y} は三角形を含まない 7 点。
 *      これを型の対ごとに表にする（pairs: 1 = 非隣接だけ可、2 = 隣接だけ可、3 = 両方可、0 = 不可）。
 *  (17) 3 点 x, y, z ∈ M が三角形をなさないとき、その間の辺 ab ごとの「a と b に共通の H 内の隣接点」の
 *      和集合を C とすると、H - C は独立な 3 点 T を含まない（含めば {v, x, y, z} ∪ T は三角形を含まない
 *      7 点: v は M と隣接しない、T は独立、M の 2 点と H の 1 点の三角形はその 2 点の辺と共通の隣接点
 *      （C に入る）が要る、M の 1 点と T の 2 点の三角形は T の辺が要る）。
 *  (18) 探索の順序: M の点の並べ方は自由なので、型を (|X|, X) の順に並べた番号が広義単調増加になる順に
 *      M の点を足す。残り r 点（今の点を含む）の型の大きさは今の型の大きさ c 以上で、H の点 u はあと
 *      d - deg(u) 個の M の点としか隣接できない（次数 <= d）ので、Σ_{u ∈ H} (d - deg(u)) >= r*c が必要。
 *      また、次数が d に達した H の点を含む型は使えない。
 *  (19) 1 点 x を足すとき、M の前の点 y との隣接を 1 個ずつ決め、そのたびに次を確かめる:
 *      ・(16) の表、(15) の非隣接点の条件、(17)（x, y と前の点 a の 3 点）。
 *      ・x, y を隣接させるとき: x と y の次数 <= d、x と y の共通の隣接点（今の時点）が三角形を含まない
 *        （含めば K_5）。K_5 に M の点が 2 個以上あれば、その中で最後に足した点 x と、残りの M の点のうち
 *        番号が最大の点 y の隣接を決めるとき、残りの 3 点はすでに x と y の共通の隣接点なので見つかる。
 *        M の点が 1 個なら残りの 4 点は H の K_4 で (15) に反し、0 個なら H が K_4 を含まないことに反する。
 *      ・最後に、x を含む独立な 4 点がないことを素朴に確かめる。
 *      M をすべて足せたグラフは、全 5 点集合と全 7 点集合の素朴な判定で確かめ、本当に (5, 6) 良いものだけを
 *      数える。全探索の集計後、1 件でもあれば N_6 >= 18 なので異常終了する。
 *      (15)〜(19) の条件はどれも上の証明により、本当の G を除くことはない。
 *  (20) 並列化: 同型類（H）を共有メモリの番号で 1 つずつ各プロセスに渡す。どの H も 1 つのプロセスが
 *      最後まで調べ、全プロセスが正常に終わったときだけ「ない」とする。
 *
 * コンパイル（nauty のライブラリが必要。Debian/Ubuntu は libnauty-dev、macOS は brew install nauty）:
 *   gcc -O3 -std=c17 -Wall -Wextra -Wpedantic -Wshadow -Wconversion -Werror 404254_01.c -o 404254_01 -lnauty
 *   （ヘッダやライブラリの場所が標準でなければ -I/-L を足す。例: -I$(brew --prefix)/include -L$(brew --prefix)/lib）
 * 実行: ./404254_01 [PROCS]（PROCS は並列プロセス数、1..256）
 *       省略時はオンライン CPU 数が 1..256 ならその値、範囲外または取得失敗なら 1。
 */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <nauty/nauty.h>

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef MAP_ANONYMOUS
#define MAP_ANONYMOUS MAP_ANON
#endif

#define MAXV 32                                         /* グラフの頂点数の上限（ビットマスク 32 ビット） */
#define NTERMS 21                                       /* 求める項数 */
#define BFILE "b404254_01.txt"

typedef uint32_t u32;

static int pc(u32 x) { return __builtin_popcount(x); }
static int lowbit(u32 x) { return __builtin_ctz(x); }
static u32 low_mask(int nv) { return nv >= 32 ? ~0u : ((1u << nv) - 1u); }

static double t_start;
static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static double elapsed(void) { return now_sec() - t_start; }

_Noreturn static void fatal(const char *msg) {
    fprintf(stderr, "\nError: %s\n", msg);
    exit(2);
}
static void *xmalloc(size_t size) {
    void *p = malloc(size == 0 ? 1 : size);
    if (!p) fatal("out of memory");
    return p;
}
static void *xrealloc(void *p, size_t size) {
    void *q = realloc(p, size == 0 ? 1 : size);
    if (!q) fatal("out of memory");
    return q;
}

typedef struct { u32 *a; size_t len, cap; } U32Vec;
static void u32vec_push(U32Vec *v, u32 x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? 2 * v->cap : 64;
        v->a = xrealloc(v->a, v->cap * sizeof *v->a);
    }
    v->a[v->len++] = x;
}

/* 独立な 3 点を含むか（adj の上で、集合 S の中） */
static bool has_indep3(const u32 *adj, u32 S) {
    for (u32 X = S; X; X &= X - 1) {
        const int i = lowbit(X);
        const u32 A = S & ~adj[i] & ~((2u << i) - 1u);
        for (u32 Y = A; Y; Y &= Y - 1) {
            const int j = lowbit(Y);
            if (A & ~adj[j] & ~((2u << j) - 1u)) return true;
        }
    }
    return false;
}
/* 三角形を含むか（集合 S の中） */
static bool has_tri(const u32 *adj, u32 S) {
    for (u32 X = S; X; X &= X - 1) {
        const int i = lowbit(X);
        const u32 up = S & adj[i] & ~((2u << i) - 1u);
        for (u32 Y = up; Y; Y &= Y - 1)
            if (up & adj[lowbit(Y)]) return true;
    }
    return false;
}

/* ======================= 第 1 部・第 2 部: canonical augmentation ======================= */

static int Tcl;                                         /* K_t を含まない（t = 4 または 5） */
static int K;                                           /* τ の上限 k */
static int Dk;                                          /* (3)(8): 次数の上限 */
static int deltaT;                                      /* (9): δ */
static int target;                                      /* 探索の目標の頂点数 */
static bool collectMode;                                /* 第 2 部: 同型類を集める */
static int collectMax;                                  /* 第 2 部: 集める頂点数の上限 */
static bool stopAll;
static u32 foundAdj[MAXV];
static int mwords;

static uint64_t mix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}
static void sort_u64(uint64_t *a, int len) {
    for (int i = 1; i < len; i++) {
        const uint64_t x = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; }
        a[j + 1] = x;
    }
}

/* (7) 頂点の色分け（color refinement）: 次数から始め、「自分の色と近傍の色の多重集合」のハッシュで細分し、
 *     色の数が増えなくなるまで繰り返す。色はハッシュ値の順位なので同型写像は色を保つ（ハッシュの衝突は
 *     色分けを粗くするだけで、同型不変であることは変わらない）。 */
static void color_refine(int nv, const u32 *adj, int *col) {
    for (int i = 0; i < nv; i++) col[i] = pc(adj[i]);
    int ncol = -1;
    for (int round = 0; round < nv; round++) {
        uint64_t h[MAXV], sorted[MAXV];
        for (int i = 0; i < nv; i++) {
            uint64_t s = 0;
            for (u32 A = adj[i]; A; A &= A - 1) s += mix64((uint64_t)col[lowbit(A)]);
            const uint64_t ci = (uint64_t)(uint32_t)col[i];
            h[i] = mix64((ci * UINT64_C(0x100000001B3)) ^ s);
            sorted[i] = h[i];
        }
        sort_u64(sorted, nv);
        int nc = 0;
        for (int i = 0; i < nv; i++)
            if (nc == 0 || sorted[nc - 1] != sorted[i]) sorted[nc++] = sorted[i];
        for (int i = 0; i < nv; i++) {
            int lo = 0, hi = nc - 1;
            while (lo < hi) {
                const int mid = (lo + hi) / 2;
                if (sorted[mid] < h[i]) lo = mid + 1; else hi = mid;
            }
            col[i] = lo;
        }
        if (nc == ncol) break;
        ncol = nc;
    }
}

/* 頂点の簡単な不変量: 近傍の次数の和と、頂点を含む三角形の数 */
static uint64_t inv1(const u32 *adj, int w) {
    uint64_t s = 0, tri = 0;
    for (u32 A = adj[w]; A; A &= A - 1) {
        const int u = lowbit(A);
        s += (uint64_t)pc(adj[u]);
        tri += (uint64_t)pc(adj[u] & adj[w]);
    }
    return s * 1024 + tri / 2;
}

/* nauty に渡す初期の色分け: 頂点を (次数, inv1) の昇順に並べ、値が同じものを同じ色にする（同型で保たれる
 * 量だけで決まり、色の並び順も値の順なので、標準形と軌道は色なしの場合と同じ意味をもつ）。 */
static void set_partition(int nv, const u32 *adj, int *lab, int *ptn) {
    uint64_t kv[MAXV];
    for (int i = 0; i < nv; i++) {
        kv[i] = ((uint64_t)pc(adj[i]) << 48) | inv1(adj, i);
        lab[i] = i;
    }
    for (int i = 1; i < nv; i++) {
        const int x = lab[i];
        int j = i - 1;
        while (j >= 0 && kv[lab[j]] > kv[x]) { lab[j + 1] = lab[j]; j--; }
        lab[j + 1] = x;
    }
    for (int i = 0; i < nv; i++) ptn[i] = (i + 1 < nv && kv[lab[i]] == kv[lab[i + 1]]) ? 1 : 0;
}

/* nauty の形のグラフ（mwords = 1 なので行 i は g[i]、頂点 j のビットは最上位から j 番目） */
static void build_nauty_graph(int nv, const u32 *adj, graph *g) {
    for (int i = 0; i < nv; i++) {
        setword row = 0;
        for (u32 A = adj[i]; A; A &= A - 1) row |= (setword)1 << (WORDSIZE - 1 - lowbit(A));
        g[i] = row;
    }
}

/* 親の自己同型群の生成元（親の頂点数ごとに別の場所に置く。再帰の深い段が浅い段のものを壊さないため） */
static int gensBuf[MAXV + 1][MAXV][MAXV];
static int gensCnt[MAXV + 1];
static int collectDepth = -1;
static void collect_gen(int count, int *perm, int *orbits, int numorbits, int stabvertex, int nv) {
    (void)count; (void)orbits; (void)numorbits; (void)stabvertex;
    if (collectDepth < 0) return;
    if (gensCnt[collectDepth] >= MAXV) fatal("too many automorphism generators");
    memcpy(gensBuf[collectDepth][gensCnt[collectDepth]], perm, (size_t)nv * sizeof(int));
    gensCnt[collectDepth]++;
}

/* 親 P（k 頂点）の自己同型群の生成元を gensBuf[k] に入れ、群の位数が GROUP_CAP 以下なら true */
#define GROUP_CAP 5000.0
static bool parent_group(int k, const u32 *adj) {
    graph g[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.defaultptn = FALSE;
    options.userautomproc = collect_gen;
    build_nauty_graph(k, adj, g);
    set_partition(k, adj, lab, ptn);
    gensCnt[k] = 0;
    collectDepth = k;
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, k, NULL);
    collectDepth = -1;
    if (stats.errstatus != 0) fatal("densenauty failed in parent_group");
    return stats.grpsize2 == 0 && stats.grpsize1 <= GROUP_CAP;
}

/* (7): S が Aut(P)（P は k 頂点）による軌道の中で（ビット列の整数として）最小か。
 *      軌道の大きさは群の位数（<= GROUP_CAP）以下。訪問済みの判定は世代番号つきのハッシュ表で行う。 */
#define HT (1 << 14)                                    /* > 2 * GROUP_CAP */
static u32 htKey[HT], htGen[HT], htStamp = 0;
static u32 orbitBuf[(int)GROUP_CAP + 1];
static bool ht_insert(u32 x) {                          /* 新しく入れたら true */
    u32 h = (u32)mix64(x) & (HT - 1);
    while (htGen[h] == htStamp) {
        if (htKey[h] == x) return false;
        h = (h + 1) & (HT - 1);
    }
    htGen[h] = htStamp;
    htKey[h] = x;
    return true;
}
static bool orbit_min(u32 S, int k) {
    if (gensCnt[k] == 0) return true;
    if (++htStamp == 0) { memset(htGen, 0, sizeof htGen); htStamp = 1; }
    int len = 0;
    orbitBuf[len++] = S;
    ht_insert(S);
    for (int h = 0; h < len; h++)
        for (int gi = 0; gi < gensCnt[k]; gi++) {
            const int *pm = gensBuf[k][gi];
            u32 img = 0;
            for (u32 X = orbitBuf[h]; X; X &= X - 1) img |= 1u << pm[lowbit(X)];
            if (img < S) return false;
            if (ht_insert(img)) {
                if (len > (int)GROUP_CAP) fatal("orbit too large");
                orbitBuf[len++] = img;
            }
        }
    return true;
}

/* 子 G（nv 頂点、新しい頂点は nv-1）の標準形を cg に入れ、新しい頂点が標準的な頂点の軌道に入るかを返す。
 * 標準的な頂点（(6)）: 最小次数の頂点のうち key = (inv1, 色) が最大のもの、その中で標準ラベルが最大のもの。 */
static bool canonical_child(int nv, const u32 *adj, const uint64_t *key, graph *cg) {
    graph g[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    build_nauty_graph(nv, adj, g);
    set_partition(nv, adj, lab, ptn);
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, nv, cg);
    if (stats.errstatus != 0) fatal("densenauty failed in canonical_child");
    const int dv = pc(adj[nv - 1]);                     /* v は最小次数（(8)） */
    uint64_t maxkey = 0;
    for (int i = 0; i < nv; i++)
        if (pc(adj[i]) == dv && key[i] > maxkey) maxkey = key[i];
    for (int i = nv - 1; i >= 0; i--) {                 /* 標準ラベルが最大のもの */
        const int w = lab[i];
        if (pc(adj[w]) == dv && key[w] == maxkey) return orbits[w] == orbits[nv - 1];
    }
    return false;
}

/* 新しい頂点 v = nv-1 が標準的な頂点の候補かを不変量だけで判定する（v は最小次数）。
 * 戻り値 0: 候補でない（棄却）、1: v が唯一の候補（受理）、2: nauty が必要。key には最小次数の頂点の
 * (inv1, 色) を入れる（inv1 だけで決まるときは色を計算しない）。 */
static int quick_test(int nv, const u32 *adj, uint64_t *key) {
    const int v = nv - 1, dv = pc(adj[v]);
    const uint64_t iv = inv1(adj, v);
    bool tie = false;
    for (int i = 0; i < v; i++) {
        if (pc(adj[i]) != dv) continue;
        const uint64_t t = inv1(adj, i);
        if (t > iv) return 0;
        if (t == iv) tie = true;
        key[i] = t << 32;
    }
    key[v] = iv << 32;
    if (!tie) return 1;
    int col[MAXV];
    color_refine(nv, adj, col);
    for (int i = 0; i < nv; i++)
        if (pc(adj[i]) == dv) key[i] = (inv1(adj, i) << 32) | (uint64_t)col[i];
    for (int i = 0; i < v; i++) {
        if (pc(adj[i]) != dv) continue;
        if (key[i] > key[v]) return 0;
        if (key[i] == key[v]) return 2;
    }
    return 1;
}

/* (8): S（K_{t-1} を含まない）に u を足すとき、以後 S に入れてはいけない点 w の集合
 *      = 「w が u と S の K_{t-3} とで K_{t-1} をなす」点。t = 4 では u と、S のうち u に隣接する 1 点の両方に隣接する点、
 *      t = 5 では u と S の辺 {a, b} の両端に隣接する点（a, b は u に隣接）。 */
static u32 ban_add(const u32 *adj, u32 S, int u) {
    const u32 X = S & adj[u];
    u32 ban = 0;
    if (Tcl == 4) {
        for (u32 Y = X; Y; Y &= Y - 1) ban |= adj[u] & adj[lowbit(Y)];
    } else {
        for (u32 Y = X; Y; Y &= Y - 1) {
            const int a = lowbit(Y);
            for (u32 Z = X & adj[a] & ~((2u << a) - 1u); Z; Z &= Z - 1)
                ban |= adj[u] & adj[a] & adj[lowbit(Z)];
        }
    }
    return ban;
}

/* (8): 親の三角形を含まない r 点集合をすべて列挙する */
static void tf_sets(const u32 *adj, u32 S, u32 cand, int r, U32Vec *out) {
    if (r == 0) { u32vec_push(out, S); return; }
    while (cand) {
        if (pc(cand) < r) return;
        const int u = lowbit(cand);
        cand &= cand - 1;
        u32 ban = 0;                                    /* S の点 s（u と隣接）と u とで三角形になる点 */
        for (u32 X = S & adj[u]; X; X &= X - 1) ban |= adj[u] & adj[lowbit(X)];
        tf_sets(adj, S | (1u << u), cand & ~ban, r - 1, out);
    }
}

/* 同じ親からの子の標準形の集合（親ごとに作る小さなハッシュ集合） */
typedef struct { uint64_t *keys; unsigned char *used; size_t cap, cnt; int len; } Seen;
static size_t seen_hash(const uint64_t *k, int len) {
    uint64_t h = 0x12345678ULL;
    for (int i = 0; i < len; i++) h = mix64(h ^ k[i]);
    return (size_t)h;
}
static void seen_put(Seen *s, const uint64_t *k) {
    size_t h = seen_hash(k, s->len) & (s->cap - 1);
    while (s->used[h]) h = (h + 1) & (s->cap - 1);
    s->used[h] = 1;
    memcpy(s->keys + h * (size_t)s->len, k, (size_t)s->len * sizeof(uint64_t));
    s->cnt++;
}
static bool seen_insert(Seen *s, const graph *cg, int len) {   /* 新しく入れたら true */
    uint64_t k[MAXV];
    for (int i = 0; i < len; i++) k[i] = (uint64_t)cg[i];
    if (s->cap == 0) {
        s->len = len;
        s->cap = 64;
        s->keys = xmalloc(s->cap * (size_t)len * sizeof(uint64_t));
        s->used = xmalloc(s->cap);
        memset(s->used, 0, s->cap);
    } else if (len != s->len) {
        fatal("internal error: canonical forms of different sizes");
    }
    size_t h = seen_hash(k, len) & (s->cap - 1);
    while (s->used[h]) {
        if (!memcmp(s->keys + h * (size_t)len, k, (size_t)len * sizeof(uint64_t))) return false;
        h = (h + 1) & (s->cap - 1);
    }
    if (2 * (s->cnt + 1) > s->cap) {                    /* 埋まり具合を 50% 以下に保つ */
        Seen t = { NULL, NULL, 2 * s->cap, 0, len };
        t.keys = xmalloc(t.cap * (size_t)len * sizeof(uint64_t));
        t.used = xmalloc(t.cap);
        memset(t.used, 0, t.cap);
        for (size_t i = 0; i < s->cap; i++)
            if (s->used[i]) seen_put(&t, s->keys + i * (size_t)len);
        free(s->keys);
        free(s->used);
        *s = t;
    }
    seen_put(s, k);
    return true;
}
static void seen_free(Seen *s) {
    free(s->keys);
    free(s->used);
}

/* 第 2 部: 集めた同型類 */
#define MAXH 13                                         /* H の頂点数の上限（D_6 + 1 以上が必要） */
typedef struct { u32 adj[MAXH]; } HGraph;
static HGraph *hcls[MAXH + 1];
static size_t hcnt[MAXH + 1], hcap[MAXH + 1];
static void collect_store(int m, const u32 *adj) {
    if (m > MAXH) fatal("H too large");
    if (hcnt[m] == hcap[m]) {
        hcap[m] = hcap[m] ? 2 * hcap[m] : 64;
        hcls[m] = xrealloc(hcls[m], hcap[m] * sizeof(HGraph));
    }
    HGraph *g = &hcls[m][hcnt[m]++];
    memset(g, 0, sizeof *g);
    for (int i = 0; i < m; i++) g->adj[i] = adj[i];
}

static void gen(int m, const u32 *adj);

typedef struct {
    int m, d;
    const u32 *adj;
    const U32Vec *Ts;                                   /* 親の三角形を含まない k 点集合 */
    Seen *seen;
    int group_state;                                    /* 親の群: 0 = 未計算、1 = 位数 <= CAP、2 = それより大 */
    bool final_found;
} ChildCtx;

static void pick(ChildCtx *cx, u32 S, u32 cand, int r) {
    if (r == 0) {
        for (size_t i = 0; i < cx->Ts->len; i++) {      /* (8): S∩T が辺を含む */
            const u32 X = S & cx->Ts->a[i];
            bool edge = false;
            for (u32 Y = X; Y && !edge; Y &= Y - 1) if (cx->adj[lowbit(Y)] & X) edge = true;
            if (!edge) return;
        }
        if (collectMode && has_indep3(cx->adj, low_mask(cx->m) & ~S)) return;   /* (11): α <= 3 */
        if (!collectMode && cx->m + 1 == target) {      /* (9): 最後の段。見つけたグラフを記録して打ち切る */
            cx->final_found = true;
            for (int i = 0; i < cx->m; i++) foundAdj[i] = cx->adj[i] | (((S >> i) & 1u) ? (1u << cx->m) : 0u);
            foundAdj[cx->m] = S;
            return;
        }
        u32 child[MAXV];
        for (int i = 0; i < cx->m; i++) child[i] = cx->adj[i] | (((S >> i) & 1u) ? (1u << cx->m) : 0u);
        child[cx->m] = S;
        uint64_t key[MAXV];
        const int q = quick_test(cx->m + 1, child, key);
        if (q == 0) return;
        if (q == 1) {                                   /* (7) */
            if (cx->group_state == 0) cx->group_state = parent_group(cx->m, cx->adj) ? 1 : 2;
            if (cx->group_state == 1) {
                if (orbit_min(S, cx->m)) gen(cx->m + 1, child);
                return;
            }
        }
        graph cg[MAXV * 4];
        if (!canonical_child(cx->m + 1, child, key, cg)) return;
        if (!seen_insert(cx->seen, cg, cx->m + 1)) return;   /* 同じ親からの同型な子 */
        gen(cx->m + 1, child);
        return;
    }
    while (cand && !cx->final_found && !stopAll) {
        if (pc(cand) < r) return;
        const int u = lowbit(cand);
        cand &= cand - 1;
        const u32 ban = ban_add(cx->adj, S, u);         /* S を K_{t-1} を含まないまま保つ */
        pick(cx, S | (1u << u), cand & ~ban, r - 1);
    }
}

static void gen(int m, const u32 *adj) {
    if (stopAll) return;
    if (collectMode) {
        collect_store(m, adj);
        if (m >= collectMax) return;
    }
    int deg[MAXV], mindeg = MAXV;
    for (int i = 0; i < m; i++) { deg[i] = pc(adj[i]); if (deg[i] < mindeg) mindeg = deg[i]; }
    if (!collectMode && mindeg < deltaT - (target - m)) return;   /* (9) */
    U32Vec Ts = { NULL, 0, 0 };
    const u32 all = low_mask(m);
    if (m >= K) tf_sets(adj, 0, all, K, &Ts);
    Seen seen = { NULL, NULL, 0, 0, 0 };
    int group_state = 0;
    int dmin = collectMode ? 0 : deltaT - (target - (m + 1));   /* (9): 子の最小次数は d */
    if (dmin < 0) dmin = 0;
    int dmax = mindeg + 1;                              /* (8): v は子の最小次数の頂点 */
    if (dmax > m) dmax = m;
    if (dmax > Dk) dmax = Dk;                           /* (3) */
    u32 full = 0;                                       /* 次数が上限の頂点（S に入れない） */
    for (int i = 0; i < m; i++) if (deg[i] >= Dk) full |= 1u << i;
    for (int d = dmin; d <= dmax && !stopAll; d++) {
        u32 forced = 0;
        bool ok = true;
        for (int i = 0; i < m; i++) { if (deg[i] == d - 1) forced |= 1u << i; if (deg[i] < d - 1) ok = false; }
        if (!ok || (forced & full)) continue;
        u32 ban = 0, base = 0;                          /* 必ず入る頂点を 1 個ずつ足す（(8)） */
        for (u32 F = forced; F && ok; F &= F - 1) {
            const int p = lowbit(F);
            if ((ban >> p) & 1u) ok = false;            /* 必ず入る頂点だけで K_{t-1} ができる */
            ban |= ban_add(adj, base, p);
            base |= 1u << p;
        }
        if (!ok) continue;
        const int r = d - pc(forced);
        if (r < 0) continue;
        const u32 cand = all & ~forced & ~ban & ~full;
        ChildCtx cx = { m, d, adj, &Ts, &seen, group_state, false };
        pick(&cx, forced, cand, r);
        group_state = cx.group_state;
        if (!collectMode && m + 1 == target && cx.final_found) stopAll = true;
    }
    seen_free(&seen);
    free(Ts.a);
}

/* 目標 m 頂点の (Tcl, K) 良いグラフがあるか（あれば foundAdj に記録して true） */
static bool search(int m) {
    const u32 adj1[MAXV] = { 0 };
    stopAll = false;
    collectMode = false;
    target = m;
    gen(1, adj1);
    return stopAll;
}

/* ======================= 素朴な判定（(10)(12)、第 4 部の確認） ======================= */

typedef struct { int nv; u32 adj[MAXV]; } Graph;

/* K_t を含むか（素朴な判定: 辺 a < b と、その両方に隣接する b より大きい点の中の K_{t-2}） */
static bool has_kt(const Graph *g, int t) {
    for (int a = 0; a < g->nv; a++)
        for (int b = a + 1; b < g->nv; b++) {
            if (!((g->adj[a] >> b) & 1u)) continue;
            const u32 C = g->adj[a] & g->adj[b] & ~((2u << b) - 1u);
            for (u32 X = C; X; X &= X - 1) {
                const int c = lowbit(X);
                if (t == 4) {
                    if (g->adj[c] & C) return true;
                } else {
                    const u32 E = C & g->adj[c];
                    for (u32 Y = E; Y; Y &= Y - 1) if (g->adj[lowbit(Y)] & E) return true;
                }
            }
        }
    return false;
}
/* 三角形を含まない誘導部分グラフの最大頂点数（素朴な分枝限定。tf_sets とは別の書き方） */
static void tau_bb(const Graph *g, u32 S, int i, int size, int *best) {
    if (size > *best) *best = size;
    if (size + (g->nv - i) <= *best) return;
    for (int v = i; v < g->nv; v++) {
        bool ok = true;                                 /* S ∪ {v} が三角形を含まないか */
        for (int a = 0; a < g->nv && ok; a++) {
            if (!((S >> a) & 1u) || !((g->adj[v] >> a) & 1u)) continue;
            if (g->adj[a] & g->adj[v] & S) ok = false;
        }
        if (ok) tau_bb(g, S | (1u << v), v + 1, size + 1, best);
        if (size + (g->nv - v - 1) <= *best) return;
    }
}
static int tau(const Graph *g) {
    int best = 0;
    tau_bb(g, 0, 0, 0, &best);
    return best;
}
static bool graph_ok(const Graph *g) {                 /* 対称で、ループがなく、範囲内 */
    if (g->nv < 0 || g->nv > MAXV) return false;
    const u32 all = low_mask(g->nv);
    for (int i = 0; i < g->nv; i++) {
        if ((g->adj[i] & ~all) || ((g->adj[i] >> i) & 1u)) return false;
        for (int j = 0; j < g->nv; j++)
            if (((g->adj[i] >> j) & 1u) != ((g->adj[j] >> i) & 1u)) return false;
    }
    return true;
}
static Graph disjoint_union(const Graph *g1, const Graph *g2) {
    Graph g;
    memset(&g, 0, sizeof g);
    g.nv = g1->nv + g2->nv;
    for (int i = 0; i < g1->nv; i++) g.adj[i] = g1->adj[i];
    for (int i = 0; i < g2->nv; i++) g.adj[g1->nv + i] = g2->adj[i] << g1->nv;
    return g;
}

/* ======================= 第 1 部: D_k と N_k を求める ======================= */

/* (Tcl, k) 良いグラフの最大頂点数 N[1..Kmax] を求める。cap[k] は (3) の次数の上限。 */
static void solve(int t, int Kmax, const int *cap, int *N) {
    static Graph W[MAXV + 1];
    Tcl = t;
    N[0] = 0;
    memset(&W[0], 0, sizeof W[0]);
    for (K = 1; K <= Kmax; K++) {
        Dk = cap[K];
        Graph one;                                      /* 孤立点 */
        memset(&one, 0, sizeof one);
        one.nv = 1;
        Graph best = disjoint_union(&W[K - 1], &one);   /* (2) */
        for (int a = 1; a < K; a++) {
            if (W[a].nv + W[K - a].nv > MAXV) fatal("vertex limit");
            const Graph g = disjoint_union(&W[a], &W[K - a]);
            if (g.nv > best.nv) best = g;
        }
        const int U = N[K - 1] + Dk + 1;                /* (3)(5) */
        if (U > MAXV) fatal("vertex limit");
        while (best.nv < U) {                           /* (5) */
            const int m = best.nv + 1;
            deltaT = m - 1 - N[K - 1];
            const bool f = search(m);
            fprintf(stderr, "[t=%d k=%d] %d vertices: %s  (%.1f s)\n", t, K, m, f ? "found" : "none", elapsed());
            if (!f) break;
            memset(&best, 0, sizeof best);
            best.nv = m;
            for (int i = 0; i < m; i++) best.adj[i] = foundAdj[i];
        }
        if (!graph_ok(&best) || has_kt(&best, t) || tau(&best) > K) fatal("bad witness");   /* (10) */
        N[K] = best.nv;
        W[K] = best;
        fprintf(stderr, "[t=%d k=%d] %s_k = %d  (%.1f s)\n", t, K, t == 4 ? "D" : "N", N[K], elapsed());
    }
}

/* ======================= 第 4 部: M を足していく探索 ======================= */

#define MAXHS (1 << MAXH)
#define MAXOPT 4096                                     /* 型の数の上限（超えたら止まる） */
#define MAXW (MAXOPT / 64)
static int NT, hd, MS, capH;                            /* 全体の頂点数、d = |H|、|M|、(15) の |X| の上限 */
static u32 FULLH;
static u32 hadj[MAXH];                                  /* H 内の隣接（ビット i が H の頂点 i） */
static unsigned char edgelessT[MAXHS], hasTriT[MAXHS], hasThreeT[MAXHS], isCliqueT[MAXHS];
static u32 tf5[MAXHS], tf6[MAXHS];
static int ntf5, ntf6;
static u32 opts[MAXOPT];                                /* 型 X（(|X|, X) の順） */
static int nopt, NW;
static unsigned char *pairs;                            /* pairs[i * nopt + j]（(16)） */
static uint64_t *rows;                                  /* rows[j]: pairs[j][i] != 0 の型 i のビット列 */
static uint64_t cm[MAXV][MAXW];                         /* cm[k]: 置いた k 点のすべてと組める型 */
/* 全体のグラフ: 頂点 0 = v、1..d = H、d+1.. = M */
static u32 fadj[MAXV];
static int fdeg[MAXV];
static int optOf[MAXV];                                 /* M の k 番目の点の型 */
static long long extNodes, extComp, extReject;
static u32 extExample[MAXV];

/* 全 5 点集合と全 7 点集合を調べる素朴な判定（K_5 がなく、どの 7 点にも三角形がある） */
static bool brute_ok(int nv, const u32 *a) {
    for (u32 S = 0; S < (1u << nv); S++) {
        const int p = pc(S);
        if (p != 5 && p != 7) continue;
        int v[7], k = 0;
        for (int i = 0; i < nv; i++) if ((S >> i) & 1u) v[k++] = i;
        if (p == 5) {
            bool clique = true;
            for (int i = 0; i < 5 && clique; i++)
                for (int j = i + 1; j < 5; j++)
                    if (!((a[v[i]] >> v[j]) & 1u)) { clique = false; break; }
            if (clique) return false;
        } else {
            bool tri = false;
            for (int i = 0; i < 7 && !tri; i++)
                for (int j = i + 1; j < 7 && !tri; j++)
                    for (int l = j + 1; l < 7; l++)
                        if (((a[v[i]] >> v[j]) & 1u) && ((a[v[i]] >> v[l]) & 1u) && ((a[v[j]] >> v[l]) & 1u)) { tri = true; break; }
            if (!tri) return false;
        }
    }
    return true;
}

static void place(int k, int lastIdx);

/* (19): M の k 番目の点 x（型 j）の、M の点 y = 0..k-1 との隣接を決める。nb = x の全体での近傍（ここまで）、
 *       nonM = x と隣接しないと決めた M の点（全体の番号のビット） */
static void decide(int k, int j, int y, u32 nb, u32 nonM) {
    const int xid = hd + 1 + k;
    const u32 X = opts[j];
    if (y == k) {
        if (has_indep3(fadj, low_mask(xid) & ~nb)) return;   /* x を含む独立な 4 点 */
        fadj[xid] = nb;
        for (u32 Z = nb; Z; Z &= Z - 1) { const int z = lowbit(Z); fadj[z] |= 1u << xid; fdeg[z]++; }
        fdeg[xid] = pc(nb);
        optOf[k] = j;
        const uint64_t *rw = rows + (size_t)j * (size_t)NW;
        for (int w = j >> 6; w < NW; w++) cm[k + 1][w] = cm[k][w] & rw[w];
        place(k + 1, j);
        for (u32 Z = nb; Z; Z &= Z - 1) { const int z = lowbit(Z); fadj[z] &= ~(1u << xid); fdeg[z]--; }
        fadj[xid] = 0;
        fdeg[xid] = 0;
        return;
    }
    const int yid = hd + 1 + y;
    const u32 Y = opts[optOf[y]];
    const unsigned char pr = pairs[(size_t)j * (size_t)nopt + (size_t)optOf[y]];
    /* 非隣接: (16)、(15) の非隣接点は互いに隣接、(17) */
    if ((pr & 1) && (fadj[yid] & nonM) == nonM) {
        bool ok = true;
        for (int a = 0; a < y && ok; a++) {
            const int aid = hd + 1 + a;
            const bool xa = (nb >> aid) & 1u, ay = (fadj[aid] >> yid) & 1u;
            const u32 A = opts[optOf[a]];
            u32 C = 0;
            if (xa) C |= X & A;
            if (ay) C |= A & Y;
            if (hasThreeT[FULLH & ~C]) ok = false;
        }
        if (ok) decide(k, j, y + 1, nb, nonM | (1u << yid));
    }
    /* 隣接: (16)、次数 <= d、共通の隣接点に三角形がない（K_5）、(17) */
    if ((pr & 2) && fdeg[yid] + 1 <= hd && pc(nb) + 1 <= hd && !has_tri(fadj, nb & fadj[yid])) {
        bool ok = true;
        for (int a = 0; a < y && ok; a++) {
            const int aid = hd + 1 + a;
            const bool xa = (nb >> aid) & 1u, ay = (fadj[aid] >> yid) & 1u;
            if (xa && ay) continue;                     /* 三角形 */
            const u32 A = opts[optOf[a]];
            u32 C = X & Y;
            if (xa) C |= X & A;
            if (ay) C |= A & Y;
            if (hasThreeT[FULLH & ~C]) ok = false;
        }
        if (ok) decide(k, j, y + 1, nb | (1u << yid), nonM);
    }
}

static void place(int k, int lastIdx) {
    extNodes++;
    if (k == MS) {                                      /* (19): 素朴な判定で確かめる */
        if (!brute_ok(NT, fadj)) { extReject++; return; }
        extComp++;
        memcpy(extExample, fadj, sizeof extExample);
        return;
    }
    const int r = MS - k;
    int Scap = 0;
    u32 full = 0;
    for (int u = 0; u < hd; u++) { Scap += hd - fdeg[u + 1]; if (fdeg[u + 1] >= hd) full |= 1u << u; }
    for (int w = lastIdx >> 6; w < NW; w++) {
        uint64_t bits = cm[k][w];
        if (w == (lastIdx >> 6)) bits &= ~0ULL << (lastIdx & 63);
        for (; bits; bits &= bits - 1) {
            const int j = (w << 6) | __builtin_ctzll(bits);
            const u32 X = opts[j];
            if (r * pc(X) > Scap) return;              /* (18) */
            if (X & full) continue;
            decide(k, j, 0, X << 1, 0);
        }
    }
}

/* H（hd 頂点、隣接 hadj）について (15)(16) の表を作り、M を足す探索をする */
static void ext_class(void) {
    const u32 NS = 1u << hd;
    for (u32 A = 0; A < NS; A++) {
        bool el = true, cl = true, tr = false, th = false;
        for (u32 Z = A; Z; Z &= Z - 1) {
            const int i = lowbit(Z);
            if (hadj[i] & A) el = false;
            if (A & ~hadj[i] & ~(1u << i)) cl = false;
        }
        tr = has_tri(hadj, A);
        th = has_indep3(hadj, A);
        edgelessT[A] = el; isCliqueT[A] = cl; hasTriT[A] = tr; hasThreeT[A] = th;
    }
    ntf5 = ntf6 = 0;                                    /* H の三角形を含まない 5 点集合と 6 点集合 */
    for (u32 A = 0; A < NS; A++) {
        const int p = pc(A);
        if (p == 5 && !hasTriT[A]) tf5[ntf5++] = A;
        if (p == 6 && !hasTriT[A]) tf6[ntf6++] = A;
    }
    nopt = 0;                                           /* (15) の型 */
    for (int sz = 0; sz <= capH; sz++)
        for (u32 X = 0; X < NS; X++) {
            if (pc(X) != sz || hasThreeT[FULLH & ~X]) continue;
            bool ok = true;
            for (u32 Z = X; Z && ok; Z &= Z - 1) if (hasTriT[X & hadj[lowbit(Z)]]) ok = false;   /* K_4 */
            for (int s = 0; s < ntf6 && ok; s++) if (edgelessT[tf6[s] & X]) ok = false;
            if (!ok) continue;
            if (nopt >= MAXOPT) fatal("too many types");
            opts[nopt++] = X;
        }
    NW = (nopt + 63) >> 6;
    /* (16) の表。S∩X が辺をもたない tf5 の番号の一覧を型ごとに作る */
    pairs = xrealloc(pairs, (size_t)nopt * (size_t)nopt + 1);
    int *elStart = xmalloc(((size_t)nopt + 1) * sizeof(int));
    int *elIdx = NULL;
    size_t elLen = 0, elCap = 0;
    for (int i = 0; i < nopt; i++) {
        elStart[i] = (int)elLen;
        for (int s = 0; s < ntf5; s++)
            if (edgelessT[tf5[s] & opts[i]]) {
                if (elLen == elCap) { elCap = elCap ? 2 * elCap : 1024; elIdx = xrealloc(elIdx, elCap * sizeof(int)); }
                elIdx[elLen++] = s;
            }
    }
    elStart[nopt] = (int)elLen;
    unsigned char *mark = xmalloc((size_t)ntf5 + 1);
    memset(mark, 0, (size_t)ntf5 + 1);
    for (int i = 0; i < nopt; i++) {
        for (int q = elStart[i]; q < elStart[i + 1]; q++) mark[elIdx[q]] = 1;
        const u32 X = opts[i];
        for (int j = i; j < nopt; j++) {
            const u32 Y = opts[j];
            bool non = isCliqueT[FULLH & ~(X | Y)], adjOk = !hasTriT[X & Y];
            for (int q = elStart[j]; q < elStart[j + 1] && (non || adjOk); q++) {
                const int s = elIdx[q];
                if (!mark[s]) continue;
                non = false;
                if (!(tf5[s] & X & Y)) adjOk = false;
            }
            const unsigned char v = (unsigned char)((non ? 1 : 0) | (adjOk ? 2 : 0));
            pairs[(size_t)i * (size_t)nopt + (size_t)j] = v;
            pairs[(size_t)j * (size_t)nopt + (size_t)i] = v;
        }
        for (int q = elStart[i]; q < elStart[i + 1]; q++) mark[elIdx[q]] = 0;
    }
    free(mark);
    free(elIdx);
    free(elStart);
    rows = xrealloc(rows, ((size_t)nopt * (size_t)NW + 1) * sizeof(uint64_t));
    memset(rows, 0, ((size_t)nopt * (size_t)NW + 1) * sizeof(uint64_t));
    for (int i = 0; i < nopt; i++)
        for (int q = 0; q < nopt; q++)
            if (pairs[(size_t)i * (size_t)nopt + (size_t)q]) rows[(size_t)i * (size_t)NW + (size_t)(q >> 6)] |= 1ULL << (q & 63);
    for (int w = 0; w < NW; w++) cm[0][w] = (w < (nopt >> 6)) ? ~0ULL : ((1ULL << (nopt & 63)) - 1);
    /* 全体のグラフの初期化（v = 0 は H のすべてと隣接） */
    memset(fadj, 0, sizeof fadj);
    memset(fdeg, 0, sizeof fdeg);
    for (int i = 0; i < hd; i++) { fadj[i + 1] = (hadj[i] << 1) | 1u; fadj[0] |= 1u << (i + 1); }
    for (int i = 0; i <= hd; i++) fdeg[i] = pc(fadj[i]);
    place(0, 0);
}

/* (20): 並列で全部の H を調べる */
typedef struct { int d; size_t idx; } Job;
typedef struct { long next, done; } Shared;
typedef struct { long long nodes, comps, rejects, compsByD[MAXH + 1]; int hasExample, d; u32 example[MAXV]; } Result;

static void run_jobs(const Job *jobs, long njobs, Shared *sh, Result *res) {
    memset(res, 0, sizeof *res);
    for (;;) {
        const long i = __atomic_fetch_add(&sh->next, 1L, __ATOMIC_RELAXED);
        if (i >= njobs) break;
        hd = jobs[i].d;
        MS = NT - 1 - hd;
        capH = hd - (MS > 5 ? MS - 5 : 0);
        FULLH = low_mask(hd);
        memcpy(hadj, hcls[hd][jobs[i].idx].adj, sizeof hadj);
        extComp = 0;
        ext_class();
        if (extComp && !res->hasExample) {
            res->hasExample = 1;
            res->d = hd;
            memcpy(res->example, extExample, sizeof res->example);
        }
        res->comps += extComp;
        res->compsByD[hd] += extComp;
        __atomic_fetch_add(&sh->done, 1L, __ATOMIC_RELAXED);
    }
    res->nodes = extNodes;
    res->rejects = extReject;
}

static bool wait_worker(pid_t pid, int *status) {
    pid_t ret;
    do { ret = waitpid(pid, status, 0); } while (ret < 0 && errno == EINTR);
    if (ret < 0) perror("waitpid");
    return ret == pid;
}

/* 18 頂点の (5, 6) 良いグラフを探す。見つかった数を返す（-1 はエラー） */
static long long check_no_18(int dmin, int dmax, int P, Result *total) {
    static const int order[] = { 11, 10, 9, 8, 12, 7, 6, 5, 4, 13, 3, 2, 1, 0 };   /* 重い頂点数から */
    long njobs = 0;
    for (int d = dmin; d <= dmax; d++) njobs += (long)hcnt[d];
    Job *jobs = xmalloc((size_t)njobs * sizeof(Job));
    long q = 0;
    for (size_t oi = 0; oi < sizeof order / sizeof order[0]; oi++) {
        const int d = order[oi];
        if (d < dmin || d > dmax) continue;
        for (size_t i = 0; i < hcnt[d]; i++) { jobs[q].d = d; jobs[q].idx = i; q++; }
    }
    if (q != njobs) fatal("internal error: job list");
    Shared *sh = mmap(NULL, sizeof(Shared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (sh == MAP_FAILED) { perror("mmap"); free(jobs); return -1; }
    sh->next = 0;
    sh->done = 0;
    memset(total, 0, sizeof *total);
    bool failed = false;
    if (P <= 1) {
        run_jobs(jobs, njobs, sh, total);
    } else {
        pid_t pids[256];
        struct pollfd pf[256];
        int started = 0;
        /* 子を明示的に回収できるよう、親から継承した SIGCHLD の無視を解除する。 */
        if (signal(SIGCHLD, SIG_DFL) == SIG_ERR) { perror("signal"); failed = true; }
        fflush(stdout);
        fflush(stderr);
        for (int w = 0; w < P && !failed; w++) {
            int fd[2];
            if (pipe(fd) != 0) { perror("pipe"); failed = true; break; }
            const pid_t pid = fork();
            if (pid < 0) {
                perror("fork");
                close(fd[0]);
                close(fd[1]);
                failed = true;
                break;
            }
            if (pid == 0) {
                close(fd[0]);
                for (int i = 0; i < started; i++) close(pf[i].fd);
                Result r;
                run_jobs(jobs, njobs, sh, &r);
                ssize_t sent;
                do { sent = write(fd[1], &r, sizeof r); } while (sent < 0 && errno == EINTR);
                close(fd[1]);
                _exit(sent == (ssize_t)sizeof r ? 0 : 1);
            }
            close(fd[1]);
            pf[w] = (struct pollfd){ .fd = fd[0], .events = POLLIN };
            pids[w] = pid;
            started++;
        }
        int remaining = started;
        double lastReport = elapsed();
        while (!failed && remaining > 0) {
            const int pr = poll(pf, (nfds_t)started, 1000);
            if (pr < 0) {
                if (errno == EINTR) continue;
                perror("poll");
                failed = true;
                break;
            }
            if (elapsed() - lastReport >= 10.0) {
                lastReport = elapsed();
                fprintf(stderr, "  %ld / %ld classes done  (%.1f s)\n", __atomic_load_n(&sh->done, __ATOMIC_RELAXED), njobs, elapsed());
            }
            for (int w = 0; w < started; w++) {
                if (pf[w].fd < 0 || !pf[w].revents) continue;
                if (pf[w].revents & POLLNVAL) { failed = true; break; }
                Result r;
                size_t got = 0;
                while (got < sizeof r) {
                    const ssize_t t = read(pf[w].fd, (char *)&r + got, sizeof r - got);
                    if (t < 0 && errno == EINTR) continue;
                    if (t <= 0) break;
                    got += (size_t)t;
                }
                if (got != sizeof r) { failed = true; break; }
                close(pf[w].fd);
                pf[w].fd = -1;                         /* 以後 poll の対象外 */
                remaining--;
                int status;
                if (!wait_worker(pids[w], &status) || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
                    failed = true;
                    break;
                }
                total->nodes += r.nodes;
                total->comps += r.comps;
                total->rejects += r.rejects;
                for (int d = 0; d <= MAXH; d++) total->compsByD[d] += r.compsByD[d];
                if (r.hasExample && !total->hasExample) {
                    total->hasExample = 1;
                    total->d = r.d;
                    memcpy(total->example, r.example, sizeof r.example);
                }
            }
        }
        if (failed) {
            /* 起動済みでまだ回収していない子だけを止め、短い読み込みの場合も必ず待つ。 */
            for (int w = 0; w < started; w++) if (pf[w].fd >= 0) {
                close(pf[w].fd);
                if (kill(pids[w], SIGKILL) < 0 && errno != ESRCH) perror("kill");
            }
            for (int w = 0; w < started; w++) if (pf[w].fd >= 0) {
                int status;
                wait_worker(pids[w], &status);
            }
            fprintf(stderr, "Parallel check failed.\n");
        }
    }
    if (!failed && sh->done != njobs) { fprintf(stderr, "Not all classes were checked.\n"); failed = true; }
    munmap(sh, sizeof(Shared));
    free(jobs);
    return failed ? -1 : total->comps;
}

/* ======================= 出力 ======================= */

static int aval[NTERMS + 1];
static void emit(int m, int v) {
    aval[m] = v;
    if (printf("%d %d\n", m, v) < 0 || fflush(stdout) != 0) { perror("write standard output"); exit(1); }
}

/* 開始前は行数を確認し、計算後は再度開いて各行を出力形式のまま照合する。 */
enum FileState { FILE_MISSING, FILE_PRESENT, FILE_ERROR };
static enum FileState check_bfile(bool compare) {
    struct stat st;
    if (lstat(BFILE, &st) != 0) {
        if (errno == ENOENT) return FILE_MISSING;
        perror(BFILE);
        return FILE_ERROR;
    }
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1) {
        fprintf(stderr, "%s is not a regular file with one link.\n", BFILE);
        return FILE_ERROR;
    }
    const int fd = open(BFILE, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) { perror(BFILE); return FILE_ERROR; }
    struct stat opened;
    if (fstat(fd, &opened) != 0 || opened.st_dev != st.st_dev || opened.st_ino != st.st_ino ||
        opened.st_nlink != 1 || !S_ISREG(opened.st_mode)) {
        fprintf(stderr, "Cannot verify %s.\n", BFILE);
        close(fd);
        return FILE_ERROR;
    }
    FILE *fp = fdopen(fd, "rb");
    if (!fp) { perror(BFILE); close(fd); return FILE_ERROR; }
    bool ok = true;
    for (int m = 1; m <= NTERMS && ok; m++) {
        char line[32], expected[32];
        if (!fgets(line, sizeof line, fp) || !strchr(line, '\n')) { ok = false; break; }
        if (compare) {
            const int len = snprintf(expected, sizeof expected, "%d %d\n", m, aval[m]);
            ok = len > 0 && (size_t)len < sizeof expected && strcmp(line, expected) == 0;
        }
    }
    if (fgetc(fp) != EOF || ferror(fp)) ok = false;
    if (fclose(fp) != 0) ok = false;
    if (!ok) {
        fprintf(stderr, "%s: %s; existing file left unchanged.\n", BFILE,
                compare ? "cannot confirm an exact match" : "unexpected length or format");
        return FILE_ERROR;
    }
    return FILE_PRESENT;
}

/* 完成した一時ファイルに link で出力名を付ける。検査後に他のプロセスが作ったファイルも置換しない。 */
static bool write_bfile(void) {
    const enum FileState state = check_bfile(true);
    if (state == FILE_ERROR) return false;
    if (state == FILE_PRESENT) {
        fprintf(stderr, "verified existing %s (unchanged)  (%.1f s)\n", BFILE, elapsed());
        return true;
    }
    char tmp[] = BFILE ".XXXXXX";
    const int fd = mkstemp(tmp);
    if (fd < 0) { perror("mkstemp"); return false; }
    FILE *fp = fdopen(fd, "w");
    if (!fp) { perror("fdopen"); close(fd); unlink(tmp); return false; }
    bool ok = true;
    for (int m = 1; m <= NTERMS && ok; m++) if (fprintf(fp, "%d %d\n", m, aval[m]) < 0) ok = false;
    if (ok && fflush(fp) != 0) ok = false;
    if (ok && fsync(fileno(fp)) != 0) ok = false;
    if (fclose(fp) != 0) ok = false;
    if (ok && chmod(tmp, 0644) != 0) ok = false;
    if (ok && link(tmp, BFILE) != 0) ok = false;
    if (!ok) perror(BFILE);
    if (unlink(tmp) != 0) { perror(tmp); return false; }
    if (!ok) return false;
    fprintf(stderr, "wrote %s  (%.1f s)\n", BFILE, elapsed());
    return true;
}

static bool parse_int(const char *text, long lo, long hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long v = strtol(text, &end, 10);
    if (errno == ERANGE || *end || v < lo || v > hi) return false;
    *value = (int)v;
    return true;
}

int main(int argc, char **argv) {
    const long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int P = (ncpu >= 1 && ncpu <= 256) ? (int)ncpu : 1;
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) {
        printf("Usage: %s [PROCS]  (computes a(1..%d) of A404254 and creates or verifies %s; PROCS in 1..256, default: online CPU count if in 1..256, otherwise 1)\n", argv[0], NTERMS, BFILE);
        return 0;
    }
    if (argc > 2 || (argc == 2 && !parse_int(argv[1], 1, 256, &P))) {
        fprintf(stderr, "Usage: %s [PROCS]  (PROCS in 1..256)\n", argv[0]);
        return 1;
    }
    if (check_bfile(false) == FILE_ERROR) return 1;
    t_start = now_sec();
    mwords = SETWORDSNEEDED(MAXV);
    if (mwords != 1) fatal("this program needs WORDSIZE >= 32 in nauty");
    nauty_check(WORDSIZE, mwords, MAXV, NAUTYVERSIONID);

    /* 第 1 部: D_k（k <= 6）、N_k（k <= 5） */
    int capT[MAXV + 1], D[MAXV + 1], N[MAXV + 1];
    for (int k = 0; k <= MAXV; k++) capT[k] = k;       /* (3): t = 4 なら次数 <= k */
    solve(4, 6, capT, D);
    solve(5, 5, D, N);                                  /* (3): t = 5 なら次数 <= D_k */
    for (int k = 1, m = 1; k <= 5; k++)                 /* (1) */
        for (; m <= N[k] && m <= NTERMS; m++) emit(m, k);

    /* 第 3 部: W6、W7 */
    static const u32 w6[17] = { 0x1f4d8, 0x1d9b0, 0x1b760, 0x17ac1, 0x1e583, 0x1fb06, 0x1b60d, 0x1d81b, 0x1e436,
                                0x1786c, 0x1a955, 0x156aa, 0x08aef, 0x0477d, 0x02bbb, 0x015f7, 0x00fff };
    Graph W6, W7;
    memset(&W6, 0, sizeof W6);
    W6.nv = 17;
    for (int i = 0; i < 17; i++) W6.adj[i] = w6[i];
    const int tau6 = tau(&W6);
    if (!graph_ok(&W6) || has_kt(&W6, 5) || tau6 != 6) fatal("bad witness W6");
    fprintf(stderr, "W6: %d vertices, no K_5, tau = %d  (%.1f s)\n", W6.nv, tau6, elapsed());
    memset(&W7, 0, sizeof W7);
    W7.nv = 21;
    {
        /* dist[a][b]: A=0, B=1, C=2 の組 a の i と組 b の j が隣接する (j-i) mod 7 の集合（ビット） */
        const unsigned dist[3][3] = {
            { 0x66u, 0x1Fu, 0x0Bu },                    /* A-A {1,2,5,6}, A-B {0,1,2,3,4}, A-C {0,1,3} */
            { 0u,    0x18u, 0x7Au },                    /* B-B {3,4}, B-C {1,3,4,5,6} */
            { 0u,    0u,    0x5Au } };                  /* C-C {1,3,4,6} */
        for (int a = 0; a < 3; a++)
            for (int b = a; b < 3; b++)
                for (int i = 0; i < 7; i++)
                    for (int j = 0; j < 7; j++) {
                        if (!((dist[a][b] >> ((j - i + 7) % 7)) & 1u)) continue;
                        const int u = 7 * a + i, v = 7 * b + j;
                        if (u == v) continue;
                        W7.adj[u] |= 1u << v;
                        W7.adj[v] |= 1u << u;
                    }
    }
    const int tau7 = tau(&W7);
    bool regular = true;
    for (int i = 0; i < 21; i++) if (pc(W7.adj[i]) != 12) regular = false;
    if (!graph_ok(&W7) || !regular || has_kt(&W7, 5) || tau7 != 7) fatal("bad witness W7");
    fprintf(stderr, "W7: %d vertices, 12-regular, no K_5, tau = %d  (%.1f s)\n", W7.nv, tau7, elapsed());
    if (N[5] >= W6.nv) fatal("unexpected N_5");
    for (int m = N[5] + 1; m <= W6.nv && m <= NTERMS; m++) emit(m, 6);   /* (1): N_5 < m <= 17 <= N_6 */

    /* 第 2 部: (4, 6) 良く α <= 3 のグラフの同型類 */
    if (D[6] + 1 > MAXH) fatal("D_6 too large");
    Tcl = 4; K = 6; Dk = MAXV; collectMode = true; collectMax = D[6] + 1; stopAll = false;
    {
        const u32 adj1[MAXV] = { 0 };
        gen(1, adj1);
    }
    collectMode = false;
    static const long expected[MAXH + 1] = { 0, 0, 0, 0, 9, 24, 84, 353, 1829, 8753, 8688, 403, 8, 0 };
    fprintf(stderr, "H classes (orders 4..%d):", collectMax);
    for (int d = 4; d <= collectMax; d++) fprintf(stderr, " %zu", hcnt[d]);
    fprintf(stderr, "  (%.1f s)\n", elapsed());
    for (int d = 4; d <= MAXH; d++)
        if ((long)hcnt[d] != expected[d]) fatal("H class counts differ from the table (11)");

    /* 第 4 部: 18 頂点の (5, 6) 良いグラフはない */
    NT = W6.nv + 1;
    if (NT - 4 <= N[5]) fatal("(13) needs NT - 4 > N_5");
    const int dmin = NT - 1 - N[5] > 0 ? NT - 1 - N[5] : 0, dmax = D[6];   /* (14) */
    fprintf(stderr, "checking %d-vertex graphs: max degree d = %d..%d, %d processes\n", NT, dmin, dmax, P);
    Result tot;
    const long long found = check_no_18(dmin, dmax, P, &tot);
    if (found < 0) return 2;
    fprintf(stderr, "  done: %lld nodes, %lld rejected at the end, %lld found  (%.1f s)\n", tot.nodes, tot.rejects, found, elapsed());
    if (found > 0) {
        fprintf(stderr, "found by max degree d:");
        for (int d = dmin; d <= dmax; d++) fprintf(stderr, " %d:%lld", d, tot.compsByD[d]);
        fprintf(stderr, "\nFound an %d-vertex graph with no K_5 and tau <= 6 (d = %d):", NT, tot.d);
        for (int i = 0; i < NT; i++) fprintf(stderr, " %x", tot.example[i]);
        fprintf(stderr, "\nThis contradicts the expected value; stopping.\n");
        return 2;
    }
    for (int m = NT; m <= W7.nv && m <= NTERMS; m++) emit(m, 7);   /* (1): N_6 = 17 < m <= 21 <= N_7 */
    return write_bfile() ? 0 : 1;
}
