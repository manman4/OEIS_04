/*
 * Erdős Problem #714 に関連する数列（r = 3 の場合）
 * a(n) = ex(n; K_{3,3}) = 完全二部グラフ K_{3,3}（Thomsen グラフ）を部分グラフとして含まない n 頂点の
 *        単純グラフの辺の数の最大値（Brown 1966 の g(n) は a(n) + 1）。
 * n = 1..NMAX を計算し、"0, 1, 3, 6, 10, 12, 16, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * 以下「K_{3,3} を含まない」を「許される」と書く。
 *
 * 使う事実（どれも証明つき、結果を変えない）:
 *  (1) 下界: K_{3,3} は 3 連結（2 頂点を除いても連結）なので、2 つのグラフを 1 頂点で貼り合わせても、
 *      辺を 1 本共有して（2 頂点で）貼り合わせても、K_{3,3} の像はどちらか一方に含まれる（両側にまたがる像は
 *      共有した高々 2 頂点で切り離されてしまう）。よって
 *        n>=3 で a(n) >= E0(n) = max( max_{2<=b<=n-1} a(b) + a(n-b+1),  max_{3<=b<=n-1} a(b) + a(n-b+2) - 1 )。
 *      （b >= 3 なら a(b) >= 3 で辺があるので、辺を共有できる。）
 *      したがって「辺の数が T = E0(n)+1 以上の許される n 頂点グラフ」があるかを調べ、あればその最大の
 *      辺の数が a(n)、なければ a(n) = E0(n)。
 *  (2) 生成（McKay の canonical augmentation）: グラフ G の親を「標準的な最小次数の頂点を除いたグラフ」とする。
 *      標準的な頂点は、最小次数の頂点のうち不変量 (inv1, 色) が辞書式で最大のもの、その中で nauty の
 *      標準ラベルが最大のもの（inv1 = 近傍の次数の和と三角形の数、色 = 次数から計算するハッシュ色。どちらも同型で
 *      保たれるので、この規則は同型写像と両立する）。親に頂点 v を 1 個足して子を作り、v がその軌道に
 *      入るときだけ子として受け入れる。同じ親から同型な子ができる重複は、子の標準形で取り除く。
 *      許される性質は部分グラフに引き継がれるので、許されるグラフはすべてこの木に 1 回ずつ現れる。
 *  (3) 必要な辺の数: k 頂点のグラフの最小次数は ⌊2e/k⌋ 以下なので、親の辺の数は
 *      e - ⌊2e/k⌋ 以上（k>=2 でこの式は e について単調非減少）。よって目標 T から
 *        L_n = T, L_k = L_{k+1} - ⌊2 L_{k+1}/(k+1)⌋
 *      とすると、辺の数 T 以上の n 頂点グラフに至る途中の k 頂点のグラフは L_k 本以上の辺をもつ。
 *  (4) 足す頂点 v の近傍 S（|S| = d）の条件:
 *      ・新しくできる K_{3,3} の像は v を通る。v の側の残り 2 頂点 u, w は親の中にあり、反対側の 3 頂点 x, y, z は
 *        v の隣接点なので S に入る。よって
 *          K_{3,3} ができない ⇔ S が「悪い 3 点組」を含まない、
 *        ただし {x, y, z} が悪い ⇔ 親の中で x, y, z の共通の隣接点が 2 個以上ある（共通の隣接点は x, y, z と
 *        異なるので、u, w はそこから選べる。逆も明らか）。
 *      ・v は子の最小次数の頂点: 親での次数が d-1 の頂点は S に必ず入り、d-2 以下の頂点があれば不可能。
 *        よって d <= （親の最小次数）+ 1。
 *      ・子の辺の数 e + d >= L_{k+1}。
 *  (5) 最後の段（n 頂点）では同型判定を省く。目標 T 以上の実現例が一つあれば返し、
 *      最大性は (11) の判定の繰り返しと上界で確定する。
 *  (6) nauty を省ける場合: 新しい頂点 v より (inv1, 色) が大きい最小次数の頂点があれば棄却。v が唯一の最大なら
 *      v が標準的な頂点で、標準形を計算せずに受け入れてよい。このとき同じ親から同型な子ができるのは、
 *      近傍 S と S' が親の自己同型群 Aut(P) の同じ軌道にあるときだけ（子の同型写像は標準的な頂点 v を v に
 *      移すので、P の自己同型を引き起こして S を S' に移す。逆も成り立つ）。そこで Aut(P) の生成元を nauty で
 *      1 回だけ求め（必要になったときに）、S がその軌道の中でビット列として最小のときだけ受け入れる。
 *      群の位数が 5000 を超える親では、この方法を使わず、子の標準形で重複を除く。どちらを使うかは親ごとに
 *      決まり、v が唯一の最大かどうかは同型な子の間で共通なので、二つの方法が混ざって取りこぼすことはない。
 *  (7) 先読みの上界: t 頂点、辺 e 本、最小次数 δ のグラフから木を下るとき、次に足す頂点の次数 d は
 *      (i) d <= δ + 1（頂点を 1 個除くと最小次数は高々 1 減るので、子の最小次数 d は親の最小次数 + 1 以下）、
 *      (ii) d (t-1) <= 2e（d は子の平均次数以下）、(iii) d <= t、(iv) e + d <= a(t+1)（t+1 < n）を満たし、
 *      子の最小次数は d。この条件での n 頂点での辺の数の最大値を動的計画法で表にし、T に届かない枝を切る。
 *      （(iv) は e について減少なので貪欲には決められず、DP が必要。）
 *  (8) 並列化: 第 min(10, n-2) 段のグラフを DFS の順に番号付けし、番号 mod P で P 個のプロセスに分担する
 *      （fork）。それより上の段の動作は最後の段の結果に依存しないので、番号付けはどのプロセスでも同じ。
 *      1 個の検証済み実現例で存在を確定でき、不在の確定には全担当の正常完了が必要。
 *      失敗・例外の際も作成済みの子とパイプを回収する。番号は剰余だけを保持する。
 *  (10) 上界: 最小次数の頂点 v について e - ⌊2e/n⌋ <= e(G-v) <= a(n-1) なので a(n) <= U = ⌊n a(n-1)/(n-2)⌋（と C(n,2)）。
 *      目標 T の探索は、T 本以上のグラフが 1 個見つかった時点で（全プロセスとも）打ち切り、そのグラフを返す。
 *  (11) 証拠のグラフ: 各 n について K_{3,3} を含まない n 頂点グラフ W(n)（辺の数 a(n)）を保存する。n では
 *      ・貼り合わせ（事実 (1)）の W どうしの貼り合わせ、
 *      ・n-1 頂点の W(n-1) や貼り合わせのグラフに、悪い 3 点組を含まない最大の近傍をもつ頂点を足したもの
 *      のうち辺の最大のものを下界 LB とする。LB+1 本以上のグラフを探し、見つかればそれを新しい証拠・下界に
 *      して繰り返し、見つからなければ a(n) = LB（LB = U なら探さない）。証拠のグラフは、悪い 3 点組を使わない
 *      素朴な判定（3 頂点の共通の隣接点が 3 個以上あるか）で K_{3,3} を含まないことと辺の数を毎回確かめる
 *      （下界の独立した検算）。
 *  (12) 最小次数の下界: 辺の数 e >= T の n 頂点グラフ G のどの頂点 v も、G - v が a(n-1) 本以下なので
 *      deg v >= δ_n = T - a(n-1)。木の上で親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は
 *      高々 1 減るので、k 頂点の段のグラフの最小次数は δ_n - (n-k) 以上。これに満たないグラフや、
 *      足す頂点の次数（= 子の最小次数）がこれに満たない子は除く。
 *  (9) nauty には (次数, inv1) による初期の色分けを渡す（細分の手間が減る）。色は同型で保たれる量の値の順で
 *      決まり、どの自己同型も色を保つので、標準形・軌道・自己同型群は色なしの場合と同じ意味をもつ。
 *
 * 算術範囲: n<=32、辺数<=496、次数<=31、2*辺数<=992、n*a(n-1)<=14880。
 * inv1<=984529、色<=31、キーとシフトは uint64_t に収まる。頂点のビットシフトは0..31。
 * DPは33*497*33要素で、値は-1..496。splitCounterは0..255に保つ。
 * mix、ハッシュ色の和、世代番号の符号なし周回は意図した剰余演算であり、未定義動作ではない。
 * 色の衝突も同型不変性を保ち、標準形や軌道の重複判定は完全なキーで比較する。
 * 群の位数のdouble値は軌道法と標準形法の選択だけに使い、極値の数値的近似には使わない。
 *
 * 検査対象: 1,2,3プロセスで最初の15項を照合し、UBSanと意図した符号なし周回を除く
 * 整数サニタイザーでn<=15を検査する。全32768個の6頂点グラフを独立な3+3分割判定と
 * 照合し、8頂点までの非同型生成数と32頂点のビット・拡張・貼り合わせ・DP境界も確認する。
 * ASanは検査環境でランタイム初期化に失敗したため、ASan合格とはしない。
 * これらの小範囲の検査と上の根拠は、n=32までの完全探索を実施したという意味ではない。
 *
 * コンパイル（macOS/Homebrew nauty、このファイルのフォルダーで実行）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   /usr/bin/xcrun --sdk macosx clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Werror \
 *     -I"$nauty_prefix/include" 400308_01.cpp -L"$nauty_prefix/lib" -lnauty -o 400308_01
 * 実行: ./400308_01 [NMAX [PROCS]]
 * NMAX=1..32（既定値16）、PROCS=1..256（既定値はCPU数、取得不能・範囲外なら1）。
 * 入力上限32は、計算時間や使用メモリの上限を保証しない。

 */
#include <nauty/nauty.h>

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <stdexcept>
#include <exception>
#include <unordered_set>
#include <vector>

#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

namespace {

constexpr int MAXV = 32;

int n;                                                 // 目標の頂点数
int L[MAXV + 2];                                       // 事実 (3) の必要な辺の数
int bestE;                                             // 最後の段で見つけた辺の数の最大値（なければ -1）
bool stopAll = false;                                  // 事実 (10): 目標以上のグラフが見つかったら全体を打ち切る
uint32_t foundAdj[MAXV];                               // 見つけたグラフ（証拠）
int Tgt;                                               // 目標の辺の数 T
int exk[MAXV + 2];                                     // 求めた a(k)（k < n）
// 事実 (12): k 頂点の段のグラフの最小次数の下界 δ_n - (n-k)、δ_n = T - a(n-1)
inline int dlow(int k) { return (n >= 2) ? Tgt - exk[n - 1] - (n - k) : 0; }
int mwords;                                            // nauty の 1 行の語数
int splitLevel = -1, nworkers = 1, workerId = 0;       // 事実 (8) の並列化
int splitCounter = 0; // 分担番号の剰余だけを保持し、常に 0..nworkers-1

// 事実 (7): j 頂点、辺 e 本、最小次数 delta のグラフから、事実 (2) の木を下って n 頂点に至るときの
//   辺の数の上界 fb[j][e][delta]。次に足す頂点の次数 d は
//     (i) d <= delta + 1（頂点を除くと最小次数は高々 1 減るので、子の最小次数 d は親の最小次数 + 1 以下）、
//     (ii) d (t-1) <= 2e（d は子の平均次数以下）、(iii) d <= t、(iv) e + d <= a(t+1)（t+1 < n のとき）
//   を満たし、子の最小次数は d になる。この条件だけを使った最大値を、n 頂点の側から動的計画法で求める
//   （(iv) は e について減少なので、貪欲には決められない）。
constexpr int MAXE = MAXV * (MAXV - 1) / 2;
std::vector<int> fbtab;                                // fb[j][e][delta]、到達できなければ -1
inline int &fb(int j, int e, int delta) { return fbtab[(static_cast<size_t>(j) * (MAXE + 1) + e) * (MAXV + 1) + delta]; }
void build_fb() {
    fbtab.assign(static_cast<size_t>(MAXV + 1) * (MAXE + 1) * (MAXV + 1), -1);
    for (int e = 0; e <= MAXE; e++) for (int dl = 0; dl <= MAXV; dl++) fb(n, e, dl) = e;
    for (int t = n - 1; t >= 1; t--)
        for (int e = 0; e <= t * (t - 1) / 2; e++)
            for (int dl = 0; dl <= t; dl++) {
                int dm = dl + 1;
                if (dm > t) dm = t;
                if (t >= 2 && 2 * e / (t - 1) < dm) dm = 2 * e / (t - 1);
                if (t + 1 < n && exk[t + 1] - e < dm) dm = exk[t + 1] - e;
                int best = -1;
                for (int d = 0; d <= dm; d++) { const int v = fb(t + 1, e + d, d); if (v > best) best = v; }
                fb(t, e, dl) = best;
            }
}

// 事実 (4): B[a][b] = {c : {a, b, c} が悪い 3 点組}（親 k 頂点）
void bad_triples(int k, const uint32_t *adj, uint32_t B[][MAXV]) {
    for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) B[a][b] = 0;
    for (int a = 0; a < k; a++)
        for (int b = a + 1; b < k; b++) {
            const uint32_t ab = adj[a] & adj[b];
            if (__builtin_popcount(ab) < 2) continue;
            for (int c = b + 1; c < k; c++) {
                if (__builtin_popcount(ab & adj[c]) < 2) continue;
                B[a][b] |= 1u << c; B[b][a] |= 1u << c;
                B[a][c] |= 1u << b; B[c][a] |= 1u << b;
                B[b][c] |= 1u << a; B[c][b] |= 1u << a;
            }
        }
}

// 次数から同型不変なハッシュ色を最大nv回計算し、色数が変わらなければ止める。
// 衝突や途中終了があっても同型な頂点間の対応を保つ。厳密な安定細分は必要としない。
// mixと色の和はuint64_tの意図した剰余演算で、確率的な採否判定ではない。
inline uint64_t mix(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}
int refine(int nv, const uint32_t *adj, int *col) {
    for (int i = 0; i < nv; i++) col[i] = __builtin_popcount(adj[i]);
    int ncol = -1;
    for (int round = 0; round < nv; round++) {
        uint64_t h[MAXV], sorted[MAXV];
        for (int i = 0; i < nv; i++) {
            uint64_t s = 0;
            for (uint32_t A = adj[i]; A; A &= A - 1) s += mix(static_cast<uint64_t>(col[__builtin_ctz(A)]));
            h[i] = mix(static_cast<uint64_t>(col[i]) * 0x100000001B3ULL ^ s);
            sorted[i] = h[i];
        }
        std::sort(sorted, sorted + nv);
        const int nc = static_cast<int>(std::unique(sorted, sorted + nv) - sorted);
        for (int i = 0; i < nv; i++) col[i] = static_cast<int>(std::lower_bound(sorted, sorted + nc, h[i]) - sorted);
        if (nc == ncol) break;
        ncol = nc;
    }
    return ncol;
}

// 頂点の簡単な不変量: 近傍の次数の和と、頂点を含む三角形の数
inline uint64_t inv1(const uint32_t *adj, int w) {
    uint64_t s = 0, tri = 0;
    for (uint32_t A = adj[w]; A; A &= A - 1) {
        const int u = __builtin_ctz(A);
        s += static_cast<uint64_t>(__builtin_popcount(adj[u]));
        tri += static_cast<uint64_t>(__builtin_popcount(adj[u] & adj[w]));
    }
    return s * 1024 + tri / 2;
}

// nauty に渡す初期の色分け（事実 (9)）: 頂点を (次数, inv1) の昇順に並べ、値が同じものを同じ色にする。
// 色は同型で保たれる量だけで決まり、色の並び順も値の順なので、標準形と軌道は色なしの場合と同じ意味をもつ
// （どの自己同型も次数と inv1 を保つ）。
void set_partition(int nv, const uint32_t *adj, int *lab, int *ptn) {
    uint64_t kv[MAXV];
    for (int i = 0; i < nv; i++) {
        kv[i] = (static_cast<uint64_t>(__builtin_popcount(adj[i])) << 48) | inv1(adj, i);
        lab[i] = i;
    }
    std::sort(lab, lab + nv, [&](int a, int b) { return kv[a] < kv[b]; });
    for (int i = 0; i < nv; i++) ptn[i] = (i + 1 < nv && kv[lab[i]] == kv[lab[i + 1]]) ? 1 : 0;
}

// 親の自己同型群の生成元（nauty の userautomproc で集める）
std::vector<std::vector<int>> *genSink = nullptr;
bool genFailed = false;
void collect_gen(int, int *perm, int *, int, int, int nv) {
    // C の nauty コールバックを例外で抜けず、呼び出し元で失敗を報告する。
    if (genSink && !genFailed) {
        try { genSink->push_back(std::vector<int>(perm, perm + nv)); }
        catch (...) { genFailed = true; }
    }
}

// 親 P（k 頂点）の自己同型群の生成元を gens に入れ、群の位数が CAP 以下なら true
constexpr double GROUP_CAP = 5000.0;
bool parent_group(int k, const uint32_t *adj, std::vector<std::vector<int>> &gens) {
    graph g[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats{};
    options.defaultptn = FALSE;
    options.userautomproc = collect_gen;
    EMPTYGRAPH(g, mwords, k);
    for (int i = 0; i < k; i++)
        for (uint32_t A = adj[i]; A; A &= A - 1) {
            const int j = __builtin_ctz(A);
            if (j > i) ADDONEEDGE(g, i, j, mwords);
        }
    set_partition(k, adj, lab, ptn);
    gens.clear();
    genFailed = false;
    genSink = &gens;
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, k, NULL);
    genSink = nullptr;
    if (stats.errstatus) throw std::runtime_error("nauty automorphism calculation failed");
    if (genFailed) throw std::runtime_error("cannot allocate automorphism generators");
    return stats.grpsize2 == 0 && stats.grpsize1 <= GROUP_CAP;
}

// 事実 (6): S が Aut(P) による軌道の中で（ビット列の整数として）最小か。
//   軌道の大きさは群の位数（<= GROUP_CAP）以下。訪問済みの判定は世代番号つきのハッシュ表で行う。
constexpr int HT = 1 << 14;                            // > 2 * GROUP_CAP
uint32_t htKey[HT], htGen[HT], htStamp = 0;
uint32_t orbitBuf[static_cast<int>(GROUP_CAP) + 1];
bool orbit_min(uint32_t S, const std::vector<std::vector<int>> &gens) {
    if (gens.empty()) return true;
    if (++htStamp == 0) { std::memset(htGen, 0, sizeof htGen); htStamp = 1; }
    auto insert = [&](uint32_t x) {                    // 新しく入れたら true
        uint32_t h = static_cast<uint32_t>(mix(x)) & (HT - 1);
        while (htGen[h] == htStamp) {
            if (htKey[h] == x) return false;
            h = (h + 1) & (HT - 1);
        }
        htGen[h] = htStamp; htKey[h] = x;
        return true;
    };
    int len = 0;
    orbitBuf[len++] = S;
    insert(S);
    for (int h = 0; h < len; h++)
        for (const auto &pm : gens) {
            uint32_t img = 0;
            for (uint32_t X = orbitBuf[h]; X; X &= X - 1) img |= 1u << pm[__builtin_ctz(X)];
            if (img < S) return false;
            if (insert(img)) {
                if (len > static_cast<int>(GROUP_CAP)) { std::fprintf(stderr, "\nInternal error: orbit too large.\n"); std::exit(2); }
                orbitBuf[len++] = img;
            }
        }
    return true;
}

// 標準的な最小次数の頂点（事実 (2) の規則）: 最小次数の頂点のうち、(inv1, 色) が辞書式で最大のもの、
// その中で nauty の標準ラベルが最大のもの。key[i] = inv1 * 2^32 + 色（最小次数の頂点だけ使う）。
// 子 G（nv 頂点、新しい頂点は nv-1）の標準形を cankey に入れ、新しい頂点がその軌道に入るかを返す。
bool canonical_child(int nv, const uint32_t *adj, const uint64_t *key, std::string &cankey) {
    graph g[MAXV * 4], cg[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats{};
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    EMPTYGRAPH(g, mwords, nv);
    for (int i = 0; i < nv; i++)
        for (uint32_t A = adj[i]; A; A &= A - 1) {
            const int j = __builtin_ctz(A);
            if (j > i) ADDONEEDGE(g, i, j, mwords);
        }
    set_partition(nv, adj, lab, ptn);
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, nv, cg);
    if (stats.errstatus) throw std::runtime_error("nauty canonical labelling failed");
    cankey.assign(reinterpret_cast<const char *>(cg), sizeof(graph) * static_cast<size_t>(mwords) * nv);
    const int dv = __builtin_popcount(adj[nv - 1]);    // v は最小次数（事実 (4)）
    uint64_t maxkey = 0;
    for (int i = 0; i < nv; i++)
        if (__builtin_popcount(adj[i]) == dv && key[i] > maxkey) maxkey = key[i];
    for (int i = nv - 1; i >= 0; i--) {                // 標準ラベルが最大のもの
        const int w = lab[i];
        if (__builtin_popcount(adj[w]) == dv && key[w] == maxkey) return orbits[w] == orbits[nv - 1];
    }
    return false;
}

// 新しい頂点 v = nv-1 が標準的な頂点の候補かを、不変量だけで判定する（v は最小次数であることが
// 事実 (4) で保証済み）。戻り値 0: 候補でない（棄却）、1: v が唯一の候補（受理）、2: nauty が必要。
// key には最小次数の頂点の (inv1, 色) を入れる（inv1 だけで決まるときは色を計算しない）。
int quick_test(int nv, const uint32_t *adj, uint64_t *key) {
    const int v = nv - 1, dv = __builtin_popcount(adj[v]);
    const uint64_t iv = inv1(adj, v);
    bool tie = false;
    for (int i = 0; i < v; i++) {
        if (__builtin_popcount(adj[i]) != dv) continue;
        const uint64_t t = inv1(adj, i);
        if (t > iv) return 0;
        if (t == iv) tie = true;
        key[i] = t << 32;
    }
    key[v] = iv << 32;
    if (!tie) return 1;
    int col[MAXV];
    refine(nv, adj, col);
    for (int i = 0; i < nv; i++)
        if (__builtin_popcount(adj[i]) == dv) key[i] = (inv1(adj, i) << 32) | static_cast<uint64_t>(col[i]);
    for (int i = 0; i < v; i++) {
        if (__builtin_popcount(adj[i]) != dv) continue;
        if (key[i] > key[v]) return 0;
        if (key[i] == key[v]) return 2;
    }
    return 1;
}

void gen(int k, const uint32_t *adj, int e);

// 親（k 頂点、辺 e 本）に、近傍 S の頂点を足す。cand から r 個を独立に選ぶ
struct ChildCtx {
    int k, e, d;
    const uint32_t *adj;
    const uint32_t (*B)[MAXV];                         // 悪い 3 点組
    std::unordered_set<std::string> *seen;
    int group_state;                                   // 親の群: 0 = 未計算、1 = 位数 <= CAP、2 = それより大
    std::vector<std::vector<int>> *gens;               // 親の自己同型群の生成元
    bool final_found;
};

void pick(ChildCtx &cx, uint32_t S, uint32_t cand, int r) {
    if (r == 0) {
        if (cx.k + 1 == n) {                           // 事実 (5): 見つけたグラフを証拠として記録
            cx.final_found = true;
            for (int i = 0; i < cx.k; i++) foundAdj[i] = cx.adj[i] | (((S >> i) & 1) ? (1u << cx.k) : 0u);
            foundAdj[cx.k] = S;
            return;
        }
        uint32_t child[MAXV];
        for (int i = 0; i < cx.k; i++) child[i] = cx.adj[i] | (((S >> i) & 1) ? (1u << cx.k) : 0u);
        child[cx.k] = S;
        uint64_t key[MAXV];
        const int q = quick_test(cx.k + 1, child, key);
        if (q == 0) return;
        if (q == 1) {                                  // 事実 (6): v が唯一の候補なら、軌道で重複を除く
            if (cx.group_state == 0) cx.group_state = parent_group(cx.k, cx.adj, *cx.gens) ? 1 : 2;
            if (cx.group_state == 1) {
                if (orbit_min(S, *cx.gens)) gen(cx.k + 1, child, cx.e + cx.d);
                return;
            }
        }
        std::string cankey;
        if (!canonical_child(cx.k + 1, child, key, cankey)) return;
        if (!cx.seen->insert(cankey).second) return;  // 同じ親からの同型な子
        gen(cx.k + 1, child, cx.e + cx.d);
        return;
    }
    if (__builtin_popcount(cand) < r) return;
    while (cand && !cx.final_found && !stopAll) {
        const int u = __builtin_ctz(cand);
        cand &= cand - 1;
        if (__builtin_popcount(cand) + 1 < r) return;
        uint32_t ban = 0;                              // S の点 s と u とで悪い 3 点組になる点
        for (uint32_t X = S; X; X &= X - 1) ban |= cx.B[u][__builtin_ctz(X)];
        pick(cx, S | (1u << u), cand & ~ban, r - 1);
    }
}

void gen(int k, const uint32_t *adj, int e) {
    if (stopAll) return;
    if (k == splitLevel) {
        const int owner = splitCounter;
        splitCounter = (splitCounter + 1) % nworkers;
        if (owner != workerId) return; // 事実 (8): 他のプロセスの担当
    }
    int deg[MAXV], mindeg = MAXV;
    for (int i = 0; i < k; i++) { deg[i] = __builtin_popcount(adj[i]); if (deg[i] < mindeg) mindeg = deg[i]; }
    if (fb(k, e, mindeg) < Tgt) return;               // 事実 (7)
    if (mindeg < dlow(k)) return;                      // 事実 (12)
    uint32_t B[MAXV][MAXV];
    bad_triples(k, adj, B);
    std::unordered_set<std::string> seen;
    std::vector<std::vector<int>> gens;
    int group_state = 0;                               // 親の群は必要になったときに計算する
    int dmin = L[k + 1] - e;
    if (dmin < 0) dmin = 0;
    int dmax = (mindeg + 1 < k) ? mindeg + 1 : k;
    // 最後の段は大きい d から調べ、見つかれば終わり
    for (int dd = 0; dd <= dmax - dmin; dd++) {
        const int d = (k + 1 == n) ? dmax - dd : dmin + dd;
        if (k + 1 == n && e + d <= bestE) break;
        if (k + 1 < n && fb(k + 1, e + d, d) < Tgt) continue;   // 事実 (7)
        if (d < dlow(k + 1)) continue;                 // 事実 (12): 子の最小次数は d
        uint32_t forced = 0;
        for (int i = 0; i < k; i++) if (deg[i] == d - 1) forced |= 1u << i;
        bool ok = true;
        for (int i = 0; i < k; i++) if (deg[i] < d - 1) ok = false;
        if (!ok) continue;
        uint32_t fh = 0;                               // 必ず入る頂点 2 個と悪い 3 点組になる点
        for (uint32_t F = forced; F; F &= F - 1) {
            const int p = __builtin_ctz(F);
            for (uint32_t G = F & (F - 1); G; G &= G - 1) fh |= B[p][__builtin_ctz(G)];
        }
        if (fh & forced) continue;                     // 必ず入る頂点だけで悪い 3 点組ができる
        const int r = d - __builtin_popcount(forced);
        if (r < 0) continue;
        const uint32_t all = (k == 32) ? ~0u : ((1u << k) - 1);
        const uint32_t cand = all & ~forced & ~fh;
        ChildCtx cx{k, e, d, adj, B, &seen, group_state, &gens, false};
        pick(cx, forced, cand, r);
        group_state = cx.group_state;
        if (k + 1 == n && cx.final_found) { bestE = e + d; stopAll = true; break; }   // 事実 (10)
        if (stopAll) return;
    }
}

// ---------------- 事実 (11): 証拠のグラフ ----------------
struct Graph { int nv = 0; uint32_t adj[MAXV] = {0}; };
int edges_of(const Graph &g) { int s = 0; for (int i = 0; i < g.nv; i++) s += __builtin_popcount(g.adj[i]); return s / 2; }

// K_{3,3} を含むか（素朴な判定: 3 頂点の共通の隣接点が 3 個以上あれば、その 3 頂点と共通の隣接点 3 個で K_{3,3}）
bool has_k33(const Graph &g) {
    for (int a = 0; a < g.nv; a++)
        for (int b = a + 1; b < g.nv; b++)
            for (int c = b + 1; c < g.nv; c++)
                if (__builtin_popcount(g.adj[a] & g.adj[b] & g.adj[c]) >= 3) return true;
    return false;
}

// G1 と G2 を 1 頂点（G1 の 0 と G2 の 0）で貼り合わせる
Graph glue1(const Graph &g1, const Graph &g2) {
    Graph g; g.nv = g1.nv + g2.nv - 1;
    for (int i = 0; i < g1.nv; i++) g.adj[i] = g1.adj[i];
    auto mp = [&](int x) { return x == 0 ? 0 : g1.nv + x - 1; };
    for (int i = 0; i < g2.nv; i++) for (uint32_t A = g2.adj[i]; A; A &= A - 1) {
        const int j = __builtin_ctz(A); g.adj[mp(i)] |= 1u << mp(j);
    }
    return g;
}
// G1 の辺 xy と G2 の辺 uv を重ねて貼り合わせる（どちらにも辺があるとき）
bool glue2(const Graph &g1, const Graph &g2, Graph &g) {
    int x = -1, y = -1, u = -1, v = -1;
    for (int i = 0; i < g1.nv && x < 0; i++) if (g1.adj[i]) { x = i; y = __builtin_ctz(g1.adj[i]); }
    for (int i = 0; i < g2.nv && u < 0; i++) if (g2.adj[i]) { u = i; v = __builtin_ctz(g2.adj[i]); }
    if (x < 0 || u < 0) return false;
    g = Graph(); g.nv = g1.nv + g2.nv - 2;
    for (int i = 0; i < g1.nv; i++) g.adj[i] = g1.adj[i];
    int mp[MAXV], nxt = g1.nv;
    for (int i = 0; i < g2.nv; i++) mp[i] = (i == u) ? x : (i == v) ? y : nxt++;
    for (int i = 0; i < g2.nv; i++) for (uint32_t A = g2.adj[i]; A; A &= A - 1) {
        const int j = __builtin_ctz(A); g.adj[mp[i]] |= 1u << mp[j];
    }
    return true;
}
// G に頂点を 1 個足し、悪い 3 点組を含まない最大の近傍 S をとる（分枝限定）
void best_ext(const uint32_t B[][MAXV], uint32_t S, uint32_t cand, uint32_t &best) {
    if (__builtin_popcount(S) + __builtin_popcount(cand) <= __builtin_popcount(best)) return;
    if (!cand) { best = S; return; }
    const int u = __builtin_ctz(cand);
    uint32_t ban = 0;
    for (uint32_t X = S; X; X &= X - 1) ban |= B[u][__builtin_ctz(X)];
    best_ext(B, S | (1u << u), cand & ~(1u << u) & ~ban, best);
    best_ext(B, S, cand & ~(1u << u), best);
}
Graph extend(const Graph &g0) {
    if (g0.nv < 1 || g0.nv >= MAXV) throw std::runtime_error("invalid extension size");
    uint32_t B[MAXV][MAXV];
    bad_triples(g0.nv, g0.adj, B);
    uint32_t best = 0;
    const uint32_t all = (g0.nv == 32) ? ~0u : ((1u << g0.nv) - 1);
    best_ext(B, 0, all, best);
    Graph g = g0; g.nv = g0.nv + 1;
    for (int i = 0; i < g0.nv; i++) if ((best >> i) & 1) g.adj[i] |= 1u << g0.nv;
    g.adj[g0.nv] = best;
    return g;
}

// 辺を足しても K_{3,3} ができない限り辺を足す（極大にする）。下界を上げるだけで、正しさには関係しない
Graph make_maximal(Graph g) {
    for (bool changed = true; changed;) {
        changed = false;
        for (int i = 0; i < g.nv; i++)
            for (int j = i + 1; j < g.nv; j++) {
                if ((g.adj[i] >> j) & 1) continue;
                g.adj[i] |= 1u << j; g.adj[j] |= 1u << i;
                if (has_k33(g)) { g.adj[i] &= ~(1u << j); g.adj[j] &= ~(1u << i); }
                else changed = true;
            }
    }
    return g;
}

// パイプで渡す隣接行は符号なしのまま保持する（頂点31のビットも保存）。
struct SearchResult { int found, edges; uint32_t adj[MAXV]; };
constexpr int MAXPROCS = 256;

bool transfer(int fd, void *data, size_t size, bool writing) {
    auto *p = static_cast<unsigned char *>(data);
    while (size) {
        const ssize_t got = writing ? write(fd, p, size) : read(fd, p, size);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return false;
        p += static_cast<size_t>(got);
        size -= static_cast<size_t>(got);
    }
    return true;
}

pid_t wait_one(pid_t pid, int *status, int flags) {
    pid_t got;
    do { got = waitpid(pid, status, flags); } while (got < 0 && errno == EINTR);
    return got;
}

// 異常終了や例外でも、この探索が起動した子とパイプを回収する。
// SIGCHLD は main で既定動作に戻す。外部の reaper がないため、wait 前の
// 子PIDは再利用されない。ECHILD が返ったPIDにはシグナルを送らない。
struct WorkerPool {
    pid_t pids[MAXPROCS]{};
    int fds[MAXPROCS];
    int count = 0;
    WorkerPool() { std::fill(fds, fds + MAXPROCS, -1); }
    WorkerPool(const WorkerPool &) = delete;
    WorkerPool &operator=(const WorkerPool &) = delete;
    bool reap(int w, int *status) noexcept {
        const pid_t pid = pids[w];
        const pid_t got = wait_one(pid, status, 0);
        if (got == pid) { pids[w] = 0; return true; }
        if (got < 0 && errno == ECHILD) pids[w] = 0;
        return false;
    }
    bool cleanup() noexcept {
        bool ok = true;
        for (int w = 0; w < count; w++) if (pids[w] > 0) {
            int status = 0;
            const pid_t got = wait_one(pids[w], &status, WNOHANG);
            if (got == pids[w]) pids[w] = 0;
            else if (got < 0) { pids[w] = 0; ok = false; }
            else if (kill(pids[w], SIGKILL) < 0 && errno != ESRCH) ok = false;
        }
        for (int w = 0; w < count; w++) {
            if (fds[w] >= 0) {
                if (close(fds[w]) != 0) ok = false;
                fds[w] = -1;
            }
            if (pids[w] > 0) {
                int status = 0;
                if (!reap(w, &status)) ok = false;
            }
        }
        return ok;
    }
    ~WorkerPool() { (void)cleanup(); }
};

// メッセージを信頼せず、範囲・単純無向性・辺数・禁止部分グラフを確認する。
bool valid_result(const SearchResult &r, int target) {
    if (r.found == 0) return r.edges == -1;
    if (r.found != 1 || r.edges < target || r.edges > n * (n - 1) / 2) return false;
    const uint32_t all = n == 32 ? UINT32_MAX : ((uint32_t{1} << n) - 1);
    Graph g; g.nv = n;
    for (int i = 0; i < n; i++) {
        if (r.adj[i] & (~all | (uint32_t{1} << i))) return false;
        for (int j = 0; j < n; j++)
            if (((r.adj[i] >> j) & 1u) != ((r.adj[j] >> i) & 1u)) return false;
        g.adj[i] = r.adj[i];
    }
    return edges_of(g) == r.edges && !has_k33(g);
}

// 辺の数 T 以上の許される n 頂点グラフがあるか（1: ある、0: ない、-1: エラー）。
// 0 を返せるのは全担当が正常完了したときだけ。失敗・例外は不在証明にしない。
int search(int T, int P) {
    if (P < 1 || P > MAXPROCS) throw std::runtime_error("invalid worker count");
    L[n] = T;
    Tgt = T;
    for (int k = n - 1; k >= 1; k--) L[k] = L[k + 1] - (2 * L[k + 1]) / (k + 1);
    if (L[1] > 0) return 0;
    bestE = -1;
    stopAll = false;
    const uint32_t adj1[MAXV] = {0};
    if (P <= 1 || n < 12) {
        splitLevel = -1;
        gen(1, adj1, 0);
        return bestE >= T ? 1 : 0;
    }
    splitLevel = std::min(10, n - 2);
    WorkerPool pool;
    if (std::fflush(stdout) != 0) return -1;
    bool failed = false;
    for (int w = 0; w < P; w++) {
        int fd[2];
        if (pipe(fd) != 0) { std::perror("pipe"); failed = true; break; }
        const pid_t pid = fork();
        if (pid < 0) {
            const int saved_errno = errno;
            close(fd[0]); close(fd[1]);
            errno = saved_errno; std::perror("fork"); failed = true; break;
        }
        if (pid == 0) {
            close(fd[0]);
            for (int j = 0; j < pool.count; j++) close(pool.fds[j]);
            try {
                nworkers = P; workerId = w; splitCounter = 0;
                gen(1, adj1, 0);
                SearchResult r{};
                r.found = bestE >= T ? 1 : 0; r.edges = bestE;
                if (r.found) std::memcpy(r.adj, foundAdj, sizeof r.adj);
                const bool sent = transfer(fd[1], &r, sizeof r, true);
                close(fd[1]); _exit(sent ? 0 : 2);
            } catch (const std::exception &e) {
                std::fprintf(stderr, "\nWorker failed: %s\n", e.what());
                close(fd[1]); _exit(2);
            } catch (...) { close(fd[1]); _exit(2); }
        }
        // fork 後は、失敗し得る操作より先にPIDと読取端を登録する。
        pool.pids[pool.count] = pid; pool.fds[pool.count] = fd[0]; ++pool.count;
        if (close(fd[1]) != 0) { failed = true; break; }
    }
    if (pool.count != P) failed = true;
    pollfd pf[MAXPROCS]{};
    for (int w = 0; w < pool.count; w++) pf[w] = pollfd{pool.fds[w], POLLIN, 0};
    int remaining = pool.count;
    bool found = false;
    while (remaining && !failed && !found) {
        const int rc = poll(pf, static_cast<nfds_t>(pool.count), -1);
        if (rc < 0 && errno == EINTR) continue;
        if (rc <= 0) { failed = true; break; }
        for (int w = 0; w < pool.count && !failed && !found; w++) {
            if (pf[w].fd < 0 || !pf[w].revents) continue;
            if (pf[w].revents & POLLNVAL) { failed = true; break; }
            SearchResult r{};
            const bool received = transfer(pool.fds[w], &r, sizeof r, false);
            const bool closed = close(pool.fds[w]) == 0;
            pool.fds[w] = -1; pf[w].fd = -1; --remaining;
            int status = 0;
            if (!pool.reap(w, &status) || !received || !closed || !WIFEXITED(status) ||
                WEXITSTATUS(status) != 0 || !valid_result(r, T)) { failed = true; break; }
            if (r.found) {
                bestE = r.edges; std::memcpy(foundAdj, r.adj, sizeof foundAdj); found = true;
            }
        }
    }
    if (!pool.cleanup()) failed = true;
    return failed ? -1 : found ? 1 : 0;
}

bool parse_limit(const char *text, long lo, long hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++)
        if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    long parsed = std::strtol(text, &end, 10);
    if (errno == ERANGE || *end || parsed < lo || parsed > hi) return false;
    *value = static_cast<int>(parsed);
    return true;
}

}  // namespace

int run_sequence(int argc, char **argv) {
    int NMAX = 16;
    const long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int P = (ncpu >= 1 && ncpu <= 256) ? static_cast<int>(ncpu) : 1;
    if (argc == 2 && (!std::strcmp(argv[1], "--help") || !std::strcmp(argv[1], "-h"))) {
        std::printf("Usage: %s [NMAX [PROCS]] (1 <= NMAX <= %d, default 16; 1 <= PROCS <= 256, default: number of CPUs)\n", argv[0], MAXV);
        return 0;
    }
    if (argc > 3 || (argc >= 2 && !parse_limit(argv[1], 1, MAXV, &NMAX)) || (argc == 3 && !parse_limit(argv[2], 1, 256, &P))) {
        std::fprintf(stderr, "Usage: %s [NMAX [PROCS]]; NMAX in 1..%d, PROCS in 1..256.\n", argv[0], MAXV);
        return 1;
    }
    // SIG_IGN / SA_NOCLDWAIT の継承で子が自動回収されないようにする。
    struct sigaction child_action{};
    child_action.sa_handler = SIG_DFL;
    if (sigemptyset(&child_action.sa_mask) != 0 || sigaction(SIGCHLD, &child_action, nullptr) != 0)
        throw std::runtime_error("cannot configure child reaping");
    mwords = SETWORDSNEEDED(MAXV);
    nauty_check(WORDSIZE, mwords, MAXV, NAUTYVERSIONID);
    std::vector<int> a(NMAX + 1, 0);
    std::vector<Graph> W(NMAX + 1);                    // 事実 (11): 各 n の証拠のグラフ
    W[1].nv = 1;
    for (n = 1; n <= NMAX; n++) {
        int E0 = 0;                                    // 事実 (1)
        for (int b = 2; b <= n - 1; b++) if (a[b] + a[n - b + 1] > E0) E0 = a[b] + a[n - b + 1];
        for (int b = 3; b <= n - 1; b++) if (a[b] + a[n - b + 2] - 1 > E0) E0 = a[b] + a[n - b + 2] - 1;
        if (n == 1) a[n] = 0;
        else {
            for (int k = 1; k < n; k++) exk[k] = a[k];
            build_fb();
            int U = n * (n - 1) / 2;                   // 事実 (10) の上界
            if (n >= 3 && n * a[n - 1] / (n - 2) < U) U = n * a[n - 1] / (n - 2);
            // 事実 (11): 証拠のグラフによる下界 LB（貼り合わせと、1 つ前の証拠への頂点の追加）
            // n 頂点の候補: 貼り合わせ。n-1 頂点の候補（証拠と貼り合わせ）に頂点を 1 個足したもの
            Graph best = extend(W[n - 1]);
            auto consider = [&](const Graph &g0) { const Graph g = make_maximal(g0); if (edges_of(g) > edges_of(best)) best = g; };
            best = make_maximal(best);
            for (int b = 2; b <= n - 1; b++) consider(glue1(W[b], W[n - b + 1]));
            for (int b = 3; b <= n - 1; b++) { Graph g; if (glue2(W[b], W[n - b + 2], g)) consider(g); }
            if (n >= 3) {
                for (int b = 2; b <= n - 2; b++) consider(extend(glue1(W[b], W[n - b])));
                for (int b = 3; b <= n - 2; b++) { Graph g; if (glue2(W[b], W[n - b + 1], g)) consider(extend(g)); }
            }
            int LB = edges_of(best);
            if (best.nv != n || LB < E0 || has_k33(best)) { std::fprintf(stderr, "\nInternal error: bad witness at n=%d.\n", n); return 2; }
            // LB+1 以上のグラフを探し、見つかればそれを新しい証拠にしてさらに上を探す
            while (LB < U) {
                const int f = search(LB + 1, P);
                if (f < 0) return 2;
                if (f == 0) break;
                Graph g; g.nv = n;
                for (int i = 0; i < n; i++) g.adj[i] = foundAdj[i];
                if (edges_of(g) != bestE || bestE <= LB || has_k33(g)) { std::fprintf(stderr, "\nInternal error: bad found graph at n=%d.\n", n); return 2; }
                best = g; LB = bestE;
            }
            a[n] = LB;
            W[n] = best;
        }
        if (std::printf(n == 1 ? "%d" : ", %d", a[n]) < 0 || std::fflush(stdout) != 0) {
            std::perror("write standard output");
            return 1;
        }
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0) {
        std::perror("write standard output");
        return 1;
    }
    return 0;
}


int main(int argc, char **argv) {
    try { return run_sequence(argc, argv); }
    catch (const std::exception &e) { std::fprintf(stderr, "\nError: %s\n", e.what()); }
    catch (...) { std::fprintf(stderr, "\nError: unexpected exception.\n"); }
    // 各確定項は既に出力済み。未完了の項を追加せず、失敗として終了する。
    (void)std::putchar('\n'); (void)std::fflush(stdout);
    return 2;
}
