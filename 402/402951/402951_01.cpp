/*
 * Erdős Problem #576 に関連する数列
 * a(n) = ex(n; Q_3) = 立方体グラフ Q_3（8 頂点、12 辺）を部分グラフとして含まない n 頂点の単純グラフの
 *        辺の数の最大値。
 * n = 1..NMAX を計算し、"0, 1, 3, 6, 10, 15, 21, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * 以下「Q3 を含まない」を「許される」と書く。
 *
 * 使う事実（どれも証明つき、結果を変えない）:
 *  (1) 下界: Q3 は 3 連結（2 頂点を除いても連結）なので、2 つのグラフを 1 頂点で貼り合わせても、
 *      辺を 1 本共有して（2 頂点で）貼り合わせても、Q3 の像はどちらか一方に含まれる（両側にまたがる像は
 *      共有した高々 2 頂点で切り離されてしまう）。よって
 *        a(n) >= E0(n) = max( max_{2<=b<=n-1} a(b) + a(n-b+1),  max_{3<=b<=n-1} a(b) + a(n-b+2) - 1 )。
 *      （b >= 3 なら a(b) >= 3 で辺があるので、辺を共有できる。）
 *      したがって「辺の数が T = E0(n)+1 以上の許される n 頂点グラフ」があるかを調べ、あればその最大の
 *      辺の数が a(n)、なければ a(n) = E0(n)。
 *  (2) 生成（McKay の canonical augmentation）: グラフ G の親を「標準的な最小次数の頂点を除いたグラフ」とする。
 *      標準的な頂点は、最小次数の頂点のうち不変量 (inv1, 色) が辞書式で最大のもの、その中で nauty の
 *      標準ラベルが最大のもの（inv1 = 近傍の次数の和と三角形の数、色 = color refinement。どちらも同型で
 *      保たれるので、この規則は同型写像と両立する）。親に頂点 v を 1 個足して子を作り、v がその軌道に
 *      入るときだけ子として受け入れる。同じ親から同型な子ができる重複は、子の標準形で取り除く。
 *      許される性質は部分グラフに引き継がれるので、許されるグラフはすべてこの木に 1 回ずつ現れる。
 *  (3) 必要な辺の数: k 頂点のグラフの最小次数は ⌊2e/k⌋ 以下なので、親の辺の数は
 *      e - ⌊2e/k⌋ 以上（この式は e について単調非減少）。よって目標 T から
 *        L_n = T, L_k = L_{k+1} - ⌊2 L_{k+1}/(k+1)⌋
 *      とすると、辺の数 T 以上の n 頂点グラフに至る途中の k 頂点のグラフは L_k 本以上の辺をもつ。
 *  (4) 足す頂点 v の近傍 S（|S| = d）の条件:
 *      ・新しくできる Q3 の像は v を通る。Q3 は頂点推移的なので v を 000 の像とし、その隣接点 001, 010, 100 の
 *        像を a, b, c ∈ S とすると、残りの 4 頂点は親の中にある。よって
 *          Q3 ができない ⇔ S が「悪い 3 点組」を含まない。
 *        ただし {a, b, c} が悪い ⇔ 親の中に相異なる x, y, z, w（a, b, c とも異なる）があって
 *          x ~ a, b、y ~ a, c、z ~ b, c、w ~ x, y, z。
 *        w を固定すると、x ∈ X = N(a)∩N(b)∩N(w)∖{c}、y ∈ Y = N(a)∩N(c)∩N(w)∖{b}、z ∈ Z = N(b)∩N(c)∩N(w)∖{a} を
 *        相異なるように選べるか（3 つの集合の相異なる代表系）で、Hall の条件
 *          |X|, |Y|, |Z| >= 1、|X∪Y|, |X∪Z|, |Y∪Z| >= 2、|X∪Y∪Z| >= 3
 *        で判定できる。
 *      ・v は子の最小次数の頂点: 親での次数が d-1 の頂点は S に必ず入り、d-2 以下の頂点があれば不可能。
 *        よって d <= （親の最小次数）+ 1。
 *      ・子の辺の数 e + d >= L_{k+1}。
 *  (5) 最後の段（n 頂点）では同型判定をせず、条件を満たす S の最大の大きさだけを求める。
 *  (6) nauty を省ける場合: 新しい頂点 v より (inv1, 色) が大きい最小次数の頂点があれば棄却。v が唯一の最大なら
 *      v が標準的な頂点で、標準形を計算せずに受け入れてよい。このとき同じ親から同型な子ができるのは、
 *      近傍 S と S' が親の自己同型群 Aut(P) の同じ軌道にあるときだけ（子の同型写像は標準的な頂点 v を v に
 *      移すので、P の自己同型を引き起こして S を S' に移す。逆も成り立つ）。そこで Aut(P) の生成元を nauty で
 *      1 回だけ求め（必要になったときに）、S がその軌道の中でビット列として最小のときだけ受け入れる。
 *      群の位数が 5000 を超える親では、この方法を使わず、子の標準形で重複を除く。どちらを使うかは親ごとに
 *      決まり、v が唯一の最大かどうかは同型な子の間で共通なので、二つの方法が混ざって取りこぼすことはない。
 *  (7) 先読みの上界: j 頂点、辺 e 本、最小次数 δ のグラフから木を下るとき、次に足す頂点の次数 d は
 *      (i) d <= δ + 1（頂点を 1 個除くと最小次数は高々 1 減るので、子の最小次数 d は親の最小次数 + 1 以下）、
 *      (ii) d (t-1) <= 2e（d は子の平均次数以下）、(iii) d <= t、(iv) e + d <= a(t+1)（t+1 < n）を満たし、
 *      子の最小次数は d。この条件での n 頂点での辺の数の最大値を動的計画法で表にし、T に届かない枝を切る。
 *      （(iv) は e について減少なので貪欲には決められず、DP が必要。）
 *  (8) 並列化: 第 min(10, n-2) 段のグラフを DFS の順に番号付けし、番号 mod P で P 個のプロセスに分担する
 *      （fork）。「ない」と判定する場合は全担当が同じ DFS 順で分割し、全ての担当の正常な探索完了を必要とする。
 *      1 つの担当が目標以上の実例を見つければ「ある」と判定し、残りを停止・回収する。
 *      起動・通信・待機に失敗した場合も、起動済みの子を停止・回収してエラーを返す。「ない」とは扱わない。
 *  (10) 上界（n >= 3）: 最小次数の頂点 v について e - ⌊2e/n⌋ <= e(G-v) <= a(n-1) なので a(n) <= U = ⌊n a(n-1)/(n-2)⌋（と C(n,2)）。
 *      目標 T の探索は、T 本以上のグラフが 1 個見つかった時点で（全プロセスとも）打ち切り、そのグラフを返す。
 *  (11) 証拠のグラフ: 各 n について Q3 を含まない n 頂点グラフ W(n)（辺の数 a(n)）を保存する。n では
 *      ・貼り合わせ（事実 (1)）の W どうしの貼り合わせ、
 *      ・n-1 頂点の W(n-1) や貼り合わせのグラフに、悪い 3 点組を含まない最大の近傍をもつ頂点を足したもの
 *      のうち辺の最大のものを下界 LB とする。LB+1 本以上のグラフを探し、見つかればそれを新しい証拠・下界に
 *      して繰り返し、見つからなければ a(n) = LB（LB = U なら探さない）。証拠のグラフは、悪い 3 点組を使わない
 *      素朴な埋め込み探索で Q3 を含まないことと辺の数を毎回確かめる（下界の独立した検算）。
 *  (12) 最小次数の下界: 辺の数 e >= T の n 頂点グラフ G のどの頂点 v も、G - v が a(n-1) 本以下なので
 *      deg v >= δ_n = T - a(n-1)。木の上で親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は
 *      高々 1 減るので、k 頂点の段のグラフの最小次数は δ_n - (n-k) 以上。これに満たないグラフや、
 *      足す頂点の次数（= 子の最小次数）がこれに満たない子は除く。
 *  (9) nauty には (次数, inv1) による初期の色分けを渡す（細分の手間が減る）。色は同型で保たれる量の値の順で
 *      決まり、どの自己同型も色を保つので、標準形・軌道・自己同型群は色なしの場合と同じ意味をもつ。
 *
 * 作成時の検証記録: n <= 11 を、nauty-geng で「除く辺」のグラフ（補グラフ）を辺の少ない順に全生成し、補グラフが Q3 を
 *       含むかを素朴な埋め込み探索で調べた結果と照合した。
 *       事実 (4) の判定（悪い 3 点組）を、ランダムな親（7〜15 頂点、Q3 を含まない）と近傍 S の 102591 例で、
 *       子グラフへの素朴な Q3 埋め込み探索と比べ、すべて一致した（うち Q3 を含むもの 31748 例）。
 *       n <= 17 を、事実 (11) を入れる前の版（目標を上界から 1 ずつ下げる版）と照合した。
 *       各 n の値は、Q3 を含まないことを素朴な探索で確かめた証拠のグラフ（下界）と、目標 a(n)+1 での
 *       探索で何も見つからないこと（上界）で決まる。
 *       プロセス数 1, 2, 3 で結果が同じことを確かめた。AddressSanitizer / UndefinedBehaviorSanitizer つきで n <= 15 を実行した。
 *       n = 1..18: 0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35, 41, 45, 50, 55, 60, 65, 71
 *       時間の目安: 2 プロセスで n <= 17 が約 30 秒、n <= 18 が約 4 分（n=18 だけで約 3.5 分）。
 *
 * 再検査の範囲: n <= 16 を C 版と照合し、n <= 14 は 1/3/8 プロセスで一致した。
 *       起動・通信・待機の故障を模擬し、子の停止・回収とエラー判定を確認した。
 *       UBSan を使用。整数検査ではハッシュの意図的な符号なし剰余演算を区別する。
 *       再検査環境では ASan が初期化エラーで起動せず、作成時の実行記録とは区別する。
 *
 * コンパイル（このファイルのあるディレクトリで実行。nauty が必要）:
 *   Linux: c++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Werror 402951_01.cpp -o 402951_01 -lnauty
 *   macOS（Homebrew nauty）:
 *     nauty_prefix=$(brew --prefix nauty)
 *     /usr/bin/xcrun --sdk macosx clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Werror \
 *       -I"$nauty_prefix/include" 402951_01.cpp -L"$nauty_prefix/lib" -lnauty -o 402951_01
 * 実行: ./402951_01 [NMAX [PROCS]]   （NMAX の既定値 16、1 <= NMAX <= 32。PROCS の既定値は CPU 数）
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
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
long long splitCounter = 0;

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
            if (!ab) continue;
            for (int c = b + 1; c < k; c++) {
                const uint32_t X0 = ab & ~(1u << c), Y0 = adj[a] & adj[c] & ~(1u << b), Z0 = adj[b] & adj[c] & ~(1u << a);
                if (!X0 || !Y0 || !Z0) continue;
                const uint32_t abc = (1u << a) | (1u << b) | (1u << c);
                bool bad = false;
                for (int w = 0; w < k && !bad; w++) {
                    if ((abc >> w) & 1) continue;
                    const uint32_t X = X0 & adj[w], Y = Y0 & adj[w], Z = Z0 & adj[w];
                    if (!X || !Y || !Z) continue;
                    if (__builtin_popcount(X | Y) < 2 || __builtin_popcount(X | Z) < 2 || __builtin_popcount(Y | Z) < 2) continue;
                    if (__builtin_popcount(X | Y | Z) < 3) continue;
                    bad = true;
                }
                if (bad) {
                    B[a][b] |= 1u << c; B[b][a] |= 1u << c;
                    B[a][c] |= 1u << b; B[c][a] |= 1u << b;
                    B[b][c] |= 1u << a; B[c][b] |= 1u << a;
                }
            }
        }
}

// 頂点の色分け（同型で保たれる）: 次数から始め、「自分の色と近傍の色の多重集合」のハッシュで細分し、
// 色の数が増えなくなるまで繰り返す（color refinement）。色はハッシュ値の順位なので、同型写像は色を保つ
// （ハッシュの衝突があっても、色分けが粗くなるだけで同型不変であることは変わらない）。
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
void collect_gen(int, int *perm, int *, int, int, int nv) {
    if (genSink) genSink->push_back(std::vector<int>(perm, perm + nv));
}

// 親 P（k 頂点）の自己同型群の生成元を gens に入れ、群の位数が CAP 以下なら true
constexpr double GROUP_CAP = 5000.0;
bool parent_group(int k, const uint32_t *adj, std::vector<std::vector<int>> &gens) {
    graph g[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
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
    genSink = &gens;
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, k, NULL);
    genSink = nullptr;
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
    statsblk stats;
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
    if (k == splitLevel && (splitCounter++ % nworkers) != workerId) return;   // 事実 (8): 他のプロセスの担当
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

// Q3 を含むか（悪い 3 点組を使わない素朴な埋め込み探索。Q3 の頂点 0..7 は i^j が 2 の冪のとき隣接）
bool q3_dfs(const Graph &g, int i, int *img, uint32_t used) {
    if (i == 8) return true;
    for (int v = 0; v < g.nv; v++) {
        if ((used >> v) & 1) continue;
        bool ok = true;
        for (int j = 0; j < i && ok; j++) { const int x = i ^ j; if ((x & (x - 1)) == 0 && !((g.adj[img[j]] >> v) & 1)) ok = false; }
        if (!ok) continue;
        img[i] = v;
        if (q3_dfs(g, i + 1, img, used | (1u << v))) return true;
    }
    return false;
}
bool has_q3(const Graph &g) { int img[8]; return q3_dfs(g, 0, img, 0); }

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
    if (g0.nv < 0 || g0.nv >= MAXV) {
        std::fprintf(stderr, "Invalid graph size for extension.\n");
        std::exit(2);
    }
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

// 自分が起動した子と読取 FD を所有する。全 return と例外の経路で後始末する。
// fork 後の子は所有権を放棄するので、例外が起きても兄弟プロセスを停止しない。
constexpr int MAXPROCS = 256;
class WorkerPool {
    int readfd_[MAXPROCS];
    pid_t pid_[MAXPROCS];
    int count_ = 0;
public:
    WorkerPool() {
        std::fill(readfd_, readfd_ + MAXPROCS, -1);
        std::fill(pid_, pid_ + MAXPROCS, 0);
    }
    WorkerPool(const WorkerPool &) = delete;
    WorkerPool &operator=(const WorkerPool &) = delete;
    ~WorkerPool() { (void)cleanup(); }
    int size() const { return count_; }
    int fd(int w) const { return readfd_[w]; }
    void add(pid_t pid, int fd) { pid_[count_] = pid; readfd_[count_] = fd; ++count_; }
    void close_read(int w) {
        if (readfd_[w] >= 0) { (void)close(readfd_[w]); readfd_[w] = -1; }
    }
    void release_in_child() {
        for (int w = 0; w < count_; ++w) { close_read(w); pid_[w] = 0; }
        count_ = 0;
    }
    bool reap(int w, int &status) {
        pid_t r;
        do { r = waitpid(pid_[w], &status, 0); } while (r < 0 && errno == EINTR);
        if (r == pid_[w]) { pid_[w] = 0; return true; }
        if (r < 0 && errno == ECHILD) pid_[w] = 0;
        return false;
    }
    bool cleanup() {
        bool ok = true;
        // 先に全て停止してから待つ。子の探索の終了を順番に待たない。
        for (int w = 0; w < count_; ++w) {
            close_read(w);
            if (pid_[w] > 0 && kill(pid_[w], SIGKILL) < 0 && errno != ESRCH) {
                std::perror("kill worker"); ok = false;
            }
        }
        for (int w = 0; w < count_; ++w) if (pid_[w] > 0) {
            int status = 0;
            if (!reap(w, status)) { std::perror("wait worker"); ok = false; }
        }
        return ok;
    }
};

// 短い read/write と EINTR を扱う。サイズは常に固定長のメッセージ以下。
bool transfer_message(int fd, void *data, size_t length, bool writing) {
    auto *p = static_cast<unsigned char *>(data);
    while (length > 0) {
        const ssize_t got = writing ? write(fd, p, length) : read(fd, p, length);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return false;
        p += static_cast<size_t>(got);
        length -= static_cast<size_t>(got);
    }
    return true;
}

// 辺の数 T 以上の許される n 頂点グラフがあるか（1: ある、0: ない、-1: エラー）。P はプロセス数
int search(int T, int P) {
    if (P < 1 || P > MAXPROCS) { std::fprintf(stderr, "Invalid worker count.\n"); return -1; }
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
    if (std::fflush(stdout) != 0) { std::perror("flush stdout"); return -1; }
    for (int w = 0; w < P; w++) {
        int fd[2];
        if (pipe(fd) != 0) { std::perror("pipe"); return -1; }
        const pid_t pid = fork();
        if (pid < 0) {
            const int saved = errno;
            (void)close(fd[0]); (void)close(fd[1]); errno = saved;
            std::perror("fork"); return -1;
        }
        if (pid == 0) {
            (void)close(fd[0]);
            pool.release_in_child();
            nworkers = P; workerId = w; splitCounter = 0;
            gen(1, adj1, 0);
            int msg[MAXV + 2] = {0};
            msg[0] = (bestE >= T) ? 1 : 0;
            msg[1] = bestE;
            for (int i = 0; i < n; i++) msg[2 + i] = static_cast<int>(foundAdj[i]);
            const bool ok = transfer_message(fd[1], msg, sizeof msg, true);
            (void)close(fd[1]);
            _exit(ok ? 0 : 1);
        }
        (void)close(fd[1]);
        pool.add(pid, fd[0]);
    }
    // 陽性は 1 実例で確定する。陰性には全担当の正常な探索完了が必要。
    int remaining = pool.size();
    while (remaining > 0) {
        pollfd pf[MAXPROCS];
        for (int w = 0; w < pool.size(); w++) pf[w] = pollfd{pool.fd(w), POLLIN, 0};
        const int rc = poll(pf, static_cast<nfds_t>(pool.size()), -1);
        if (rc < 0 && errno == EINTR) continue;
        if (rc <= 0) { std::perror("poll"); return -1; }
        for (int w = 0; w < pool.size(); w++) {
            if (pf[w].revents & POLLNVAL) { std::fprintf(stderr, "Invalid worker descriptor.\n"); return -1; }
            if (!(pf[w].revents & (POLLIN | POLLHUP | POLLERR))) continue;
            int msg[MAXV + 2] = {0};
            const bool received = transfer_message(pool.fd(w), msg, sizeof msg, false);
            pool.close_read(w);
            if (!received) { std::fprintf(stderr, "\nWorker message failed at n=%d.\n", n); return -1; }
            int status = 0;
            const bool reaped = pool.reap(w, status);
            if (!reaped || !WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
                (msg[0] != 0 && msg[0] != 1) || (msg[0] == 0 && msg[1] != -1) ||
                (msg[0] == 1 && (msg[1] < T || msg[1] > MAXE))) {
                std::fprintf(stderr, "\nWorker process failed at n=%d.\n", n);
                return -1;
            }
            --remaining;
            if (msg[0] == 1) {
                bestE = msg[1];
                for (int i = 0; i < n; i++) foundAdj[i] = static_cast<uint32_t>(msg[2 + i]);
                return pool.cleanup() ? 1 : -1;
            }
        }
    }
    return pool.cleanup() ? 0 : -1;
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

int main(int argc, char **argv) {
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
            auto consider = [&](const Graph &g) { if (edges_of(g) > edges_of(best)) best = g; };
            for (int b = 2; b <= n - 1; b++) consider(glue1(W[b], W[n - b + 1]));
            for (int b = 3; b <= n - 1; b++) { Graph g; if (glue2(W[b], W[n - b + 2], g)) consider(g); }
            if (n >= 3) {
                for (int b = 2; b <= n - 2; b++) consider(extend(glue1(W[b], W[n - b])));
                for (int b = 3; b <= n - 2; b++) { Graph g; if (glue2(W[b], W[n - b + 1], g)) consider(extend(g)); }
            }
            int LB = edges_of(best);
            if (best.nv != n || LB < E0 || has_q3(best)) { std::fprintf(stderr, "\nInternal error: bad witness at n=%d.\n", n); return 2; }
            // LB+1 以上のグラフを探し、見つかればそれを新しい証拠にしてさらに上を探す
            while (LB < U) {
                const int f = search(LB + 1, P);
                if (f < 0) return 2;
                if (f == 0) break;
                Graph g; g.nv = n;
                for (int i = 0; i < n; i++) g.adj[i] = foundAdj[i];
                if (edges_of(g) != bestE || bestE <= LB || has_q3(g)) { std::fprintf(stderr, "\nInternal error: bad found graph at n=%d.\n", n); return 2; }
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
