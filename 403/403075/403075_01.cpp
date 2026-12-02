/*
 * Erdős Problem #182 に関連する数列（k = 3 の場合）  (A403075)
 * a(n) = 3 正則な部分グラフ（空でないもの。誘導部分グラフでなくてよい）を含まない n 頂点の単純グラフの
 *        辺の数の最大値。
 * n = 1..NMAX を計算し、"0, 1, 3, 5, 8, 10, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * 以下「3 正則な部分グラフを含まない」を「許される」と書く。
 *
 * 使う事実（どれも証明つき、結果を変えない）:
 *  (1) 下界: ・許される G1, G2 の互いに素な和は許される（3 正則な部分グラフの各連結成分は 3 正則なので、
 *            どちらか一方に含まれる）。よって a(n) >= a(b) + a(n-b)。
 *          ・許されるグラフに次数 2 の頂点を足しても許される（その頂点は 3 正則な部分グラフに入れない）。
 *            よって a(n) >= a(n-1) + 2（n >= 3）。
 *      E0(n) をこれらの最大とし、「辺の数が T = E0(n)+1 以上の許される n 頂点グラフ」があるかを調べる。
 *      （注意: 3 正則グラフは橋や切断点をもちうるので、1 頂点での貼り合わせは使わない。）
 *  (2) 生成（McKay の canonical augmentation）: グラフ G の親を「標準的な最小次数の頂点を除いたグラフ」とする。
 *      標準的な頂点は、最小次数の頂点のうち不変量 (inv1, 色) が辞書式で最大のもの、その中で nauty の
 *      標準ラベルが最大のもの（inv1 = 近傍の次数の和と三角形の数、色 = 固定回数の近傍ハッシュで得る不変量。どちらも同型で
 *      保たれるので、この規則は同型写像と両立する）。親に頂点 v を 1 個足して子を作り、v がその軌道に
 *      入るときだけ子として受け入れる。同じ親から同型な子ができる重複は、子の標準形で取り除く。
 *      許される性質は部分グラフに引き継がれるので、許されるグラフはすべてこの木に 1 回ずつ現れる。
 *  (3) 必要な辺の数: k 頂点のグラフの最小次数は ⌊2e/k⌋ 以下なので、親の辺の数は
 *      e - ⌊2e/k⌋ 以上（この式は e について単調非減少）。よって目標 T から
 *        L_n = T, L_k = L_{k+1} - ⌊2 L_{k+1}/(k+1)⌋
 *      とすると、辺の数 T 以上の n 頂点グラフに至る途中の k 頂点のグラフは L_k 本以上の辺をもつ。
 *  (4) 足す頂点 v の近傍 S（|S| = d）の条件:
 *      ・新しくできる 3 正則な部分グラフ H' は v を通る（親は許される）。v の H' での隣接点 a, b, c は S に入り、
 *        H = H' - v は親の部分グラフで、a, b, c の次数が 2、ほかの頂点の次数が 0 か 3。逆も成り立つ。よって
 *          3 正則な部分グラフができない ⇔ S が「悪い 3 点組」を含まない、
 *        ただし {a, b, c} が悪い ⇔ 親に「a, b, c の次数が 2、ほかの頂点の次数が 0 か 3」の部分グラフ H がある。
 *        H の連結成分はどれも a, b, c のどれかを含む（含まない成分は親の 3 正則な部分グラフになってしまう）
 *        ので、H は a, b, c から辺を伸ばす探索ですべて見つかる（bad_triple）。悪い 3 点組の判定は必要に
 *        なったものだけ行い、親ごとに結果を覚えておく。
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
 *      （fork）。それより上の段の動作は最後の段の結果に依存しないので、番号付けはどのプロセスでも同じ。
 *      全プロセスの正常終了で「なし」を確定し、1 個の検証済み実例で「あり」として残りを停止する。
 *      最終的な最大値は事実 (11) の繰り返しで求めるので、プロセス数によらない。
 *  (10) 上界: 最小次数の頂点 v について e - ⌊2e/n⌋ <= e(G-v) <= a(n-1) なので a(n) <= U = ⌊n a(n-1)/(n-2)⌋（と C(n,2)）。
 *      目標 T の探索は、T 本以上のグラフが 1 個見つかった時点で（全プロセスとも）打ち切り、そのグラフを返す。
 *  (11) 証拠のグラフ: 各 n について許される n 頂点グラフ W(n)（辺の数 a(n)）を保存する。n では
 *      ・事実 (1) の構成（W どうしの互いに素な和）、
 *      ・n-1 頂点の W(n-1) や互いに素な和に、悪い 3 点組を含まない最大の近傍をもつ頂点を足したもの
 *      のうち辺の最大のものを下界 LB とする。LB+1 本以上のグラフを探し、見つかればそれを新しい証拠・下界に
 *      して繰り返し、見つからなければ a(n) = LB（LB = U なら探さない）。証拠のグラフは、悪い 3 点組を使わない
 *      素朴な探索（辺を 1 本ずつ使う／使わないと決め、次数がすべて 0 か 3 になるか）で 3 正則な部分グラフを
 *      含まないことと辺の数を毎回確かめる（下界の独立した検算）。
 *  (12) 最小次数の下界: 辺の数 e >= T の n 頂点グラフ G のどの頂点 v も、G - v が a(n-1) 本以下なので
 *      deg v >= δ_n = T - a(n-1)。木の上で親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は
 *      高々 1 減るので、k 頂点の段のグラフの最小次数は δ_n - (n-k) 以上。これに満たないグラフや、
 *      足す頂点の次数（= 子の最小次数）がこれに満たない子は除く。
 *  (9) nauty には (次数, inv1) による初期の色分けを渡す（細分の手間が減る）。色は同型で保たれる量の値の順で
 *      決まり、どの自己同型も色を保つので、標準形・軌道・自己同型群は色なしの場合と同じ意味をもつ。
 *  (13) 悪い 3 点組の判定を減らす工夫（どれも結果を変えない）:
 *      ・速い判定: a, b, c が三角形なら H = その三角形（3 点とも次数 2）で悪い。親での次数が 2 未満の点が
 *        あれば、その点は H で次数 2 になれないので悪くない。
 *      ・親の記録の引き継ぎ: 親で悪いと分かった 3 点組は子でも悪い（H は親の部分グラフで、子にも含まれる）。
 *        「悪くない」は引き継がない（子では新しい頂点を使う H ができうる）。
 *      ・判定の順序: 最後の段以外では、近傍 S を選び終えてから、まず不変量による判定（事実 (6) の棄却）を行い、
 *        通ったものだけ S の悪い 3 点組を調べる。受け入れる子の集合は、選ぶ途中で調べる場合と同じ
 *        （条件の判定順を入れ替えただけ）。最後の段では、最大の S を探すので選ぶ途中で調べる。
 *
 * 初版の検証記録（以下の時間・ASan の実行は初版の環境による）: n <= 10 を、nauty-geng で全グラフを生成し、3 正則な部分グラフの有無を素朴な探索で調べた結果と照合した
 *       （n = 10 は 22 辺の 1358852 グラフにはなく、21 辺の 62 グラフにはないことを確認）。
 *       事実 (4) の判定を、ランダムな親（5〜13 頂点、3 正則な部分グラフを含まない）と近傍 S の 114110 例で、
 *       子グラフへの素朴な探索と比べ、すべて一致した（うち 3 正則な部分グラフを含むもの 29803 例）。
 *       プロセス数 1, 2, 3 で結果が同じことを確かめた。AddressSanitizer / UndefinedBehaviorSanitizer つきで n <= 13 を実行した。
 *       各 n の値は、素朴な探索で確かめた証拠のグラフ（下界）と、目標 a(n)+1 での探索で何も見つからないこと
 *       （上界）で決まる。
 *       n = 1..15: 0, 1, 3, 5, 8, 10, 13, 16, 18, 21, 24, 27, 30, 33, 36
 *       時間の目安（初版）: 1 プロセスで n = 14 が約 4 秒、n = 15 が約 27 秒（n が 1 増えるごとに約 6〜7 倍）。
 * 事実 (13) を入れた版: n = 1..15 の値が上と同じことをプロセス数 1, 3 で確かめた。
 *       AddressSanitizer / UndefinedBehaviorSanitizer つきで n <= 12 を実行した。
 *       悪い 3 点組の判定回数は n = 14 で約 1/6 になり、1 プロセスで n = 1..15 が約 11 秒（初版の約 2.5 倍速）。
 *
 * コンパイル（nauty のライブラリが必要。Debian/Ubuntu は libnauty-dev、macOS は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   /usr/bin/xcrun --sdk macosx clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403075_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403075_01
 *   Debian/Ubuntu では g++ と -lnauty を使い、必要ならヘッダ・ライブラリの場所を指定する。
 * 実行: ./403075_01 [NMAX [PROCS]]   （NMAX の既定値 16、1 <= NMAX <= 32。PROCS の既定値は CPU 数）
 *
 * エラー処理: 起動済みの子と FD は SearchWorkers が管理し、通常終了・エラー・例外のいずれでも回収する。
 * nauty の errstatus は結果を読む前に確認する。C コールバック内の例外は保存し、nauty の復帰後に再送出する。
 * 親だけに SIGINT/SIGTERM が届いた場合も、未確定の項を出さず子を停止・回収する。SIGCHLD は既定に戻す。
 * 子からの実例は uint32_t の隣接行で受け取り、単純グラフの条件・辺数・禁止部分グラフの有無を親でも確認する。
 *
 * 数値範囲: 頂点番号 0..31、辺数 <=496、辺列挙の配列容量 512、次数 <=31、近傍次数和 <=961、
 * 三角形数 <=465、inv1 <2^20、候補判定キー <2^52、初期分割キー <2^53、n*a(n-1) <=14880。DP の添字は
 * j=0..32、e=0..496、delta=0..32（全 541233 要素）。3 点組探索が閉じる頂点は高々32
 * （関数呼出し段数161以下）、辺の検証は高々496本（呼出し段数497以下）。分担の番号は
 * 深さ10までのラベル付きグラフ数 <=2^45 なので long long に収まる。
 * uint64_t のハッシュと uint32_t の世代番号の周回は、C++ で定義された剰余演算である。衝突でグラフを同一視しない。
 * 群の位数 <=5000 の場合の軌道は高々5000、格納領域は5001、ハッシュ表は16384要素。
 * n<=32 は表現上の上限で、完走時間や必要な動的メモリ量の保証ではない。
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <stdexcept>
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
constexpr int MAXPROCS = 256;
volatile sig_atomic_t interrupted = 0;
int emitted_terms = 0;
void on_signal(int sig) { interrupted = sig; }
int interrupt_status() { return 128 + static_cast<int>(interrupted); }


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
long long splitCounter = 0; // 深さ <= 10 のラベル付きグラフは高々 2^45 個なので収まる。

// 事実 (7): j 頂点、辺 e 本、最小次数 delta のグラフから、事実 (2) の木を下って n 頂点に至るときの
//   辺の数の上界 fb[j][e][delta]。次に足す頂点の次数 d は
//     (i) d <= delta + 1（頂点を除くと最小次数は高々 1 減るので、子の最小次数 d は親の最小次数 + 1 以下）、
//     (ii) d (t-1) <= 2e（d は子の平均次数以下）、(iii) d <= t、(iv) e + d <= a(t+1)（t+1 < n のとき）
//   を満たし、子の最小次数は d になる。この条件だけを使った最大値を、n 頂点の側から動的計画法で求める
//   （(iv) は e について減少なので、貪欲には決められない）。
constexpr int MAXE = MAXV * (MAXV - 1) / 2;
std::vector<int> fbtab;                                // fb[j][e][delta]、到達できなければ -1
inline int &fb(int j, int e, int delta) { return fbtab[(static_cast<size_t>(j) * (MAXE + 1) + static_cast<size_t>(e)) * (MAXV + 1) + static_cast<size_t>(delta)]; }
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

// 事実 (4): {a, b, c} が悪い 3 点組か（親 m 頂点）。a, b, c から辺を伸ばして H を探す。
//   含めた頂点 x は目標の次数 tgt[x]（a, b, c は 2、ほかは 3）をもつ。まだ「閉じて」いない頂点のうち、
//   使える辺（閉じていない頂点で、次数が目標未満のものへの辺）が最も少ないもの x を選び、x の残りの
//   辺をまとめて選んで x を閉じる。辺は片方の端点を閉じるときにだけ足すので、同じ辺を 2 回使わない。
struct BadSearch {
    int m;
    const uint32_t *adj;
    int tgt[MAXV], deg[MAXV];
    uint32_t inc, closed;
    bool rec() {
        if (interrupted) return false;
        int best = -1, bestAvail = 99;
        uint32_t bestY = 0;
        for (uint32_t X = inc & ~closed; X; X &= X - 1) {
            const int x = __builtin_ctz(X);
            const int dx = tgt[x] - deg[x];
            uint32_t Y = adj[x] & ~closed;
            for (uint32_t Z = Y & inc; Z; Z &= Z - 1) { const int y = __builtin_ctz(Z); if (deg[y] >= tgt[y]) Y &= ~(1u << y); }
            const int av = __builtin_popcount(Y);
            if (av < dx) return false;                 // 目標の次数に届かない
            if (av - dx < bestAvail) { bestAvail = av - dx; best = x; bestY = Y; }
        }
        if (best < 0) return true;                     // すべて閉じた: H が見つかった
        return choose(best, bestY, tgt[best] - deg[best]);
    }
    bool choose(int x, uint32_t Y, int need) {
        if (interrupted) return false;
        if (need == 0) {
            closed |= 1u << x;
            const bool ok = rec();
            closed &= ~(1u << x);
            return ok;
        }
        while (Y && !interrupted) {
            if (__builtin_popcount(Y) < need) return false;
            const int y = __builtin_ctz(Y);
            Y &= Y - 1;
            const bool newv = !((inc >> y) & 1);
            if (newv) { inc |= 1u << y; tgt[y] = 3; deg[y] = 0; }
            deg[x]++; deg[y]++;
            const bool ok = choose(x, Y, need - 1);
            deg[x]--; deg[y]--;
            if (newv) inc &= ~(1u << y);
            if (ok) return true;
        }
        return false;
    }
};
bool bad_triple(int m, const uint32_t *adj, int a, int b, int c) {
    // 事実 (13) の速い判定
    if (((adj[a] >> b) & 1u) && ((adj[a] >> c) & 1u) && ((adj[b] >> c) & 1u)) return true;
    if (__builtin_popcount(adj[a]) < 2 || __builtin_popcount(adj[b]) < 2 || __builtin_popcount(adj[c]) < 2) return false;
    BadSearch bs;
    bs.m = m; bs.adj = adj; bs.closed = 0;
    bs.inc = (1u << a) | (1u << b) | (1u << c);
    for (int x : {a, b, c}) { bs.tgt[x] = 2; bs.deg[x] = 0; }
    return bs.rec();
}
// 親ごとの悪い 3 点組の記録（必要になったものだけ計算する）
struct BadMemo {
    int m;
    const uint32_t *adj;
    uint32_t known[MAXV][MAXV], bad[MAXV][MAXV];
    void init(int m0, const uint32_t *adj0) {
        m = m0; adj = adj0;
        for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) { known[i][j] = 0; bad[i][j] = 0; }
    }
    // 事実 (13): 親（頂点 0..m-2 が共通）の記録のうち「悪い」ものを引き継ぐ
    void inherit_bad(const BadMemo &parent) {
        for (int i = 0; i < parent.m; i++) for (int j = 0; j < parent.m; j++) {
            known[i][j] |= parent.bad[i][j];
            bad[i][j] |= parent.bad[i][j];
        }
    }
    bool query(int a, int b, int c) {
        if ((known[a][b] >> c) & 1) return (bad[a][b] >> c) & 1;
        const bool v = bad_triple(m, adj, a, b, c);
        const int t[3] = {a, b, c};
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) {
            const int k = 3 - i - j;
            known[t[i]][t[j]] |= 1u << t[k];
            if (v) bad[t[i]][t[j]] |= 1u << t[k];
        }
        return v;
    }
    // S に u を足しても悪い 3 点組ができないか
    bool can_add(uint32_t S, int u) {
        for (uint32_t X = S; X; X &= X - 1) {
            const int s1 = __builtin_ctz(X);
            for (uint32_t Y = X & (X - 1); Y; Y &= Y - 1) if (query(s1, __builtin_ctz(Y), u)) return false;
        }
        return true;
    }
};

// The memo borrows adjacency only for its current invocation.
struct MemoBorrow {
    BadMemo &memo;
    ~MemoBorrow() { memo.adj = nullptr; memo.m = 0; }
};

// 次数と近傍の色から有限回のハッシュで同型不変量を作る。同型な入力では各ラウンドの色数も
// 同じなので、停止条件も同型で保たれる。ハッシュの衝突は識別を弱めるが、同型不変性を壊さない。
// 安定した分割への厳密な color refinement とは区別する。以下の uint64_t 演算は法 2^64 で行う。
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
std::exception_ptr genFailure;
void collect_gen(int, int *perm, int *, int, int, int nv) noexcept {
    if (!genSink || genFailure) return;
    try { genSink->push_back(std::vector<int>(perm, perm + nv)); }
    catch (...) { genFailure = std::current_exception(); }
}
struct GeneratorSinkGuard {
    ~GeneratorSinkGuard() { genSink = nullptr; genFailure = nullptr; }
};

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
    genSink = &gens;
    genFailure = nullptr;
    GeneratorSinkGuard sink_guard;
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, k, NULL);
    if (stats.errstatus != 0) throw std::runtime_error("nauty automorphism calculation failed");
    if (genFailure) std::rethrow_exception(genFailure);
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
            for (uint32_t X = orbitBuf[h]; X; X &= X - 1) img |= 1u << pm[static_cast<size_t>(__builtin_ctz(X))];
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
    if (stats.errstatus != 0) throw std::runtime_error("nauty canonical labelling failed");
    cankey.assign(reinterpret_cast<const char *>(cg), sizeof(graph) * static_cast<size_t>(mwords) * static_cast<size_t>(nv));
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
    BadMemo *B;                                        // 悪い 3 点組（親ごとの記録）
    std::unordered_set<std::string> *seen;
    int group_state;                                   // 親の群: 0 = 未計算、1 = 位数 <= CAP、2 = それより大
    std::vector<std::vector<int>> *gens;               // 親の自己同型群の生成元
    bool final_found;
};

void pick(ChildCtx &cx, uint32_t S, uint32_t cand, int r) {
    if (interrupted || stopAll || cx.final_found) return;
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
        uint64_t key[MAXV] = {0};
        const int q = quick_test(cx.k + 1, child, key);
        if (q == 0) return;
        {                                              // 事実 (13): 不変量の判定を通った S だけ悪い 3 点組を調べる
            uint32_t T = 0;
            for (uint32_t X = S; X; X &= X - 1) {
                const int u = __builtin_ctz(X);
                if (!cx.B->can_add(T, u)) return;
                T |= 1u << u;
            }
        }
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
    while (cand && !cx.final_found && !stopAll && !interrupted) {
        const int u = __builtin_ctz(cand);
        cand &= cand - 1;
        if (__builtin_popcount(cand) + 1 < r) return;
        if (cx.k + 1 == n && !cx.B->can_add(S, u)) continue;   // 最後の段だけ選ぶ途中で調べる（事実 (13)）
        pick(cx, S | (1u << u), cand, r - 1);
    }
}

void gen(int k, const uint32_t *adj, int e) {
    if (stopAll || interrupted) return;
    if (k == splitLevel && (splitCounter++ % nworkers) != workerId) return;   // 事実 (8): 他のプロセスの担当
    int deg[MAXV], mindeg = MAXV;
    for (int i = 0; i < k; i++) { deg[i] = __builtin_popcount(adj[i]); if (deg[i] < mindeg) mindeg = deg[i]; }
    if (fb(k, e, mindeg) < Tgt) return;               // 事実 (7)
    if (mindeg < dlow(k)) return;                      // 事実 (12)
    static thread_local BadMemo memoStack[MAXV + 1];   // 段ごとに 1 つ（再帰の深さ = 段）
    BadMemo &B = memoStack[k];
    B.init(k, adj);
    // 事実 (13): 親（memoStack[k-1]、頂点 0..k-2 が共通）の「悪い」を引き継ぐ
    if (k >= 2 && memoStack[k - 1].adj != nullptr && memoStack[k - 1].m == k - 1) B.inherit_bad(memoStack[k - 1]);
    MemoBorrow memo_borrow{B};
    std::unordered_set<std::string> seen;
    std::vector<std::vector<int>> gens;
    int group_state = 0;                               // 親の群は必要になったときに計算する
    int dmin = L[k + 1] - e;
    if (dmin < 0) dmin = 0;
    int dmax = (mindeg + 1 < k) ? mindeg + 1 : k;
    // 最後の段は大きい d から調べ、見つかれば終わり
    for (int dd = 0; dd <= dmax - dmin && !interrupted; dd++) {
        const int d = (k + 1 == n) ? dmax - dd : dmin + dd;
        if (k + 1 == n && e + d <= bestE) break;
        if (k + 1 < n && fb(k + 1, e + d, d) < Tgt) continue;   // 事実 (7)
        if (d < dlow(k + 1)) continue;                 // 事実 (12): 子の最小次数は d
        uint32_t forced = 0;
        for (int i = 0; i < k; i++) if (deg[i] == d - 1) forced |= 1u << i;
        bool ok = true;
        for (int i = 0; i < k; i++) if (deg[i] < d - 1) ok = false;
        if (!ok) continue;
        bool fok = true;                               // 必ず入る頂点だけで悪い 3 点組ができないか
        uint32_t Fs = 0;
        for (uint32_t F = forced; F && fok; F &= F - 1) { const int u = __builtin_ctz(F); if (!B.can_add(Fs, u)) fok = false; Fs |= 1u << u; }
        if (!fok) continue;
        const uint32_t fh = 0;
        const int r = d - __builtin_popcount(forced);
        if (r < 0) continue;
        const uint32_t all = (k == 32) ? ~0u : ((1u << k) - 1);
        const uint32_t cand = all & ~forced & ~fh;
        ChildCtx cx{k, e, d, adj, &B, &seen, group_state, &gens, false};
        pick(cx, forced, cand, r);
        group_state = cx.group_state;
        if (k + 1 == n && cx.final_found) { bestE = e + d; stopAll = true; break; }   // 事実 (10)
        if (stopAll || interrupted) return;
    }
}

// ---------------- 事実 (11): 証拠のグラフ ----------------
struct Graph { int nv = 0; uint32_t adj[MAXV] = {0}; };
int edges_of(const Graph &g) { int s = 0; for (int i = 0; i < g.nv; i++) s += __builtin_popcount(g.adj[i]); return s / 2; }

// 3 正則な部分グラフを含むか（素朴な探索: 辺を順に「使う／使わない」と決め、全頂点の次数が 0 か 3 で
// 空でないものがあるか。悪い 3 点組とは別の書き方）
struct CubicCheck {
    int nv, m;
    int eu[MAXV * MAXV / 2], ev[MAXV * MAXV / 2], last[MAXV], deg[MAXV];
    bool rec(int e, bool any) {
        if (interrupted) return false;
        if (e == m) {
            if (!any) return false;
            for (int i = 0; i < nv; i++) if (deg[i] != 0 && deg[i] != 3) return false;
            return true;
        }
        const int u = eu[e], v = ev[e];
        if (deg[u] < 3 && deg[v] < 3) {                // 使う
            deg[u]++; deg[v]++;
            const bool ok = (last[u] != e || deg[u] == 3) && (last[v] != e || deg[v] == 3) && rec(e + 1, true);
            deg[u]--; deg[v]--;
            if (ok) return true;
        }
        // 使わない: u, v の最後の辺なら、次数は 0 か 3 で確定していなければならない
        if (last[u] == e && deg[u] != 0 && deg[u] != 3) return false;
        if (last[v] == e && deg[v] != 0 && deg[v] != 3) return false;
        return rec(e + 1, any);
    }
};
bool has_cubic(const Graph &g) {
    CubicCheck c;
    c.nv = g.nv; c.m = 0;
    for (int i = 0; i < g.nv; i++) { c.last[i] = -1; c.deg[i] = 0; }
    for (int i = 0; i < g.nv; i++)
        for (int j = i + 1; j < g.nv; j++)
            if ((g.adj[i] >> j) & 1) { c.eu[c.m] = i; c.ev[c.m] = j; c.last[i] = c.m; c.last[j] = c.m; c.m++; }
    return c.rec(0, false);
}

// 互いに素な和
Graph disjoint_union(const Graph &g1, const Graph &g2) {
    if (g1.nv < 1 || g2.nv < 1 || g1.nv > MAXV || g2.nv > MAXV || g1.nv + g2.nv > MAXV)
        throw std::runtime_error("invalid disjoint-union sizes");
    Graph g; g.nv = g1.nv + g2.nv;
    for (int i = 0; i < g1.nv; i++) g.adj[i] = g1.adj[i];
    for (int i = 0; i < g2.nv; i++) g.adj[g1.nv + i] = g2.adj[i] << g1.nv;
    return g;
}
// G に頂点を 1 個足し、悪い 3 点組を含まない最大の近傍 S をとる（分枝限定）
void best_ext(BadMemo &B, uint32_t S, uint32_t cand, uint32_t &best) {
    if (interrupted) return;
    if (__builtin_popcount(S) + __builtin_popcount(cand) <= __builtin_popcount(best)) return;
    if (!cand) { best = S; return; }
    const int u = __builtin_ctz(cand);
    if (B.can_add(S, u)) best_ext(B, S | (1u << u), cand & ~(1u << u), best);
    best_ext(B, S, cand & ~(1u << u), best);
}
Graph extend(const Graph &g0) {
    if (g0.nv < 1 || g0.nv >= MAXV) throw std::runtime_error("invalid vertex-extension size");
    static BadMemo B;
    B.init(g0.nv, g0.adj);
    MemoBorrow memo_borrow{B};
    uint32_t best = 0;
    const uint32_t all = (g0.nv == 32) ? ~0u : ((1u << g0.nv) - 1);
    best_ext(B, 0, all, best);
    Graph g = g0; g.nv = g0.nv + 1;
    for (int i = 0; i < g0.nv; i++) if ((best >> i) & 1) g.adj[i] |= 1u << g0.nv;
    g.adj[g0.nv] = best;
    return g;
}

// POSIX resources have one owner. The guard also runs while exceptions unwind.
struct WorkerResult {
    int code = 2; // 0: exhausted, 1: witness, 2: error/interruption
    int edges = -1;
    uint32_t adj[MAXV] = {0};
};
struct PipePair {
    int fd[2] = {-1, -1};
    PipePair() = default;
    PipePair(const PipePair &) = delete;
    PipePair &operator=(const PipePair &) = delete;
    static bool close_fd(int &handle) noexcept {
        if (handle < 0) return true;
        const int old = handle; handle = -1;
        return close(old) == 0;
    }
    ~PipePair() { (void)close_fd(fd[0]); (void)close_fd(fd[1]); }
    int release_read() noexcept { const int out = fd[0]; fd[0] = -1; return out; }
};
struct SearchWorkers {
    struct Slot {
        pid_t pid = 0;
        int fd = -1;
        size_t used = 0;
        WorkerResult result;
    } slots[MAXPROCS];
    int count = 0;
    SearchWorkers() = default;
    SearchWorkers(const SearchWorkers &) = delete;
    SearchWorkers &operator=(const SearchWorkers &) = delete;
    static pid_t wait_one(pid_t pid, int &status, int flags) noexcept {
        pid_t got;
        do { got = waitpid(pid, &status, flags); } while (got < 0 && errno == EINTR);
        return got;
    }
    void adopt(pid_t pid, int fd) noexcept {
        slots[count].pid = pid; slots[count].fd = fd; ++count;
    }
    void detach_in_child() noexcept {
        // These are inherited read ends, not resources owned by this child.
        for (int i = 0; i < count; ++i) {
            (void)PipePair::close_fd(slots[i].fd); slots[i].pid = 0;
        }
        count = 0;
    }
    bool reap(int index, int &status) noexcept {
        Slot &s = slots[index];
        const pid_t got = wait_one(s.pid, status, 0);
        if (got == s.pid) { s.pid = 0; return true; }
        if (got < 0 && errno == ECHILD) s.pid = 0;
        return false;
    }
    bool finish() noexcept {
        bool ok = true;
        for (int i = 0; i < count; ++i)
            if (!PipePair::close_fd(slots[i].fd)) ok = false;
        // Check ownership before signalling; an unreaped child PID cannot be reused.
        for (int i = 0; i < count; ++i) {
            Slot &s = slots[i]; if (s.pid <= 0) continue;
            int status = 0;
            const pid_t got = wait_one(s.pid, status, WNOHANG);
            if (got == s.pid) { s.pid = 0; continue; }
            if (got < 0) { s.pid = 0; ok = false; continue; }
            if (kill(s.pid, SIGKILL) < 0 && errno != ESRCH) ok = false;
        }
        for (int i = 0; i < count; ++i) {
            if (slots[i].pid > 0) { int status = 0; if (!reap(i, status)) ok = false; }
        }
        return ok;
    }
    ~SearchWorkers() { (void)finish(); }
};
bool write_result(int fd, const WorkerResult &result) {
    const auto *bytes = reinterpret_cast<const unsigned char *>(&result);
    size_t used = 0;
    while (used < sizeof result) {
        const ssize_t put = write(fd, bytes + used, sizeof result - used);
        if (put < 0 && errno == EINTR) continue;
        if (put <= 0) return false;
        used += static_cast<size_t>(put);
    }
    return true;
}
bool simple_graph(const Graph &g) {
    if (g.nv < 1 || g.nv > MAXV) return false;
    const uint32_t allowed = g.nv == MAXV ? UINT32_MAX : (1u << g.nv) - 1u;
    for (int i = 0; i < g.nv; ++i) {
        if (g.adj[i] & (~allowed | (1u << i))) return false;
        for (int j = 0; j < g.nv; ++j)
            if (((g.adj[i] >> j) & 1u) != ((g.adj[j] >> i) & 1u)) return false;
    }
    return true;
}

// 1: a witnessed YES; 0: complete exhaustion; -1: failure/interruption.
int search(int T, int P) {
    L[n] = T;
    Tgt = T;
    for (int k = n - 1; k >= 1; --k) L[k] = L[k + 1] - (2 * L[k + 1]) / (k + 1);
    if (L[1] > 0) return 0;
    bestE = -1; stopAll = false;
    const uint32_t adj1[MAXV] = {0};
    if (P <= 1 || n < 12) {
        splitLevel = -1;
        gen(1, adj1, 0);
        return interrupted ? -1 : (bestE >= T ? 1 : 0);
    }
    splitLevel = std::min(10, n - 2);
    SearchWorkers workers;
    if (std::fflush(stdout) != 0) return -1;
    for (int w = 0; w < P; ++w) {
        if (interrupted) return -1;
        PipePair channel;
        if (pipe(channel.fd) != 0) { std::perror("pipe"); return -1; }
        const pid_t pid = fork();
        if (pid < 0) { std::perror("fork"); return -1; }
        if (pid == 0) {
            (void)PipePair::close_fd(channel.fd[0]);
            workers.detach_in_child();
            (void)signal(SIGTERM, SIG_DFL);
            WorkerResult result;
            try {
                nworkers = P; workerId = w; splitCounter = 0;
                gen(1, adj1, 0);
                if (!interrupted) {
                    result.code = bestE >= T ? 1 : 0;
                    result.edges = bestE;
                    if (result.code == 1) std::copy(foundAdj, foundAdj + n, result.adj);
                }
            } catch (const std::exception &e) {
                std::fprintf(stderr, "Worker failed at n=%d: %s\n", n, e.what());
            } catch (...) {
                std::fprintf(stderr, "Worker failed at n=%d.\n", n);
            }
            const bool sent = write_result(channel.fd[1], result);
            (void)PipePair::close_fd(channel.fd[1]);
            _exit(sent && result.code != 2 ? 0 : 2);
        }
        workers.adopt(pid, channel.release_read());
        if (!PipePair::close_fd(channel.fd[1])) return -1;
    }
    int completed = 0;
    while (completed < P && !interrupted) {
        pollfd ready[MAXPROCS];
        for (int w = 0; w < P; ++w) ready[w] = pollfd{workers.slots[w].fd, POLLIN, 0};
        const int rc = poll(ready, static_cast<nfds_t>(P), 100);
        if (rc < 0 && errno == EINTR) continue;
        if (rc < 0) { std::perror("poll"); return -1; }
        if (rc == 0) continue;
        for (int w = 0; w < P && !interrupted; ++w) {
            auto &slot = workers.slots[w];
            if (slot.fd < 0 || ready[w].revents == 0) continue;
            if (ready[w].revents & (POLLERR | POLLNVAL)) return -1;
            if (!(ready[w].revents & (POLLIN | POLLHUP))) continue;
            auto *bytes = reinterpret_cast<unsigned char *>(&slot.result);
            const ssize_t got = read(slot.fd, bytes + slot.used, sizeof slot.result - slot.used);
            if (got < 0 && errno == EINTR) continue;
            if (got <= 0) return -1;
            slot.used += static_cast<size_t>(got);
            if (slot.used != sizeof slot.result) continue;
            if (!PipePair::close_fd(slot.fd)) return -1;
            int status = 0;
            if (!workers.reap(w, status) || !WIFEXITED(status) || WEXITSTATUS(status) != 0) return -1;
            const WorkerResult &result = slot.result;
            if (result.code == 0) {
                if (result.edges != -1) return -1;
                ++completed;
            } else if (result.code == 1) {
                if (result.edges < T || result.edges > n * (n - 1) / 2) return -1;
                Graph witness; witness.nv = n;
                std::copy(result.adj, result.adj + n, witness.adj);
                if (!simple_graph(witness) || edges_of(witness) != result.edges || has_cubic(witness)) return -1;
                if (interrupted) return -1;
                bestE = result.edges;
                std::copy(result.adj, result.adj + n, foundAdj);
                return workers.finish() ? 1 : -1;
            } else return -1;
        }
    }
    if (interrupted) return -1;
    return workers.finish() ? 0 : -1;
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

int run(int argc, char **argv) {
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
    if (mwords < 1 || mwords > 4) throw std::runtime_error("unsupported nauty word size");
    nauty_check(WORDSIZE, mwords, MAXV, NAUTYVERSIONID);
    int a[MAXV + 1] = {0};
    Graph W[MAXV + 1];                    // 事実 (11): 各 n の証拠のグラフ
    W[1].nv = 1;
    for (n = 1; n <= NMAX && !interrupted; n++) {
        int E0 = 0;                                    // 事実 (1)
        for (int b = 1; b <= n - 1; b++) if (a[b] + a[n - b] > E0) E0 = a[b] + a[n - b];
        if (n >= 3 && a[n - 1] + 2 > E0) E0 = a[n - 1] + 2;
        if (n == 1) a[n] = 0;
        else {
            for (int k = 1; k < n; k++) exk[k] = a[k];
            build_fb();
            int U = n * (n - 1) / 2;                   // 事実 (10) の上界
            if (n >= 3 && n * a[n - 1] / (n - 2) < U) U = n * a[n - 1] / (n - 2);
            // 事実 (11): 証拠のグラフによる下界 LB（互いに素な和と、1 つ前の証拠への頂点の追加）
            // n 頂点の候補: 互いに素な和。n-1 頂点の候補（証拠と互いに素な和）に頂点を 1 個足したもの
            Graph best = extend(W[n - 1]);
            auto consider = [&](const Graph &g) { if (edges_of(g) > edges_of(best)) best = g; };
            for (int b = 1; b <= n - 1 && !interrupted; b++) consider(disjoint_union(W[b], W[n - b]));
            for (int b = 1; b <= n - 2 && !interrupted; b++) consider(extend(disjoint_union(W[b], W[n - 1 - b])));
            if (interrupted) break;
            int LB = edges_of(best);
            if (best.nv != n || !simple_graph(best) || LB < E0 || has_cubic(best)) { std::fprintf(stderr, "\nInternal error: bad witness at n=%d.\n", n); return 2; }
            // LB+1 以上のグラフを探し、見つかればそれを新しい証拠にしてさらに上を探す
            while (LB < U && !interrupted) {
                const int f = search(LB + 1, P);
                if (f < 0) {
                    if (emitted_terms > 0) { (void)std::putchar('\n'); (void)std::fflush(stdout); }
                    std::fprintf(stderr, "Search at n=%d did not complete; this term is not certified.\n", n);
                    return interrupted ? interrupt_status() : 2;
                }
                if (f == 0) break;
                Graph g; g.nv = n;
                for (int i = 0; i < n; i++) g.adj[i] = foundAdj[i];
                if (!simple_graph(g) || edges_of(g) != bestE || bestE <= LB || has_cubic(g)) { std::fprintf(stderr, "\nInternal error: bad found graph at n=%d.\n", n); return 2; }
                if (interrupted) break;
                best = g; LB = bestE;
            }
            if (interrupted) break;
            a[n] = LB;
            W[n] = best;
        }
        if (interrupted) break;
        if (std::printf(n == 1 ? "%d" : ", %d", a[n]) < 0 || std::fflush(stdout) != 0) {
            std::perror("write standard output");
            return 1;
        }
        emitted_terms = n;
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0) {
        std::perror("write standard output");
        return 1;
    }
    return interrupted ? interrupt_status() : 0;
}


int main(int argc, char **argv) {
    struct sigaction act{};
    act.sa_handler = on_signal;
    struct sigaction child{};
    child.sa_handler = SIG_DFL;
    if (sigemptyset(&act.sa_mask) != 0 || sigaction(SIGINT, &act, nullptr) != 0 ||
        sigaction(SIGTERM, &act, nullptr) != 0 || sigemptyset(&child.sa_mask) != 0 ||
        sigaction(SIGCHLD, &child, nullptr) != 0 || signal(SIGPIPE, SIG_IGN) == SIG_ERR) {
        std::perror("signal setup"); return 2;
    }
    try { return run(argc, argv); }
    catch (const std::exception &e) { std::fprintf(stderr, "Error: %s\n", e.what()); }
    catch (...) { std::fprintf(stderr, "Error: unexpected exception.\n"); }
    if (emitted_terms > 0) { (void)std::putchar('\n'); (void)std::fflush(stdout); }
    return interrupted ? interrupt_status() : 2;
}
