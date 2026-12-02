/*
 * Erdős Problem #620（Erdős–Rogers 問題）  (A403071)
 * a(n) = f(n) = K_4 を含まないどの n 頂点グラフにも、三角形を含まない誘導部分グラフで f(n) 頂点のものがある
 *        ような最大の値（= K_4 を含まない n 頂点グラフ G についての τ(G) の最小値。τ(G) は三角形を含まない
 *        誘導部分グラフの最大頂点数）。
 * n = 1..NMAX を計算し、"1, 2, 2, 3, 4, ..." の形で標準出力に書き出す（ファイルは作らない）。
 *
 * 記法: 「k 良い」グラフ = K_4 を含まず τ <= k のグラフ（どの k+1 頂点にも三角形がある）。
 *       N_k = k 良いグラフの最大頂点数（N_0 = 0）。
 *
 * 使う事実（どれも証明つき、結果を変えない）:
 *  (1) f(n) = min{k : N_k >= n}。k 良いことは誘導部分グラフに引き継がれる（頂点を除いても K_4 はできず、
 *      三角形を含まない集合は大きくならない）ので、「t 頂点の k 良いグラフがある」は t について単調。
 *  (2) 下界: a 良い G1 と b 良い G2 の互いに素な和は (a+b) 良い
 *      （K_4 も三角形も連結成分の中にしかなく、τ は足し算）。よって N_k >= N_a + N_b（a+b = k）、
 *      N_k >= N_{k-1} + 1（孤立点を足す）。
 *  (3) 次数の上下界: k 良い n 頂点グラフの頂点 v（次数 d）について、
 *      ・N(v) は三角形を含まない（含めば v と K_4）ので、三角形を含まない集合として d <= τ <= k。
 *      ・G - N[v] の三角形を含まない集合に v を加えても三角形を含まないので、G - N[v] は (k-1) 良い。
 *        よって n - 1 - d <= N_{k-1}、つまり d >= n - 1 - N_{k-1}。
 *      合わせて N_k <= N_{k-1} + k + 1。
 *  (4) N_k の求め方: 下界 L（(2) と、見つけたグラフ）から t = L+1, L+2, ... の順に「t 頂点の k 良いグラフが
 *      あるか」を調べ、最初になかった t の 1 つ前が N_k（(1) の単調性）。t <= N_{k-1}+k+1 の範囲だけ調べる。
 *  (5) 生成（McKay の canonical augmentation）: グラフの親を「標準的な最小次数の頂点を除いたグラフ」とする
 *      （標準的な頂点は、最小次数の頂点のうち不変量 (inv1, 色) が最大のもの、その中で nauty の標準ラベルが
 *      最大のもの）。親に頂点 v を足して子を作り、v がその軌道に入るときだけ受け入れる。同じ親からの同型な
 *      子は、子の標準形、または親の自己同型群の軌道で除く（事実 (6)）。k 良いグラフはこの木に 1 回ずつ現れる。
 *  (6) nauty を省ける場合: v より (inv1, 色) が大きい最小次数の頂点があれば棄却。v が唯一の最大なら v が標準的な
 *      頂点で、同じ親から同型な子ができるのは近傍 S, S' が親の自己同型群 Aut(P) の同じ軌道にあるときだけ
 *      （子の同型写像は v を v に移し、P の自己同型を引き起こす）。Aut(P) の生成元を nauty で 1 回求め、S が
 *      軌道の中で最小のときだけ受け入れる（群の位数が 5000 を超える親では子の標準形で重複を除く）。
 *  (7) 足す頂点 v の近傍 S（|S| = d）の条件（親 P は k 良い）:
 *      ・K_4 ができない ⇔ S が三角形を含まない。
 *      ・新しくできる三角形を含まない (k+1) 点集合は v を含み、その残りは P の三角形を含まない k 点集合 T で、
 *        v が三角形を作らない ⇔ S∩T に辺がない。よって「τ <= k のまま」⇔ P の三角形を含まない k 点集合
 *        T のどれについても、S∩T が辺を含む。
 *      ・事実 (3) より、次数が k の頂点は S に入れない（入れると次数 k+1）。
 *      ・v は子の最小次数の頂点: 親での次数が d-1 の頂点は S に必ず入り、d-2 以下の頂点があれば不可能。
 *  (8) 頂点数の上限: 結合が MAXV を超えるときは、和の先頭 MAXV 点の誘導部分グラフだけを作る。
 *      事実 (1) により k 良さを保つので N_k >= MAXV の証拠になる。これを N_k の確定値にはしない。
 *  (9) 最小次数による枝刈り: 目標 t の探索で、最後の t 頂点のグラフの最小次数は δ_t = t - 1 - N_{k-1} 以上
 *      （事実 (3)）。親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は高々 1 減るので、途中の
 *      m 頂点のグラフの最小次数は δ_t - (t-m) 以上。これに満たないグラフや、足す頂点の次数（= 子の最小次数）が
 *      これに満たない子は除く。最後の段では同型判定をせず、見つかった時点で（全プロセスとも）打ち切る。
 *  (10) 並列化: 第 min(10, t-2) 段のグラフを DFS の順に番号付けし、番号 mod P で P 個のプロセスに分担する
 *      （fork）。それより上の段の動作は打ち切り以外どのプロセスでも同じなので、番号付けは共通。
 *  (11) 証拠のグラフ: 確定した各 N_k について、k 良い N_k 頂点のグラフ W(k) をメモリ内に保存する（(2) の和か、探索で見つけたもの）。
 *      必要な項数に達した最後の k は、N_k を確定せず終了してよい。証拠のグラフは生成とは別の素朴な判定（K_4 の有無、三角形を含まない最大集合の分枝限定）で毎回確かめる。
 *  (12) 下界を上げる工夫: 証拠のグラフに、事実 (7) の条件を満たす近傍をもつ頂点を足せる限り足す（近傍を全探索）。
 *      また、巡回グラフで k 良いものを頂点数の小さい順に探す。どちらも下界を上げるだけで、結果は素朴な検査で確かめる。
 *
 * 作成時の検証記録（今回の修正検査とは別）: n <= 10 を、nauty-geng -k で K_4 を含まないグラフを全生成し、τ を全探索した結果と照合した。
 *       各 k の証拠のグラフ（下界）は、毎回、生成とは別の素朴な判定で K_4 を含まず τ <= k であることを確かめる。
 *       n = 1..17: 1, 2, 2, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8, 8（N_6 = 12、N_7 = 14）。
 *       作成時の時間記録: 2 プロセスで n <= 17 が約 2.5 分（ほとんどは N_7 = 14 の確定、つまり t = 15 の探索）。
 *
 * コンパイル（nauty のライブラリが必要。Debian/Ubuntu は libnauty-dev、macOS は brew install nauty）:
 *   c++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *       403071_01.cpp -o 403071_01 -lnauty
 *   macOS/Homebrew（SDK とコンパイラをそろえる）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   /usr/bin/xcrun --sdk macosx clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic \
 *       -Wconversion -Wshadow -Werror -isystem "$nauty_prefix/include" \
 *       403071_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403071_01
 * 数値範囲: 頂点は 0..31、次数は 0..31、inv1 は 2^20 未満、key は 2^52 未満。
 * splitLevel <= 10 なので splitCounter は高々 2^45（10 頂点のラベル付きグラフ数）、long long に収まる。
 * mix と色ハッシュの unsigned 演算は 2^64 を法とする意図的な計算。htStamp の周回時は表を初期化する。
 * 実行: ./403071_01 [NMAX [PROCS]]   （NMAX の既定値 20、1 <= NMAX <= 32。PROCS の既定値は CPU 数）
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <cerrno>
#include <cstddef>
#include <exception>
#include <stdexcept>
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
constexpr int MAXPROCS = 256;
static_assert(MAXV > 0 && MAXV <= 32, "32-bit vertex masks");

uint32_t low_mask(int count) {
    return count == 32 ? UINT32_MAX : ((UINT32_C(1) << count) - 1u);
}

int n;                                                 // 目標の頂点数 t
int K;                                                 // τ の上限 k
int Nprev;                                             // N_{k-1}
int deltaT;                                            // 事実 (9): δ_t = t - 1 - N_{k-1}
bool stopAll = false;                                  // 見つかったら全体を打ち切る
uint32_t foundAdj[MAXV];                               // 見つけたグラフ
int mwords;                                            // nauty の 1 行の語数
int splitLevel = -1, nworkers = 1, workerId = 0;       // 事実 (10) の並列化
long long splitCounter = 0;

// 次数から始め、色と近傍色のハッシュを使って同型不変な色を作る。
// 色数が同じになるか nv 回で終了する。ハッシュ衝突があっても同型不変性は保たれる。
// 厳密な細分や固定点到達は仮定しない。unsigned の桁あふれは 2^64 を法とする意図的な演算。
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

// nauty に渡す初期の色分け（事実 (5)(6)）: 頂点を (次数, inv1) の昇順に並べ、値が同じものを同じ色にする。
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
    EMPTYGRAPH(g, static_cast<std::size_t>(mwords), k);
    for (int i = 0; i < k; i++)
        for (uint32_t A = adj[i]; A; A &= A - 1) {
            const int j = __builtin_ctz(A);
            if (j > i) ADDONEEDGE(g, i, j, static_cast<std::size_t>(mwords));
        }
    set_partition(k, adj, lab, ptn);
    gens.clear();
    genSink = &gens;
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, k, NULL);
    genSink = nullptr;
    if (stats.errstatus != 0) throw std::runtime_error("nauty failed in parent_group");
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
            for (uint32_t X = orbitBuf[h]; X; X &= X - 1) img |= 1u << pm[static_cast<std::size_t>(__builtin_ctz(X))];
            if (img < S) return false;
            if (insert(img)) {
                if (len > static_cast<int>(GROUP_CAP)) { std::fprintf(stderr, "\nInternal error: orbit too large.\n"); std::exit(2); }
                orbitBuf[len++] = img;
            }
        }
    return true;
}

// 標準的な最小次数の頂点（事実 (5) の規則）: 最小次数の頂点のうち、(inv1, 色) が辞書式で最大のもの、
// その中で nauty の標準ラベルが最大のもの。key[i] = inv1 * 2^32 + 色（最小次数の頂点だけ使う）。
// 子 G（nv 頂点、新しい頂点は nv-1）の標準形を cankey に入れ、新しい頂点がその軌道に入るかを返す。
bool canonical_child(int nv, const uint32_t *adj, const uint64_t *key, std::string &cankey) {
    graph g[MAXV * 4], cg[MAXV * 4];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    EMPTYGRAPH(g, static_cast<std::size_t>(mwords), nv);
    for (int i = 0; i < nv; i++)
        for (uint32_t A = adj[i]; A; A &= A - 1) {
            const int j = __builtin_ctz(A);
            if (j > i) ADDONEEDGE(g, i, j, static_cast<std::size_t>(mwords));
        }
    set_partition(nv, adj, lab, ptn);
    densenauty(g, lab, ptn, orbits, &options, &stats, mwords, nv, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty failed in canonical_child");
    cankey.assign(reinterpret_cast<const char *>(cg), sizeof(graph) * static_cast<std::size_t>(mwords) * static_cast<std::size_t>(nv));
    const int dv = __builtin_popcount(adj[nv - 1]);    // v は最小次数（事実 (7)）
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
// 事実 (7) で保証済み）。戻り値 0: 候補でない（棄却）、1: v が唯一の候補（受理）、2: nauty が必要。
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

// 事実 (7): 親（m 頂点）の三角形を含まない k 点集合をすべて列挙する
void tf_sets(int m, const uint32_t *adj, uint32_t S, uint32_t cand, int r, std::vector<uint32_t> &out) {
    if (r == 0) { out.push_back(S); return; }
    while (cand) {
        if (__builtin_popcount(cand) < r) return;
        const int u = __builtin_ctz(cand);
        cand &= cand - 1;
        uint32_t ban = 0;                              // S の点 s（u と隣接）と u とで三角形になる点
        for (uint32_t X = S & adj[u]; X; X &= X - 1) ban |= adj[u] & adj[__builtin_ctz(X)];
        tf_sets(m, adj, S | (1u << u), cand & ~ban, r - 1, out);
    }
}

void gen(int m, const uint32_t *adj);

struct ChildCtx {
    int m, d;
    const uint32_t *adj;
    const std::vector<uint32_t> *Ts;                   // 親の三角形を含まない k 点集合
    std::unordered_set<std::string> *seen;
    int group_state;                                   // 親の群: 0 = 未計算、1 = 位数 <= CAP、2 = それより大
    std::vector<std::vector<int>> *gens;
    bool final_found;
};

void pick(ChildCtx &cx, uint32_t S, uint32_t cand, int r) {
    if (r == 0) {
        for (uint32_t T : *cx.Ts) {                    // 事実 (7): S∩T が辺を含む
            const uint32_t X = S & T;
            bool edge = false;
            for (uint32_t Y = X; Y && !edge; Y &= Y - 1) if (cx.adj[__builtin_ctz(Y)] & X) edge = true;
            if (!edge) return;
        }
        if (cx.m + 1 == n) {                           // 最後の段: 見つけたグラフを記録して打ち切る
            cx.final_found = true;
            for (int i = 0; i < cx.m; i++) foundAdj[i] = cx.adj[i] | (((S >> i) & 1) ? (1u << cx.m) : 0u);
            foundAdj[cx.m] = S;
            return;
        }
        uint32_t child[MAXV];
        for (int i = 0; i < cx.m; i++) child[i] = cx.adj[i] | (((S >> i) & 1) ? (1u << cx.m) : 0u);
        child[cx.m] = S;
        uint64_t key[MAXV];
        const int q = quick_test(cx.m + 1, child, key);
        if (q == 0) return;
        if (q == 1) {                                  // 事実 (6)
            if (cx.group_state == 0) cx.group_state = parent_group(cx.m, cx.adj, *cx.gens) ? 1 : 2;
            if (cx.group_state == 1) {
                if (orbit_min(S, *cx.gens)) gen(cx.m + 1, child);
                return;
            }
        }
        std::string cankey;
        if (!canonical_child(cx.m + 1, child, key, cankey)) return;
        if (!cx.seen->insert(cankey).second) return;  // 同じ親からの同型な子
        gen(cx.m + 1, child);
        return;
    }
    while (cand && !cx.final_found && !stopAll) {
        if (__builtin_popcount(cand) < r) return;
        const int u = __builtin_ctz(cand);
        cand &= cand - 1;
        uint32_t ban = 0;                              // S を三角形を含まないまま保つ
        for (uint32_t X = S & cx.adj[u]; X; X &= X - 1) ban |= cx.adj[u] & cx.adj[__builtin_ctz(X)];
        pick(cx, S | (1u << u), cand & ~ban, r - 1);
    }
}

void gen(int m, const uint32_t *adj) {
    if (stopAll) return;
    if (m == splitLevel && (splitCounter++ % nworkers) != workerId) return;   // 事実 (10)
    int deg[MAXV], mindeg = MAXV;
    for (int i = 0; i < m; i++) { deg[i] = __builtin_popcount(adj[i]); if (deg[i] < mindeg) mindeg = deg[i]; }
    if (mindeg < deltaT - (n - m)) return;             // 事実 (9)
    std::vector<uint32_t> Ts;
    const uint32_t all = low_mask(m);
    if (m >= K) tf_sets(m, adj, 0, all, K, Ts);
    std::unordered_set<std::string> seen;
    std::vector<std::vector<int>> gens;
    int group_state = 0;
    int dmin = deltaT - (n - (m + 1));                 // 事実 (9): 子の最小次数は d
    if (dmin < 0) dmin = 0;
    int dmax = std::min(std::min(mindeg + 1, m), K);   // 事実 (3)(7)
    uint32_t full = 0;                                 // 次数が k の頂点（S に入れない）
    for (int i = 0; i < m; i++) if (deg[i] >= K) full |= 1u << i;
    for (int d = dmin; d <= dmax; d++) {
        uint32_t forced = 0;
        bool ok = true;
        for (int i = 0; i < m; i++) { if (deg[i] == d - 1) forced |= 1u << i; if (deg[i] < d - 1) ok = false; }
        if (!ok || (forced & full)) continue;
        uint32_t ban = 0;                              // 必ず入る頂点 2 個と三角形になる点
        for (uint32_t F = forced; F; F &= F - 1) {
            const int p = __builtin_ctz(F);
            for (uint32_t G = forced & adj[p]; G; G &= G - 1) ban |= adj[p] & adj[__builtin_ctz(G)];
        }
        if (ban & forced) continue;                    // 必ず入る頂点だけで三角形ができる
        const int r = d - __builtin_popcount(forced);
        if (r < 0) continue;
        const uint32_t cand = all & ~forced & ~ban & ~full;
        ChildCtx cx{m, d, adj, &Ts, &seen, group_state, &gens, false};
        pick(cx, forced, cand, r);
        group_state = cx.group_state;
        if (m + 1 == n && cx.final_found) { stopAll = true; return; }
        if (stopAll) return;
    }
}

// ---------------- 事実 (11): 証拠のグラフと素朴な検査 ----------------
struct Graph { int nv = 0; uint32_t adj[MAXV] = {0}; };

bool has_k4(const Graph &g) {
    for (int a = 0; a < g.nv; a++)
        for (int b = a + 1; b < g.nv; b++) {
            if (!((g.adj[a] >> b) & 1)) continue;
            const uint32_t C = g.adj[a] & g.adj[b] & ~low_mask(b + 1);   // a, b と隣接する b より大きい点
            for (uint32_t X = C; X; X &= X - 1) if (g.adj[__builtin_ctz(X)] & C) return true;
        }
    return false;
}
// 三角形を含まない誘導部分グラフの最大頂点数（素朴な分枝限定。tf_sets とは別の書き方）
void tau_bb(const Graph &g, uint32_t S, int i, int size, int &best) {
    if (size > best) best = size;
    if (size + (g.nv - i) <= best) return;
    for (int v = i; v < g.nv; v++) {
        bool ok = true;                                // S ∪ {v} が三角形を含まないか
        for (int a = 0; a < g.nv && ok; a++) {
            if (!((S >> a) & 1) || !((g.adj[v] >> a) & 1)) continue;
            if (g.adj[a] & g.adj[v] & S) ok = false;
        }
        if (ok) tau_bb(g, S | (1u << v), v + 1, size + 1, best);
        if (size + (g.nv - v - 1) <= best) return;
    }
}
int tau(const Graph &g) { int best = 0; tau_bb(g, 0, 0, 0, best); return best; }
// 事実 (2)(8): 上限を超える和は先頭 MAXV 点の誘導部分グラフにする。
// 各引数を検査し、書き込み先とシフト幅を決めてから構築する。
Graph disjoint_union(const Graph &g1, const Graph &g2) {
    if (g1.nv < 0 || g1.nv > MAXV || g2.nv < 0 || g2.nv > MAXV)
        throw std::invalid_argument("invalid graph size in disjoint_union");
    const int first_count = g1.nv;
    const int second_count = std::min(g2.nv, MAXV - first_count);
    Graph g; g.nv = first_count + second_count;
    for (int i = 0; i < first_count; i++) g.adj[i] = g1.adj[i] & low_mask(first_count);
    // second_count > 0 implies first_count <= 31: never shift by 32.
    for (int i = 0; i < second_count; i++)
        g.adj[first_count + i] = (g2.adj[i] & low_mask(second_count)) << first_count;
    return g;
}

// 事実 (12): k 良いグラフ G に、k 良さを保つように頂点を 1 個足せるか（近傍 S を全探索し、大きい S を選ぶ）。
//   S の条件は事実 (7) と同じ（最小次数の条件は不要）。下界を上げるためだけに使い、結果は素朴な検査で確かめる。
bool ext_rec(const Graph &g, const std::vector<uint32_t> &Ts, uint32_t S, uint32_t cand, uint32_t &out, bool &any) {
    bool okall = true;                                 // いまの S で条件を満たすか
    for (uint32_t T : Ts) {
        const uint32_t X = S & T;
        bool edge = false;
        for (uint32_t Y = X; Y && !edge; Y &= Y - 1) if (g.adj[__builtin_ctz(Y)] & X) edge = true;
        if (!edge) { okall = false; break; }
    }
    if (okall && (!any || __builtin_popcount(S) > __builtin_popcount(out))) { out = S; any = true; }   // 大きい S を優先
    if (__builtin_popcount(S) >= K || (any && __builtin_popcount(S) + __builtin_popcount(cand) <= __builtin_popcount(out))) return any;
    while (cand) {
        const int u = __builtin_ctz(cand);
        cand &= cand - 1;
        uint32_t ban = 0;
        for (uint32_t X = S & g.adj[u]; X; X &= X - 1) ban |= g.adj[u] & g.adj[__builtin_ctz(X)];
        ext_rec(g, Ts, S | (1u << u), cand & ~ban, out, any);
        if (any && __builtin_popcount(out) >= K) return true;
    }
    return any;
}
bool extend_good(Graph &g) {
    if (g.nv >= MAXV) return false;
    std::vector<uint32_t> Ts;
    const uint32_t all = low_mask(g.nv);
    if (g.nv >= K) tf_sets(g.nv, g.adj, 0, all, K, Ts);
    uint32_t cand = all;
    for (int i = 0; i < g.nv; i++) if (__builtin_popcount(g.adj[i]) >= K) cand &= ~(1u << i);   // 次数 k の頂点は不可
    uint32_t S = 0;
    bool any = false;
    if (!ext_rec(g, Ts, 0, cand, S, any)) return false;
    for (int i = 0; i < g.nv; i++) if ((S >> i) & 1) g.adj[i] |= 1u << g.nv;
    g.adj[g.nv] = S;
    g.nv++;
    return true;
}

// 事実 (12): 巡回グラフ C_t(D)（i と j が隣接 ⇔ |i-j| mod t ∈ D ∪ -D）で k 良いものを探す。あれば true
bool circulant_good(int t, Graph &out) {
    const int h = t / 2;
    for (uint32_t D = 1; D < (1u << h); D++) {
        Graph g; g.nv = t;
        for (int i = 0; i < t; i++)
            for (int s2 = 1; s2 <= h; s2++)
                if ((D >> (s2 - 1)) & 1) { const int j = (i + s2) % t; g.adj[i] |= 1u << j; g.adj[j] |= 1u << i; }
        bool degok = true;                             // 事実 (3): 次数 <= k
        for (int i = 0; i < t && degok; i++) if (__builtin_popcount(g.adj[i]) > K) degok = false;
        if (!degok || has_k4(g) || tau(g) > K) continue;
        out = g;
        return true;
    }
    return false;
}

// 所有する子と読み口を、正常終了・途中失敗・例外のすべてで回収する。
struct SearchWorkers {
    struct Worker { pid_t pid = -1; int fd = -1; };
    std::vector<Worker> jobs;
    explicit SearchWorkers(std::size_t count) : jobs(count) {}
    SearchWorkers(const SearchWorkers &) = delete;
    SearchWorkers &operator=(const SearchWorkers &) = delete;
    void close_input(std::size_t w) noexcept {
        if (jobs[w].fd >= 0) { (void)close(jobs[w].fd); jobs[w].fd = -1; }
    }
    bool reap(std::size_t w, int &status) noexcept {
        pid_t got;
        do { got = waitpid(jobs[w].pid, &status, 0); } while (got < 0 && errno == EINTR);
        if (got == jobs[w].pid) { jobs[w].pid = -1; return true; }
        if (got < 0 && errno == ECHILD) jobs[w].pid = -1;
        return false;
    }
    ~SearchWorkers() noexcept {
        for (const auto &job : jobs) if (job.pid > 0) (void)kill(job.pid, SIGKILL);
        for (std::size_t w = 0; w < jobs.size(); w++) {
            close_input(w);
            if (jobs[w].pid > 0) { int status = 0; (void)reap(w, status); }
        }
    }
};

bool write_message(int fd, const uint32_t *msg, std::size_t bytes) {
    const char *p = reinterpret_cast<const char *>(msg);
    std::size_t used = 0;
    while (used < bytes) {
        const ssize_t sent = write(fd, p + used, bytes - used);
        if (sent < 0 && errno == EINTR) continue;
        if (sent <= 0) return false;
        used += static_cast<std::size_t>(sent);
    }
    return true;
}

// t 頂点の k 良いグラフがあるか（1: ある、0: 全探索でない、-1: エラー）。
// エラーを「ない」に読み替えない。成功時は foundAdj に実例を記録する。
int search(int T, int P) {
    if (T < 1 || T > MAXV || P < 1 || P > MAXPROCS) return -1;
    n = T;
    stopAll = false;
    const uint32_t adj1[MAXV] = {0};
    try {
        if (P == 1 || n < 12) {
            splitLevel = -1;
            gen(1, adj1);
            return stopAll ? 1 : 0;
        }
        // 事実 (10): 第 splitLevel 段を DFS 順の番号 mod P で分担する。
        splitLevel = std::min(10, n - 2);
        const std::size_t count = static_cast<std::size_t>(P);
        SearchWorkers workers(count);
        std::vector<char> done(count, 0);
        std::vector<pollfd> pf; pf.reserve(count);
        std::vector<std::size_t> who; who.reserve(count);
        if (std::fflush(stdout) != 0) { std::perror("flush stdout"); return -1; }
        for (std::size_t w = 0; w < count; w++) {
            int fd[2];
            if (pipe(fd) != 0) { std::perror("pipe"); return -1; }
            const pid_t pid = fork();
            if (pid < 0) {
                const int saved = errno;
                (void)close(fd[0]); (void)close(fd[1]);
                errno = saved; std::perror("fork"); return -1;
            }
            if (pid == 0) {
                (void)close(fd[0]);
                // 継承した他の子の読み口だけを閉じる。兄弟の PID は触らない。
                for (const auto &job : workers.jobs) if (job.fd >= 0) (void)close(job.fd);
                nworkers = P; workerId = static_cast<int>(w); splitCounter = 0;
                try {
                    gen(1, adj1);
                    uint32_t msg[MAXV + 2] = {0};
                    msg[0] = stopAll ? 1u : 0u;
                    msg[1] = static_cast<uint32_t>(n);
                    if (stopAll) for (int i = 0; i < n; i++) msg[2 + i] = foundAdj[i];
                    const bool ok = write_message(fd[1], msg, sizeof msg);
                    (void)close(fd[1]);
                    _exit(ok ? 0 : 1);
                } catch (const std::exception &e) {
                    std::fprintf(stderr, "\nWorker exception: %s\n", e.what());
                    (void)close(fd[1]); _exit(1);
                }
            }
            (void)close(fd[1]);
            workers.jobs[w].pid = pid;
            workers.jobs[w].fd = fd[0];
        }
        // 完了した子を順に検査する。実例があれば残りは所有者が回収する。
        std::size_t remaining = count;
        bool found = false;
        while (remaining > 0 && !found) {
            pf.clear(); who.clear();
            for (std::size_t w = 0; w < count; w++) if (!done[w]) {
                pf.push_back(pollfd{workers.jobs[w].fd, POLLIN, 0}); who.push_back(w);
            }
            if (pf.empty()) return -1;
            if (poll(pf.data(), static_cast<nfds_t>(pf.size()), -1) < 0) {
                if (errno == EINTR) continue;
                std::perror("poll"); return -1;
            }
            for (std::size_t i = 0; i < pf.size(); i++) {
                if (pf[i].revents & POLLNVAL) { std::fprintf(stderr, "Invalid worker pipe.\n"); return -1; }
                if (!(pf[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
                const std::size_t w = who[i];
                uint32_t msg[MAXV + 2] = {0};
                std::size_t used = 0;
                while (used < sizeof msg) {
                    const ssize_t got = read(workers.jobs[w].fd, reinterpret_cast<char *>(msg) + used, sizeof msg - used);
                    if (got < 0 && errno == EINTR) continue;
                    if (got <= 0) break;
                    used += static_cast<std::size_t>(got);
                }
                workers.close_input(w);
                int status = 0;
                const bool reaped = workers.reap(w, status);
                done[w] = 1; remaining--;
                if (!reaped || used != sizeof msg || !WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
                    msg[0] > 1u || msg[1] != static_cast<uint32_t>(n)) {
                    std::fprintf(stderr, "\nWorker process failed at n=%d.\n", n);
                    return -1;
                }
                if (msg[0] == 1u) {
                    found = true;
                    for (int v = 0; v < n; v++) foundAdj[v] = msg[2 + v];
                    break;
                }
            }
        }
        return found ? 1 : 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nSearch exception: %s\n", e.what());
        return -1;
    }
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
    // このプロセスの子は waitpid で回収できる状態にしておく。
    struct sigaction child_action {};
    child_action.sa_handler = SIG_DFL;
    if (sigemptyset(&child_action.sa_mask) != 0 || sigaction(SIGCHLD, &child_action, nullptr) != 0) {
        std::perror("SIGCHLD"); return 2;
    }
    int NMAX = 20;
    const long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int P = (ncpu >= 1 && ncpu <= MAXPROCS) ? static_cast<int>(ncpu) : 1;
    if (argc == 2 && (!std::strcmp(argv[1], "--help") || !std::strcmp(argv[1], "-h"))) {
        std::printf("Usage: %s [NMAX [PROCS]] (1 <= NMAX <= %d, default 20; 1 <= PROCS <= 256, default: number of CPUs)\n", argv[0], MAXV);
        return 0;
    }
    if (argc > 3 || (argc >= 2 && !parse_limit(argv[1], 1, MAXV, &NMAX)) || (argc == 3 && !parse_limit(argv[2], 1, MAXPROCS, &P))) {
        std::fprintf(stderr, "Usage: %s [NMAX [PROCS]]; NMAX in 1..%d, PROCS in 1..256.\n", argv[0], MAXV);
        return 1;
    }
    mwords = SETWORDSNEEDED(MAXV);
    nauty_check(WORDSIZE, mwords, MAXV, NAUTYVERSIONID);
    std::vector<int> N(1, 0);                          // N[0] = 0
    std::vector<Graph> W(1);                           // W[0] = 空グラフ
    int printed = 0;
    // f(m) = K を m = printed+1..upto について出力する（m <= N_{K-1} は出力済み、m <= upto には K 良いグラフがある）
    auto print_upto = [&](int upto) {
        for (; printed < upto && printed < NMAX; printed++)
            if (std::printf(printed == 0 ? "%d" : ", %d", K) < 0 || std::fflush(stdout) != 0) {
                std::perror("write standard output");
                std::exit(1);
            }
    };
    for (K = 1; printed < NMAX; K++) {
        // 事実 (2): 下界と証拠のグラフ
        const std::size_t previous = static_cast<std::size_t>(K - 1);
        Graph best = disjoint_union(W[previous], Graph{1, {0}});
        for (int a2 = 1; a2 < K; a2++) {
            const Graph g = disjoint_union(W[static_cast<std::size_t>(a2)], W[static_cast<std::size_t>(K - a2)]);
            if (g.nv > best.nv) best = g;
        }
        const int U = N[previous] + K + 1;                // 事実 (3)
        Nprev = N[previous];
        while (best.nv < U && extend_good(best)) {}    // 事実 (12)
        for (int t = best.nv + 1; t <= U && t <= MAXV; t++) { Graph g; if (circulant_good(t, g)) best = g; else break; }
        if (has_k4(best) || tau(best) > K) { std::fprintf(stderr, "\nInternal error: bad witness for k=%d.\n", K); return 2; }
        print_upto(best.nv);                           // 見つけた範囲はすぐ出力する
        if (printed >= NMAX) break;                    // 必要な範囲は出力し終えた（これ以上探さない）
        // 事実 (4): t = L+1, L+2, ... の順に調べる
        while (best.nv < U && best.nv < MAXV) {
            n = best.nv + 1;
            deltaT = n - 1 - Nprev;
            const int f = search(n, P);
            if (f < 0) return 2;
            if (f == 0) break;
            Graph g; g.nv = n;
            for (int i = 0; i < n; i++) g.adj[i] = foundAdj[i];
            best = g;
            while (best.nv < U && extend_good(best)) {}
            if (has_k4(best) || tau(best) > K) { std::fprintf(stderr, "\nInternal error: bad witness for k=%d.\n", K); return 2; }
            print_upto(best.nv);
            if (printed >= NMAX) break;                // 必要な範囲は出力し終えた
        }
        if (printed >= NMAX) break;
        if (has_k4(best) || tau(best) > K) {           // 事実 (11): 素朴な検査
            std::fprintf(stderr, "\nInternal error: bad witness for k=%d.\n", K);
            return 2;
        }
        if (best.nv == MAXV && best.nv < U) {           // これ以上は調べられない
            std::fprintf(stderr, "\nReached the vertex limit %d.\n", MAXV);
            return 2;
        }
        N.push_back(best.nv);                          // N_K が確定（事実 (4)）
        W.push_back(best);
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0) {
        std::perror("write standard output");
        return 1;
    }
    return 0;
}
