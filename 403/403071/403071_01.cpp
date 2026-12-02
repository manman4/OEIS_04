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
 *  (2) 下界: k 良いグラフ G1 と (k-a)... 一般に a 良い G1 と b 良い G2 の互いに素な和は (a+b) 良い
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
 *  (9) 最小次数による枝刈り: 目標 t の探索で、最後の t 頂点のグラフの最小次数は δ_t = t - 1 - N_{k-1} 以上
 *      （事実 (3)）。親は最小次数の頂点を除いたもので、頂点を 1 個除くと最小次数は高々 1 減るので、途中の
 *      m 頂点のグラフの最小次数は δ_t - (t-m) 以上。これに満たないグラフや、足す頂点の次数（= 子の最小次数）が
 *      これに満たない子は除く。最後の段では同型判定をせず、見つかった時点で（全プロセスとも）打ち切る。
 *  (10) 並列化: 第 min(10, t-2) 段のグラフを DFS の順に番号付けし、番号 mod P で P 個のプロセスに分担する
 *      （fork）。それより上の段の動作は打ち切り以外どのプロセスでも同じなので、番号付けは共通。
 *  (11) 証拠のグラフ: 各 k について k 良い N_k 頂点のグラフ W(k) を保存する（(2) の和か、探索で見つけたもの）。
 *      W(k) は、生成とは別の素朴な判定（K_4 の有無、三角形を含まない最大集合の分枝限定）で毎回確かめる。
 *  (12) 下界を上げる工夫: 証拠のグラフに、事実 (7) の条件を満たす近傍をもつ頂点を足せる限り足す（近傍を全探索）。
 *      また、巡回グラフで k 良いものを頂点数の小さい順に探す。どちらも下界を上げるだけで、結果は素朴な検査で確かめる。
 *
 * 検証: n <= 10 を、nauty-geng -k で K_4 を含まないグラフを全生成し、τ を全探索した結果と照合した。
 *       各 k の証拠のグラフ（下界）は、毎回、生成とは別の素朴な判定で K_4 を含まず τ <= k であることを確かめる。
 *       n = 1..17: 1, 2, 2, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8, 8（N_6 = 12、N_7 = 14）。
 *       時間の目安: 2 プロセスで n <= 17 が約 2.5 分（ほとんどは N_7 = 14 の確定、つまり t = 15 の探索）。
 *
 * コンパイル（nauty のライブラリが必要。Debian/Ubuntu は libnauty-dev、macOS は brew install nauty）:
 *   g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Werror 403071_01.cpp -o 403071_01 -lnauty
 *   （ヘッダやライブラリの場所が標準でなければ -I/-L を足す。例: -I$(brew --prefix)/include -L$(brew --prefix)/lib）
 * 実行: ./403071_01 [NMAX [PROCS]]   （NMAX の既定値 20、1 <= NMAX <= 32。PROCS の既定値は CPU 数）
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

int n;                                                 // 目標の頂点数 t
int K;                                                 // τ の上限 k
int Nprev;                                             // N_{k-1}
int deltaT;                                            // 事実 (9): δ_t = t - 1 - N_{k-1}
bool stopAll = false;                                  // 見つかったら全体を打ち切る
uint32_t foundAdj[MAXV];                               // 見つけたグラフ
int mwords;                                            // nauty の 1 行の語数
int splitLevel = -1, nworkers = 1, workerId = 0;       // 事実 (10) の並列化
long long splitCounter = 0;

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
    const uint32_t all = (m == 32) ? ~0u : ((1u << m) - 1);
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
            const uint32_t C = g.adj[a] & g.adj[b] & ~((2u << b) - 1);   // a, b と隣接する b より大きい点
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
Graph disjoint_union(const Graph &g1, const Graph &g2) {
    Graph g; g.nv = g1.nv + g2.nv;
    for (int i = 0; i < g1.nv; i++) g.adj[i] = g1.adj[i];
    for (int i = 0; i < g2.nv; i++) g.adj[g1.nv + i] = g2.adj[i] << g1.nv;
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
    const uint32_t all = (g.nv == 32) ? ~0u : ((1u << g.nv) - 1);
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

// t 頂点の k 良いグラフがあるか（1: ある（foundAdj に記録）、0: ない、-1: エラー）。P はプロセス数
int search(int T, int P) {
    (void)T;
    stopAll = false;
    const uint32_t adj1[MAXV] = {0};
    if (P <= 1 || n < 12) {
        splitLevel = -1;
        gen(1, adj1);
        return stopAll ? 1 : 0;
    }
    // 事実 (10): 第 splitLevel 段の頂点を DFS の順に番号付けし、番号 mod P で P 個のプロセスに分ける
    splitLevel = std::min(10, n - 2);
    std::vector<int> fds;
    std::vector<pid_t> pids;
    std::fflush(stdout);
    for (int w = 0; w < P; w++) {
        int fd[2];
        if (pipe(fd) != 0) { std::perror("pipe"); return -1; }
        const pid_t pid = fork();
        if (pid < 0) { std::perror("fork"); return -1; }
        if (pid == 0) {
            close(fd[0]);
            nworkers = P; workerId = w; splitCounter = 0;
            gen(1, adj1);
            int msg[MAXV + 2] = {0};
            msg[0] = stopAll ? 1 : 0;
            msg[1] = 0;
            for (int i = 0; i < n; i++) msg[2 + i] = static_cast<int>(foundAdj[i]);
            const bool ok = write(fd[1], msg, sizeof msg) == static_cast<ssize_t>(sizeof msg);
            close(fd[1]);
            _exit(ok ? 0 : 1);
        }
        close(fd[1]);
        fds.push_back(fd[0]);
        pids.push_back(pid);
    }
    // 終わった順に結果を受け取り、見つかったら残りのプロセスを止める
    int found = 0, remaining = P;
    std::vector<char> done(P, 0);
    while (remaining > 0 && !found) {
        std::vector<pollfd> pf;
        std::vector<int> who;
        for (int w = 0; w < P; w++) if (!done[w]) { pf.push_back(pollfd{fds[w], POLLIN, 0}); who.push_back(w); }
        if (poll(pf.data(), pf.size(), -1) < 0) { if (errno == EINTR) continue; std::perror("poll"); return -1; }
        for (size_t i = 0; i < pf.size(); i++) {
            if (!(pf[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
            const int w = who[i];
            int msg[MAXV + 2] = {0};
            ssize_t got = 0;                           // パイプは分割して届くことがあるので全部読む
            while (got < static_cast<ssize_t>(sizeof msg)) {
                const ssize_t t = read(fds[w], reinterpret_cast<char *>(msg) + got, sizeof msg - got);
                if (t <= 0) break;
                got += t;
            }
            const bool ok = got == static_cast<ssize_t>(sizeof msg);
            const int v = msg[0];
            close(fds[w]);
            done[w] = 1; remaining--;
            int status = 0;
            if (waitpid(pids[w], &status, 0) != pids[w] || !ok || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
                std::fprintf(stderr, "\nWorker process failed at n=%d.\n", n);
                return -1;
            }
            if (v == 1 && !found) {
                found = 1;
                for (int i = 0; i < n; i++) foundAdj[i] = static_cast<uint32_t>(msg[2 + i]);
            }
        }
    }
    for (int w = 0; w < P; w++) {
        if (done[w]) continue;
        kill(pids[w], SIGKILL);                        // 見つかったので残りは不要
        close(fds[w]);
        int status = 0;
        waitpid(pids[w], &status, 0);
    }
    return found;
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
    int NMAX = 20;
    const long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int P = (ncpu >= 1 && ncpu <= 256) ? static_cast<int>(ncpu) : 1;
    if (argc == 2 && (!std::strcmp(argv[1], "--help") || !std::strcmp(argv[1], "-h"))) {
        std::printf("Usage: %s [NMAX [PROCS]] (1 <= NMAX <= %d, default 20; 1 <= PROCS <= 256, default: number of CPUs)\n", argv[0], MAXV);
        return 0;
    }
    if (argc > 3 || (argc >= 2 && !parse_limit(argv[1], 1, MAXV, &NMAX)) || (argc == 3 && !parse_limit(argv[2], 1, 256, &P))) {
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
        Graph best = disjoint_union(W[K - 1], Graph{1, {0}});
        for (int a2 = 1; a2 < K; a2++) {
            const Graph g = disjoint_union(W[a2], W[K - a2]);
            if (g.nv > best.nv) best = g;
        }
        if (best.nv > MAXV) { std::fprintf(stderr, "\nToo many vertices.\n"); return 2; }
        const int U = N[K - 1] + K + 1;                // 事実 (3)
        Nprev = N[K - 1];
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
