/*
 * Erdős Problem #1182  (A403238)
 * a(n) = F(n) = 辺数が m 以下の n 頂点の連結グラフ G がすべて R(K3, G) = 2n - 1 を満たすような最大の整数 m（n >= 3）。
 * n = 3..N を計算し、"2, 5, 7, 8, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * 経過はオプション -v のときだけ標準エラーに書く。G の列挙には nauty の geng を使う（パイプで読む）。
 *
 * 記号: N = 2n - 1。G が「良い」とは R(K3, G) = 2n - 1 のこと。H^c は H の補グラフ。
 * 使う事実（どれも証明つき、結果を変えない）:
 *  (1) n 頂点の連結グラフ G について R(K3, G) >= 2n - 1（K_{n-1,n-1} は三角形なしで、その補グラフ 2K_{n-1} は
 *      G を含まない）。よって G が良い ⇔「N 頂点の三角形なしグラフ H で H^c が G を含まないもの」が存在しない。
 *  (2) 厳密判定: H は極大三角形なしとしてよく、極大三角形なしの Ramsey グラフ（H^c ⊉ G）は 1 頂点少ないものから
 *      「頂点 v を加え、v の近傍 S の内部の辺を除く」操作で全部得られる（Brandt–Brinkmann–Harmuth の mtf の考え方。
 *      証明は MtfSearch の前のコメント）。N 頂点のものが見つかれば G は悪い（その H が証拠）、なければ良い。
 *  (3) 悪いことの証拠: 三角形なしの H（N 頂点）で H^c に G が埋め込めないもの（α(H) < ω(G) ならクリーク数だけで判定）。
 *      ランダムな極大三角形なしグラフ、三角形なし巡回グラフの N 頂点の誘導部分グラフ、17 頂点の (3,6)-Ramsey グラフ、
 *      (2) で見つかった Ramsey グラフを蓄える。どの証拠も三角形なし・独立数を実行時に計算して使う。
 *  (4) 良いグラフの部分グラフは良い（G ⊆ G' なら R(K3, G) <= R(K3, G')）。そこで良いと厳密に確かめたグラフ M
 *      （Brandt–Brinkmann–Harmuth の MAXGRAPH）を蓄え、G が M の全域部分グラフ（同型を除く）なら良いとする。
 *      M が足りないときは、G に辺を加えて (3) で棄却されない密なグラフ M を作り、(2) で M を厳密に判定する
 *      （密なほど判定が軽い）。M が悪ければその証拠を蓄えてやり直し、最後は G 自身を判定する。
 *  (5) Q(e) =「e 辺の連結グラフはすべて良い」は e について単調: e' < e 辺の連結グラフは、辺を加えて e 辺の連結グラフに
 *      でき、(4) で良い。n >= 3 では K_n が悪い（R(K3, K_n) > 2n - 1）ので F(n) = max{e : Q(e)} は定まる。
 *      Q(e) が真で Q(e+1) が偽なら F(n) = e。Q(e+1) が偽であることは悪いグラフを 1 個見つければよく、Q(e) が真で
 *      あることは e 辺の連結グラフをすべて (3)(4)(2) で調べて確かめる。
 *  (6) 木は良い（Chvátal 1977: どの木 T（t 頂点）についても R(T, K_m) = (t-1)(m-1) + 1、m = 3 で 2t - 1）。
 *      よって Q(n-1) は真で、n-1 辺の段は調べない。
 *  (7) 探索の出発点: Brandt–Brinkmann–Harmuth (1998) 表 2 の f(K3, n)（n = 3..12）の値 + 1 から調べる。
 *      出発点は調べる順序を決めるだけで、結果は (5) の判定だけで決まる。
 *
 * 検証: n = 3..9: 2, 5, 7, 8, 11, 11, 16（Brandt–Brinkmann–Harmuth (1998) の表 2 の f(K3, n) と一致。
 *       n = 3..6 は Burr–Erdős–Faudree–Rousseau–Schelp (1980) の値とも一致）。
 *       時間の目安（1 コア）: n <= 8 は約 5 秒、n <= 9 は約 3 分（調べる段のグラフ数が n ごとに数十倍に増える）。
 *       論文の表 2 では F(10..12) = 18, 23, 23。
 *
 * コンパイル（nauty が必要。mac は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403238_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403238_01
 *   Linux: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403238_01.cpp -o 403238_01 -lnauty
 * 実行:       ./403238_01 [-v] [N]   （既定値 8、3 <= N <= 12。-v で経過を標準エラーに書く）
 *             geng のコマンド名は環境変数 GENG で指定できる（既定値 geng。Debian/Ubuntu では nauty-geng）。
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

#include <sys/wait.h>

namespace {

constexpr int NMAX = 12;
bool verbose = false;            // -v のときだけ経過を標準エラーに書く
constexpr int VMAX = 2 * NMAX - 1;

inline uint32_t vb(int i) { return 1u << i; }
inline uint32_t low(int n) { return n >= 32 ? ~0u : vb(n) - 1u; }

double elapsed(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

// ---------------- 小道具 ----------------
bool triangle_free(int n, const uint32_t *a) {
    for (int i = 0; i < n; i++)
        for (uint32_t X = a[i] & ~low(i + 1); X; X &= X - 1)
            if (a[i] & a[__builtin_ctz(X)]) return false;
    return true;
}
int max_clique_rec(const uint32_t *a, uint32_t P, int size, int best) {
    if (!P) return size > best ? size : best;
    if (size + __builtin_popcount(P) <= best) return best;
    while (P) {
        if (size + __builtin_popcount(P) <= best) return best;
        const int v = __builtin_ctz(P);
        best = max_clique_rec(a, P & a[v], size + 1, best);
        P &= ~vb(v);
    }
    return best;
}
int clique_number(int n, const uint32_t *a) { return max_clique_rec(a, low(n), 0, 0); }
int independence_number(int n, const uint32_t *a) {
    uint32_t c[32];
    for (int i = 0; i < n; i++) c[i] = ~a[i] & low(n) & ~vb(i);
    return clique_number(n, c);
}

// G（gn 頂点）を T（m 頂点）に埋め込む。root >= 0 なら G のある頂点を T の root に写すものだけ
struct Embedder {
    int gn = 0;
    uint32_t G[32] = {0};
    int gdeg[32] = {0};
    int m = 0;
    const uint32_t *T = nullptr;
    int img[32] = {0};
    uint32_t used = 0;
    int ord[32] = {0};
    void set_graph(int n, const uint32_t *a) {
        gn = n;
        for (int i = 0; i < n; i++) { G[i] = a[i]; gdeg[i] = __builtin_popcount(a[i]); }
    }
    void make_order(int first) {
        bool in[32] = {false};
        int c = 0;
        ord[c++] = first; in[first] = true;
        while (c < gn) {
            int b = -1, bs = -1;
            for (int i = 0; i < gn; i++) if (!in[i]) {
                int con = 0;
                for (int j = 0; j < c; j++) if ((G[i] >> ord[j]) & 1u) con++;
                const int sc = con * 100 + gdeg[i];
                if (sc > bs) { bs = sc; b = i; }
            }
            ord[c++] = b; in[b] = true;
        }
    }
    bool rec(int k) {
        if (k == gn) return true;
        const int v = ord[k];
        uint32_t cand = low(m) & ~used;
        for (int j = 0; j < k; j++) { const int u = ord[j]; if ((G[v] >> u) & 1u) cand &= T[img[u]]; }
        for (; cand; cand &= cand - 1) {
            const int x = __builtin_ctz(cand);
            if (__builtin_popcount(T[x]) < gdeg[v]) continue;
            img[v] = x; used |= vb(x);
            if (rec(k + 1)) return true;
            used &= ~vb(x);
        }
        return false;
    }
    bool embeds(int m0, const uint32_t *T0, int root) {
        m = m0; T = T0;
        if (root < 0) {
            int first = 0;
            for (int i = 1; i < gn; i++) if (gdeg[i] > gdeg[first]) first = i;
            make_order(first);
            used = 0;
            return rec(0);
        }
        for (int g0 = 0; g0 < gn; g0++) {
            if (__builtin_popcount(T[root]) < gdeg[g0]) continue;
            make_order(g0);
            used = vb(root); img[g0] = root;
            if (rec(1)) return true;
        }
        return false;
    }
};

// ---------------- nauty の標準形 ----------------
typedef std::array<uint64_t, 5> Key;       // 23 頂点まで（253 bit）
struct KeyHash {
    size_t operator()(const Key &k) const {
        uint64_t h = 0;
        for (uint64_t x : k) h = (h ^ x) * 0x9E3779B97F4A7C15ULL;
        return static_cast<size_t>(h ^ (h >> 29));
    }
};
Key pack(int n, const uint32_t *a) {
    Key k{};
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, b++)
            if ((a[i] >> j) & 1u) k[static_cast<size_t>(b >> 6)] |= 1ULL << (b & 63);
    return k;
}
Key canonical(int n, const uint32_t *a) {
    const int m = SETWORDSNEEDED(VMAX);
    graph g[VMAX * SETWORDSNEEDED(VMAX)], cg[VMAX * SETWORDSNEEDED(VMAX)];
    int lab[VMAX], ptn[VMAX], orbits[VMAX];
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    statsblk stats;
    EMPTYGRAPH(g, m, n);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((a[i] >> j) & 1u) ADDONEEDGE(g, i, j, m);
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty canonical labelling failed");
    uint32_t c[32];
    for (int i = 0; i < n; i++) {
        c[i] = 0;
        for (int j = 0; j < n; j++) if (ISELEMENT(GRAPHROW(cg, i, m), j)) c[i] |= vb(j);
    }
    return pack(n, c);
}

// ---------------- 事実 (2): G の極大三角形なし Ramsey グラフの生成（Brandt–Brinkmann–Harmuth の mtf の考え方） ----------------
// m+1 頂点の極大三角形なしグラフ F と頂点 v について、F - v に v の近傍 S の内部の辺を足して極大にしたものを F0 とする
// （F - v で共通の隣接点を失う非隣接の組は、v が唯一の共通隣接点だった組なので S の内部にある。S の内部に辺を足しても
// ほかの組の共通隣接点は失われないので、足す辺はすべて S の内部）。F0 は m 頂点の極大三角形なしグラフで、
// F = (F0 から S の内部の辺を除く) + v（v は S に隣接）。逆にこの形の F が極大三角形なしである条件は
//   (a) S の外の点はどれも S に隣接点をもつ（v との共通隣接点）
//   (b) S の点 x と S の外の点 y が非隣接なら、S の外に共通の隣接点がある（S の内部の辺は除かれている）
// （S の外どうしの組は F0 での共通隣接点が残る。S の内部の組は v が共通隣接点。三角形は S の内部の辺がないので生じない）。
// F0 ⊇ F - v なので F0^c ⊆ F^c。よって F が Ramsey グラフ（F^c ⊉ G）なら F0 も Ramsey グラフで、
// m 頂点の Ramsey グラフ（極大三角形なし）の一覧から m+1 頂点のものが全部得られる。同型なものは nauty の標準形でまとめる。
// N 頂点に 1 個も残らなければ G は良い（極大でない Ramsey グラフも、辺を足して極大にすれば補グラフが小さくなり Ramsey グラフ）。
// この生成で G の判定を外すと、極大三角形なしグラフの個数 1, 1, 2, 3, 4, 6, 10, 16, 31, 61, 147, 392, 1274, 5036, 25617
// （2..16 頂点、A216783）がすべて一致することを確かめた。
struct MtfSearch {
    // 深さ優先で調べる（悪い G の証拠を早く見つけるため）。同型なものはレベルごとに 1 度だけ調べるので、
    // 見つからずに終われば幅優先と同じくすべてを調べたことになる。
    Embedder E;
    int N = 0;
    std::vector<std::unordered_set<Key, KeyHash>> seen;   // レベルごと（調べた子。G を含むものも含む）
    bool hit = false;
    uint32_t found[32] = {0};
    void kids(const uint32_t *A, int m, int i, uint32_t S, std::vector<uint32_t> &out) {
        if (i == m) {
            const uint32_t O = low(m) & ~S;
            for (uint32_t X = O; X; X &= X - 1) if (!(A[__builtin_ctz(X)] & S)) return;            // (a)
            for (uint32_t X = S; X; X &= X - 1) {                                                  // (b)
                const int x = __builtin_ctz(X);
                for (uint32_t Y = O & ~A[x]; Y; Y &= Y - 1) if (!(A[x] & A[__builtin_ctz(Y)] & O)) return;
            }
            out.push_back(S);
            return;
        }
        kids(A, m, i + 1, S | vb(i), out);
        kids(A, m, i + 1, S, out);
    }
    void explore(const uint32_t *A, int m) {
        if (hit) return;
        if (m == N) { hit = true; for (int i = 0; i < N; i++) found[i] = A[i]; return; }
        std::vector<uint32_t> sets;
        kids(A, m, 0, 0, sets);
        for (uint32_t S : sets) {
            uint32_t B[32];
            for (int x = 0; x < m; x++) { B[x] = A[x]; if ((S >> x) & 1u) B[x] &= ~S; }
            for (uint32_t X = S; X; X &= X - 1) B[__builtin_ctz(X)] |= vb(m);
            B[m] = S;
            const Key k = canonical(m + 1, B);
            if (!seen[static_cast<size_t>(m + 1)].insert(k).second) continue;
            uint32_t T[32];
            for (int x = 0; x <= m; x++) T[x] = ~B[x] & low(m + 1) & ~vb(x);
            if (E.embeds(m + 1, T, -1)) continue;           // 除いた辺が補グラフに入るので、v を使わない埋め込みもありうる
            explore(B, m + 1);
            if (hit) return;
        }
    }
    bool good(int n, const uint32_t *g, std::vector<uint32_t> &witness) {
        E.set_graph(n, g);
        N = 2 * n - 1;
        seen.assign(static_cast<size_t>(N + 1), std::unordered_set<Key, KeyHash>());
        hit = false;
        uint32_t a0[1] = {0};
        explore(a0, 1);
        seen.clear();
        if (!hit) return true;
        witness.assign(found, found + N);
        return false;
    }
};

// ---------------- 証拠の蓄え（事実 (3)） ----------------
struct Witness { std::vector<uint32_t> co; int alpha; };
struct Library {
    int N = 0;
    std::vector<Witness> W;
    std::unordered_set<Key, KeyHash> seen;
    void add(const std::vector<uint32_t> &H) {
        // 極大にする（三角形を作らない辺を足す。補グラフは小さくなるので証拠として強くなる）
        std::vector<uint32_t> a = H;
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if (!((a[static_cast<size_t>(i)] >> j) & 1u) && !(a[static_cast<size_t>(i)] & a[static_cast<size_t>(j)])) {
                    a[static_cast<size_t>(i)] |= vb(j); a[static_cast<size_t>(j)] |= vb(i);
                }
        if (!triangle_free(N, a.data())) throw std::runtime_error("internal error: witness has a triangle");
        const Key k = canonical(N, a.data());
        if (!seen.insert(k).second) return;
        Witness w;
        w.alpha = independence_number(N, a.data());
        w.co.resize(static_cast<size_t>(N));
        for (int i = 0; i < N; i++) w.co[static_cast<size_t>(i)] = ~a[static_cast<size_t>(i)] & low(N) & ~vb(i);
        W.insert(W.begin(), w);                                  // 新しい証拠を先頭に
    }
    void init(int n, unsigned seed, int tries) {
        N = 2 * n - 1;
        std::mt19937 rng(seed);
        std::vector<std::pair<int, int>> edges;
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) edges.push_back({i, j});
        for (int t = 0; t < tries; t++) {
            std::shuffle(edges.begin(), edges.end(), rng);
            std::vector<uint32_t> a(static_cast<size_t>(N), 0);
            for (auto [i, j] : edges)
                if (!(a[static_cast<size_t>(i)] & a[static_cast<size_t>(j)])) { a[static_cast<size_t>(i)] |= vb(j); a[static_cast<size_t>(j)] |= vb(i); }
            if (independence_number(N, a.data()) <= n - 1) add(a);   // 独立数 >= n なら H^c ⊇ K_n で証拠にならない
        }
        // 既知の Ramsey 型の反例: m 頂点（N <= m <= N+8, m <= 31）の三角形なし巡回グラフの最初の N 頂点
        // （誘導部分グラフなので三角形なしで、独立数は巡回グラフ以下）。独立数の小さいものが K_k を含む G をまとめて棄却する
        for (int m = N; m <= N + 8 && m <= 31; m++) {
            const int half = m / 2;
            for (uint32_t Sd = 1; Sd < vb(half); Sd++) {
                std::vector<uint32_t> c(static_cast<size_t>(m), 0);
                for (int i = 0; i < m; i++)
                    for (int d = 1; d <= half; d++)
                        if ((Sd >> (d - 1)) & 1u) { const int j = (i + d) % m; c[static_cast<size_t>(i)] |= vb(j); c[static_cast<size_t>(j)] |= vb(i); }
                if (!triangle_free(m, c.data())) continue;
                std::vector<uint32_t> a(static_cast<size_t>(N));
                for (int i = 0; i < N; i++) a[static_cast<size_t>(i)] = c[static_cast<size_t>(i)] & low(N);
                if (independence_number(N, a.data()) <= n - 1) add(a);
            }
        }
        // 17 頂点の (3,6)-Ramsey グラフ（三角形なし・独立数 5。R(3,6) = 18 の下界を与える 7 個の 1 つ）。
        // 巡回グラフでは 17 頂点で独立数 6 までしか得られないので明示する。三角形なし・独立数は add と下で確かめる
        static const uint32_t R36[17] = {30, 24673, 84993, 98945, 45313, 71938, 71170, 15368, 17968, 10568,
                                         33220, 33444, 16624, 66194, 37126, 19480, 8300};
        for (int m0 = N; m0 <= 17; m0++) {
            if (m0 != 17) continue;
            std::vector<uint32_t> a(static_cast<size_t>(N));
            for (int i = 0; i < N; i++) a[static_cast<size_t>(i)] = R36[i] & low(N);
            bool sym = true;
            for (int i = 0; i < 17; i++) for (int j = 0; j < 17; j++) if (((R36[i] >> j) & 1u) != ((R36[j] >> i) & 1u)) sym = false;
            if (!sym || independence_number(N, a.data()) > 5) throw std::runtime_error("internal error: (3,6)-graph check failed");
            add(a);
        }
        std::stable_sort(W.begin(), W.end(), [](const Witness &x, const Witness &y) { return x.alpha < y.alpha; });
        if (verbose) std::fprintf(stderr, "[n=%d: library %zu witnesses, smallest independence number %d]\n", n, W.size(), W.empty() ? -1 : W[0].alpha);
    }
};

// ---------------- geng ----------------
std::string geng_name() {
    const char *e = std::getenv("GENG");
    std::string s = (e && *e) ? e : "geng";
    for (char ch : s) if (ch == '\'' || ch == '\n') throw std::runtime_error("GENG must not contain quotes or newlines");
    return s;
}
bool parse_graph6(const char *s, int want, uint32_t *a) {
    size_t len = std::strlen(s);
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r')) len--;
    if (len < 1) return false;
    const int n = s[0] - 63;
    if (n != want) return false;
    const size_t bits = static_cast<size_t>(n) * static_cast<size_t>(n - 1) / 2;
    if (len != 1 + (bits + 5) / 6) return false;
    for (size_t i = 1; i < len; i++) if (s[i] < 63 || s[i] > 126) return false;
    for (int i = 0; i < n; i++) a[i] = 0;
    size_t k = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, k++)
            if (((s[1 + k / 6] - 63) >> (5 - static_cast<int>(k % 6))) & 1) { a[i] |= vb(j); a[j] |= vb(i); }
    return true;
}

// (3) の証拠で悪いと分かるか
bool refuted(int n, const uint32_t *g, Library &lib, Embedder &E) {
    E.set_graph(n, g);
    const int w = clique_number(n, g);
    for (size_t t = 0; t < lib.W.size(); t++) {
        const Witness &h = lib.W[t];
        if (h.alpha < w || !E.embeds(lib.N, h.co.data(), -1)) {
            if (t > 0) std::rotate(lib.W.begin(), lib.W.begin() + static_cast<long>(t), lib.W.begin() + static_cast<long>(t) + 1);
            return true;
        }
    }
    return false;
}

// (2) の厳密判定。悪ければ証拠を確かめて蓄える
bool exact_good(int n, const uint32_t *g, Library &lib, MtfSearch &MS, Embedder &E, unsigned long long &exact) {
    exact++;
    std::vector<uint32_t> wit;
    if (MS.good(n, g, wit)) return true;
    uint32_t co[32];
    for (int i = 0; i < lib.N; i++) co[i] = ~wit[static_cast<size_t>(i)] & low(lib.N) & ~vb(i);
    E.set_graph(n, g);
    if (!triangle_free(lib.N, wit.data()) || E.embeds(lib.N, co, -1))
        throw std::runtime_error("internal error: Ramsey witness check failed");
    lib.add(wit);
    return false;
}

// (4) 良いと確かめたグラフの蓄え
struct GoodList {
    std::vector<std::vector<uint32_t>> M;
    bool covers(int n, const uint32_t *g, Embedder &E) {
        E.set_graph(n, g);
        for (size_t t = 0; t < M.size(); t++)
            if (E.embeds(n, M[t].data(), -1)) {                 // G を M の全域部分グラフとして埋め込む
                if (t > 0) std::rotate(M.begin(), M.begin() + static_cast<long>(t), M.begin() + static_cast<long>(t) + 1);
                return true;
            }
        return false;
    }
};

// G が良いことを (4)(2) で確かめる。悪ければ false
bool prove_good(int n, const uint32_t *g, Library &lib, MtfSearch &MS, GoodList &GL, std::mt19937 &rng,
                unsigned long long &exact) {
    Embedder E;
    if (refuted(n, g, lib, E)) return false;
    if (GL.covers(n, g, E)) return true;
    std::vector<std::pair<int, int>> nonedges;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!((g[i] >> j) & 1u)) nonedges.push_back({i, j});
    for (;;) {
        // 辺を加えて (3) で棄却されない密なグラフ M を作る
        uint32_t M[32];
        for (int i = 0; i < n; i++) M[i] = g[i];
        std::shuffle(nonedges.begin(), nonedges.end(), rng);
        for (auto [i, j] : nonedges) {
            M[i] |= vb(j); M[j] |= vb(i);
            if (refuted(n, M, lib, E)) { M[i] &= ~vb(j); M[j] &= ~vb(i); }
        }
        if (exact_good(n, M, lib, MS, E, exact)) {
            GL.M.insert(GL.M.begin(), std::vector<uint32_t>(M, M + n));
            return true;
        }
        // M は悪かった（証拠が蓄えに加わり、次は別の M になる）。M = G なら G は悪い
        bool same = true;
        for (int i = 0; i < n; i++) if (M[i] != g[i]) same = false;
        if (same) return false;
        if (refuted(n, g, lib, E)) return false;
    }
}

// e 辺の連結グラフがすべて良いか（Q(e)）。悪いものが見つかればそこで打ち切って false
bool level_all_good(const std::string &geng, int n, int e, Library &lib, MtfSearch &MS, GoodList &GL, std::mt19937 &rng,
                    unsigned long long &graphs, unsigned long long &exact, std::string &badg6) {
    char cmd[512];
    std::snprintf(cmd, sizeof cmd, "'%s' -cq %d %d:%d", geng.c_str(), n, e, e);
    FILE *fp = popen(cmd, "r");
    if (!fp) throw std::runtime_error("popen failed");
    char line[128];
    uint32_t g[32];
    bool bad = false;
    while (std::fgets(line, sizeof line, fp)) {
        if (!parse_graph6(line, n, g)) { pclose(fp); throw std::runtime_error("bad graph6 line from geng"); }
        graphs++;
        if (!prove_good(n, g, lib, MS, GL, rng, exact)) {
            bad = true;
            badg6 = line;
            while (!badg6.empty() && (badg6.back() == '\n' || badg6.back() == '\r')) badg6.pop_back();
            break;
        }
        if (verbose && graphs % 10000 == 0)
            std::fprintf(stderr, "  [n=%d e=%d: %llu graphs good so far, %llu exact checks, %zu good graphs stored]\n",
                         n, e, graphs, exact, GL.M.size());
    }
    const int st = pclose(fp);
    // 打ち切った場合（悪いものを確かめた後）は geng の終わり方を問わない。段を最後まで読んだ場合は正常終了でなければならない
    const bool ok = bad || (st != -1 && WIFEXITED(st) && WEXITSTATUS(st) == 0);
    if (!ok) throw std::runtime_error("geng failed (set GENG to the geng command)");
    return !bad;
}

bool parse_int(const char *text, int lo, int hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long v = std::strtol(text, &end, 10);
    if (errno == ERANGE || *end || v < lo || v > hi) return false;
    *value = static_cast<int>(v);
    return true;
}

int run(int Nmax) {
    nauty_check(WORDSIZE, SETWORDSNEEDED(VMAX), VMAX, NAUTYVERSIONID);
    const std::string geng = geng_name();
    const auto t0 = std::chrono::steady_clock::now();
    static const int GUESS[NMAX + 1] = {0, 0, 0, 2, 5, 7, 8, 11, 11, 16, 18, 23, 23};   // 事実 (7)
    for (int n = 3; n <= Nmax; n++) {
        Library lib;
        lib.init(n, 12345u + static_cast<unsigned>(n), 20000);
        MtfSearch MS;
        GoodList GL;
        std::mt19937 rng(777u + static_cast<unsigned>(n));
        const int emax = n * (n - 1) / 2, emin = n - 1;
        auto Q = [&](int e) {                                   // 事実 (5)(6)
            if (e <= emin) return true;                         // 木（Chvátal）
            unsigned long long graphs = 0, exact = 0;
            std::string badg6;
            const bool all = level_all_good(geng, n, e, lib, MS, GL, rng, graphs, exact, badg6);
            if (verbose) std::fprintf(stderr, "[n=%d e=%d: %llu graphs read, %llu exact checks, %zu good graphs stored, library %zu, %.1fs]%s%s\n",
                         n, e, graphs, exact, GL.M.size(), lib.W.size(), elapsed(t0), all ? " all good" : " bad: ", all ? "" : badg6.c_str());
            return all;
        };
        const int s0 = std::min(emax, std::max(emin, GUESS[n] + 1));
        int F;
        if (Q(s0)) {
            F = s0;
            while (F < emax && Q(F + 1)) F++;
            if (F == emax) throw std::runtime_error("internal error: K_n reported good");
        } else {
            F = s0 - 1;
            while (!Q(F)) F--;                                 // F = n-1 で必ず真
        }
        if (verbose) std::fprintf(stderr, "[n=%d: F(n) = %d (Brandt-Brinkmann-Harmuth table: %d)]\n", n, F, GUESS[n]);
        if (std::printf(n == 3 ? "%d" : ", %d", F) < 0 || std::fflush(stdout) != 0)
            throw std::runtime_error("write standard output failed");
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int N = 8;
    int i = 1;
    if (i < argc && (!std::strcmp(argv[i], "--help") || !std::strcmp(argv[i], "-h"))) {
        std::printf("Usage: %s [-v] [N] (3 <= N <= %d; default 8; -v: progress on standard error)\n", argv[0], NMAX);
        return 0;
    }
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 3, NMAX, &N))) {
        std::fprintf(stderr, "Usage: %s [-v] [N]; N must be a decimal integer in 3..%d.\n", argv[0], NMAX);
        return 1;
    }
    try {
        return run(N);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
