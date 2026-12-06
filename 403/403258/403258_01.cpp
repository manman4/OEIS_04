/*
 * A403258 (Erdős Problem #159)
 * a(n) = R(C4, K_n) = どの n 点以上のグラフにも 4-閉路 C4 か独立な n 点集合があるような最小の頂点数
 *      = 1 + max{N : C4 を含まず独立数 <= n-1 の N 頂点グラフがある}。
 * n = 1..M（M <= 10）を "1, 4, 7, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * -v のときは経過と各項の根拠を標準エラーに書き、標準出力は 1 行 1 項の "n a(n)"（b-file 形式）にする
 * （2>&1 でまとめて見ても行が混ざらない）。
 *
 * 言葉: (C4,K_k;N)-グラフ = C4 を含まず独立数 <= k-1 の N 頂点グラフ。R(C4,K_k) はこれが無くなる最小の N。
 *
 * 使う事実:
 *  (1) R(C4,K_1) = 1 は自明。
 *  (2) 頂点追加（k <= 6）: (C4,K_k)-グラフは誘導部分グラフで閉じているので、頂点を 1 個ずつ加えて全部作れる。
 *      新しい頂点 x の近傍 S の条件は、(i) どの既存の頂点も S に 2 個以上の隣接点を持たない（C4 なし）、
 *      (ii) x と非隣接な点の集合が独立な k-1 点集合を含まない（独立数）。同型なものは nauty の標準形でまとめる。
 *      R(C4,K_2..K_6) = 4, 7, 10, 14, 18 を得る（約 10 秒）。
 *  (3) 貼り付け（k = 7, 8, 9）: G を (C4,K_k;N)-グラフ、v を最小次数 δ の頂点とする。
 *      (a) G - N[v] は (C4,K_{k-1};N-1-δ)-グラフ（独立集合に v を加えられる）。よって N-1-δ <= R(C4,K_{k-1})-1。
 *      (b) C4 なしなので 2 点の共通の隣接点は 1 個以下。長さ 2 の道を数えて N·δ(δ-1)/2 <= Σ C(d_i,2) <= C(N,2)、
 *          つまり δ(δ-1)+1 <= N（Lange–Livinsky–Radziszowski の Lemma 1）。
 *      (c) N(v) の各点 u の G - N[v] への近傍（錐）C_u は、互いに素（u と u' の共通の隣接点は v だけ）で、
 *          どの点も C_u に 2 個以上の隣接点を持たない。N(v) の中の辺は共通の端点を持たず（マッチング）、
 *          u ~ u' なら C_u と C_u' の間に辺はない。逆に、これらが成り立てば G は C4 を含まない。
 *      (d) N(v) の独立集合 I について α(H - ∪_{u∈I} C_u) <= k-1-|I|（H = G - N[v]）。全頂点の次数 >= δ。
 *      完全な一覧 H ∈ (C4,K_{k-1};N-1-δ) から (c)(d) をすべて満たす貼り付け方を全部探せば、最小次数 δ の
 *      (C4,K_k;N)-グラフが全部得られる。δ は (a)(b) の範囲だけ調べればよい。
 *        R(C4,K_7) <= 22: N = 22 では (b) より δ <= 5、(a) より δ >= 4。H は 17, 16 頂点の (C4,K_6)-グラフ（5, 561 個）
 *                          で、貼り付けは 0 個。21 頂点のものは 3 個できる（下界の証拠）。
 *        R(C4,K_8) <= 26: N = 26 では δ ∈ {4, 5}、H は (C4,K_7;21)（3 個）と (C4,K_7;20)（9463 個、δ = 2..4 の貼り付けで
 *                          作る）で、貼り付けは 0 個。25 頂点の証拠は (C4,K_7;21) に δ = 3 で貼り付けて作る（6 個）。
 *        R(C4,K_9) > 29:   その 6 個に δ = 3 で貼り付けると 29 頂点の (C4,K_9)-グラフができる（41 個）。
 *      個数 (C4,K_7;20) 9463 個、(C4,K_7;21) 3 個は Lange–Livinsky–Radziszowski の表 3, 4 と一致する。
 *      別に確かめたこと: 貼り付けで作った (C4,K_6;10..18) の個数は頂点追加の個数とすべて一致。
 *      (C4,K_8;25) を δ = 3, 4 で全部作ると 36 個（同論文の総数 36 と一致）、その 36 個に δ = 3 で貼り付けた
 *      (C4,K_9;29) は 49 個（同論文の表 7 の δ = 3 の個数 49 と一致）。δ = 4 で (C4,K_9;30) は 0 個。
 *      得られたグラフはすべて C4 なし・独立数・最小次数を計算し直して確かめる。
 *  (4) R(C4,K_9) <= 30、R(C4,K_10) <= 36 は文献の値を使う（(C4,K_7;18)-グラフだけで 2682 万個あり重いため）:
 *        A. Lange, I. Livinsky, S. Radziszowski, Computation of the Ramsey numbers R(C4,K9) and R(C4,K10),
 *        J. Combin. Math. Combin. Comput. 97 (2016), 139-154（arXiv:1310.3017）。
 *      R(C4,K_10) > 35 の証拠は、Z5 の 7 個のブロックからなる 6-正則グラフ（35 頂点・105 辺・三角形 35 個）で、
 *      頂点 (i, x)（i = 0..6, x ∈ Z5）について (i, x) ~ (j, x + g) ⇔ g ∈ D_ij（D_ji = -D_ij）。実行時に確かめる。
 *      R(C4,K_11) は未確定（下界 39 は同論文、現在の範囲は Radziszowski のサーベイ DS1 を参照）なので M <= 10。
 *  参考: R(C4,K_7) = 22 は Jayawardene–Rousseau と Radziszowski–Tse (2002)、R(C4,K_8) = 26 は Radziszowski–Tse (2002)。
 *
 * 結果: n = 1..10: 1, 4, 7, 10, 14, 18, 22, 26, 30, 36
 *       時間の目安（1 コア）: 約 1 分（M <= 5 なら一瞬、M = 6 で約 10 秒）。
 *
 * コンパイル（nauty が必要。mac は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403258_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403258_01
 *   Linux: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403258_01.cpp -o 403258_01 -lnauty
 * 実行:       ./403258_01 [-v] [M]   （既定値 10、1 <= M <= 10）
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

constexpr int MMAX = 10;
constexpr int MAXV = 30;                  // 標準形を作る最大の頂点数
bool verbose = false;

typedef uint64_t u64;
inline u64 B1(int i) { return 1ULL << i; }
inline int pc(u64 x) { return __builtin_popcountll(x); }
inline int lowbit(u64 x) { return __builtin_ctzll(x); }
inline u64 all_bits(int n) { return n >= 64 ? ~0ULL : B1(n) - 1; }

typedef std::array<u64, 7> Key;           // 上三角（30 頂点で 435 bit）
struct KeyHash {
    size_t operator()(const Key &k) const {
        u64 h = 0;
        for (u64 x : k) h = (h ^ x) * 0x9E3779B97F4A7C15ULL;
        return static_cast<size_t>(h ^ (h >> 29));
    }
};
typedef std::unordered_set<Key, KeyHash> KeySet;
typedef std::vector<Key> List;

Key pack(int n, const u64 *a) {
    Key k{};
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, b++)
            if ((a[i] >> j) & 1ULL) k[static_cast<size_t>(b >> 6)] |= 1ULL << (b & 63);
    return k;
}
void unpack(int n, const Key &k, u64 *a) {
    for (int i = 0; i < n; i++) a[i] = 0;
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, b++)
            if ((k[static_cast<size_t>(b >> 6)] >> (b & 63)) & 1ULL) { a[i] |= B1(j); a[j] |= B1(i); }
}
Key canonical(int n, const u64 *a) {
    const int m = SETWORDSNEEDED(MAXV);
    graph g[MAXV * SETWORDSNEEDED(MAXV)], cg[MAXV * SETWORDSNEEDED(MAXV)];
    int lab[MAXV], ptn[MAXV], orbits[MAXV];
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    statsblk stats;
    EMPTYGRAPH(g, m, n);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((a[i] >> j) & 1ULL) ADDONEEDGE(g, i, j, m);
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty canonical labelling failed");
    u64 c[MAXV];
    for (int i = 0; i < n; i++) {
        c[i] = 0;
        for (int j = 0; j < n; j++) if (ISELEMENT(GRAPHROW(cg, i, m), j)) c[i] |= B1(j);
    }
    return pack(n, c);
}

// P の中に独立な r 点集合があるか
bool has_indep(const u64 *A, u64 P, int r) {
    if (r <= 0) return true;
    if (pc(P) < r) return false;
    if (r == 1) return true;
    const int v = lowbit(P);
    const u64 rest = P & (P - 1);
    return has_indep(A, rest & ~A[v], r - 1) || has_indep(A, rest, r);
}
int alpha_rec(const u64 *A, u64 P, int s, int best) {
    if (!P) return s > best ? s : best;
    while (P) {
        if (s + pc(P) <= best) return best;
        const int v = lowbit(P);
        best = alpha_rec(A, P & ~A[v] & ~B1(v), s + 1, best);
        P &= ~B1(v);
    }
    return best;
}
int independence_number(int n, const u64 *A) { return alpha_rec(A, all_bits(n), 0, 0); }
bool simple_graph(int n, const u64 *A) {
    for (int i = 0; i < n; i++) {
        if ((A[i] >> i) & 1ULL || (A[i] & ~all_bits(n))) return false;
        for (int j = 0; j < n; j++) if (((A[i] >> j) & 1ULL) != ((A[j] >> i) & 1ULL)) return false;
    }
    return true;
}
bool c4_free(int n, const u64 *A) {
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (pc(A[i] & A[j]) > 1) return false;
    return true;
}
int min_degree(int n, const u64 *A) {
    int d = n;
    for (int i = 0; i < n; i++) d = std::min(d, pc(A[i]));
    return d;
}
// (C4,K_k;n)-グラフであることを確かめる
void check_graph(int n, const u64 *A, int k) {
    if (!simple_graph(n, A) || !c4_free(n, A) || independence_number(n, A) > k - 1)
        throw std::runtime_error("internal error: a generated graph failed the check");
}

// ---------------- 事実 (2): 頂点追加 ----------------
struct Extender {
    int k = 0, m = 0;
    u64 A[MAXV] = {0};
    KeySet *out = nullptr;
    void dfs(int i, u64 S, u64 O, u64 M) {     // S: 近傍, O: 非隣接, M: S に隣接点を持つ頂点
        if (i == m) {
            u64 G[MAXV];
            for (int x = 0; x < m; x++) G[x] = A[x] | (((S >> x) & 1ULL) ? B1(m) : 0ULL);
            G[m] = S;
            out->insert(canonical(m + 1, G));
            return;
        }
        if (!(A[i] & M)) dfs(i + 1, S | B1(i), O, M | A[i]);
        if (!has_indep(A, O & ~A[i], k - 2)) dfs(i + 1, S, O | B1(i), M);
    }
};
// L[N] = (C4,K_k;N)-グラフの一覧（N = 1..R(C4,K_k)、最後は空）
std::vector<List> extend_all(int k) {
    std::vector<List> L(2);
    u64 a0[1] = {0};
    L[1].push_back(pack(1, a0));
    Extender E;
    E.k = k;
    for (int n = 1; n < MAXV; n++) {
        KeySet nxt;
        E.out = &nxt;
        E.m = n;
        for (const Key &key : L[static_cast<size_t>(n)]) { unpack(n, key, E.A); E.dfs(0, 0, 0, 0); }
        L.emplace_back(nxt.begin(), nxt.end());
        std::sort(L.back().begin(), L.back().end());
        if (verbose) std::fprintf(stderr, "  [(C4,K%d;%d)-graphs by vertex extension: %zu]\n", k, n + 1, L.back().size());
        if (nxt.empty()) return L;
    }
    throw std::runtime_error("internal error: vertex extension limit reached");
}

// ---------------- 事実 (3): 貼り付け ----------------
struct Gluer {
    int k = 0, N = 0, d = 0, h = 0;
    u64 H[MAXV] = {0}, N2[MAXV] = {0}, need = 0, used = 0;
    std::vector<u64> cones, nbr;                 // 錐とその隣接点の和集合
    std::vector<int> ci, mate;                   // N(v) の i 番目の点の錐の番号、マッチングの相手（-1 はなし）
    KeySet *out = nullptr;

    void cone_dfs(int i, u64 C, u64 forb) {
        if (i == h) {
            // u の次数 1 + |C| + (相手) >= d、u を含む独立集合: α(H - C) <= k-2
            if (pc(C) >= d - 2 && !has_indep(H, all_bits(h) & ~C, k - 1)) {
                cones.push_back(C);
                u64 nb = 0;
                for (u64 X = C; X; X &= X - 1) nb |= H[lowbit(X)];
                nbr.push_back(nb);
            }
            return;
        }
        if (!((forb >> i) & 1ULL)) cone_dfs(i + 1, C | B1(i), forb | N2[i]);
        cone_dfs(i + 1, C, forb);
    }
    // t を含む N(v) の独立集合 I ⊆ {0..t} すべてで事実 (3)(d) を確かめる
    bool alpha_ok(int t) const {
        for (int mask = 0; mask < (1 << t); mask++) {
            if (mate[static_cast<size_t>(t)] >= 0 && ((mask >> mate[static_cast<size_t>(t)]) & 1)) continue;
            bool independent = true;
            u64 removed = cones[static_cast<size_t>(ci[static_cast<size_t>(t)])];
            int size = 1;
            for (int s = 0; s < t; s++) {
                if (!((mask >> s) & 1)) continue;
                const int ms = mate[static_cast<size_t>(s)];
                if (ms >= 0 && ms < t && ((mask >> ms) & 1)) { independent = false; break; }
                removed |= cones[static_cast<size_t>(ci[static_cast<size_t>(s)])];
                size++;
            }
            if (independent && has_indep(H, all_bits(h) & ~removed, k - size)) return false;
        }
        return true;
    }
    void emit() {
        if (need & ~used) return;                             // 次数 d-1 の H の点は錐に入る必要がある
        for (int s = 0; s < d; s++)
            if (1 + pc(cones[static_cast<size_t>(ci[static_cast<size_t>(s)])]) + (mate[static_cast<size_t>(s)] >= 0 ? 1 : 0) < d)
                return;
        u64 G[MAXV] = {0};                                    // v = 0, N(v) = 1..d, H = d+1..
        auto add = [&G](int a, int b) { G[a] |= B1(b); G[b] |= B1(a); };
        for (int s = 0; s < d; s++) {
            add(0, 1 + s);
            if (mate[static_cast<size_t>(s)] > s) add(1 + s, 1 + mate[static_cast<size_t>(s)]);
            for (u64 X = cones[static_cast<size_t>(ci[static_cast<size_t>(s)])]; X; X &= X - 1) add(1 + s, 1 + d + lowbit(X));
        }
        for (int x = 0; x < h; x++)
            for (u64 X = H[x]; X; X &= X - 1)
                if (lowbit(X) > x) add(1 + d + x, 1 + d + lowbit(X));
        out->insert(canonical(N, G));
    }
    void search(int t, size_t from) {
        if (t == d) { emit(); return; }
        for (size_t c = from; c < cones.size(); c++) {
            const u64 C = cones[c];
            if (C & used) continue;                           // 錐は互いに素
            ci[static_cast<size_t>(t)] = static_cast<int>(c);
            for (int s = -1; s < t; s++) {                    // s = -1: 今は相手なし、s >= 0: s と隣接
                if (s >= 0) {
                    if (mate[static_cast<size_t>(s)] >= 0 || (nbr[c] & cones[static_cast<size_t>(ci[static_cast<size_t>(s)])])) continue;
                    mate[static_cast<size_t>(s)] = t;
                    mate[static_cast<size_t>(t)] = s;
                } else {
                    mate[static_cast<size_t>(t)] = -1;
                }
                if (alpha_ok(t)) {
                    used |= C;
                    search(t + 1, C ? c + 1 : c);             // 空の錐だけは何度でも使える
                    used &= ~C;
                }
                if (s >= 0) { mate[static_cast<size_t>(s)] = -1; mate[static_cast<size_t>(t)] = -1; }
            }
        }
    }
    void run(const Key &key) {
        h = N - 1 - d;
        unpack(h, key, H);
        need = 0;
        for (int x = 0; x < h; x++) {
            const int dx = pc(H[x]);
            if (dx < d - 1) return;
            if (dx == d - 1) need |= B1(x);
        }
        for (int x = 0; x < h; x++) {
            N2[x] = B1(x);
            for (u64 X = H[x]; X; X &= X - 1) N2[x] |= H[lowbit(X)];
        }
        cones.clear();
        nbr.clear();
        cone_dfs(0, 0, 0);
        ci.assign(static_cast<size_t>(d), 0);
        mate.assign(static_cast<size_t>(d), -1);
        used = 0;
        search(0, 0);
    }
};

// 最小次数 d の (C4,K_k;N)-グラフを Hs（(C4,K_{k-1};N-1-d) の一覧）から全部作る
List glue(int k, int N, int d, const List &Hs) {
    KeySet out;
    Gluer G;
    G.k = k; G.N = N; G.d = d; G.out = &out;
    for (const Key &key : Hs) G.run(key);
    List v(out.begin(), out.end());
    std::sort(v.begin(), v.end());
    for (const Key &key : v) {
        u64 A[MAXV];
        unpack(N, key, A);
        check_graph(N, A, k);
        if (min_degree(N, A) != d) throw std::runtime_error("internal error: wrong minimum degree after gluing");
    }
    if (verbose) std::fprintf(stderr, "  [(C4,K%d;%d)-graphs with minimum degree %d by gluing %zu graphs: %zu]\n", k, N, d, Hs.size(), v.size());
    return v;
}
// (C4,K_k;N)-グラフの一覧（prev[m] = (C4,K_{k-1};m) の完全な一覧, m <= rprev-1）
List glue_all_degrees(int k, int N, const std::vector<List> &prev, int rprev) {
    List all;
    for (int d = 0; d * (d - 1) + 1 <= N; d++) {             // 事実 (3)(b)
        const int h = N - 1 - d;
        if (h > rprev - 1 || h < 1) continue;                 // 事実 (3)(a)
        List v = glue(k, N, d, prev[static_cast<size_t>(h)]);
        all.insert(all.end(), v.begin(), v.end());
    }
    std::sort(all.begin(), all.end());
    all.erase(std::unique(all.begin(), all.end()), all.end());
    return all;
}

// ---------------- 事実 (4): 35 頂点の証拠 ----------------
struct Block { int i, j; std::vector<int> g; };
const Block W35[] = {
    {0, 0, {1, 4}}, {0, 1, {0, 1}}, {0, 2, {0}}, {0, 3, {0}}, {1, 2, {2}}, {1, 4, {0, 2}}, {1, 5, {0}},
    {2, 3, {0}}, {2, 4, {4}}, {2, 5, {3}}, {2, 6, {0}}, {3, 3, {2, 3}}, {3, 5, {2, 4}}, {4, 4, {2, 3}},
    {4, 6, {1}}, {5, 6, {0, 4}}, {6, 6, {1, 4}}};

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

int printed = 0;
void put(int n, int value, const std::string &reason) {
    if (verbose) std::fprintf(stderr, "[n=%d: R(C4,K%d)=%d; %s]\n", n, n, value, reason.c_str());
    const int rc = verbose ? std::printf("%d %d\n", n, value) : std::printf(n == 1 ? "%d" : ", %d", value);
    if (rc < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    printed = n;
}
std::string count_reason(int k, int r, size_t below) {
    return "computed: " + std::to_string(below) + " (C4,K" + std::to_string(k) + ";" + std::to_string(r - 1) +
           ")-graphs, none on " + std::to_string(r) + " vertices";
}

int run(int M) {
    nauty_check(WORDSIZE, SETWORDSNEEDED(MAXV), MAXV, NAUTYVERSIONID);
    const int known[MMAX + 1] = {0, 1, 4, 7, 10, 14, 18, 22, 26, 30, 36};
    int R[MMAX + 1] = {0};
    put(1, 1, "trivial");
    if (M == 1) return 0;

    // k = 2..6: 頂点追加
    std::vector<List> L6;
    for (int k = 2; k <= 6 && k <= M; k++) {
        std::vector<List> L = extend_all(k);
        R[k] = static_cast<int>(L.size()) - 1;
        if (R[k] != known[k]) throw std::runtime_error("internal error: computed value differs from the known value");
        for (size_t n = 1; n < L.size(); n++)
            for (const Key &key : L[n]) { u64 A[MAXV]; unpack(static_cast<int>(n), key, A); check_graph(static_cast<int>(n), A, k); }
        put(k, R[k], count_reason(k, R[k], L[static_cast<size_t>(R[k] - 1)].size()));
        if (k == 6) L6 = L;
    }
    if (M <= 6) return 0;

    // k = 7: 22 頂点は無し、21・20 頂点は全部作る（k = 8 で使う）
    std::vector<List> L7(23);
    for (int N = 22; N >= 20; N--) L7[static_cast<size_t>(N)] = glue_all_degrees(7, N, L6, R[6]);
    if (!L7[22].empty() || L7[21].empty()) throw std::runtime_error("internal error: R(C4,K7) differs from the known value");
    R[7] = 22;
    put(7, R[7], count_reason(7, 22, L7[21].size()) + " (by gluing)");
    if (M == 7) return 0;

    // k = 8: 26 頂点は無し（δ = 4, 5）、25 頂点の証拠は δ = 3
    {
        List a = glue(8, 26, 4, L7[21]), b = glue(8, 26, 5, L7[20]);
        if (!a.empty() || !b.empty()) throw std::runtime_error("internal error: R(C4,K8) differs from the known value");
    }
    List L825 = glue(8, 25, 3, L7[21]);
    if (L825.empty()) throw std::runtime_error("internal error: no witness on 25 vertices");
    R[8] = 26;
    put(8, R[8], "computed: none on 26 vertices (minimum degree 4, 5 by gluing); witness: " + std::to_string(L825.size()) +
                     " (C4,K8;25)-graphs of minimum degree 3");
    if (M == 8) return 0;

    // k = 9: 29 頂点の証拠（δ = 3）、上界は文献
    List L929 = glue(9, 29, 3, L825);
    if (L929.empty()) throw std::runtime_error("internal error: no witness on 29 vertices");
    put(9, 30, "lower bound: " + std::to_string(L929.size()) +
                   " verified (C4,K9;29)-graphs; upper bound: literature (Lange-Livinsky-Radziszowski 2016)");
    if (M == 9) return 0;

    // k = 10: 35 頂点の証拠、上界は文献
    {
        const int n = 35;
        u64 A[64] = {0};
        for (const Block &b : W35)
            for (int g : b.g)
                for (int x = 0; x < 5; x++) {
                    const int u = 5 * b.i + x, w = 5 * b.j + (x + g) % 5;
                    if (u == w) throw std::runtime_error("internal error: loop in the witness");
                    A[u] |= B1(w);
                    A[w] |= B1(u);
                }
        if (!simple_graph(n, A) || !c4_free(n, A) || independence_number(n, A) > 9)
            throw std::runtime_error("internal error: the 35-vertex witness failed the check");
        put(10, 36, "lower bound: verified C4-free 6-regular graph on 35 vertices with independence number 9; "
                    "upper bound: literature (Lange-Livinsky-Radziszowski 2016)");
    }
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int M = MMAX, i = 1;
    if (i < argc && (!std::strcmp(argv[i], "--help") || !std::strcmp(argv[i], "-h"))) {
        std::printf("Usage: %s [-v] [M] (1 <= M <= %d; default %d; -v: reasons on standard error)\n", argv[0], MMAX, MMAX);
        return 0;
    }
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 1, MMAX, &M))) {
        std::fprintf(stderr, "Usage: %s [-v] [M]; M must be a decimal integer in 1..%d.\n", argv[0], MMAX);
        return 1;
    }
    try {
        run(M);
        if (!verbose && (std::printf("\n") < 0 || std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
