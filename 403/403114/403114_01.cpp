/*
 * Erdős Problem #758  (A403114)
 * a(n) = z(n) = n 頂点の単純グラフ G の余彩色数 ζ(G) の最大値。
 *   ζ(G): 頂点を色分けして、どの色の頂点集合も完全グラフか辺のないグラフを誘導するようにするときの最少の色数。
 *   クリークと独立集合をまとめて「同質な集合」と呼ぶ。ζ(G) は V(G) を同質な集合に分ける最少個数。
 * n = 1..N（N <= 28）を計算し、完了時に "1, 1, 2, 2, ..." の形で標準出力へ 1 行で書き出す（ファイルは作らない）。
 * 途中で確定した各項と計算の経過は、標準エラーへ 1 行ずつ書く。
 *
 * 使う事実（どれも証明つき、結果を変えない）。m(k) = min{ j : z(j) >= k } と書く。
 *  (1) 同質な集合 S について ζ(G) <= 1 + ζ(G - S)（S を 1 色にする）。また誘導部分グラフ H について ζ(H) <= ζ(G)
 *      （G の分割を H に制限する）。よって z(n-1) <= z(n) <= z(n-1) + 1。
 *  (2) Ramsey: R(s,s) <= n なら n 頂点のどのグラフも同質な s 点集合を含むので z(n) <= 1 + z(n-s)。
 *      R(2,2) = 2 は自明。R(3,3) <= 6, R(4,4) <= 18 はこのプログラムが確かめる（下の (5) の生成で、
 *      (3,3)-グラフが 6 頂点で、(4,4)-グラフが 18 頂点で 0 個になる）。
 *      ここで (s,s)-グラフとは、K_s も独立な s 点集合も含まないグラフ。
 *  (3) 上界の絞り込み: L = z(n-1) とし、(1)(2) の上界が L+1 のとき、ζ(G) >= L+1 となる n 頂点の G を考える。
 *      同質な集合 S について、(1) から ζ(G - S) >= L、つまり n - |S| >= m(L)。よって G の同質な集合は
 *      高々 smax = n - m(L) 点で、G は (smax+1, smax+1)-グラフ。smax <= 3 なら、G は (5) で生成した
 *      (s,s)-グラフの一覧（s = smax+1）のどれかなので、一覧のすべての ζ を調べれば z(n) が決まる。
 *  (4) n = 20 の絞り込み（smax = 4 の場合の一般形）: n >= R(4,4) なので G は同質な 4 点集合 T を含む。
 *      ζ(G - T) >= L で、G - T の同質な集合は高々 (n-4) - m(L-1) 点。これが 3 以下なら G - T は (4,4)-グラフで、
 *      (5) の (n-4) 頂点の一覧のどれか。さらに、同質な 4 点集合 T, T' が交わらなければ G - T が T' を含んで
 *      矛盾するので、G の同質な 4 点集合はどの 2 つも交わる。同質な 5 点集合はない（smax = 4）。
 *      補グラフをとっても ζ は変わらず、(4,4)-グラフの一覧は補グラフで閉じているので、T はクリークとしてよい。
 *      そこで、一覧の各グラフ H に T = K4 の 4 頂点を 1 個ずつ、近傍を 1 頂点ずつ決めながら加え、
 *      決まった頂点だけからなる同質な 5 点集合ができたら、または交わらない同質な 4 点集合の組ができたら
 *      枝を切る。最後まで残ったグラフは ζ を厳密に計算して確かめる。n = 20 では何も残らない（z(20) = 6）。
 *  (5) (s,s)-グラフ（s = 3, 4）の一覧は、頂点を 1 個ずつ加えて作る。(s,s)-グラフの誘導部分グラフは
 *      (s,s)-グラフなので、n 頂点の一覧は (n-1) 頂点の一覧の各グラフに新しい頂点 v を加えて得られる。
 *      v の近傍 N は、N が K_{s-1} を含まず、N の補集合が独立な (s-1) 点集合を含まないものすべて。
 *      近傍は頂点を 1 個ずつ決めながら作り、新しくできうる K_{s-1}（独立集合）を決めた頂点で調べる。
 *      同型なものは nauty の標準形で 1 個にまとめる。
 *      (4,4)-グラフの個数は n = 1..17 で 1, 2, 4, 9, 24, 84, 362, 2079, 14701, 103706, 546356,
 *      1449166, 1184231, 130816, 640, 2, 1 と McKay–Radziszowski の値に一致し、n = 18 で 0 個になる。
 *  (6) 下界の証拠: (s,s)-グラフの一覧からの探索（n = 3, 5, 9, 13, 16）と、次の 2 つの具体的なグラフ。
 *      ・21 頂点: Paley グラフ P17（i ~ j ⇔ i - j が mod 17 の 0 でない平方）に K4 = {t1,..,t4} を加え、
 *        t1: {0,1,3,4,6,10,11,15}, t2: {0,2,3,5,9,10,14,16}, t3: t1 ∪ {2}, t4: t2 ∪ {1} と結ぶ。ζ = 7。
 *        （P17 の 6 分割はどのクラスも P17 と交わるので、ζ <= 6 は「P17 のある 6 分割に t たちを入れられる」と
 *        同値。この形の SAT 問題を、見つかった分割を節で禁止しながら解いて見つけた）
 *      ・25 頂点: 巡回グラフ C25(1,4,5,6,9,11)（i ~ j ⇔ i - j ≡ ±1, ±4, ±5, ±6, ±9, ±11 mod 25）。ζ = 8。
 *      どちらも実行時に ζ を厳密に計算して確かめ、さらに (7) の別の方法でも確かめる。
 *  (7) ζ の厳密計算は 2 通り:
 *      (a) 頂点を番号順に既存のクラスか新しいクラスに入れる分割の探索（1 点のクラスは型を決めず、2 点目で型が決まる）。
 *      (b) 極大な同質集合を Bron–Kerbosch 法で列挙し、その部分集合として同質な集合をすべて作る。
 *          最小番号の未割り当て点を最小の点とする同質な集合を、大きい順に選んで分割を探す。
 *          数え上げによる絞り込み: 同質な集合が高々 h 点なら、残り u 点を残り k' 個に分けるには u <= h·k' が要る。
 *          余裕 h·k - n は、大きさ s のクラスを作るたびに h - s 減る（25 頂点の証拠は h = 4, k = 7 で余裕 3）。
 *      一覧からの証拠探し・全数調べには (a) を使う。
 *      21・25 頂点の具体的な証拠と、拡張探索で証拠が得られた場合は、(a)(b) の両方で ζ >= U を確かめる。
 *
 * 上界と下界のまとめ（このプログラムが実際にたどる道筋）:
 *   n = 2, 4, 6, 7, 10, 11, 14, 15, 17..19, 22..24, 26..28 は (1)(2) の上界が z(n-1) に等しい。
 *   n = 8, 12 は (3) で (4,4)-グラフの一覧をすべて調べて上がらないことを示す（z(8) = 3, z(12) = 4）。
 *   n = 3, 5, 9, 13, 16 は (3)(6) の一覧から証拠が見つかる。n = 20 は (4) で上がらない。
 *   n = 21, 25 は (6) の具体的なグラフで上がる。n = 29 は (3)(4) の条件を満たさないので扱わない。
 *
 * 検証: n <= 9 の値と ζ の計算 (a) を、nauty-geng で全グラフを作って ζ を調べた結果と照合した。
 *       (a) と (b) を、5〜14 頂点のランダムなグラフ 20000 個のすべての k（190540 通り）で比べ、すべて一致した。
 *       n = 20 は、(4) を別の実装（3 点集合の族の交差をビット集合で判定する方法）でも調べ、
 *       途中の残り数（2 頂点目まで 131175 と 48）が一致し、どちらも残りは 0 だった。
 *       21, 25 頂点の証拠の ζ は、(a)(b) に加えて SAT（クラス番号の対称性を除いた符号化）でも確かめた。
 *       n = 1..28: 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8
 *       時間の目安: 1 コアで約 4 分（(4,4)-グラフの生成が約 3 分、n = 20 の探索が約 40 秒、証拠の確認が約 10 秒）。
 *
 * コンパイル（nauty のライブラリが必要。Debian/Ubuntu は libnauty-dev、macOS は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403114_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403114_01
 *   Linux: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403114_01.cpp -o 403114_01 -lnauty
 * 実行: ./403114_01 [N]   （N の既定値 28、1 <= N <= 28）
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
#include <exception>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {

constexpr int NMAX = 28;          // 扱う最大の n
constexpr int GENMAX = 18;        // (s,s)-グラフを生成する最大の頂点数（C(18,2) = 153 bit）

typedef std::array<uint64_t, 3> Key;   // 上三角を詰めた隣接行列（頂点数 <= 18）
// uint64_t の加算・乗算は、意図的に 2^64 を法として計算する。
// ハッシュ値が衝突しても、unordered_set は Key の全要素の等値比較で区別する。
struct KeyHash {
    size_t operator()(const Key &k) const {
        uint64_t h = k[0] * 0x9E3779B97F4A7C15ULL;
        h ^= (k[1] + 0x632BE59BD9B4E019ULL) * 0xBF58476D1CE4E5B9ULL;
        h ^= k[2] * 0x94D049BB133111EBULL;
        return static_cast<size_t>(h ^ (h >> 31));
    }
};

inline uint32_t vb(int i) { return 1u << i; }
inline uint32_t low(int n) { return n >= 32 ? ~0u : (vb(n) - 1u); }

Key pack(int n, const uint32_t *a) {
    Key k{0, 0, 0};
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, b++)
            if ((a[i] >> j) & 1u) k[static_cast<size_t>(b >> 6)] |= 1ULL << (b & 63);
    return k;
}

void unpack(int n, const Key &k, uint32_t *a) {
    for (int i = 0; i < n; i++) a[i] = 0;
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, b++)
            if ((k[static_cast<size_t>(b >> 6)] >> (b & 63)) & 1ULL) { a[i] |= vb(j); a[j] |= vb(i); }
}

// 隣接の妥当性（ループなし・対称）
bool simple_graph(int n, const uint32_t *a) {
    for (int i = 0; i < n; i++) {
        if ((a[i] >> i) & 1u) return false;
        if (a[i] & ~low(n)) return false;
        for (int j = 0; j < n; j++)
            if (((a[i] >> j) & 1u) != ((a[j] >> i) & 1u)) return false;
    }
    return true;
}

// nauty の標準形（頂点数 <= 18）
Key canonical(int n, const uint32_t *a) {
    const int m = SETWORDSNEEDED(n);
    graph g[GENMAX * SETWORDSNEEDED(GENMAX)], cg[GENMAX * SETWORDSNEEDED(GENMAX)];
    int lab[GENMAX], ptn[GENMAX], orbits[GENMAX];
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    statsblk stats;
    EMPTYGRAPH(g, m, n);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((a[i] >> j) & 1u) ADDONEEDGE(g, i, j, m);
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty canonical labelling failed");
    uint32_t c[GENMAX];
    for (int i = 0; i < n; i++) {
        c[i] = 0;
        for (int j = 0; j < n; j++)
            if (ISELEMENT(GRAPHROW(cg, i, m), j)) c[i] |= vb(j);
    }
    return pack(n, c);
}

// ---------------- ζ の厳密計算 (a): 分割の探索（事実 (7a)） ----------------
struct ZetaSearch {
    const uint32_t *adj = nullptr;
    uint32_t mem[32] = {0};
    int typ[32] = {0};     // 0: 1 点（型未定）, 1: クリーク, 2: 独立集合
    int cnt = 0;
    bool rec(uint32_t left, int k) {
        if (!left) return true;
        const int v = __builtin_ctz(left);
        const uint32_t rest = left & (left - 1);
        for (int c = 0; c < cnt; c++) {
            const uint32_t M = mem[c];
            const int t = typ[c];
            const bool cl = (adj[v] & M) == M, in = (adj[v] & M) == 0;
            int nt;
            if (t == 0) nt = cl ? 1 : 2;
            else if (t == 1) { if (!cl) continue; nt = 1; }
            else { if (!in) continue; nt = 2; }
            mem[c] = M | vb(v); typ[c] = nt;
            const bool r = rec(rest, k);
            mem[c] = M; typ[c] = t;
            if (r) return true;
        }
        if (cnt < k) {
            mem[cnt] = vb(v); typ[cnt] = 0; cnt++;
            const bool r = rec(rest, k);
            cnt--;
            if (r) return true;
        }
        return false;
    }
    // V を k 個以下の同質な集合に分けられるか
    bool atmost(int n, const uint32_t *a, int k) { adj = a; cnt = 0; return rec(low(n), k); }
};

// ---------------- ζ の厳密計算 (b): 同質な集合の一覧からの分割（事実 (7b)） ----------------
struct CoverSearch {
    int n = 0;
    std::vector<uint32_t> sets;
    void bron_kerbosch(const uint32_t *adj, uint32_t R, uint32_t P, uint32_t X) {
        if (!P && !X) { sets.push_back(R); return; }
        const int u = __builtin_ctz(P | X);
        for (uint32_t Y = P & ~adj[u]; Y; Y &= Y - 1) {
            const int v = __builtin_ctz(Y);
            bron_kerbosch(adj, R | vb(v), P & adj[v], X & adj[v]);
            P &= ~vb(v); X |= vb(v);
        }
    }
    bool atmost(int n0, const uint32_t *a, int k) {
        n = n0;
        sets.clear();
        if (k <= 0) return n == 0;
        uint32_t comp[32];
        for (int i = 0; i < n; i++) comp[i] = ~a[i] & low(n) & ~vb(i);
        bron_kerbosch(a, 0, low(n), 0);        // 極大クリーク
        bron_kerbosch(comp, 0, low(n), 0);     // 極大独立集合
        std::sort(sets.begin(), sets.end(), [](uint32_t x, uint32_t y) { return __builtin_popcount(x) > __builtin_popcount(y); });
        // 同質な集合すべて（極大な同質集合の空でない部分集合）を、最小番号の点ごとに分けて持つ
        std::unordered_set<uint32_t> all;
        for (uint32_t M : sets)
            for (uint32_t X = M; X; X = (X - 1) & M) all.insert(X);
        for (int v = 0; v < 32; v++) bymin[v].clear();
        h = 0;
        for (uint32_t X : all) { bymin[__builtin_ctz(X)].push_back(X); h = std::max(h, __builtin_popcount(X)); }
        for (int v = 0; v < n; v++)
            std::sort(bymin[v].begin(), bymin[v].end(), [](uint32_t x, uint32_t y) {
                const int px = __builtin_popcount(x), py = __builtin_popcount(y);
                return px != py ? px > py : x < y;
            });
        // 数え上げによる絞り込み: 同質な集合は高々 h 点なので、残り u 点を残り k' 個に分けるには u <= h·k'。
        // 余裕 slack = h·k - n は、大きさ s のクラスを作るたびに h - s 減る。
        const int slack = h * k - n;
        if (slack < 0) return false;
        return part(low(n), k, slack);
    }
    int h = 0;
    std::vector<uint32_t> bymin[32];
    // 分割として探す: 最小番号の未割り当て点 v を含むクラスは、v を最小の点とする同質な集合で、未割り当て点だけからなる
    bool part(uint32_t unc, int k, int slack) {
        if (!unc) return true;
        if (k == 0) return false;
        const int v = __builtin_ctz(unc);
        for (uint32_t S : bymin[v]) {
            if (S & ~unc) continue;
            const int lose = h - __builtin_popcount(S);
            if (lose > slack) break;                       // 大きい順に並んでいるので、以降も小さすぎる
            if (part(unc & ~S, k - 1, slack - lose)) return true;
        }
        return false;
    }
};

// ---------------- (s,s)-グラフの生成（事実 (5)） ----------------
struct RamseyGen {
    int s = 0;
    int level = 0;                 // cur は level 頂点の (s,s)-グラフ全部
    std::vector<Key> cur;
    // 子の列挙用
    int m = 0;
    uint32_t A[GENMAX] = {0};
    std::unordered_set<Key, KeyHash> *out = nullptr;

    // S が K_r（r = 1, 2）を含むか
    bool hasK(uint32_t S, int r) const {
        if (r <= 0) return true;
        if (r == 1) return S != 0;
        for (uint32_t X = S; X; X &= X - 1) if (A[__builtin_ctz(X)] & S) return true;
        return false;
    }
    // S が独立な r 点集合（r = 1, 2）を含むか
    bool hasI(uint32_t S, int r) const {
        if (r <= 0) return true;
        if (r == 1) return S != 0;
        for (uint32_t X = S; X; X &= X - 1) {
            const int a = __builtin_ctz(X);
            if (S & ~A[a] & ~vb(a)) return true;
        }
        return false;
    }
    void dfs(int i, uint32_t N, uint32_t O) {
        if (i == m) {
            uint32_t B[GENMAX];
            for (int x = 0; x < m; x++) B[x] = A[x] | (((N >> x) & 1u) ? vb(m) : 0u);
            B[m] = N;
            out->insert(canonical(m + 1, B));
            return;
        }
        // i を N に入れる: 新しい K_{s-1} ⊆ N（i を含む）⇔ N ∩ adj(i) が K_{s-2} を含む
        if (!hasK(N & A[i], s - 2)) dfs(i + 1, N | vb(i), O);
        // i を補集合に入れる: 新しい独立な (s-1) 点集合 ⇔ O \ adj(i) が独立な (s-2) 点集合を含む
        if (!hasI(O & ~A[i], s - 2)) dfs(i + 1, N, O | vb(i));
    }
    void init(int s0) { s = s0; level = 1; cur.clear(); uint32_t a0[1] = {0}; cur.push_back(pack(1, a0)); }
    void advance() {
        std::unordered_set<Key, KeyHash> nxt;
        out = &nxt; m = level;
        for (const Key &k : cur) { unpack(m, k, A); dfs(0, 0, 0); }
        cur.assign(nxt.begin(), nxt.end());
        std::sort(cur.begin(), cur.end());
        level++;
    }
};

// ---------------- n = 20 型の絞り込み探索（事実 (4)） ----------------
struct Extension {
    int nH = 0, n = 0, k = 0;          // 基底の頂点数、全体の頂点数、ζ <= k を否定したい
    uint32_t G[32] = {0};
    std::vector<uint32_t> hom4;
    long long leaves[5] = {0, 0, 0, 0, 0};
    bool found = false;
    uint32_t witness[32] = {0};
    ZetaSearch Z;

    bool isclique(uint32_t S) const {
        for (uint32_t X = S; X; X &= X - 1) { const int a = __builtin_ctz(X); if ((G[a] & S) != (S & ~vb(a))) return false; }
        return true;
    }
    bool isindep(uint32_t S) const {
        for (uint32_t X = S; X; X &= X - 1) { const int a = __builtin_ctz(X); if (G[a] & S) return false; }
        return true;
    }
    // t と x を含み、残りが D の頂点からなる 4, 5 点集合を素朴に調べる
    bool check(int t, int x, uint32_t D, size_t &added) {
        const uint32_t base = vb(t) | vb(x);
        int d[32], md = 0;
        for (uint32_t X = D; X; X &= X - 1) d[md++] = __builtin_ctz(X);
        for (int i = 0; i < md; i++)
            for (int j = i + 1; j < md; j++) {
                const uint32_t S = base | vb(d[i]) | vb(d[j]);
                if (isclique(S) || isindep(S)) {
                    for (uint32_t P : hom4) if (!(P & S)) return false;   // 交わらない同質 4 点集合
                    hom4.push_back(S); added++;
                }
                for (int l = j + 1; l < md; l++) {
                    const uint32_t S5 = S | vb(d[l]);
                    if (isclique(S5) || isindep(S5)) return false;        // 同質な 5 点集合
                }
            }
        return true;
    }
    void dfs(int stage, int x) {
        if (found) return;
        const int t = nH + stage - 1;
        if (x == nH) {
            leaves[stage]++;
            if (stage == 4) {
                if (!Z.atmost(n, G, k)) { found = true; std::memcpy(witness, G, sizeof G); }
            } else {
                add_t(stage + 1);
            }
            return;
        }
        uint32_t D = vb(x) - 1u;
        for (int u = nH; u < t; u++) D |= vb(u);
        for (int in = 0; in < 2 && !found; in++) {
            if (in) { G[t] |= vb(x); G[x] |= vb(t); }
            size_t added = 0;
            if (check(t, x, D, added)) dfs(stage, x + 1);
            hom4.resize(hom4.size() - added);
            if (in) { G[t] &= ~vb(x); G[x] &= ~vb(t); }
        }
    }
    void add_t(int stage) {
        const int t = nH + stage - 1;
        for (int u = nH; u < t; u++) { G[t] |= vb(u); G[u] |= vb(t); }
        size_t added = 0;
        bool ok = true;
        if (stage == 4) {                              // T 自身も同質な 4 点集合
            const uint32_t S = 0xFu << nH;
            for (uint32_t P : hom4) if (!(P & S)) { ok = false; break; }
            if (ok) { hom4.push_back(S); added++; }
        }
        if (ok) dfs(stage, 0);
        hom4.resize(hom4.size() - added);
        for (int u = nH; u < t; u++) { G[t] &= ~vb(u); G[u] &= ~vb(t); }
    }
    // 基底 H（nH 頂点）に K4 を加えて ζ > k のものを探す
    bool run(int nH0, const uint32_t *H, int k0) {
        nH = nH0; n = nH + 4; k = k0;
        for (int i = 0; i < 32; i++) G[i] = 0;
        for (int i = 0; i < nH; i++) G[i] = H[i];
        hom4.clear();
        add_t(1);
        return found;
    }
};

// ---------------- 下界の具体的な証拠（事実 (6)） ----------------
void paley17(uint32_t *a) {
    bool sq[17] = {false};
    for (int x = 1; x < 17; x++) sq[(x * x) % 17] = true;
    for (int i = 0; i < 17; i++) {
        a[i] = 0;
        for (int j = 0; j < 17; j++)
            if (i != j && sq[((i - j) % 17 + 17) % 17]) a[i] |= vb(j);
    }
}

void witness21(uint32_t *a) {
    for (int i = 0; i < 32; i++) a[i] = 0;
    paley17(a);
    const int nb[4][9] = {{0, 1, 3, 4, 6, 10, 11, 15, -1},
                          {0, 2, 3, 5, 9, 10, 14, 16, -1},
                          {0, 1, 2, 3, 4, 6, 10, 11, 15},
                          {0, 1, 2, 3, 5, 9, 10, 14, 16}};
    for (int t = 0; t < 4; t++) {
        const int v = 17 + t;
        for (int u = 17; u < 21; u++) if (u != v) a[v] |= vb(u);
        for (int q = 0; q < 9 && nb[t][q] >= 0; q++) { a[v] |= vb(nb[t][q]); a[nb[t][q]] |= vb(v); }
    }
}

void witness25(uint32_t *a) {
    const int D[6] = {1, 4, 5, 6, 9, 11};
    for (int i = 0; i < 32; i++) a[i] = 0;
    for (int i = 0; i < 25; i++)
        for (int d : D) { const int j = (i + d) % 25; a[i] |= vb(j); a[j] |= vb(i); }
}

double elapsed(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

bool parse_limit(const char *text, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long parsed = std::strtol(text, &end, 10);
    if (errno == ERANGE || *end || parsed < 1 || parsed > NMAX) return false;
    *value = static_cast<int>(parsed);
    return true;
}

void report_term(int n, int v) {
    if (std::fprintf(stderr, "[n=%d: a(n)=%d]\n", n, v) < 0 || std::fflush(stderr) != 0)
        throw std::runtime_error("write standard error failed");
}

void print_terms(int N, const int *z) {
    for (int n = 1; n <= N; n++)
        if (std::printf(n == 1 ? "%d" : ", %d", z[n]) < 0)
            throw std::runtime_error("write standard output failed");
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0)
        throw std::runtime_error("write standard output failed");
}

int run(int N) {
    nauty_check(WORDSIZE, SETWORDSNEEDED(GENMAX), GENMAX, NAUTYVERSIONID);
    const auto t0 = std::chrono::steady_clock::now();
    int z[NMAX + 1];
    z[0] = 0;
    // R(s,s) の上界（生成で (s,s)-グラフが 0 個になった頂点数）。0 は未確認
    int R[5] = {0, 0, 2, 0, 0};
    RamseyGen gen3, gen4;
    gen3.init(3);
    gen4.init(4);
    std::vector<Key> saved4[GENMAX + 1];      // 事実 (4) で使う (4,4)-グラフの一覧
    ZetaSearch Z;
    CoverSearch Cv;

    auto m_of = [&](int k, int upto) {        // m(k) = min{ j : z(j) >= k }（j <= upto で）
        for (int j = 0; j <= upto; j++) if (z[j] >= k) return j;
        return -1;
    };

    for (int n = 1; n <= N; n++) {
        // (s,s)-グラフの一覧を n 頂点まで進める
        while (gen3.level < n && gen3.level < GENMAX && R[3] == 0) {
            gen3.advance();
            if (gen3.cur.empty()) R[3] = gen3.level;
        }
        while (gen4.level < n && gen4.level < GENMAX && R[4] == 0) {
            gen4.advance();
            std::fprintf(stderr, "[(4,4)-graphs on %d vertices: %zu, %.1fs]\n", gen4.level, gen4.cur.size(), elapsed(t0));
            if (gen4.cur.empty()) R[4] = gen4.level;
            else saved4[gen4.level] = (gen4.level == 16) ? gen4.cur : std::vector<Key>();
        }
        if (n == 1) { z[1] = 1; report_term(1, 1); continue; }   // 1 頂点のグラフは 1 色

        const int L = z[n - 1];
        int U = L + 1;                                        // 事実 (1)
        for (int s = 2; s <= 4; s++)
            if (R[s] != 0 && n >= R[s]) U = std::min(U, 1 + z[n - s]);   // 事実 (2)
        if (U == L) { z[n] = L; report_term(n, L); continue; }

        // ζ(G) >= U となる n 頂点の G はあるか（事実 (3)）
        const int mL = m_of(L, n - 1);
        if (mL < 0) throw std::runtime_error("internal error: m(L) undefined");
        const int smax = n - mL;
        bool found = false, decided = false;

        // 一覧からの証拠探しと、smax <= 3 のときの全数調べ
        for (int s = 3; s <= 4 && !found; s++) {
            const RamseyGen &g = (s == 3) ? gen3 : gen4;
            if (g.level != n) continue;                       // n 頂点の一覧がない
            uint32_t a[32] = {0};
            for (const Key &k : g.cur) {
                unpack(n, k, a);
                if (!Z.atmost(n, a, U - 1)) { found = true; break; }
            }
            if (!found && smax + 1 == s) decided = true;      // 候補をすべて調べて上がらない
        }
        // 具体的な証拠
        if (!found && (n == 21 || n == 25)) {
            uint32_t a[32];
            if (n == 21) witness21(a); else witness25(a);
            if (!simple_graph(n, a)) throw std::runtime_error("internal error: witness is not a simple graph");
            if (Z.atmost(n, a, U - 1) || Cv.atmost(n, a, U - 1))
                throw std::runtime_error("internal error: witness check failed");
            found = true;
            std::fprintf(stderr, "[n=%d: witness with cochromatic number >= %d verified, %.1fs]\n", n, U, elapsed(t0));
        }
        // 事実 (4)
        if (!found && !decided && smax == 4 && R[4] != 0 && n >= R[4] && n - 4 >= 1) {
            const int mL1 = m_of(L - 1, n - 1);
            const int nb = n - 4;
            if (mL1 >= 0 && nb - mL1 <= 3 && nb <= GENMAX && !saved4[nb].empty()) {
                long long cnt = 0;
                for (const Key &k : saved4[nb]) {
                    uint32_t H[32] = {0};
                    unpack(nb, k, H);
                    Extension E;
                    const bool f = E.run(nb, H, U - 1);
                    std::fprintf(stderr, "[n=%d: base %lld, survivors after t1..t4: %lld %lld %lld %lld, %.1fs]\n",
                                 n, cnt, E.leaves[1], E.leaves[2], E.leaves[3], E.leaves[4], elapsed(t0));
                    cnt++;
                    if (f) {
                        if (!simple_graph(n, E.witness) || Cv.atmost(n, E.witness, U - 1))
                            throw std::runtime_error("internal error: extension witness check failed");
                        found = true;
                        break;
                    }
                }
                decided = true;
            }
        }
        if (found) z[n] = U;
        else if (decided) z[n] = L;
        else {
            std::fprintf(stderr, "\nn=%d is not covered by the proved reductions; stopping.\n", n);
            return 2;
        }
        report_term(n, z[n]);
    }
    if (std::fprintf(stderr, "[done, %.1fs]\n", elapsed(t0)) < 0 || std::fflush(stderr) != 0)
        throw std::runtime_error("write standard error failed");
    print_terms(N, z);
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int N = NMAX;
    if (argc == 2 && (!std::strcmp(argv[1], "--help") || !std::strcmp(argv[1], "-h"))) {
        std::printf("Usage: %s [N] (1 <= N <= %d; default %d)\n", argv[0], NMAX, NMAX);
        return 0;
    }
    if (argc > 2 || (argc == 2 && !parse_limit(argv[1], &N))) {
        std::fprintf(stderr, "Usage: %s [N]; N must be a decimal integer in 1..%d.\n", argv[0], NMAX);
        return 1;
    }
    try {
        return run(N);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
