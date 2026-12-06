/*
 * A403257 (Erdős Problem #151)
 * a(n) = H(n) = n 頂点のどの三角形なしグラフも独立な H(n) 点集合を含むような最大の整数
 *       = n 頂点の三角形なしグラフの独立数の最小値 = max{k >= 1 : R(3,k) <= n}。
 * n = 1..N（N <= 39）を "1, 1, 2, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * -v のときは各項の根拠を標準エラーに書き、標準出力は 1 行 1 項の "n H(n)"（b-file 形式）にする
 * （2>&1 でまとめて見ても行が混ざらない）。
 *
 * 使う事実:
 *  (1) H(n) >= k ⇔ R(3,k) <= n、H(n) <= k-1 ⇔ 三角形なしで独立数 <= k-1 の n 頂点グラフがある。
 *      誘導部分グラフは三角形なしのままで独立数は増えないので、m >= n 頂点の証拠グラフから n 頂点の証拠が得られる。
 *  (2) R(3,1) = 1、R(3,2) = 3 は自明。
 *  (3) R(3,k)（k = 3..6）はこのプログラムで計算する: (3,k)-グラフ（三角形なし・独立数 < k）は誘導部分グラフで
 *      閉じているので、頂点を 1 個ずつ加えて全部作れる（新しい頂点の近傍 S は独立集合で、S の補集合は独立な (k-1) 点
 *      集合を含まない）。同型なものは nauty の標準形でまとめる。0 個になった頂点数が R(3,k)。
 *      最大の頂点数での個数は (3,3) 5 頂点 1 個、(3,4) 8 頂点 3 個、(3,5) 13 頂点 1 個、(3,6) 17 頂点 7 個で、
 *      McKay のデータと一致する。R(3,3..6) = 6, 9, 14, 18 を得る。
 *  (4) R(3,7) <= 23、R(3,8) <= 28、R(3,9) <= 36 は文献の値を使う（全数調べが巨大なため）。
 *        R(3,7) = 23: Graver–Yackel (1968)。R(3,8) = 28: Grinstead–Roberts (1982)、McKay–Zhang (1992)。
 *        R(3,9) = 36: Grinstead–Roberts (1982)。
 *      R(3,10) は 40 か 41（下界 Exoo (1989)、上界 Angeltveit (2024)）なので H(40) は未確定。ここで止める。
 *  (5) 上界側の証拠（H(n) <= k-1）は実行時に三角形なし・独立数を計算して確かめる:
 *      (3) で作った (3,k)-グラフ（5, 8, 13, 17 頂点）と、次の三角形なし巡回グラフ
 *      C_m(D)（i ~ j ⇔ i - j ≡ ±d (mod m), d ∈ D）。
 *        C21(3,4,5)（独立数 6）、C26(4,5,7,13)（独立数 7）、C35(2,3,13,14)（独立数 8）、C38(6,7,9,11,19)（独立数 9）。
 *      n = 22, 27, 39 の証拠は巡回グラフでは得られない（三角形なし巡回グラフの最小独立数は
 *      22 頂点で 7、27 頂点で 8、39 頂点で 10）ので、文献の構成を使う:
 *        R(3,7) > 22: Kalbfleisch (1966)、R(3,8) > 27: Grinstead–Roberts (1982)、R(3,10) > 39: Exoo (1989)。
 *      どの n でも、証拠の独立数が表の H(n) より小さくならないこと（文献値との矛盾がないこと）を毎回確かめる。
 *
 * 結果: n = 1..39: 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7,
 *       8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9
 *       時間の目安（1 コア）: N >= 14 で約 45 秒（(3,6)-グラフの生成）、N <= 13 なら一瞬。
 *
 * コンパイル（nauty が必要。mac は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -isystem "$nauty_prefix/include" 403257_01.cpp -L"$nauty_prefix/lib" -lnauty -o 403257_01
 *   Linux: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403257_01.cpp -o 403257_01 -lnauty
 * 実行:       ./403257_01 [-v] [N]   （既定値 39、1 <= N <= 39）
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

constexpr int NMAX = 39;
constexpr int GENMAX = 18;          // (3,k)-グラフを作る最大の頂点数
bool verbose = false;

typedef uint64_t u64;
inline u64 bit64(int i) { return 1ULL << i; }

// ---------------- 小道具（64 bit の隣接、頂点数 <= 63） ----------------
bool triangle_free(int n, const u64 *a) {
    for (int i = 0; i < n; i++)
        for (u64 X = a[i] & ~(bit64(i + 1) - 1); X; X &= X - 1)
            if (a[i] & a[__builtin_ctzll(X)]) return false;
    return true;
}
int indep_rec(const u64 *a, u64 P, int size, int best) {
    if (!P) return size > best ? size : best;
    while (P) {
        if (size + __builtin_popcountll(P) <= best) return best;
        const int v = __builtin_ctzll(P);
        best = indep_rec(a, P & ~a[v] & ~bit64(v), size + 1, best);
        P &= ~bit64(v);
    }
    return best;
}
int independence_number(int n, const u64 *a) { return indep_rec(a, (n == 64) ? ~0ULL : bit64(n) - 1, 0, 0); }
bool symmetric_loopless(int n, const u64 *a) {
    for (int i = 0; i < n; i++) {
        if ((a[i] >> i) & 1ULL) return false;
        for (int j = 0; j < n; j++) if (((a[i] >> j) & 1ULL) != ((a[j] >> i) & 1ULL)) return false;
    }
    return true;
}

// ---------------- (3,k)-グラフの生成（事実 (3)） ----------------
typedef std::array<u64, 3> Key;            // 18 頂点まで（153 bit）
struct KeyHash {
    size_t operator()(const Key &k) const {
        u64 h = 0;
        for (u64 x : k) h = (h ^ x) * 0x9E3779B97F4A7C15ULL;
        return static_cast<size_t>(h ^ (h >> 29));
    }
};
Key pack(int n, const u64 *a) {
    Key k{0, 0, 0};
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
            if ((k[static_cast<size_t>(b >> 6)] >> (b & 63)) & 1ULL) { a[i] |= bit64(j); a[j] |= bit64(i); }
}
Key canonical(int n, const u64 *a) {
    const int m = SETWORDSNEEDED(GENMAX);
    graph g[GENMAX * SETWORDSNEEDED(GENMAX)], cg[GENMAX * SETWORDSNEEDED(GENMAX)];
    int lab[GENMAX], ptn[GENMAX], orbits[GENMAX];
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    statsblk stats;
    EMPTYGRAPH(g, m, n);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((a[i] >> j) & 1ULL) ADDONEEDGE(g, i, j, m);
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty canonical labelling failed");
    u64 c[GENMAX];
    for (int i = 0; i < n; i++) {
        c[i] = 0;
        for (int j = 0; j < n; j++) if (ISELEMENT(GRAPHROW(cg, i, m), j)) c[i] |= bit64(j);
    }
    return pack(n, c);
}

struct Gen {
    int k = 0, m = 0;
    u64 A[64] = {0};
    std::unordered_set<Key, KeyHash> *out = nullptr;
    // S が独立な r 点集合を含むか
    bool has_indep(u64 S, int r) const {
        if (r <= 0) return true;
        if (__builtin_popcountll(S) < r) return false;
        const int v = __builtin_ctzll(S);
        const u64 rest = S & (S - 1);
        return has_indep(rest & ~A[v], r - 1) || has_indep(rest, r);
    }
    void dfs(int i, u64 N, u64 O) {
        if (i == m) {
            u64 B[64];
            for (int x = 0; x < m; x++) B[x] = A[x] | (((N >> x) & 1ULL) ? bit64(m) : 0ULL);
            B[m] = N;
            out->insert(canonical(m + 1, B));
            return;
        }
        if (!(N & A[i])) dfs(i + 1, N | bit64(i), O);                   // 近傍は独立集合（三角形なし）
        // 新しい頂点と非隣接の点に独立な k-1 点集合ができない（i を含むものだけ新しく調べればよい）
        if (!has_indep((O & ~A[i]), k - 2)) dfs(i + 1, N, O | bit64(i));
    }
    // R(3,k) を返す。witness に R(3,k)-1 頂点の (3,k)-グラフを 1 個入れる
    int ramsey(int k0, std::vector<u64> &witness) {
        k = k0;
        std::vector<Key> cur;
        u64 a0[1] = {0};
        cur.push_back(pack(1, a0));
        for (int n = 1; n < GENMAX; n++) {
            std::unordered_set<Key, KeyHash> nxt;
            out = &nxt; m = n;
            for (const Key &key : cur) { unpack(n, key, A); dfs(0, 0, 0); }
            if (nxt.empty()) {
                witness.assign(static_cast<size_t>(n), 0);
                unpack(n, cur[0], witness.data());
                return n + 1;
            }
            cur.assign(nxt.begin(), nxt.end());
            std::sort(cur.begin(), cur.end());
            if (verbose) std::fprintf(stderr, "  [(3,%d)-graphs on %d vertices: %zu]\n", k, n + 1, cur.size());
        }
        throw std::runtime_error("internal error: generation limit reached");
    }
};

// ---------------- 証拠の巡回グラフ（事実 (5)） ----------------
struct Circ { int m; std::vector<int> D; };
const Circ CIRCS[] = {{21, {3, 4, 5}}, {26, {4, 5, 7, 13}}, {35, {2, 3, 13, 14}}, {38, {6, 7, 9, 11, 19}}};

void circulant(const Circ &c, u64 *a) {
    for (int i = 0; i < c.m; i++) a[i] = 0;
    for (int i = 0; i < c.m; i++)
        for (int d : c.D) { const int j = (i + d) % c.m; a[i] |= bit64(j); a[j] |= bit64(i); }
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

int run(int N) {
    nauty_check(WORDSIZE, SETWORDSNEEDED(GENMAX), GENMAX, NAUTYVERSIONID);
    // R(3,k)（k = 1..10、R[10] は下界 40 だけ使う）
    // 計算しない k（N が小さく不要なとき）には既知の値を入れておく（H(n), n <= N には使われない）
    int R[11] = {0, 1, 3, 6, 9, 14, 18, 23, 28, 36, 40};
    bool computed[11] = {false, true, true, false, false, false, false, false, false, false, false};
    const int expect[7] = {0, 0, 0, 6, 9, 14, 18};
    std::vector<std::vector<u64>> gw(7);      // 生成で得た証拠（k = 3..6）
    Gen G;
    for (int k = 3; k <= 6; k++) {
        R[k] = G.ramsey(k, gw[static_cast<size_t>(k)]);
        computed[k] = true;
        if (verbose) std::fprintf(stderr, "[R(3,%d) = %d computed]\n", k, R[k]);
        if (R[k] != expect[k]) throw std::runtime_error("internal error: computed R(3,k) differs from the known value");
        if (R[k] > N) break;                  // H(n) <= k-1 (n <= N)。これより大きい k は不要
    }

    // 証拠の一覧: (頂点数 m, 隣接) を確かめて独立数を求めておく
    struct W { int m; std::vector<u64> a; int alpha; const char *name; };
    std::vector<W> ws;
    for (int k = 3; k <= 6; k++) {
        if (gw[static_cast<size_t>(k)].empty()) continue;
        W w{static_cast<int>(gw[static_cast<size_t>(k)].size()), gw[static_cast<size_t>(k)], 0, "generated (3,k)-graph"};
        ws.push_back(w);
    }
    for (const Circ &c : CIRCS) {
        W w{c.m, std::vector<u64>(static_cast<size_t>(c.m)), 0, "circulant"};
        circulant(c, w.a.data());
        ws.push_back(w);
    }
    for (W &w : ws) {
        if (!symmetric_loopless(w.m, w.a.data()) || !triangle_free(w.m, w.a.data()))
            throw std::runtime_error("internal error: witness is not a triangle-free simple graph");
        w.alpha = independence_number(w.m, w.a.data());
    }

    for (int n = 1; n <= N; n++) {
        int h = 0;                                     // 事実 (1): H(n) = max{k : R(3,k) <= n}
        for (int k = 1; k <= 9; k++) if (R[k] <= n) h = k;
        if (R[h + 1] <= n) throw std::runtime_error("internal error: H(n) beyond the known range");
        // 上界側の証拠: 頂点数 >= n で独立数 <= h のもの。先頭の n 頂点の誘導部分グラフを確かめる
        const W *best = nullptr;
        for (const W &w : ws) {
            if (w.m >= n && w.alpha < h) throw std::runtime_error("internal error: witness contradicts the table");
            if (!best && w.m >= n && w.alpha <= h) best = &w;
        }
        if (best) {
            std::vector<u64> sub(static_cast<size_t>(n));
            for (int i = 0; i < n; i++) sub[static_cast<size_t>(i)] = best->a[static_cast<size_t>(i)] & (bit64(n) - 1);
            if (independence_number(n, sub.data()) > h) throw std::runtime_error("internal error: witness check failed");
        }
        if (verbose) {
            std::string lo = (h <= 2) ? "trivial" : (computed[h] ? "computed" : "literature");
            std::string up;
            if (h == 1) up = "K_" + std::to_string(n) + " (trivial)";
            else if (best) up = std::string("verified ") + best->name + " on " + std::to_string(best->m) + " vertices";
            else up = "literature: R(3," + std::to_string(h + 1) + ") > " + std::to_string(n);
            std::fprintf(stderr, "[n=%d: H(n)=%d; lower bound R(3,%d)=%d (%s); upper bound %s]\n", n, h, h, R[h], lo.c_str(),
                         up.c_str());
        }
        const int rc = verbose ? std::printf("%d %d\n", n, h) : std::printf(n == 1 ? "%d" : ", %d", h);
        if (rc < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    }
    if ((!verbose && std::printf("\n") < 0) || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int N = NMAX, i = 1;
    if (i < argc && (!std::strcmp(argv[i], "--help") || !std::strcmp(argv[i], "-h"))) {
        std::printf("Usage: %s [-v] [N] (1 <= N <= %d; default %d; -v: reasons on standard error)\n", argv[0], NMAX, NMAX);
        return 0;
    }
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 1, NMAX, &N))) {
        std::fprintf(stderr, "Usage: %s [-v] [N]; N must be a decimal integer in 1..%d.\n", argv[0], NMAX);
        return 1;
    }
    try {
        return run(N);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
