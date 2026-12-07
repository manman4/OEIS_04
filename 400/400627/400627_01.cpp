/*
 * A400627: Erdős Problem #614, k = 3
 * a(n) = f(n,3) = n 頂点の単純グラフで、どの 5 頂点の誘導部分グラフも最大次数 3 以上になるものの辺の最小数。
 * n = 1, 2, ... を "0, 0, 0, 0, 3, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * -v のときは経過と各項の根拠（補グラフ側の最大グラフの辺）を標準エラーに書き、標準出力は 1 行 1 項の "n a(n)" にする。
 *
 * 使う事実（証明つき）:
 *  (1) 補グラフ H で考える。5 点集合 S の中で G での次数が 3 以上 ⇔ H での次数が 1 以下。よって G が条件を満たす
 *      ⇔ H のどの 5 点の誘導部分グラフにも次数 1 以下の頂点がある ⇔ H は最小次数 2 以上の 5 頂点部分グラフを持たない。
 *      5 頂点で最小次数 2 以上のグラフは必ず C5、K_{2,3}、K1∨2K2（2 つの三角形が 1 点を共有）のどれかを含む
 *      （Ma–Tang のノートの k = 3 の場合）。よって a(n) = C(n,2) - ex(n), ex(n) = ex(n, {C5, K_{2,3}, K1∨2K2})。
 *      このプログラムは ex(n) を求める。以下「F なし」= 3 つのどれも部分グラフに持たない。
 *  (2) F なしの性質は部分グラフで閉じている。孤立点の追加から ex(n-1) <= ex(n)（n >= 2）。
 *      n >= 3 では ex(n) <= floor(n·ex(n-1)/(n-2))
 *      （各頂点を除いた n 個のグラフの辺数の和は (n-2)e）。
 *  (3) 最小次数の頂点の追加: 実際の辺数を E、探索目標を t（E >= t）とする。最小次数 δ <= floor(2E/n) なので、
 *      最小次数の頂点を除くと E-floor(2E/n) 本以上の辺が残る。n >= 2 でこの式は E について単調だから、
 *      残る辺数は t-floor(2t/n) 以上である。
 *      よって「n 頂点で t 本以上」のグラフは、「n-1 頂点で t - floor(2t/n) 本以上」のグラフに次数最小の頂点を
 *      加えて全部得られる。新しい頂点 v の次数 d は、すべての頂点の次数が d 以上になるように選ぶ
 *      （H で次数 d-1 の頂点は必ず v と隣接、次数 d-2 以下の頂点があれば不可）。
 *  (4) v の近傍 S が F を作らない条件（H はすでに F なし）:
 *        C5:       S の 2 点 a, b を結ぶ長さ 3 の道 a-x-y-b がない。
 *        K_{2,3}:  H のどの点 u も S に 3 個以上の隣接点を持たない（v が 2 点の側）、
 *                  S の 2 点の共通の隣接点が H に 2 個以上ない（v が 3 点の側）。
 *        K1∨2K2:   H[S] に互いに素な 2 辺がない（v が中心）、S の隣接 2 点 a, c について、c の近傍から a を除いた
 *                  部分に辺がない（c が中心で v を含む三角形 v-a-c と、c を通る別の三角形）。
 *  (5) 中間グラフは McKay の canonical augmentation で同型類ごとに 1 回ずつ作る。受け入れるのは、新しい頂点が
 *      「nauty の標準ラベルで最初に来る最小次数の頂点」と同じ軌道にあるときだけ。同じ親からの重複は親ごとに除く。
 *      どの G も G - w（w は上の頂点）を親として作られるので漏れはなく、違う親から同じ G は作られない。
 *      最終段では存在するグラフを一つ見つければよいため、標準化を省く。
 *  各 n で、t = (2) の上界から下げながら「t 本以上の F なしグラフがあるか」を調べ、最初にあった t が ex(n)。
 *  見つかったグラフは、5 点集合をすべて調べる素朴なコードで、補グラフが元の条件を満たすことを確かめる（下界）。
 *  検証範囲: n <= 8 の辺数別列挙個数を C 版（geng と Burnside 計数で検証済み）と照合。
 *  6 頂点までの親への近傍追加を直接判定と照合し、n <= 16 の値を C 版および 1・2・8 スレッドで比較した。
 *  n <= 14 は先行する別方式の計算とも一致。以前記載されていた n <= 26 の別実装照合には再現資料がなく、
 *  このファイルでは検証済み範囲に含めない。
 *
 * 参考値（元の実装の記録。本修正で n >= 17 を再計算しておらず、探索には使わない）: n = 1..28: 0, 0, 0, 0, 3, 7, 11, 15, 22, 29, 37, 45, 54, 63, 76, 88, 101, 114, 129, 144, 160, 176,
 *       197, 216, 237, 258, 280, 302
 *       （ex(n) = 0, 1, 3, 6, 7, 8, 10, 13, 14, 16, 18, 21, 24, 28, 29, 32, 35, 39, 42, 46, 50, 55, 56, 60, 63, 67, 71, 76）
 *       元の実装で報告された参考時間（1 コア、機種依存、本修正版では未計測）: n = 25 まで約 1 分、n = 26 まで約 3 分、n = 27 まで約 8 分、n = 28 まで約 13 分。
 *       -j P で P スレッドに分けて計算できる。P > 1 には TLS 対応の nauty が必要。
 *
 * コンパイル（nauty が必要。mac は brew install nauty）:
 *   nauty_prefix=$(brew --prefix nauty)
 *   /usr/bin/xcrun --sdk macosx clang++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -pthread \
 *     -isystem "$nauty_prefix/include" 400627_01.cpp -L"$nauty_prefix/lib" -lnauty -o 400627_01_cpp
 *   Linux: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -pthread 400627_01.cpp -o 400627_01_cpp -lnauty
 * 実行:       ./400627_01_cpp [-v] [-j P] [M]   （M: 最後の n、既定値 30、1 <= M <= 40、1 <= P <= 256）
 *
 * 境界: n <= 40、マスクのシフト幅 <= 40、辺数 <= 780、次数和 <= 1560、n*ex(n-1) <= 29640。
 * T の計算も 0..1560 内であり、配列は MAXV=48 頂点分を確保する。
 * 分割カウンタは 10 頂点の同型類ごとの節点数以下、従って標識付き全グラフ数 2^45 以下で long long に収まる。
 * ハッシュは 32 ビットに制限し、中間積 < 2^57。衝突時は Rows の全行を比較する。
 * スレッド内の例外・生成途中の失敗では探索を中止し、全スレッドの終了を待ってからエラーを返す。
 * nauty の TLS 作業領域は各ワーカー自身が終了時に解放する。正常終了と例外の両方で解放される。
 * これらの入力上限は表現上の制限であり、実用的な実行時間を保証しない。
 */
#include <nauty/nauty.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <exception>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

namespace {

constexpr int MMAX = 40;
constexpr int MAXV = 48;
static_assert(MMAX < 64 && MMAX <= MAXV, "vertex masks and arrays must cover MMAX");
constexpr int SPLIT = 10;           // スレッドへの分け方: この頂点数の節点を順に配る
bool verbose = false;

typedef uint64_t u64;
inline u64 B1(int i) { return 1ULL << i; }
inline int pc(u64 x) { return __builtin_popcountll(x); }
inline int lowbit(u64 x) { return __builtin_ctzll(x); }

struct Rows {
    int n = 0;
    std::array<u64, MAXV> r{};
    bool operator==(const Rows &o) const {
        if (n != o.n) return false;
        for (int i = 0; i < n; i++) if (r[static_cast<size_t>(i)] != o.r[static_cast<size_t>(i)]) return false;
        return true;
    }
};
struct RowsHash {
    size_t operator()(const Rows &k) const noexcept {
        // Bucket selection only. h and fold are <2^32, so each product is
        // <2^57; explicit masking replaces implicit unsigned overflow.
        u64 h = UINT64_C(2166136261) ^ static_cast<u64>(k.n);
        for (int i = 0; i < k.n; i++) {
            const u64 row = k.r[static_cast<size_t>(i)];
            const u64 fold = (row & UINT64_C(0xffffffff)) ^ (row >> 32);
            h = ((h ^ fold) * UINT64_C(16777619)) & UINT64_C(0xffffffff);
        }
        return static_cast<size_t>(h);
    }
};

// Own nauty's per-thread scratch allocations for the entire worker lifetime.
// Destruction runs on the owning thread after recursive search has unwound,
// both on success and on exceptions. No parent-thread cleanup of TLS memory.
struct NautyWorkspace {
    NautyWorkspace() = default;
    NautyWorkspace(const NautyWorkspace &) = delete;
    NautyWorkspace &operator=(const NautyWorkspace &) = delete;
    ~NautyWorkspace() noexcept {
        nauty_freedyn();
        nautil_freedyn();
        naugraph_freedyn();
    }
};

// ---------------- 探索の共有状態 ----------------
int target_n = 0;
int T[MAXV + 1];                     // 各頂点数で必要な辺の数（事実 (3)）
std::atomic<bool> found(false);
std::atomic<bool> stop_requested(false); // Cancellation is not a positive existence result.
std::mutex wmutex;
u64 witness[MAXV];
int nthreads = 1;

// 事実 (5): 新しい頂点 n-1 を受け入れるか。受け入れるなら標準形を canon に入れる
bool accept(int n, const u64 *a, Rows &canon) {
    const int m = SETWORDSNEEDED(MAXV);
    graph g[MAXV * SETWORDSNEEDED(MAXV)], cg[MAXV * SETWORDSNEEDED(MAXV)];
    int lab[MAXV], ptn[MAXV], orb[MAXV];
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    statsblk stats;
    EMPTYGRAPH(g, m, n);
    int mind = MAXV;
    for (int i = 0; i < n; i++) {
        mind = std::min(mind, pc(a[i]));
        for (u64 X = a[i] & ~(B1(i + 1) - 1); X; X &= X - 1) ADDONEEDGE(g, i, lowbit(X), m);
    }
    densenauty(g, lab, ptn, orb, &options, &stats, m, n, cg);
    if (stats.errstatus != 0) throw std::runtime_error("nauty failed");
    int w = -1;
    for (int i = 0; i < n; i++) if (pc(a[lab[i]]) == mind) { w = lab[i]; break; }
    if (w < 0 || orb[w] != orb[n - 1]) return false;
    canon.n = n;
    for (int i = 0; i < n; i++) {
        u64 r = 0;
        for (int j = 0; j < n; j++) if (ISELEMENT(GRAPHROW(cg, i, m), j)) r |= B1(j);
        canon.r[static_cast<size_t>(i)] = r;
    }
    return true;
}

struct Worker {
    int id = 0;
    long long split_counter = 0;
    void level(int n, const u64 *A);
};

// 事実 (4): 近傍 S の条件
struct Extender {
    Worker *wk = nullptr;
    int n = 0, d = 0;
    const u64 *A = nullptr;
    u64 P3[MAXV], cod2[MAXV], cen[MAXV];   // cen[a]: a と隣接し、近傍から a を除いた部分に辺がある点 c
    int deg[MAXV];
    u64 must = 0, allowed = 0;
    bool final_level = false;
    std::unordered_set<Rows, RowsHash> kids;

    void prepare() {
        for (int a = 0; a < n; a++) {
            deg[a] = pc(A[a]);
            P3[a] = 0; cod2[a] = 0; cen[a] = 0;
            for (u64 X = A[a]; X; X &= X - 1) {
                const int x = lowbit(X);
                for (u64 Y = A[x] & ~B1(a); Y; Y &= Y - 1) P3[a] |= A[lowbit(Y)] & ~B1(a) & ~B1(x);
            }
            for (int b = 0; b < n; b++) if (b != a && pc(A[a] & A[b]) >= 2) cod2[a] |= B1(b);
        }
        for (int c = 0; c < n; c++)
            for (u64 X = A[c]; X; X &= X - 1) {
                const int a = lowbit(X);
                const u64 Nc = A[c] & ~B1(a);
                for (u64 Y = Nc; Y; Y &= Y - 1) if (A[lowbit(Y)] & Nc) { cen[a] |= B1(c); break; }
            }
    }
    bool two_disjoint_edges(u64 S) const {
        for (u64 X = S; X; X &= X - 1) {
            const int a = lowbit(X);
            for (u64 Y = A[a] & S & ~(B1(a + 1) - 1); Y; Y &= Y - 1) {
                const u64 R = S & ~B1(a) & ~B1(lowbit(Y));
                for (u64 Z = R; Z; Z &= Z - 1) if (A[lowbit(Z)] & R) return true;
            }
        }
        return false;
    }
    void dfs(int i, u64 S, int k, u64 forb, int edges_in_S) {
        if (found.load(std::memory_order_relaxed) || stop_requested.load(std::memory_order_relaxed)) return;
        if (k == d) { if (!(must & ~S)) emit(S); return; }
        if (i == n || k + pc(allowed & ~(B1(i) - 1)) < d) return;
        const bool can = ((allowed >> i) & 1ULL) && !((forb >> i) & 1ULL);
        if ((must >> i) & 1ULL) { if (can) take(i, S, k, forb, edges_in_S); return; }
        if (can) take(i, S, k, forb, edges_in_S);
        dfs(i + 1, S, k, forb, edges_in_S);
    }
    void take(int i, u64 S, int k, u64 forb, int edges_in_S) {
        const u64 eS = A[i] & S, S2 = S | B1(i);
        const int e2 = edges_in_S + pc(eS);
        if (e2 >= 2 && two_disjoint_edges(S2)) return;                       // K1∨2K2（v が中心）
        if (eS & cen[i]) return;                                             // K1∨2K2（中心 c ∈ S、三角形 v-i-c）
        for (u64 X = eS; X; X &= X - 1) if ((cen[lowbit(X)] >> i) & 1ULL) return;   // K1∨2K2（中心 i）
        for (int u = 0; u < n; u++) if (pc(A[u] & S2) >= 3) return;          // K_{2,3}（v が 2 点の側）
        dfs(i + 1, S2, k + 1, forb | P3[i] | cod2[i], e2);                    // C5、K_{2,3}（v が 3 点の側）
    }
    void emit(u64 S) {
        u64 G[MAXV];
        for (int x = 0; x < n; x++) G[x] = A[x] | (((S >> x) & 1ULL) ? B1(n) : 0ULL);
        G[n] = S;
        if (final_level) {
            std::lock_guard<std::mutex> lock(wmutex);
            if (!found.load()) { for (int x = 0; x <= n; x++) witness[x] = G[x]; found.store(true); }
            return;
        }
        Rows c;
        if (!accept(n + 1, G, c) || !kids.insert(c).second) return;
        wk->level(n + 1, G);
    }
};

void Worker::level(int n, const u64 *A) {
    if (n == SPLIT && nthreads > 1 && (split_counter++ % nthreads) != id) return;
    if (found.load(std::memory_order_relaxed) || stop_requested.load(std::memory_order_relaxed)) return;
    int e = 0;
    for (int i = 0; i < n; i++) e += pc(A[i]);
    e /= 2;
    Extender E;
    E.wk = this; E.n = n; E.A = A; E.final_level = (n + 1 == target_n);
    E.prepare();
    int mind = MAXV;
    for (int x = 0; x < n; x++) mind = std::min(mind, E.deg[x]);
    const int m = n + 1;
    for (int d = std::max(0, T[m] - e); d <= n && d <= mind + 1; d++) {
        if (d * m > 2 * (e + d)) break;                                     // 新しい頂点は最小次数
        E.d = d; E.must = 0; E.allowed = 0;
        for (int x = 0; x < n; x++) {
            if (E.deg[x] == d - 1) E.must |= B1(x);
            if (E.deg[x] >= d - 1) E.allowed |= B1(x);
        }
        E.dfs(0, 0, 0, 0, 0);
        if (found.load() || stop_requested.load(std::memory_order_relaxed)) return;
    }
}

// t 本以上の辺を持つ n 頂点の F なしグラフがあるか
bool exists(int n, int t) {
    if (n == 1) { witness[0] = 0; return t <= 0; }
    target_n = n;
    T[n] = t;
    for (int k = n; k >= 2; k--) T[k - 1] = std::max(0, T[k] - (2 * T[k]) / k);
    found.store(false);
    stop_requested.store(false);
    std::vector<Worker> ws(static_cast<size_t>(nthreads));
    std::vector<std::exception_ptr> errors(static_cast<size_t>(nthreads));
    // Captured data outlives th. Reserve before launching any thread.
    std::vector<std::thread> th;
    th.reserve(static_cast<size_t>(nthreads));
    const auto join_all = [&th]() {
        for (auto &x : th) if (x.joinable()) x.join();
    };
    try {
        for (int w = 0; w < nthreads; w++) {
            ws[static_cast<size_t>(w)].id = w;
            th.emplace_back([&ws, &errors, w]() {
                const NautyWorkspace workspace;
                try {
                    const u64 a0[1] = {0};
                    ws[static_cast<size_t>(w)].level(1, a0);
                } catch (...) {
                    // exception_ptr avoids allocating an error-message string
                    // during allocation failure. Each thread owns its slot.
                    errors[static_cast<size_t>(w)] = std::current_exception();
                    stop_requested.store(true, std::memory_order_relaxed);
                }
            });
        }
    } catch (...) {
        stop_requested.store(true, std::memory_order_relaxed);
        join_all();
        throw;
    }
    join_all();
    for (const auto &error : errors) if (error) std::rethrow_exception(error);
    return found.load();
}

// 素朴な確認: 補グラフ G のどの 5 点集合にも G での次数 3 以上の頂点がある（元の条件）
bool check_original_condition(int n, const u64 *H) {
    const u64 all = (n == 64) ? ~0ULL : B1(n) - 1;
    int idx[5];
    if (n < 5) return true;
    for (idx[0] = 0; idx[0] < n; idx[0]++)
        for (idx[1] = idx[0] + 1; idx[1] < n; idx[1]++)
            for (idx[2] = idx[1] + 1; idx[2] < n; idx[2]++)
                for (idx[3] = idx[2] + 1; idx[3] < n; idx[3]++)
                    for (idx[4] = idx[3] + 1; idx[4] < n; idx[4]++) {
                        u64 S = 0;
                        for (int j = 0; j < 5; j++) S |= B1(idx[j]);
                        bool ok = false;
                        for (int j = 0; j < 5; j++) {
                            const u64 Gnb = all & ~H[idx[j]] & ~B1(idx[j]);   // 補グラフ G の近傍
                            if (pc(Gnb & S) >= 3) { ok = true; break; }
                        }
                        if (!ok) return false;
                    }
    return true;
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

int run(int M) {
#if !defined(HAVE_TLS) || !HAVE_TLS
    if (nthreads > 1)
        throw std::runtime_error("parallel execution requires TLS-enabled nauty; use -j 1");
#endif
    nauty_check(WORDSIZE, SETWORDSNEEDED(MAXV), MAXV, NAUTYVERSIONID);
    std::vector<int> ex(static_cast<size_t>(M + 1), 0);
    const auto t0 = std::time(nullptr);
    for (int n = 1; n <= M; n++) {
        const int pairs = n * (n - 1) / 2;
        const int prev = ex[static_cast<size_t>(n - 1)];
        const int U = (n <= 2) ? pairs : std::min(pairs, (n * prev) / (n - 2));   // 事実 (2)
        int t = U;
        while (t > prev && !exists(n, t)) t--;
        if (t == prev && !exists(n, t)) throw std::runtime_error("internal error: no graph at the lower bound");
        int e = 0;
        for (int i = 0; i < n; i++) e += pc(witness[i]);
        e /= 2;
        if (e < t || !check_original_condition(n, witness))
            throw std::runtime_error("internal error: the extremal graph failed the check");
        ex[static_cast<size_t>(n)] = t;
        const int a = pairs - t;
        if (verbose) {
            std::fprintf(stderr, "[n=%d: ex=%d, a(n)=%d; %lds; complement edges:", n, t, a,
                         static_cast<long>(std::time(nullptr) - t0));
            for (int i = 0; i < n; i++)
                for (u64 X = witness[i] & ~(B1(i + 1) - 1); X; X &= X - 1) std::fprintf(stderr, " %d-%d", i, lowbit(X));
            std::fprintf(stderr, "]\n");
        }
        const int rc = verbose ? std::printf("%d %d\n", n, a) : std::printf(n == 1 ? "%d" : ", %d", a);
        if (rc < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    }
    if (!verbose && (std::printf("\n") < 0 || std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int M = 30;
    for (int i = 1; i < argc; i++) {
        if (!std::strcmp(argv[i], "-v")) verbose = true;
        else if (!std::strcmp(argv[i], "-j") && i + 1 < argc && parse_int(argv[i + 1], 1, 256, &nthreads)) i++;
        else if (!std::strcmp(argv[i], "-h") || !std::strcmp(argv[i], "--help")) {
            std::printf("Usage: %s [-v] [-j P] [M]  (1 <= M <= %d, default 30)\n", argv[0], MMAX);
            return 0;
        } else if (!parse_int(argv[i], 1, MMAX, &M)) {
            std::fprintf(stderr, "Usage: %s [-v] [-j P] [M]  (1 <= M <= %d)\n", argv[0], MMAX);
            return 1;
        }
    }
    try {
        return run(M);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    } catch (...) {
        std::fprintf(stderr, "\nError: unknown exception; unfinished term is not certified\n");
        return 2;
    }
}
