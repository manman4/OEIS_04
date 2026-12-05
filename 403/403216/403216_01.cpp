/*
 * Erdős Problem #150  (A403216)
 * a(n) = c(n) = n 頂点の単純グラフがもつ「極小な切断集合」の個数の最大値。
 *   切断集合: 取り除くと残りのグラフが非連結になる頂点集合（残りは 2 頂点以上）。
 *   極小: 包含関係で極小（真部分集合はどれも切断集合でない）。
 *   非連結なグラフでは空集合が唯一の極小な切断集合なので 1 個と数える。1 頂点のグラフは 0 個。
 * n = 1..N を計算し、"0, 1, 1, 2, 5, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * 経過は標準エラーに書く。グラフの生成には nauty の geng を使う（パイプで読む）。
 *
 * 使う事実（どれも証明つき、結果を変えない）。
 *  (1) S が極小な切断集合 ⇔ G - S が非連結で、G - S のどの連結成分 C も N(C) = S（「full」）。
 *      証明: (⇒) s ∈ S について G - (S - s) は連結なので、s は G - S のすべての成分に隣接する。
 *      (⇐) s を戻すと s がすべての成分に隣接するので G - (S - s) は連結。部分集合 S' ⊂ S を除いても、
 *      ある s ∈ S - S' を含む G - S' は連結（G - (S - s) の上位グラフ）なので切断集合でない。
 *      よって極小な切断集合 S の各点は、G - S の 2 点以上と隣接する（成分が 2 個以上あるため）。
 *  (2) 非連結なグラフ（n >= 2）は空集合だけをもつので 1 個。
 *  (3) 切断点 w をもつ連結グラフ G: G - w の成分の 1 つを D とし、G1 = G[D ∪ {w}]、G2 = G - D とする
 *      （頂点数 a = |D| + 1, b = n - |D|、a + b = n + 1、a, b >= 2）。{w} は極小な切断集合で、ほかの極小な
 *      切断集合 S は w を含まない（{w} ⊂ S になるため）。S が D と G2 - w の両方と交わると、w を含む成分以外の
 *      成分は片側にしか隣接せず (1) に反する（成分は 2 個以上あるので w を含まない成分がある）。よって
 *      S ⊆ D または S ⊆ V(G2) - w で、S はそれぞれ G1, G2 の極小な切断集合（w を含む成分は片側に制限しても
 *      連結で、近傍は変わらない）。したがって c(G) <= 1 + c(G1) + c(G2) <= 1 + c(a) + c(b)。
 *  (4) よって n >= 3 で、2 連結なグラフでの最大値 B(n) が max(1, max_{a+b=n+1, 2<=a<=b} (1 + c(a) + c(b)))
 *      以上なら c(n) = B(n)。満たさないときは連結グラフ全体を調べる（n <= 7 は最初から全グラフを調べる）。
 *  (5) 数えるときは (1) を使う。S の各点が S の外に 2 点以上の隣接点をもつことを先に確かめて、
 *      連結成分の計算を省く。
 *
 * 安全のための確認:
 *  ・geng が出したグラフの個数を、2 連結グラフの個数（A002218: n = 3..12 で 1, 3, 10, 56, 468, 7123,
 *    194066, 9743542, 900969091, 153620333545）と照合する。全グラフ・連結グラフを調べた n では照合しない。
 *  ・最大値を与えたグラフは、定義どおりの素朴な数え方（G - S が非連結で、どの s ∈ S についても
 *    G - (S - s) が連結）でも数え直し、一致を確かめる。
 *  ・graph6 の各行は長さ・文字・頂点数を検査し、geng の終了状態も確かめる。
 *
 * 検証: n <= 10 を、全グラフ（geng の出力すべて）を素朴な方法で数えた結果と照合した。
 *       n = 1..10: 0, 1, 1, 2, 5, 9, 14, 20, 28, 39
 *       時間の目安（CPU 時間）: n = 10 は約 3 分、n = 11 は約 9 時間（8 並列で約 1 時間強）、
 *       n = 12 は約 4 か月（8 並列で約 2 週間）。グラフ数（A002218）が n ごとに 100 倍以上に増えるため。
 *
 * コンパイル: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403216_01.cpp -o 403216_01
 * 実行:       ./403216_01 [N [P]]   （N の既定値 10、1 <= N <= 12。P は並列プロセス数、既定値 1、1 <= P <= 64）
 *             geng のコマンド名は環境変数 GENG で指定できる（既定値 geng。Debian/Ubuntu では nauty-geng）。
 */
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

namespace {

constexpr int NMAX = 12;
constexpr int PMAX = 64;

inline uint32_t vb(int i) { return 1u << i; }

struct Graph {
    int n = 0;
    uint32_t a[32] = {0};
};

// graph6 を読む（n <= 31）。不正なら false
bool parse_graph6(const char *s, Graph &g) {
    size_t len = std::strlen(s);
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r')) len--;
    if (len < 1) return false;
    const int n = s[0] - 63;
    if (n < 1 || n > 31) return false;
    const size_t bits = static_cast<size_t>(n) * static_cast<size_t>(n - 1) / 2;
    if (len != 1 + (bits + 5) / 6) return false;
    for (size_t i = 1; i < len; i++) if (s[i] < 63 || s[i] > 126) return false;
    g.n = n;
    for (int i = 0; i < 32; i++) g.a[i] = 0;
    size_t k = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, k++) {
            const int b = ((s[1 + k / 6] - 63) >> (5 - static_cast<int>(k % 6))) & 1;
            if (b) { g.a[i] |= vb(j); g.a[j] |= vb(i); }
        }
    // 余りのビットは 0 のはず
    for (; k < (len - 1) * 6; k++)
        if (((s[1 + k / 6] - 63) >> (5 - static_cast<int>(k % 6))) & 1) return false;
    return true;
}

inline uint32_t component(const uint32_t *a, uint32_t start, uint32_t within) {
    uint32_t c = start, f = start;
    while (f) {
        const int v = __builtin_ctz(f);
        f &= f - 1;
        const uint32_t nb = a[v] & within & ~c;
        c |= nb;
        f |= nb;
    }
    return c;
}

// 事実 (1)(5) による数え方
long count_fast(const Graph &g) {
    const int n = g.n;
    const uint32_t full = (n == 32) ? ~0u : (vb(n) - 1u);
    long c = 0;
    for (uint32_t S = 0; S <= full; S++) {
        const uint32_t left = full & ~S;
        if (__builtin_popcount(left) < 2) continue;
        bool ok = true;
        for (uint32_t X = S; X; X &= X - 1)
            if (__builtin_popcount(g.a[__builtin_ctz(X)] & left) < 2) { ok = false; break; }
        if (!ok) continue;
        const uint32_t c0 = component(g.a, left & (~left + 1u), left);
        if (c0 == left) continue;                          // 連結
        uint32_t rest = left;
        while (rest && ok) {
            const uint32_t cc = component(g.a, rest & (~rest + 1u), left);
            uint32_t N = 0;
            for (uint32_t X = cc; X; X &= X - 1) N |= g.a[__builtin_ctz(X)];
            if ((N & S) != S) ok = false;
            rest &= ~cc;
        }
        if (ok) c++;
        if (S == full) break;
    }
    return c;
}

// 定義どおりの素朴な数え方（確認用）
bool disconnected(const Graph &g, uint32_t keep) {
    if (__builtin_popcount(keep) < 2) return false;
    return component(g.a, keep & (~keep + 1u), keep) != keep;
}
long count_naive(const Graph &g) {
    const int n = g.n;
    const uint32_t full = vb(n) - 1u;
    long c = 0;
    for (uint32_t S = 0;; S++) {
        if (disconnected(g, full & ~S)) {
            bool minimal = true;
            for (uint32_t X = S; X && minimal; X &= X - 1)
                if (disconnected(g, full & ~(S & ~(X & (~X + 1u))))) minimal = false;
            if (minimal) c++;
        }
        if (S == full) break;
    }
    return c;
}

// A002218（2 連結グラフの個数）n = 0..12、n < 3 は使わない
const unsigned long long BICONNECTED[NMAX + 1] = {0, 0, 0, 1ULL, 3ULL, 10ULL, 56ULL, 468ULL, 7123ULL, 194066ULL,
                                                  9743542ULL, 900969091ULL, 153620333545ULL};

std::string geng_name() {
    const char *e = std::getenv("GENG");
    std::string s = (e && *e) ? e : "geng";
    for (char ch : s)
        if (ch == '\'' || ch == '\n') throw std::runtime_error("GENG must not contain quotes or newlines");
    return s;
}

struct Result {
    long best = -1;
    unsigned long long graphs = 0;
    std::string g6;
};

// 1 つの子プロセス: geng の出力（mod 分割の r 番目）を読み、最大値と個数と最良のグラフを返す
Result worker(const std::string &geng, const char *flags, int n, int r, int P) {
    char cmd[512];
    if (P > 1)
        std::snprintf(cmd, sizeof cmd, "'%s' %s %d %d/%d", geng.c_str(), flags, n, r, P);
    else
        std::snprintf(cmd, sizeof cmd, "'%s' %s %d", geng.c_str(), flags, n);
    FILE *fp = popen(cmd, "r");
    if (!fp) throw std::runtime_error("popen failed");
    Result res;
    char line[128];
    Graph g;
    while (std::fgets(line, sizeof line, fp)) {
        if (!parse_graph6(line, g) || g.n != n) { pclose(fp); throw std::runtime_error("bad graph6 line from geng"); }
        res.graphs++;
        const long c = count_fast(g);
        if (c > res.best) {
            res.best = c;
            res.g6 = line;
            while (!res.g6.empty() && (res.g6.back() == '\n' || res.g6.back() == '\r')) res.g6.pop_back();
        }
    }
    const int st = pclose(fp);
    if (st == -1 || !WIFEXITED(st) || WEXITSTATUS(st) != 0) throw std::runtime_error("geng failed (set GENG to the geng command)");
    return res;
}

// P 個のプロセスで分担し、結果をまとめる
Result run_parallel(const std::string &geng, const char *flags, int n, int P) {
    if (P == 1) return worker(geng, flags, n, 0, 1);
    std::vector<pid_t> pids;
    std::vector<int> fds;
    for (int r = 0; r < P; r++) {
        int pfd[2];
        if (pipe(pfd) != 0) throw std::runtime_error("pipe failed");
        std::fflush(nullptr);
        const pid_t pid = fork();
        if (pid < 0) throw std::runtime_error("fork failed");
        if (pid == 0) {
            close(pfd[0]);
            int code = 0;
            std::string out;
            try {
                Result res = worker(geng, flags, n, r, P);
                out = std::to_string(res.best) + " " + std::to_string(res.graphs) + " " + (res.g6.empty() ? "-" : res.g6) + "\n";
            } catch (const std::exception &e) {
                std::fprintf(stderr, "\nworker %d: %s\n", r, e.what());
                code = 3;
            }
            size_t off = 0;
            while (code == 0 && off < out.size()) {
                const ssize_t w = write(pfd[1], out.data() + off, out.size() - off);
                if (w < 0) { if (errno == EINTR) continue; code = 4; break; }
                off += static_cast<size_t>(w);
            }
            close(pfd[1]);
            _exit(code);
        }
        close(pfd[1]);
        pids.push_back(pid);
        fds.push_back(pfd[0]);
    }
    Result total;
    bool failed = false;
    for (int r = 0; r < P; r++) {
        std::string buf;
        char tmp[256];
        for (;;) {
            const ssize_t got = read(fds[static_cast<size_t>(r)], tmp, sizeof tmp);
            if (got < 0) { if (errno == EINTR) continue; failed = true; break; }
            if (got == 0) break;
            buf.append(tmp, static_cast<size_t>(got));
        }
        close(fds[static_cast<size_t>(r)]);
        int st = 0;
        while (waitpid(pids[static_cast<size_t>(r)], &st, 0) < 0) { if (errno != EINTR) { failed = true; break; } }
        if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) failed = true;
        long best = -1;
        unsigned long long graphs = 0;
        char g6[128] = {0};
        if (std::sscanf(buf.c_str(), "%ld %llu %127s", &best, &graphs, g6) != 3) { failed = true; continue; }
        total.graphs += graphs;
        if (best > total.best) { total.best = best; total.g6 = g6; }
    }
    if (failed) throw std::runtime_error("a worker failed");
    return total;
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

void put_term(int n, long v) {
    if (std::printf(n == 1 ? "%ld" : ", %ld", v) < 0 || std::fflush(stdout) != 0)
        throw std::runtime_error("write standard output failed");
}

int run(int N, int P) {
    const std::string geng = geng_name();
    long c[NMAX + 1];
    c[0] = 0;
    for (int n = 1; n <= N; n++) {
        long value;
        if (n == 1) value = 0;                                   // 1 頂点は切れない
        else if (n <= 7) {                                       // 全グラフを調べる
            Result r = run_parallel(geng, "-q", n, 1);
            value = r.best;
            Graph g;
            if (!parse_graph6(r.g6.c_str(), g) || count_naive(g) != r.best) throw std::runtime_error("witness check failed");
        } else {
            long bound = 1;                                      // 事実 (2)(3)
            for (int a = 2; a <= (n + 1) / 2; a++) {
                const int b = n + 1 - a;
                if (1 + c[a] + c[b] > bound) bound = 1 + c[a] + c[b];
            }
            Result r = run_parallel(geng, "-Cq", n, P);
            if (r.graphs != BICONNECTED[n])
                throw std::runtime_error("unexpected number of biconnected graphs from geng");
            Graph g;
            if (!parse_graph6(r.g6.c_str(), g) || count_naive(g) != r.best) throw std::runtime_error("witness check failed");
            std::fprintf(stderr, "[n=%d: %llu biconnected graphs, max %ld (%s), cut-vertex bound %ld]\n",
                         n, r.graphs, r.best, r.g6.c_str(), bound);
            if (r.best >= bound) value = r.best;                 // 事実 (4)
            else {
                Result rc = run_parallel(geng, "-cq", n, P);
                value = rc.best > 1 ? rc.best : 1;
                if (!parse_graph6(rc.g6.c_str(), g) || count_naive(g) != rc.best) throw std::runtime_error("witness check failed");
            }
        }
        c[n] = value;
        put_term(n, value);
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int N = 10, P = 1;
    if (argc == 2 && (!std::strcmp(argv[1], "--help") || !std::strcmp(argv[1], "-h"))) {
        std::printf("Usage: %s [N [P]] (1 <= N <= %d, default 10; 1 <= P <= %d, default 1)\n", argv[0], NMAX, PMAX);
        return 0;
    }
    if (argc > 3 || (argc >= 2 && !parse_int(argv[1], 1, NMAX, &N)) || (argc == 3 && !parse_int(argv[2], 1, PMAX, &P))) {
        std::fprintf(stderr, "Usage: %s [N [P]]; 1 <= N <= %d, 1 <= P <= %d.\n", argv[0], NMAX, PMAX);
        return 1;
    }
    try {
        return run(N, P);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
