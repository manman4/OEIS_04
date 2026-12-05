/*
 * Erdős Problem #150  (A403216)
 * a(n) = c(n) = n 頂点の単純グラフがもつ「極小な切断集合」の個数の最大値。
 *   切断集合: 取り除くと残りのグラフが非連結になる頂点集合（残りは 2 頂点以上）。
 *   極小: 包含関係で極小（真部分集合はどれも切断集合でない）。
 *   非連結なグラフでは空集合が唯一の極小な切断集合なので 1 個と数える。1 頂点のグラフは 0 個。
 * 各項の結果は標準エラーに 1 行ずつ書く。終了時には計算済みの項を
 * "0, 1, 1, 2, 5, ..." の形で標準出力に 1 行でまとめる（中断・エラー時も完了分のみ。ファイルは作らない）。
 * グラフの生成には nauty の geng を使う（パイプで読む）。
 *
 * 使う事実（どれも証明つき、結果を変えない）。
 *  (1) S が極小な切断集合 ⇔ G - S が非連結で、G - S のどの連結成分 C も N(C) = S（「full」）。
 *      証明: (⇒) s ∈ S について G - (S - s) は連結なので、s は G - S のすべての成分に隣接する。
 *      (⇐) s を戻すと s がすべての成分に隣接するので G - (S - s) は連結。部分集合 S' ⊂ S を除いても、
 *      ある s ∈ S - S' を含む G - S' は連結（G - (S - s) に加える点も各成分に隣接する）ので切断集合でない。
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
 *  ・graph6 の各行は埋め込み NUL・長さ・文字・頂点数を検査し、読み取りエラーと geng の終了状態も確かめる。
 *  ・異常・中断時は今回起動したワーカーと列挙器を停止し、未完了の項は出力しない。
 *
 * 検証: n <= 6 の全ラベル付きグラフと n=8 の全同型類で、全真部分集合を調べる独立実装と一致。
 *       n <= 12 の境界グラフ、直列・並列、読み取りエラー・不正入力・資源不足・中断を検査。
 *       通常実行の再確認は n <= 9。n=10..12 の全列挙は今回の検証対象外。
 *       strict warnings・Clang 静的解析・UBSan・integer sanitizer を実行。
 *       ASan は実行環境の初期化障害により未確認。
 *       時間の目安（CPU 時間）: n = 10 は約 3 分、n = 11 は約 9 時間（8 並列で約 1 時間強）、
 *       n = 12 は約 4 か月（8 並列で約 2 週間）。列挙数と 1 グラフあたりの処理量が増えるため。時間は環境に依存する見積もり。
 *
 * コンパイル: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403216_01.cpp -o 403216_01
 * 実行:       ./403216_01 [N [P]]   （N の既定値 10、1 <= N <= 12。P は並列プロセス数、既定値 1、1 <= P <= 64）
 *             geng のコマンド名は環境変数 GENG で指定できる（既定値 geng。Debian/Ubuntu では nauty-geng）。
 */
#include <cerrno>
#include <climits>
#include <csignal>
#include <poll.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>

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

volatile sig_atomic_t interrupted = 0;
void on_signal(int sig) { interrupted = sig; }

std::runtime_error os_error(const std::string &operation, int error = errno) {
    return std::runtime_error(operation + ": " + std::strerror(error) +
                              " (errno=" + std::to_string(error) + ")");
}
void check_interrupted() {
    if (interrupted) throw std::runtime_error("interrupted");
}
pid_t wait_child(pid_t pid, int &status) {
    pid_t got;
    do { got = waitpid(pid, &status, 0); }
    while (got < 0 && errno == EINTR && !interrupted);
    return got;
}
void check_exit(int status, const char *name) {
    if (WIFEXITED(status) && WEXITSTATUS(status) == 0) return;
    if (WIFEXITED(status))
        throw std::runtime_error(std::string(name) + " exited with status " + std::to_string(WEXITSTATUS(status)));
    if (WIFSIGNALED(status))
        throw std::runtime_error(std::string(name) + " terminated by signal " + std::to_string(WTERMSIG(status)));
    throw std::runtime_error(std::string(name) + " returned an unexpected wait status");
}

// 自分で起動した列挙器だけを所有し、例外でも停止・回収する。
struct Generator {
    pid_t pid = -1;
    int fd = -1;
    FILE *input = nullptr;
    Generator() = default;
    Generator(const Generator &) = delete;
    Generator &operator=(const Generator &) = delete;
    ~Generator() {
        if (pid > 0) (void)kill(pid, SIGKILL);
        if (input) (void)std::fclose(input);
        if (fd >= 0) (void)close(fd);
        if (pid > 0) {
            int status;
            while (waitpid(pid, &status, 0) < 0 && errno == EINTR) { }
        }
    }
    void finish() {
        FILE *stream = input;
        input = nullptr;
        if (std::fclose(stream) != 0) throw os_error("close geng stream");
        int status = 0;
        if (wait_child(pid, status) != pid) throw os_error("wait for geng");
        pid = -1; // 回収した PID に後からシグナルを送らない。
        check_exit(status, "geng");
    }
};

// 1 ワーカー: シェルを介さず geng を実行する。列挙器に結果用パイプを継承させない。
Result worker(const std::string &geng, const char *flags, int n, int r, int P, int result_fd = -1) {
    check_interrupted();
    const std::string order = std::to_string(n), part = std::to_string(r) + "/" + std::to_string(P);
    Generator gen;
    int pipefd[2];
    if (pipe(pipefd) != 0) throw os_error("create geng pipe");
    const pid_t pid = fork();
    if (pid < 0) {
        const int error = errno;
        (void)close(pipefd[0]); (void)close(pipefd[1]);
        throw os_error("fork geng", error);
    }
    if (pid == 0) {
        if (result_fd >= 0) (void)close(result_fd);
        (void)close(pipefd[0]);
        if (dup2(pipefd[1], STDOUT_FILENO) < 0) {
            const int error = errno;
            std::fprintf(stderr, "redirect geng output: %s (errno=%d)\n", std::strerror(error), error);
            _exit(126);
        }
        if (pipefd[1] != STDOUT_FILENO) (void)close(pipefd[1]);
        if (P > 1) execlp(geng.c_str(), geng.c_str(), flags, order.c_str(), part.c_str(), static_cast<char *>(nullptr));
        else execlp(geng.c_str(), geng.c_str(), flags, order.c_str(), static_cast<char *>(nullptr));
        const int error = errno;
        std::fprintf(stderr, "execute geng: %s (errno=%d); check GENG\n", std::strerror(error), error);
        _exit(127);
    }
    gen.pid = pid;
    (void)close(pipefd[1]);
    gen.fd = pipefd[0];
    gen.input = fdopen(gen.fd, "r");
    if (!gen.input) throw os_error("open geng stream");
    gen.fd = -1;
    Result res;
    char line[128];
    Graph g;
    for (;;) {
        check_interrupted();
        // fgets の終端以外の NUL も検出できるよう未使用部分を非ゼロで埋める。
        std::memset(line, 127, sizeof line);
        if (!std::fgets(line, sizeof line, gen.input)) {
            if (std::ferror(gen.input)) throw os_error("read geng stream");
            break;
        }
        const size_t length = std::strlen(line);
        if (std::memchr(line + length + 1, 0, sizeof line - length - 1))
            throw std::runtime_error("embedded NUL in graph6 record");
        if (!parse_graph6(line, g) || g.n != n) throw std::runtime_error("bad graph6 line from geng");
        if (res.graphs == ULLONG_MAX) throw std::runtime_error("graph counter overflow");
        res.graphs++;
        const long c = count_fast(g);
        if (c > res.best) {
            res.best = c;
            res.g6 = line;
            while (!res.g6.empty() && (res.g6.back() == '\n' || res.g6.back() == '\r')) res.g6.pop_back();
        }
    }
    gen.finish();
    return res;
}

struct Packet {
    long best;
    unsigned long long graphs;
    int n, job;
    char g6[128];
};
static_assert(sizeof(Packet) <= 512, "Worker result must fit the POSIX minimum PIPE_BUF");

void transfer(int fd, void *buffer, size_t size, bool writing) {
    auto *p = static_cast<unsigned char *>(buffer);
    while (size) {
        check_interrupted();
        const ssize_t got = writing ? write(fd, p, size) : read(fd, p, size);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) throw os_error(writing ? "write worker result" : "read worker result");
        if (got == 0) throw std::runtime_error(writing ? "worker result write made no progress" : "unexpected EOF in worker result");
        p += static_cast<size_t>(got); size -= static_cast<size_t>(got);
    }
}

// 各ワーカーとその列挙器は専用グループを共有する。PID は回収まで保持する。
struct ProcessPool {
    pid_t pids[PMAX] = {};
    int fds[PMAX];
    ProcessPool() { for (int &fd : fds) fd = -1; }
    ProcessPool(const ProcessPool &) = delete;
    ProcessPool &operator=(const ProcessPool &) = delete;
    ~ProcessPool() {
        for (pid_t pid : pids) if (pid > 0) {
            (void)kill(-pid, SIGTERM); (void)kill(-pid, SIGKILL);
        }
        for (int fd : fds) if (fd >= 0) (void)close(fd);
        for (pid_t pid : pids) if (pid > 0) {
            int status;
            while (waitpid(pid, &status, 0) < 0 && errno == EINTR) { }
        }
    }
};

// P=1 でも親が監督する。異常・中断時は起動済みの全グループを止めて回収する。
Result run_parallel(const std::string &geng, const char *flags, int n, int P) {
    ProcessPool pool;
    for (int r = 0; r < P; r++) {
        check_interrupted();
        int pfd[2];
        if (pipe(pfd) != 0) throw os_error("create worker result pipe");
        (void)std::fflush(nullptr);
        const pid_t pid = fork();
        if (pid < 0) {
            const int error = errno;
            (void)close(pfd[0]); (void)close(pfd[1]);
            throw os_error("fork worker", error);
        }
        if (pid == 0) {
            if (setpgid(0, 0) != 0) {
                const int error = errno;
                std::fprintf(stderr, "worker %d process group: %s (errno=%d)\n", r, std::strerror(error), error);
                _exit(3);
            }
            (void)signal(SIGINT, SIG_DFL); (void)signal(SIGTERM, SIG_DFL); (void)signal(SIGHUP, SIG_DFL);
            (void)close(pfd[0]);
            for (int fd : pool.fds) if (fd >= 0) (void)close(fd);
            int code = 0;
            try {
                Result res = worker(geng, flags, n, r, P, pfd[1]);
                Packet out{}; out.best = res.best; out.graphs = res.graphs; out.n = n; out.job = r;
                if (res.g6.size() >= sizeof out.g6) throw std::runtime_error("oversized worker witness");
                std::memcpy(out.g6, res.g6.c_str(), res.g6.size() + 1);
                transfer(pfd[1], &out, sizeof out, true);
            } catch (const std::exception &e) {
                std::fprintf(stderr, "\nworker %d: %s\n", r, e.what());
                code = 3;
            }
            (void)close(pfd[1]);
            _exit(code);
        }
        pool.pids[r] = pid;
        pool.fds[r] = pfd[0];
        (void)close(pfd[1]);
        if (setpgid(pid, pid) != 0 && errno != ESRCH) throw os_error("set worker process group");
    }
    pollfd fds[PMAX]{};
    for (int r = 0; r < P; r++) { fds[r].fd = pool.fds[r]; fds[r].events = POLLIN; }
    Result total;
    for (int remaining = P; remaining;) {
        check_interrupted();
        const int ready = poll(fds, static_cast<nfds_t>(P), -1);
        if (ready < 0 && errno == EINTR) continue;
        if (ready < 0) throw os_error("poll worker results");
        for (int r = 0; r < P; r++) if (fds[r].fd >= 0 && fds[r].revents) {
            Packet result{};
            transfer(fds[r].fd, &result, sizeof result, false);
            if (result.n != n || result.job != r || result.best < -1 || result.best > static_cast<long>(vb(n)) ||
                !std::memchr(result.g6, 0, sizeof result.g6) ||
                (result.graphs == 0 ? (result.best != -1 || result.g6[0] != 0) : (result.best < 0 || result.g6[0] == 0)))
                throw std::runtime_error("invalid worker result");
            if (result.graphs > ULLONG_MAX - total.graphs) throw std::runtime_error("total graph counter overflow");
            int status = 0;
            if (wait_child(pool.pids[r], status) != pool.pids[r]) throw os_error("wait for worker");
            pool.pids[r] = 0; // 完了パケット送信前に列挙器の終了・回収も確認済み。
            check_exit(status, "worker");
            (void)close(pool.fds[r]); pool.fds[r] = -1; fds[r].fd = -1;
            total.graphs += result.graphs;
            if (result.best > total.best) { total.best = result.best; total.g6 = result.g6; }
            --remaining;
        }
    }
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

void put_sequence(const long *values, int count) {
    if (count == 0) return;
    std::string line;
    for (int n = 1; n <= count; n++) {
        if (n > 1) line += ", ";
        line += std::to_string(values[n]);
    }
    line += '\n';
    if (std::fwrite(line.data(), 1, line.size(), stdout) != line.size() || std::fflush(stdout) != 0)
        throw std::runtime_error("write standard output failed");
}

int run(int N, int P) {
    const std::string geng = geng_name();
    long c[NMAX + 1];
    c[0] = 0;
    int completed = 0;
    try {
        for (int n = 1; n <= N; n++) {
            check_interrupted();
            long value;
            std::string details;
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
                details = "; biconnected graphs=" + std::to_string(r.graphs) +
                          "; witness=" + r.g6 + "; cut-vertex bound=" + std::to_string(bound);
                if (r.best >= bound) value = r.best;                 // 事実 (4)
                else {
                    Result rc = run_parallel(geng, "-cq", n, P);
                    value = rc.best > 1 ? rc.best : 1;
                    if (!parse_graph6(rc.g6.c_str(), g) || count_naive(g) != rc.best) throw std::runtime_error("witness check failed");
                    details = "; connected graphs=" + std::to_string(rc.graphs) + "; witness=" + rc.g6;
                }
            }
            check_interrupted();
            c[n] = value;
            completed = n;
            (void)std::fprintf(stderr, "n=%d: a(n)=%ld%s\n", n, value, details.c_str());
            (void)std::fflush(stderr);
        }
        check_interrupted();
    } catch (...) {
        (void)std::fprintf(stderr, "Stopped after n=%d; completed terms only.\n", completed);
        put_sequence(c, completed);
        throw;
    }
    put_sequence(c, completed);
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
    struct sigaction action{};
    action.sa_handler = on_signal;
    (void)sigemptyset(&action.sa_mask);
    if (sigaction(SIGINT, &action, nullptr) != 0 || sigaction(SIGTERM, &action, nullptr) != 0 ||
        sigaction(SIGHUP, &action, nullptr) != 0) {
        const int error = errno;
        std::fprintf(stderr, "install signal handlers: %s (errno=%d)\n", std::strerror(error), error);
        return 2;
    }
    try {
        return run(N, P);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return interrupted ? 128 + static_cast<int>(interrupted) : 2;
    }
}
