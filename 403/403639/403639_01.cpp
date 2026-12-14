/*
 * A403639（Erdős Problem #635, t = 2）
 * a(N) = {1..N} の部分集合 A で、「a, b ∈ A, b - a >= 2 なら b - a は b を割らない」を満たすものの最大の大きさ。
 * N = 1, ..., M を計算し、b-file b403639_01.txt（1 行 "N a(N)"）に保存する。標準出力にも "1, 2, 3, 3, ..." の形で書く。
 * -v のときは標準出力を 1 行 1 項の "N a(N)" にする。N <= 64 と N が 1000 の倍数のときは、
 * 下界の構成と上界の被覆の要約も標準エラーに書く。
 *
 * 保存の安全性:
 *  - b403639_01.txt.lock を flock して、同時に 2 つ動かないようにする。
 *  - 既存の b403639_01.txt があれば読み、改行で終わる行だけを使う。番号が 1 から連続、ceil(N/2) <= a(N) <= N、
 *    隣の差が 0 か 1 であることを確かめ、おかしければファイルを変えずに止める。
 *  - 既存の値は使わず N = 1 から照合する。食い違えばファイルを変えずに止める。
 *    M より後ろの既存の項は照合せず、ファイルをそのまま残す。
 *  - 書き込みは同じフォルダの一時ファイル（mkstemp）に全体を書き、fflush・fsync・fclose を確かめてから rename で置き換える。
 *    新しい確定項があれば N が 100000 の倍数のときと最後に保存する。
 *    中断しても最後に保存したファイルが残り、未確定の項は追加されない。
 *  - b403639_01.txt がシンボリックリンクや通常ファイル以外なら、読み書きしない。
 *
 * 使う事実（証明つき）:
 *  (1) 衝突グラフ G_N: 頂点 1..N、a < b を b - a >= 2 かつ (b - a) | b のとき結ぶ（(b - a) | b ⇔ (b - a) | a）。
 *      a(N) は G_N の最大独立集合の大きさ。
 *  (2) 下界: A_0 = {奇数} ∪ {2^k : k は奇数, 2^k <= N} は独立。
 *        奇数どうし: b - a は偶数で a は奇数なので割らない。
 *        奇数 o と 2^k: 差 d は奇数で、d | o なら d | 2^k でもあるので d = 1（差 2 以上でない）。
 *        2^i < 2^j（i, j 奇数, j >= i + 2）: 差 2^i(2^{j-i} - 1) は 2^i を割らない。
 *      よって a(N) >= L(N) := ceil(N/2) + s(N), s(N) = #{奇数 k >= 1 : 2^k <= N}。
 *  (3) 上界: G_N の頂点を c 個のクリークで覆えれば、独立集合は各クリークから 1 点以下なので a(N) <= c。
 *      このプログラムは、L(N) 個のクリークによる被覆を作って確かめる。形は
 *        各奇数 o について {o} ∪ (o に割り当てた偶数)、および s(N) 個の偶数だけのクリーク（「枠」）。
 *      各偶数 b を「b と隣接する奇数」か枠に割り当て、同じ所に割り当てた偶数どうしが隣接すれば、これはクリーク被覆で、
 *      個数は ceil(N/2) + s(N) = L(N)。b = 2^e q（q 奇数）と隣接する奇数は b ± d（d は q の 3 以上の約数）。
 *  (4) 被覆の作り方: N を 1 ずつ増やし、前の被覆を直して使う（既存の頂点どうしの隣接関係は変わらない）。
 *        N が奇数: {N} を加える。N = 2^k（k 奇数）: 新しい枠 {N} を加える。それ以外の偶数: N を割り当て、
 *        衝突（同じ所の隣接しない 2 点）がなくなるまで、衝突している偶数を衝突が最少になる所へ移す（min-conflicts、
 *        直前に動かした所へは少しの間戻さない、乱数は固定の種）。
 *      作り方は発見的だが、結果の被覆は毎回確かめる: 変更のあった所の全組の隣接、割り当て先の奇数との隣接、
 *      枠の数 s(N)、全部の偶数が割り当て済みであること。確かめた被覆があれば a(N) = L(N) が確定する。
 *      決められた手数で被覆が見つからなければ、その N で止めて知らせる（確定しない値は出力しない）。
 *
 * 結果: N <= 10^6 で被覆が見つかり、a(N) = floor((N+1)/2) + s(N)。
 *   N = 1..50: 1, 2, 3, 3, 4, 4, 5, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17,
 *              17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28
 *   別に確かめたこと: N <= 160 は CP-SAT（最大独立集合）、N <= 200 と N = 300, 400 は最大流による分枝限定の
 *   厳密解と一致。N <= 120 では CP-SAT で最小クリーク被覆の大きさも L(N) と一致。
 *   時間の目安（1 コア）: N = 10^5 まで約 0.6 秒、10^6 まで約 1.5 分。
 *
 * コンパイル: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 403639_01.cpp -o 403639_01
 *            （mac は clang++ でも同じ）
 * 実行:       ./403639_01 [-v] [M]   （M: 最後の N、既定値 10000、1 <= M <= 100000000）
 *             既定では N <= 10000 を約 0.1 秒で計算し、b403639_01.txt に保存する。
 */
#include <algorithm>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
#include <cerrno>
#include <cctype>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

bool verbose = false;
constexpr long long MAX_REPAIR_ATTEMPTS_PER_N = 50000000;   // 1 つの N で許す修復の試行回数

inline bool adjacent(int a, int b) {              // 事実 (1)
    if (a > b) std::swap(a, b);
    const int d = b - a;
    return d >= 2 && a % d == 0;
}

struct Cover {
    int N = 0;
    std::vector<int> spf;                         // 最小素因数（奇数の約数を列挙する）
    std::vector<int> host;                        // 偶数 b の割り当て先: 奇数 o (> 0) または枠 -(i+1)
    std::vector<std::vector<int>> mem_odd;        // 奇数 o に割り当てた偶数
    std::vector<std::vector<int>> mem_slot;       // 枠 i の偶数
    std::vector<int> dirty;                       // この N で変更のあった割り当て先
    std::mt19937_64 rng{12345};
    long long total_repair_attempts = 0;
    int assigned = 0;                             // 割り当て済みの偶数の数

    explicit Cover(int M) : spf(static_cast<size_t>(M) + 1, 0), host(static_cast<size_t>(M) + 1, 0),
                            mem_odd(static_cast<size_t>(M) + 1) {
        for (int i = 2; i <= M; i++)
            if (spf[static_cast<size_t>(i)] == 0)
                for (long long j = i; j <= M; j += i)
                    if (spf[static_cast<size_t>(j)] == 0) spf[static_cast<size_t>(j)] = i;
    }
    std::vector<int> &members(int h) {
        return h > 0 ? mem_odd[static_cast<size_t>(h)] : mem_slot[static_cast<size_t>(-h - 1)];
    }
    // b の割り当て先の候補（事実 (3)）
    void hosts(int b, std::vector<int> &out) {
        out.clear();
        int q = b;
        while (q % 2 == 0) q /= 2;
        std::vector<int> divs{1};
        while (q > 1) {
            const int p = spf[static_cast<size_t>(q)];
            int e = 0;
            while (q % p == 0) { q /= p; e++; }
            const size_t sz = divs.size();
            int pk = 1;
            for (int k = 1; k <= e; k++) {
                pk *= p;
                for (size_t i = 0; i < sz; i++) divs.push_back(divs[i] * pk);
            }
        }
        for (int d : divs) {
            if (d < 3) continue;
            out.push_back(b - d);
            if (b + d <= N) out.push_back(b + d);
        }
        for (size_t i = 0; i < mem_slot.size(); i++) out.push_back(-static_cast<int>(i) - 1);
    }
    int conflicts(int b, int h) {
        int c = 0;
        for (int x : members(h)) if (x != b && !adjacent(b, x)) c++;
        return c;
    }
    void assign(int b, int h) {
        host[static_cast<size_t>(b)] = h;
        members(h).push_back(b);
        assigned++;
        dirty.push_back(h);
    }
    void unassign(int b) {
        const int h = host[static_cast<size_t>(b)];
        std::vector<int> &m = members(h);
        m.erase(std::find(m.begin(), m.end(), b));
        host[static_cast<size_t>(b)] = 0;
        assigned--;
        dirty.push_back(h);
    }
    // 偶数 N を加えて衝突をなくす（事実 (4)）
    bool add_even(int b) {
        std::vector<int> hs;
        hosts(b, hs);
        int bestc = 1 << 30, besth = 0;
        for (int h : hs) {
            const int c = conflicts(b, h);
            if (c < bestc || (c == bestc && (rng() & 1))) { bestc = c; besth = h; }
        }
        if (besth == 0) return false;
        assign(b, besth);
        std::vector<int> bad;
        auto refresh = [&](int x) { if (conflicts(x, host[static_cast<size_t>(x)]) > 0) bad.push_back(x); };
        refresh(b);
        std::unordered_map<long long, long long> tabu;
        long long it = 0;
        while (true) {
            // 衝突している偶数の一覧を整理
            std::vector<int> cur;
            for (int x : bad) if (host[static_cast<size_t>(x)] != 0 && conflicts(x, host[static_cast<size_t>(x)]) > 0) cur.push_back(x);
            std::sort(cur.begin(), cur.end());
            cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
            bad.swap(cur);
            if (bad.empty()) break;
            if (++it > MAX_REPAIR_ATTEMPTS_PER_N) return false;
            const int x = bad[static_cast<size_t>(rng() % bad.size())];
            const int from = host[static_cast<size_t>(x)];
            hosts(x, hs);
            int bc = 1 << 30, bh = 0;
            for (int h : hs) {
                if (h == from) continue;
                const auto tk = tabu.find(static_cast<long long>(x) * 4000000007LL + h);
                if (tk != tabu.end() && tk->second > it) continue;
                const int c = conflicts(x, h);
                if (c < bc || (c == bc && (rng() & 1))) { bc = c; bh = h; }
            }
            if (bh == 0) continue;                                   // 移せる所がない（他を動かして待つ）
            unassign(x);
            tabu[static_cast<long long>(x) * 4000000007LL + from] = it + 10;
            assign(x, bh);
            bad.push_back(x);
            for (int y : members(bh)) if (y != x && !adjacent(x, y)) bad.push_back(y);
        }
        total_repair_attempts += it;
        return true;
    }
    // 変更のあった所を確かめる（事実 (3)）
    void verify_dirty() {
        std::sort(dirty.begin(), dirty.end());
        dirty.erase(std::unique(dirty.begin(), dirty.end()), dirty.end());
        for (int h : dirty) {
            const std::vector<int> &m = members(h);
            for (size_t i = 0; i < m.size(); i++) {
                const int x = m[i];
                if (x < 2 || x > N || x % 2 != 0 || host[static_cast<size_t>(x)] != h)
                    throw std::runtime_error("internal error: bad assignment");
                if (h > 0 && (h % 2 == 0 || h > N || !adjacent(x, h)))
                    throw std::runtime_error("internal error: an even number is not adjacent to its odd host");
                for (size_t j = i + 1; j < m.size(); j++)
                    if (!adjacent(x, m[j])) throw std::runtime_error("internal error: a group is not a clique");
            }
        }
        dirty.clear();
    }
};

int s_of(int N) {                                  // #{奇数 k : 2^k <= N}
    int s = 0;
    for (int k = 1; k < 31 && (1LL << k) <= N; k += 2) s++;
    return s;
}

// 下界の集合 A_0 が独立であることを素朴に確かめる（小さい N だけ）
void check_lower_bound_small(int N) {
    std::vector<int> A;
    for (int v = 1; v <= N; v++) {
        bool in = (v % 2 == 1);
        for (int k = 1; k < 31; k += 2) if ((1LL << k) == v) in = true;
        if (in) A.push_back(v);
    }
    for (size_t i = 0; i < A.size(); i++)
        for (size_t j = i + 1; j < A.size(); j++)
            if (adjacent(A[i], A[j])) throw std::runtime_error("internal error: the lower-bound set is not independent");
    if (static_cast<int>(A.size()) != (N + 1) / 2 + s_of(N)) throw std::runtime_error("internal error: lower-bound size");
}

bool parse_int(const char *text, long long lo, long long hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long long v = std::strtoll(text, &end, 10);
    if (errno == ERANGE || *end || v < lo || v > hi) return false;
    *value = static_cast<int>(v);
    return true;
}


const char *const BFILE = "b403639_01.txt";
const char *const LOCKFILE = "b403639_01.txt.lock";

[[noreturn]] void fail(const std::string &msg) { throw std::runtime_error(msg); }

void lock_or_die() {                               // 閉じずに持ち続ける（終了で解放）
    const int fd = open(LOCKFILE, O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0644);
    if (fd < 0) fail(std::string("cannot open ") + LOCKFILE + ": " + std::strerror(errno));
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_nlink != 1) fail(std::string(LOCKFILE) + " is not a plain file");
    if (flock(fd, LOCK_EX | LOCK_NB) != 0) fail("another run holds the lock " + std::string(LOCKFILE));
}

// 既存の b-file を読む（無ければ空）。値は照合にだけ使い、計算には使わない。
std::vector<int> read_existing() {
    std::vector<int> v{0};                         // v[N] = a(N)、v[0] は未使用
    const int fd = open(BFILE, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) {
        if (errno == ENOENT) return v;
        fail(std::string("cannot open ") + BFILE + ": " + std::strerror(errno));
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_nlink != 1) { close(fd); fail(std::string(BFILE) + " is not a plain file"); }
    std::string text;
    char buf[1 << 16];
    for (;;) {
        const ssize_t r = read(fd, buf, sizeof buf);
        if (r < 0) {
            if (errno == EINTR) continue;
            const int error = errno;
            close(fd);
            fail(std::string("read failed: ") + std::strerror(error));
        }
        if (r == 0) break;
        text.append(buf, static_cast<size_t>(r));
    }
    close(fd);
    size_t pos = 0;
    while (true) {
        const size_t nl = text.find('\n', pos);
        if (nl == std::string::npos) break;        // 改行で終わらない最後の行は捨てる
        const std::string line = text.substr(pos, nl - pos);
        pos = nl + 1;
        const char *field = line.data();
        const char *const end = field + line.size();
        auto at_space = [&]() {
            return field != end && std::isspace(static_cast<unsigned char>(*field));
        };
        auto read_number = [&](int &value) {
            while (at_space()) ++field;
            if (field != end && *field == '+') ++field;
            if (field == end || *field < '0' || *field > '9') return false;
            const auto parsed = std::from_chars(field, end, value);
            field = parsed.ptr;
            return parsed.ec == std::errc{};
        };
        int n = 0, a = 0;
        if (!read_number(n) || !at_space() || !read_number(a) || field != end)
            fail(std::string(BFILE) + ": malformed or out-of-range integer at line " + std::to_string(v.size()));
        if (n > 100000000 || static_cast<size_t>(n) != v.size())
            fail(std::string(BFILE) + ": line numbers are not 1, 2, 3, ...: " + line);
        if (a < (n + 1) / 2 || a > n) fail(std::string(BFILE) + ": value out of range: " + line);
        if (n > 1 && a - v.back() != 0 && a - v.back() != 1) fail(std::string(BFILE) + ": consecutive values differ by not 0 or 1: " + line);
        v.push_back(a);
    }
    return v;
}

// 既存の全項を照合し、新しい確定項が加わった時点でだけ保存する。
void save(const std::vector<int> &computed) {
    struct stat st;
    if (lstat(BFILE, &st) == 0 && (!S_ISREG(st.st_mode) || st.st_nlink != 1)) fail(std::string(BFILE) + " is not a plain file; not replaced");
    char tmpl[] = "b403639_01.txt.XXXXXX";
    const int fd = mkstemp(tmpl);
    if (fd < 0) fail(std::string("mkstemp failed: ") + std::strerror(errno));
    FILE *f = fdopen(fd, "w");
    if (!f) { close(fd); unlink(tmpl); fail("fdopen failed"); }
    bool ok = true;
    for (size_t n = 1; n < computed.size() && ok; n++)
        ok = std::fprintf(f, "%zu %d\n", n, computed[n]) > 0;
    ok = ok && std::fflush(f) == 0 && fsync(fd) == 0;
    ok = (std::fclose(f) == 0) && ok;
    if (!ok || chmod(tmpl, 0644) != 0 || rename(tmpl, BFILE) != 0) {
        const int e = errno;
        unlink(tmpl);
        fail(std::string("writing ") + BFILE + " failed: " + std::strerror(e));
    }
}

int run(int M) {
    lock_or_die();
    const std::vector<int> old = read_existing();
    std::vector<int> computed{0};
    bool dirty_file = false;                        // まだ保存していない新しい項がある
    auto checkpoint = [&]() {
        if (dirty_file) { save(computed); dirty_file = false; }
    };
    auto report_file_status = [&]() {
        const size_t checked = computed.size() - 1;
        const size_t previous_last = old.size() - 1;
        if (checked > previous_last) {
            std::fprintf(stderr, "Saved verified a(1..%zu) to %s.\n", checked, BFILE);
        } else if (checked > 0) {
            std::fprintf(stderr, "Verified a(1..%zu) against %s.\n", checked, BFILE);
        }
        if (checked < previous_last)
            std::fprintf(stderr, "Existing a(%zu..%zu) were preserved without rechecking.\n",
                         checked + 1, previous_last);
    };
    Cover C(M);
    for (int N = 1; N <= M; N++) {
        C.N = N;
        const int s = s_of(N);
        if (N % 2 == 0) {
            const bool new_slot = (N & (N - 1)) == 0 && s > static_cast<int>(C.mem_slot.size());
            if (new_slot) {
                C.mem_slot.emplace_back();
                C.assign(N, -static_cast<int>(C.mem_slot.size()));
            } else if (!C.add_even(N)) {
                if (!verbose && std::printf("\n") < 0) throw std::runtime_error("write standard output failed");
                checkpoint();
                std::fprintf(stderr, "Stopped: no clique cover of size L(N) was found for N = %d within the repair limit.\n", N);
                report_file_status();
                return 3;
            }
        }
        if (static_cast<int>(C.mem_slot.size()) != s) throw std::runtime_error("internal error: wrong number of slots");
        C.verify_dirty();
        if (N <= 200) check_lower_bound_small(N);
        if (C.assigned != N / 2) throw std::runtime_error("internal error: an even number is unassigned");
        const int a = (N + 1) / 2 + s;                 // 下界 = 上界
        if (static_cast<size_t>(N) < old.size() && old[static_cast<size_t>(N)] != a) {
            fail(std::string(BFILE) + " has a(" + std::to_string(N) + ") = " + std::to_string(old[static_cast<size_t>(N)]) +
                 " but the computed value is " + std::to_string(a) + "; the file was not changed");
        }
        computed.push_back(a);
        if (static_cast<size_t>(N) >= old.size()) dirty_file = true;
        if (N % 100000 == 0) checkpoint();
        if (verbose && (N % 1000 == 0 || N <= 64)) {
            size_t maxg = 1;
            for (int o = 1; o <= N; o += 2) maxg = std::max(maxg, C.mem_odd[static_cast<size_t>(o)].size() + 1);
            for (const auto &slot : C.mem_slot) maxg = std::max(maxg, slot.size());
            std::fprintf(stderr, "[N=%d: a(N)=%d = %d odd + %d powers 2^k (k odd); clique cover of size %d verified "
                                 "(largest clique %zu, total repair attempts %lld)]\n",
                         N, a, (N + 1) / 2, s, a, maxg, C.total_repair_attempts);
        }
        const int rc = verbose ? std::printf("%d %d\n", N, a) : std::printf(N == 1 ? "%d" : ", %d", a);
        if (rc < 0 || (N % 1000 == 0 && std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
    }
    if ((!verbose && std::printf("\n") < 0) || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    checkpoint();
    report_file_status();
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int M = 10000;
    int i = 1;
    if (i < argc && (!std::strcmp(argv[i], "--help") || !std::strcmp(argv[i], "-h"))) {
        std::printf("Usage: %s [-v] [M]  (1 <= M <= 100000000; default 10000)\n"
                    "Computes A403639(1..M) and saves it to %s.\n", argv[0], BFILE);
        return 0;
    }
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 1, 100000000, &M))) {
        std::fprintf(stderr, "Usage: %s [-v] [M]  (1 <= M <= 100000000; default 10000)\n", argv[0]);
        return 1;
    }
    try {
        return run(M);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
