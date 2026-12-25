// A402328: Maximum size of a subset S of {1, ..., n} such that every positive
// integer m has at most two representations m = x - y with x, y in S.
//
// Call a finite set of integers admissible if every positive m has at most two
// representations m = x - y with x, y in the set. Admissibility is preserved by
// translations, by the reflection x -> c - x, and by taking subsets.
//
// Facts used by the search (all proved here):
// (F1) a(n-1) <= a(n) <= a(n-1) + 1 for n >= 2. Enlarging the interval keeps
//      all old sets admissible. Removing n loses at most one element.
// (F2) Let k = a(n-1) + 1. Every admissible k-subset S of {1..n} contains 1 and n.
//      It contains n, since otherwise S lies in {1..n-1}; if min S = s > 1, then
//      S - (s - 1) is an admissible k-subset of {1..n-1}. Both contradict a(n-1) < k.
// (F3) An admissible subset of L consecutive integers has at most a(L) elements
//      (translate it into {1..L}). Hence a(n) <= a(j) + a(n-j) for 0 < j < n, and in
//      the search: if y is the next element and r elements of S lie in [y, n],
//      then a(n - y + 1) >= r.
// (F4) With 1 = s_1 < s_2 < ... < s_k = n, the reflection x -> n + 1 - x maps S to
//      an admissible k-set with 1 and n whose first and last gaps are exchanged.
//      So we may assume s_2 - 1 <= n - s_{k-1}, i.e. every s_i < n is <= n + 1 - s_2.
// (F5) For 1 <= m < n there are n - m possible pairs with difference m.
//      At most min(2, n - m) of them occur in an admissible set. Summing gives
//      k(k-1)/2 <= 2(n-2) + 1 = 2n - 3 for n >= 2.
// Only values a(L), L < n, computed in this run are used in (F3). Saved values are
// never used as bounds. Each search witness is checked by direct counting.
//
// Search. The elements 1 and n are fixed and the others are added in increasing
// order. For every difference the program keeps two bitsets, "occurs at least once"
// and "occurs twice". The differences y - s with s < y chosen are one shifted copy
// of the reversed chosen set; n - y is added separately. A third bitset holds the
// positions that are not yet excluded (see "cand" below); it limits the choices and
// gives a counting bound.
// OpenMP splits the search after the first two free elements (one for k = 3).
//
// Build:  g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror
//             -fopenmp 402328_01.cpp -o 402328_01
//         (macOS with Homebrew GCC: g++-14 ...). -DMAXN=... changes the largest n
//         (default 127, compile-time range 2..4095).
// Usage:  ./402328_01 N        computes a(1..N)
// Output: the terms on stdout as "1, 2, 3, 3, ...", and the b-file b402328_01.txt
//         ("n a(n)" per line), rewritten safely after each new term.
// Restart: each run recomputes from n = 1 and checks saved terms through N.
//         A final newline is optional. A malformed row, an index above MAXN,
//         or a mismatch stops the run without replacing the b-file.
//         Saved rows beyond N are retained without recomputing those terms.
// Progress: stdout shows each term as the current run completes it.
//           'tail -n 1 b402328_01.txt' shows the last saved term, which may be
//           ahead of the current run during recomputation.
#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <omp.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

#ifndef MAXN
#define MAXN 127 // largest n; crossing a 64-bit word boundary can increase the cost
#endif
static_assert(MAXN >= 2 && MAXN <= 4095, "MAXN out of range");

namespace {

constexpr int maxN = MAXN;
constexpr const char *bfileName = "b402328_01.txt";
constexpr const char *lockName = "b402328_01.txt.lock";

using Terms = std::vector<int>; // terms[n] = a(n), terms[0] unused
using u64 = std::uint64_t;

// Bit set for 0..64*words-1, words chosen so that maxN fits.
class Bits {
public:
    static constexpr int words = maxN / 64 + 1;

    void set(int i) { w_[static_cast<std::size_t>(i >> 6)] |= u64{1} << (i & 63); }
    bool test(int i) const { return (w_[static_cast<std::size_t>(i >> 6)] >> (i & 63)) & 1; }
    bool any() const {
        for (const u64 x : w_)
            if (x != 0)
                return true;
        return false;
    }
    int count() const {
        int c = 0;
        for (const u64 x : w_)
            c += __builtin_popcountll(x);
        return c;
    }
    // Least element >= i, or -1. Callers pass nonnegative indices.
    int next(int i) const {
        const int first = i >> 6;
        for (int k = first; k < words; ++k) {
            u64 x = w_[static_cast<std::size_t>(k)];
            if (k == first)
                x &= shiftLeft(~u64{0}, i & 63);
            if (x != 0)
                return 64 * k + __builtin_ctzll(x);
        }
        return -1;
    }
    // Removes all elements <= i.
    void clearUpTo(int i) {
        const int k = i >> 6;
        for (int j = 0; j < k; ++j)
            w_[static_cast<std::size_t>(j)] = 0;
        const int b = (i & 63) + 1;
        w_[static_cast<std::size_t>(k)] &= b == 64 ? 0 : shiftLeft(~u64{0}, b);
    }
    Bits shiftedUp(int d) const { // {x + d : x + d < 64 * words}
        Bits r;
        const int q = d >> 6, b = d & 63;
        for (int j = words - 1; j >= q; --j) {
            u64 x = shiftLeft(w_[static_cast<std::size_t>(j - q)], b);
            if (b != 0 && j - q > 0)
                x |= w_[static_cast<std::size_t>(j - q - 1)] >> (64 - b);
            r.w_[static_cast<std::size_t>(j)] = x;
        }
        return r;
    }
    Bits shiftedDown(int d) const { // {x - d : x >= d}
        Bits r;
        const int q = d >> 6, b = d & 63;
        for (int j = 0; j + q < words; ++j) {
            u64 x = w_[static_cast<std::size_t>(j + q)] >> b;
            if (b != 0 && j + q + 1 < words)
                x |= shiftLeft(w_[static_cast<std::size_t>(j + q + 1)], 64 - b);
            r.w_[static_cast<std::size_t>(j)] = x;
        }
        return r;
    }
    Bits operator&(const Bits &o) const { return combine(o, [](u64 x, u64 y) { return x & y; }); }
    Bits operator|(const Bits &o) const { return combine(o, [](u64 x, u64 y) { return x | y; }); }
    Bits without(const Bits &o) const { return combine(o, [](u64 x, u64 y) { return x & ~y; }); }

private:
    // Keep only bits whose shifted position is in this word (0 <= b < 64).
    static u64 shiftLeft(u64 x, int b) {
        return (x & (~u64{0} >> b)) << b;
    }

    template <class F> Bits combine(const Bits &o, F f) const {
        Bits r;
        for (std::size_t j = 0; j < static_cast<std::size_t>(words); ++j)
            r.w_[j] = f(w_[j], o.w_[j]);
        return r;
    }
    std::array<u64, static_cast<std::size_t>(words)> w_{};
};

// ------------------------------------------------------------------ search

struct State {
    Bits chosen;   // chosen elements below n
    Bits rev;      // bit maxN - s for every chosen s < n
    Bits once;     // differences occurring at least once
    Bits twice;    // differences occurring twice
    Bits cand;     // positions z, last < z < n, not yet excluded (see below)
    int last;      // largest chosen element below n
    int count;     // number of chosen elements, 1 and n included
    int second;    // s_2, or 0 if not chosen yet
};
// cand: z is removed as soon as z - s or n - z, for a chosen s < z, occurs twice.
// Counts only grow, so every later element below n lies in cand. Hence a state
// needing r more elements below n is dead if cand has fewer than r elements.

class Search {
public:
    Search(const Terms &a, int n, int k, std::atomic<bool> &stop)
        : n_(n), k_(k), stop_(stop) {
        // minSpan_[t] = least L < n with a(L) >= t, or n + 1 if there is none.
        minSpan_.assign(static_cast<std::size_t>(k + 2), n + 1);
        for (int t = 0; t <= k + 1; ++t)
            for (int len = 1; len < n; ++len)
                if (a[static_cast<std::size_t>(len)] >= t) {
                    minSpan_[static_cast<std::size_t>(t)] = len;
                    break;
                }
    }

    State start() const {
        State s;
        s.chosen.set(1);
        s.rev.set(maxN - 1);
        s.once.set(n_ - 1);
        for (int z = 2; z < n_; ++z)
            s.cand.set(z);
        s.last = 1;
        s.count = 2;
        s.second = 0;
        return s;
    }

    // Candidates for the next element: elements of cand from last+1 to limit(s).
    int limit(const State &s) const {
        const int r = k_ - s.count; // elements still to choose below n
        int y = std::min(n_ - 1, n_ + 1 - minSpan_[static_cast<std::size_t>(r + 1)]); // (F3)
        if (s.second != 0)
            y = std::min(y, n_ + 1 - s.second); // (F4)
        else
            y = std::min(y, (n_ + 1) / 2); // (F4) for y = s_2 itself
        return y;
    }

    // Adds y to s, or returns false if a difference would occur three times
    // or too few candidates remain.
    bool add(const State &s, int y, State &out) const {
        const Bits diffs = s.rev.shiftedDown(maxN - y); // all y - s_i
        if ((diffs & s.twice).any())
            return false;
        out.twice = s.twice | (diffs & s.once);
        out.once = s.once | diffs;
        const int t = n_ - y;
        if (out.twice.test(t))
            return false;
        if (out.once.test(t))
            out.twice.set(t);
        out.once.set(t);
        out.count = s.count + 1;

        // New exclusions: z = y + d for every d occurring twice, and z = s + d,
        // z = n - d for the chosen s < y and every newly saturated d.
        Bits gone = out.twice.shiftedUp(y);
        const Bits fresh = out.twice.without(s.twice);
        for (int d = fresh.next(0); d >= 0; d = fresh.next(d + 1)) {
            gone = gone | s.chosen.shiftedUp(d);
            if (n_ - d > y)
                gone.set(n_ - d);
        }
        out.cand = s.cand.without(gone);
        out.cand.clearUpTo(y);
        if (out.cand.count() < k_ - out.count)
            return false;

        out.chosen = s.chosen;
        out.chosen.set(y);
        out.rev = s.rev;
        out.rev.set(maxN - y);
        out.last = y;
        out.second = s.second != 0 ? s.second : y;
        return true;
    }

    bool complete(const State &s) const { return s.count == k_; }

    // Depth-first search below s. Returns true if a k-set was found.
    bool dfs(const State &s, std::vector<int> &path) {
        if (complete(s))
            return true;
        if (stop_.load(std::memory_order_relaxed))
            return false;
        const int top = limit(s);
        State next;
        for (int y = s.cand.next(s.last + 1); y >= 0 && y <= top; y = s.cand.next(y + 1)) {
            if (!add(s, y, next))
                continue;
            path.push_back(y);
            if (dfs(next, path))
                return true;
            path.pop_back();
        }
        return false;
    }

private:
    int n_, k_;
    std::atomic<bool> &stop_;
    std::vector<int> minSpan_;
};

// Direct check of the definition.
bool admissible(const std::vector<int> &set, int n) {
    std::vector<int> count(static_cast<std::size_t>(n), 0);
    for (std::size_t i = 0; i < set.size(); ++i)
        for (std::size_t j = 0; j < i; ++j) {
            const int d = set[i] > set[j] ? set[i] - set[j] : set[j] - set[i];
            if (d == 0 || ++count[static_cast<std::size_t>(d)] > 2)
                return false;
        }
    return true;
}

// Test the only possible increase, k = a(n-1) + 1, using a(1..n-1).
bool exists(const Terms &a, int n, int k) {
    if (k <= 2)
        return k <= n;
    if (k * (k - 1) / 2 > 2 * n - 3) // (F5)
        return false;
    for (int j = 1; j < n; ++j) // (F3)
        if (k > a[static_cast<std::size_t>(j)] + a[static_cast<std::size_t>(n - j)])
            return false;

    std::atomic<bool> stop{false};
    Search search(a, n, k, stop);

    // Subtrees after the first two free elements, searched in parallel.
    struct Task {
        State state;
        std::vector<int> path;
    };
    std::vector<Task> tasks;
    const State root = search.start();
    State s1, s2;
    for (int y = root.cand.next(2); y >= 0 && y <= search.limit(root); y = root.cand.next(y + 1)) {
        if (!search.add(root, y, s1))
            continue;
        if (search.complete(s1)) {
            tasks.push_back({s1, {y}});
            continue;
        }
        for (int z = s1.cand.next(y + 1); z >= 0 && z <= search.limit(s1); z = s1.cand.next(z + 1))
            if (search.add(s1, z, s2))
                tasks.push_back({s2, {y, z}});
    }

    std::vector<int> witness;
#pragma omp parallel for schedule(dynamic, 1)
    for (std::ptrdiff_t i = 0; i < static_cast<std::ptrdiff_t>(tasks.size()); ++i) {
        if (stop.load(std::memory_order_relaxed))
            continue;
        const Task &task = tasks[static_cast<std::size_t>(i)];
        std::vector<int> path = task.path;
        if (search.dfs(task.state, path)) {
#pragma omp critical(witness)
            if (!stop.exchange(true))
                witness = path;
        }
    }
    if (!stop.load())
        return false;

    witness.push_back(1);
    witness.push_back(n);
    std::sort(witness.begin(), witness.end());
    if (static_cast<int>(witness.size()) != k || witness.front() != 1 || witness.back() != n ||
        std::adjacent_find(witness.begin(), witness.end()) != witness.end() ||
        !admissible(witness, n)) {
        std::fprintf(stderr, "internal error: invalid set found for n=%d\n", n);
        std::abort();
    }
    return true;
}

// ------------------------------------------------------------------ files

bool lineOpen = false; // stdout holds an unfinished line of terms
mode_t fileMode = 0644;

[[noreturn]] void fail(const std::string &message) {
    if (lineOpen)
        std::printf("\n");
    std::fflush(stdout);
    std::fprintf(stderr, "Error: %s\n", message.c_str());
    std::exit(EXIT_FAILURE);
}

std::string systemError(const std::string &what) {
    return what + ": " + std::strerror(errno);
}

// Require a regular file with one link and return its access permissions.
mode_t checkPlainFile(int fd, const char *name) {
    struct stat st;
    if (fstat(fd, &st) != 0)
        fail(systemError(std::string("fstat ") + name));
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
        fail(std::string(name) + " is not a plain file with a single link");
    return static_cast<mode_t>(st.st_mode & 0777);
}

// Keeps the lock until the program ends.
void takeLock() {
    const int fd = open(lockName, O_RDWR | O_CREAT | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC, 0644);
    if (fd < 0)
        fail(systemError(std::string("open ") + lockName));
    checkPlainFile(fd, lockName);
    if (flock(fd, LOCK_EX | LOCK_NB) != 0)
        fail(errno == EWOULDBLOCK ? std::string("another run holds ") + lockName
                                  : systemError(std::string("flock ") + lockName));
}

bool parseNumber(const std::string &text, long low, long high, long &value) {
    if (text.empty() || text.size() > 18 ||
        text.find_first_not_of("0123456789") != std::string::npos)
        return false;
    errno = 0;
    char *end = nullptr;
    value = std::strtol(text.c_str(), &end, 10);
    return errno == 0 && *end == '\0' && value >= low && value <= high;
}

// Validate every row, including an unterminated final row. Leave the file
// untouched on a format error. The main loop checks the recomputed values.
Terms readSaved() {
    Terms saved(1, 0);
    const int fd = open(bfileName, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) {
        if (errno == ENOENT)
            return saved;
        fail(systemError(std::string("open ") + bfileName));
    }
    fileMode = checkPlainFile(fd, bfileName);
    // Two decimal fields of at most 18 digits, one space and one newline.
    constexpr std::size_t maxBytes = static_cast<std::size_t>(maxN) * 38;
    std::string data;
    char buffer[1 << 16];
    for (;;) {
        const ssize_t got = read(fd, buffer, sizeof buffer);
        if (got < 0)
            fail(systemError(std::string("read ") + bfileName));
        if (got == 0)
            break;
        if (static_cast<std::size_t>(got) > maxBytes - data.size())
            fail(std::string(bfileName) + ": file too large for this MAXN");
        data.append(buffer, static_cast<std::size_t>(got));
    }
    close(fd);
    if (!data.empty() && data.back() != '\n')
        data.push_back('\n');

    std::size_t pos = 0;
    for (std::size_t nl; (nl = data.find('\n', pos)) != std::string::npos; pos = nl + 1) {
        const std::string line = data.substr(pos, nl - pos);
        const std::size_t space = line.find(' ');
        const long n = static_cast<long>(saved.size());
        if (n > maxN)
            fail(std::string(bfileName) + ": saved terms exceed this MAXN");
        long index = 0, value = 0;
        if (space == std::string::npos || !parseNumber(line.substr(0, space), n, n, index) ||
            !parseNumber(line.substr(space + 1), 1, n, value))
            fail(std::string(bfileName) + ": bad line " + std::to_string(n) + ": \"" + line + "\"");
        if (n > 1 && (value < saved.back() || value > saved.back() + 1)) // (F1)
            fail(std::string(bfileName) + ": line " + std::to_string(n) + " contradicts (F1)");
        saved.push_back(static_cast<int>(value));
    }
    return saved;
}

// Replaces the b-file by the given terms, atomically.
void writeAll(const Terms &terms) {
    std::string tempName = std::string(bfileName) + ".XXXXXX";
    const int fd = mkstemp(tempName.data());
    if (fd < 0)
        fail(systemError("mkstemp"));
    FILE *file = fdopen(fd, "w");
    if (file == nullptr) {
        close(fd);
        unlink(tempName.c_str());
        fail(systemError("fdopen"));
    }
    bool ok = true;
    for (std::size_t n = 1; n < terms.size() && ok; ++n)
        ok = std::fprintf(file, "%zu %d\n", n, terms[n]) > 0;
    // Keep the temporary file private until all rows have been written.
    ok = ok && std::fflush(file) == 0 && fchmod(fd, fileMode) == 0 && fsync(fd) == 0;
    int writeError = ok ? 0 : errno;
    if (std::fclose(file) != 0 && ok) {
        ok = false;
        writeError = errno;
    }
    if (!ok) {
        unlink(tempName.c_str());
        fail(std::string("writing ") + bfileName + ": " + std::strerror(writeError));
    }
    struct stat st;
    if (lstat(bfileName, &st) == 0) {
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1) {
            unlink(tempName.c_str());
            fail(std::string(bfileName) + " is not a plain file; not replacing it");
        }
    } else if (errno != ENOENT) {
        const std::string message = systemError(std::string("lstat ") + bfileName);
        unlink(tempName.c_str());
        fail(message);
    }
    if (rename(tempName.c_str(), bfileName) != 0) {
        const std::string message = systemError(std::string("writing ") + bfileName);
        unlink(tempName.c_str());
        fail(message);
    }
}

void usage(FILE *out) {
    std::fprintf(out,
                 "Usage: 402328_01 N   (1 <= N <= %d)\n"
                 "Computes a(1..N) of A402328, prints them on stdout and keeps the\n"
                 "b-file %s up to date. Only saved terms with n <= N are\n"
                 "recomputed and compared. Later saved terms are retained.\n",
                 maxN, bfileName);
}

} // namespace

int main(int argc, char **argv) {
    if (argc == 2 && std::strcmp(argv[1], "--help") == 0) {
        usage(stdout);
        return EXIT_SUCCESS;
    }
    long lastN = 0;
    if (argc != 2 || !parseNumber(argv[1], 1, maxN, lastN)) {
        usage(stderr);
        return EXIT_FAILURE;
    }
    const mode_t mask = umask(0);
    umask(mask);
    fileMode = 0666 & ~mask;
    takeLock();
    const Terms saved = readSaved();

    Terms a(1, 0);
    for (int n = 1; n <= lastN; ++n) {
        const int k = n == 1 ? 1 : a.back() + 1;
        const int value = n == 1 || exists(a, n, k) ? k : k - 1;
        a.push_back(value);
        if (static_cast<std::size_t>(n) < saved.size()) {
            if (saved[static_cast<std::size_t>(n)] != value)
                fail("a(" + std::to_string(n) + ") = " + std::to_string(value) +
                     " differs from the saved value " +
                     std::to_string(saved[static_cast<std::size_t>(n)]) + "; file not changed");
        } else {
            writeAll(a);
        }
        if (std::printf(n == 1 ? "%d" : ", %d", value) < 0 || std::fflush(stdout) != 0)
            fail("writing to stdout");
        lineOpen = true;
    }
    if (std::printf("\n") < 0 || std::fflush(stdout) != 0)
        fail("writing to stdout");
    return EXIT_SUCCESS;
}
