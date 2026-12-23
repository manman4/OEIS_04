// a(n) = |Q_n|, where Q_0 = {3, 5, 7, 11} and Q_{i+1} consists of Q_i together
// with all primes that are the sum of three distinct elements of Q_i
// (Erdos Problem 471, a question of Ulam).
//
// Low-memory version. Q_i is not stored. With M = max(Q_i), the state is only M, |Q_i|
// and the list "missing" of the odd primes < M that are not in Q_i, so
//     v is in Q_i  <=>  v <= M, v is an odd prime, and v is not in missing.
// This is exact for every i; nothing is assumed about the length of the list. (It
// turns out to be very short, which is why this saves memory.)
//
// Let limit be the sum of the three largest elements of Q_i. No new prime
// exceeds limit. Use findTriple() directly for every old missing prime.
// For each prime p in (M, limit]:
//  1. If M >= FAST_SEARCH_FROM, first look for p = M + x + y with distinct
//     x,y in Q_i below M. Try small x for p <= 2M and large x for p > 2M.
//     Look up y in a sieved window. Any hit proves membership in Q_{i+1}.
//  2. If this search is skipped or misses, call findTriple(). For a < b < c
//     with p = a + b + c, we have c <= p - 8 and p < 3c. For r = p - c,
//     b < c, b <= r - 3 and r < 2b. Try all such (c,b) until a hit.
// Thus a negative decision always follows a complete search. Primality is
// decided by sieving or Miller-Rabin with the 12 prime bases through 37,
// deterministic for uint64_t (Sorenson and Webster, Theorem 1.1,
// https://doi.org/10.1090/mcom/3134).
//
// Build with GCC and OpenMP (use g++-14 for Homebrew GCC 14):
//   g++ -O3 -march=native -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -fopenmp 404042_01.cpp -o 404042_01
// Usage: ./404042_01 [N]  (0 <= N <= 30, default 20)
// Print "n a(n)" after each step, then a(0), ..., a(N) on one line.
// Progress goes to stderr.
// The three bit buffers use about 0.8 MB per worker with the default lists.
// Shared memory includes the wheel, base primes and missing-prime lists.
// Sample run: macOS arm64, GCC 14.2, OMP_NUM_THREADS=4, N=22 took 125 s.
// Earlier four-thread timings (hardware and compiler unspecified):
// measured through N=24, estimates thereafter. Times are cumulative.
//           N   time        memory           N   time        memory
//           20  7 s         9 MB             26  2 h         11 MB
//           21  20 s        9 MB             27  7 h         14 MB
//           22  1 min       9 MB             28  1 day       18 MB
//           23  3 min       9 MB             29  3.5 days    25 MB
//           24  10.5 min    9 MB             30  11 days     40 MB
//           25  35 min      10 MB
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cinttypes>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <system_error>
#include <type_traits>
#include <utility>
#include <vector>

#include <omp.h>

namespace {

using u64 = std::uint64_t;
using i64 = std::int64_t;
using Words = std::vector<u64>;
using Clock = std::chrono::steady_clock;
__extension__ typedef unsigned __int128 u128;

constexpr int maxN = 30;
constexpr i64 segmentWords = i64{1} << 15; // 2^21 odd numbers, 256 KiB
// Tuning parameters: positive integer list length, nonnegative thresholds.
// A shorter list can leave more candidates for the complete search.
#ifndef LIST_LENGTH
#define LIST_LENGTH 256
#endif
#ifndef FAST_SEARCH_FROM
#define FAST_SEARCH_FROM 1000000
#endif
#ifndef BULK_LIMIT
#define BULK_LIMIT 2048
#endif
static_assert(std::is_integral_v<decltype(LIST_LENGTH)> && (LIST_LENGTH) > 0,
              "LIST_LENGTH must be a positive integer");
constexpr std::size_t listLength{LIST_LENGTH}; // maximum number of x values in the fast search
static_assert(listLength > 0, "LIST_LENGTH must remain positive after conversion to size_t");
static_assert(FAST_SEARCH_FROM >= 0 && BULK_LIMIT >= 0, "Search thresholds must be nonnegative");
constexpr u64 fastSearchFrom = FAST_SEARCH_FROM; // below this M only findTriple() is used
constexpr u64 bulkLimit = BULK_LIMIT;            // uncovered primes that are handled one by one

// ---------------------------------------------------------------- primality

u64 powMod(u64 base, u64 e, u64 m) {
    u64 result = 1;
    for (base %= m; e != 0; e >>= 1) {
        if (e & 1)
            result = static_cast<u64>(static_cast<u128>(result) * base % m);
        base = static_cast<u64>(static_cast<u128>(base) * base % m);
    }
    return result;
}

bool isPrime(u64 n) {
    constexpr std::array<u64, 12> bases{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2)
        return false;
    for (const u64 p : bases)
        if (n % p == 0)
            return n == p;
    const int s = __builtin_ctzll(n - 1);
    const u64 d = (n - 1) >> s;
    for (const u64 a : bases) {
        u64 x = powMod(a, d, n);
        bool pass = x == 1 || x == n - 1;
        for (int i = 1; i < s && !pass; ++i) {
            x = static_cast<u64>(static_cast<u128>(x) * x % n);
            pass = x == n - 1;
        }
        if (!pass)
            return false;
    }
    return true;
}

// Sieve for windows of odd numbers. Index k stands for the number 2k+1.
class WindowSieve {
public:
    // Valid for windows of numbers <= limit.
    explicit WindowSieve(u64 limit) : wheel_(wheelPeriod, ~u64{0}) {
        for (const i64 p : wheelPrimes)
            for (i64 k = p / 2; k < 64 * wheelPeriod; k += p)
                clearBit(wheel_, k);
        u64 root = 1;
        while ((root + 1) * (root + 1) <= limit)
            ++root;
        std::vector<char> composite(root / 2 + 1, 0); // composite[k] is for 2k+1
        for (u64 p = 3; p <= root; p += 2) {
            if (composite[p / 2])
                continue;
            if (p > static_cast<u64>(wheelPrimes.back()))
                base_.push_back(static_cast<i64>(p));
            for (u64 k = p * p / 2; k <= root / 2; k += p)
                composite[k] = 1;
        }
    }

    // For 0 <= t < 64*count and 2*(start+t)+1 <= limit, bit t is set
    // iff 2*(start+t)+1 is an odd prime. Ignore padding beyond limit.
    // Negative indices are allowed and give 0.
    void run(i64 start, i64 count, Words &out) const {
        // The wheel is periodic with period wheelPeriod in bits and in words.
        // 64*w = start (mod wheelPeriod) gives the first word to copy.
        const i64 residue = ((start % wheelPeriod) + wheelPeriod) % wheelPeriod;
        i64 w = residue * inverse64 % wheelPeriod;
        for (i64 j = 0; j < count; ++j) {
            out[static_cast<std::size_t>(j)] = wheel_[static_cast<std::size_t>(w)];
            if (++w == wheelPeriod)
                w = 0;
        }
        const i64 bits = 64 * count;
        for (const i64 p : base_) {
            i64 k = p * p / 2 - start;
            if (k >= bits)
                break; // p*p is beyond the window, also for all larger p
            if (k < 0)
                k += (-k + p - 1) / p * p;
            for (; k < bits; k += p)
                clearBit(out, k);
        }
        if (start <= 0) { // 1 and the negative numbers are not primes
            for (i64 t = 0; t < std::min(bits, 1 - start); ++t)
                clearBit(out, t);
        }
        for (const i64 p : wheelPrimes) { // these were removed by the wheel
            const i64 t = p / 2 - start;
            if (t >= 0 && t < bits)
                setBit(out, t);
        }
    }

    static bool testBit(const Words &w, i64 k) {
        return ((w[static_cast<std::size_t>(k >> 6)] >> (k & 63)) & 1) != 0;
    }
    static void setBit(Words &w, i64 k) {
        w[static_cast<std::size_t>(k >> 6)] |= u64{1} << (k & 63);
    }
    static void clearBit(Words &w, i64 k) {
        w[static_cast<std::size_t>(k >> 6)] &= ~(u64{1} << (k & 63));
    }

private:
    static constexpr std::array<i64, 5> wheelPrimes{3, 5, 7, 11, 13};
    static constexpr i64 wheelPeriod = 3 * 5 * 7 * 11 * 13;
    static constexpr i64 inverse64 = 9619;
    static_assert(64 * inverse64 % wheelPeriod == 1);
    Words wheel_;
    std::vector<i64> base_; // primes from 17 up to sqrt(limit)
};

// ---------------------------------------------------------------- the set Q_i

struct PrimeSet {
    u64 largest;              // M
    u64 size;                 // |Q_i|
    std::vector<u64> missing; // odd primes < M not in Q_i, increasing

    bool contains(u64 v) const {
        return v >= 3 && v <= largest && v % 2 == 1 &&
               !std::binary_search(missing.begin(), missing.end(), v) && isPrime(v);
    }
    // Largest element <= v, or 0 if there is none.
    u64 atMost(u64 v) const {
        if (v >= largest)
            return largest;
        for (v -= v % 2 == 0 && v > 0 ? 1 : 0; v >= 3; v -= 2)
            if (contains(v))
                return v;
        return 0;
    }
};

// Complete search. See the comment at the top.
bool findTriple(const PrimeSet &q, u64 p) {
    if (p < 3 + 5 + 7)
        return false;
    for (u64 c = q.atMost(p - 8); 3 * c > p; c = q.atMost(c - 1)) {
        const u64 r = p - c;
        for (u64 b = q.atMost(std::min(c - 1, r - 3)); 2 * b > r; b = q.atMost(b - 1))
            if (q.contains(r - b))
                return true;
    }
    return false;
}

// ---------------------------------------------------------------- one step

// Decides all primes in a range that lies on one side of 2M.
class RangeSearch {
public:
    // xs: increasing elements of q, all different from q.largest.
    RangeSearch(const PrimeSet &q, const WindowSieve &sieve, std::vector<u64> xs)
        : q_(q), sieve_(sieve), xs_(std::move(xs)),
          windowWords_(segmentWords + static_cast<i64>((xs_.back() - xs_.front()) / 128) + 2) {}

    struct Buffers {
        Words primes, window, covered;
    };

    // Primes p with index in [first, last), last - first <= 64*segmentWords.
    // Returns their number and appends those that are not representable to failures.
    u64 run(i64 first, i64 last, Buffers &buf, std::vector<u64> &failures) const {
        const i64 count = (last - first + 63) / 64;
        buf.primes.resize(static_cast<std::size_t>(segmentWords));
        buf.covered.assign(static_cast<std::size_t>(segmentWords), 0);
        buf.window.resize(static_cast<std::size_t>(windowWords_));
        sieve_.run(first, count, buf.primes);
        for (i64 t = last - first; t < 64 * count; ++t)
            WindowSieve::clearBit(buf.primes, t);

        // y = p - M - x has index index(p) - (M+x)/2. The window starts at the
        // index for y when p = 2*first + 1 and x is the largest listed value.
        const i64 windowStart = first - static_cast<i64>((q_.largest + xs_.back()) / 2);
        makeWindow(windowStart, buf.window);

        std::size_t used = 0;
        u64 open = countOpen(buf, count);
        const u64 total = open;
        while (used < xs_.size() && open > bulkLimit) {
            const std::size_t stop = std::min(used + 8, xs_.size());
            for (; used < stop; ++used)
                cover(xs_[used], first, count, buf);
            open = countOpen(buf, count);
        }
        for (i64 j = 0; j < count; ++j) {
            const auto word = static_cast<std::size_t>(j);
            for (u64 rest = buf.primes[word] & ~buf.covered[word]; rest != 0; rest &= rest - 1) {
                const i64 t = 64 * j + __builtin_ctzll(rest);
                const u64 p = 2 * static_cast<u64>(first + t) + 1;
                if (!searchList(p, t, used, buf.window) && !findTriple(q_, p))
                    failures.push_back(p);
            }
        }
        return total;
    }

private:
    i64 shiftFor(u64 x) const { return static_cast<i64>((xs_.back() - x) / 2); }

    // Members of q other than M.
    void makeWindow(i64 start, Words &window) const {
        sieve_.run(start, windowWords_, window);
        const i64 bits = 64 * windowWords_;
        const i64 end = start + bits;
        for (auto it = std::lower_bound(q_.missing.begin(), q_.missing.end(),
                                        start > 0 ? 2 * static_cast<u64>(start) : 0);
             it != q_.missing.end() && static_cast<i64>(*it / 2) < end; ++it)
            WindowSieve::clearBit(window, static_cast<i64>(*it / 2) - start);
        for (i64 t = std::max<i64>(0, static_cast<i64>(q_.largest / 2) - start); t < bits; ++t)
            WindowSieve::clearBit(window, t);
    }

    static u64 countOpen(const Buffers &buf, i64 count) {
        u64 open = 0;
        for (std::size_t j = 0; j < static_cast<std::size_t>(count); ++j)
            open += static_cast<u64>(__builtin_popcountll(buf.primes[j] & ~buf.covered[j]));
        return open;
    }

    // Mark all p = M + x + y with y in the window and y != x.
    void cover(u64 x, i64 first, i64 count, Buffers &buf) const {
        const i64 same = static_cast<i64>(q_.largest / 2 + x) - first; // p = M + 2x
        const bool inside = same >= 0 && same < 64 * count;
        const bool before = inside && WindowSieve::testBit(buf.covered, same);
        const i64 shift = shiftFor(x);
        const u64 *from = buf.window.data() + (shift >> 6);
        u64 *to = buf.covered.data();
        const auto right = static_cast<unsigned>(shift & 63);
        if (right == 0) {
            for (i64 j = 0; j < count; ++j)
                to[j] |= from[j];
        } else {
            const unsigned left = 64 - right;
            // Keep the lowest bits of the next word that fit after the left shift.
            const u64 mask = (u64{1} << right) - 1;
            for (i64 j = 0; j < count; ++j)
                to[j] |= (from[j] >> right) | ((from[j + 1] & mask) << left);
        }
        if (inside && !before)
            WindowSieve::clearBit(buf.covered, same);
    }

    bool searchList(u64 p, i64 t, std::size_t from, const Words &window) const {
        for (std::size_t i = from; i < xs_.size(); ++i)
            if (p != q_.largest + 2 * xs_[i] && WindowSieve::testBit(window, t + shiftFor(xs_[i])))
                return true;
        return false;
    }

    const PrimeSet &q_;
    const WindowSieve &sieve_;
    std::vector<u64> xs_;
    i64 windowWords_;
};

// Decides all primes with index in [first, last) and returns their number.
u64 searchRange(const RangeSearch &search, i64 first, i64 last, const char *label,
                std::vector<RangeSearch::Buffers> &buffers, std::vector<u64> &failures) {
    constexpr i64 segmentBits = 64 * segmentWords;
    const i64 segments = (last - first + segmentBits - 1) / segmentBits;
    u64 primes = 0;
    i64 done = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : primes)
    for (i64 s = 0; s < segments; ++s) {
        const i64 lo = first + s * segmentBits;
        std::vector<u64> found;
        primes += search.run(lo, std::min(last, lo + segmentBits),
                             buffers[static_cast<std::size_t>(omp_get_thread_num())], found);
#pragma omp critical
        {
            failures.insert(failures.end(), found.begin(), found.end());
            ++done;
            if (segments >= 20000 && done % (segments / 20) == 0)
                std::fprintf(stderr, "  %s: %d%%\n", label, static_cast<int>(100 * done / segments));
        }
    }
    return primes;
}

PrimeSet nextSet(const PrimeSet &q, std::vector<RangeSearch::Buffers> &buffers) {
    const u64 m = q.largest;
    const u64 second = q.atMost(m - 1), third = q.atMost(second - 1);
    const u64 limit = m + second + third;
    std::vector<u64> failures; // primes in (M, limit] that are not representable
    u64 primes = 0;            // number of primes in (M, limit]

    if (m < fastSearchFrom) {
        for (u64 p = m + 2; p <= limit; p += 2) {
            if (!isPrime(p))
                continue;
            ++primes;
            if (!findTriple(q, p))
                failures.push_back(p);
        }
    } else {
        // Take up to listLength elements below M from each end of q.
        // Both lists are nonempty since 3 belongs to q and M >= 11.
        std::vector<u64> smallest, greatest;
        for (u64 v = 3; v < m && smallest.size() < listLength; v += 2)
            if (q.contains(v))
                smallest.push_back(v);
        for (u64 v = second; v != 0 && greatest.size() < listLength; v = q.atMost(v - 1))
            greatest.push_back(v);
        std::reverse(greatest.begin(), greatest.end());
        const WindowSieve sieve(limit);
        const auto begin = static_cast<i64>(m / 2 + 1); // p = M + 2
        const auto middle = static_cast<i64>(m);        // p = 2M + 1
        const auto end = static_cast<i64>(limit / 2 + 1);
        primes += searchRange(RangeSearch(q, sieve, std::move(smallest)), begin, middle,
                              "first half", buffers, failures);
        primes += searchRange(RangeSearch(q, sieve, std::move(greatest)), middle, end,
                              "second half", buffers, failures);
        std::sort(failures.begin(), failures.end());
    }

    PrimeSet next{0, q.size + primes - failures.size(), {}};
    for (const u64 p : q.missing) {
        if (findTriple(q, p))
            ++next.size;
        else
            next.missing.push_back(p);
    }
    // The largest element is the largest prime <= limit that did not fail.
    next.largest = limit;
    while (next.largest > m &&
           (!isPrime(next.largest) ||
            std::binary_search(failures.begin(), failures.end(), next.largest)))
        next.largest -= 2;
    for (const u64 p : failures)
        if (p < next.largest)
            next.missing.push_back(p);
    return next;
}

// ---------------------------------------------------------------- main program

bool parseN(const char *text, int &value) {
    const char *last = text + std::strlen(text);
    const auto result = std::from_chars(text, last, value);
    return result.ec == std::errc{} && result.ptr == last && value >= 0 && value <= maxN;
}

int runProgram(int lastIndex) {
    const auto start = Clock::now();
    std::vector<RangeSearch::Buffers> buffers(static_cast<std::size_t>(omp_get_max_threads()));
    std::array<u64, maxN + 1> terms{};
    PrimeSet q{11, 4, {}};
    for (int n = 0;; ++n) {
        const std::chrono::duration<double> elapsed = Clock::now() - start;
        std::fprintf(stderr, "n=%d: largest %" PRIu64 ", %zu missing, %.1fs\n", n, q.largest,
                     q.missing.size(), elapsed.count());
#ifdef DUMP_MISSING
        std::printf("# %d %" PRIu64 ":", n, q.largest);
        for (const u64 p : q.missing)
            std::printf(" %" PRIu64, p);
        std::printf("\n");
#endif
        if (std::printf("%d %" PRIu64 "\n", n, q.size) < 0 || std::fflush(stdout) != 0)
            return EXIT_FAILURE;
        terms[static_cast<std::size_t>(n)] = q.size;
        if (n == lastIndex)
            break;
        q = nextSet(q, buffers);
    }
    for (int n = 0; n <= lastIndex; ++n)
        if (std::printf("%s%" PRIu64, n == 0 ? "" : ", ", terms[static_cast<std::size_t>(n)]) < 0)
            return EXIT_FAILURE;
    if (std::putchar('\n') == EOF || std::fflush(stdout) != 0)
        return EXIT_FAILURE;
    return EXIT_SUCCESS;
}

} // namespace

int main(int argc, char **argv) {
    int lastIndex = 20;
    if (argc > 2 || (argc == 2 && !parseN(argv[1], lastIndex))) {
        std::fprintf(stderr, "Usage: ./404042_01 [N: 0..%d]\n", maxN);
        return EXIT_FAILURE;
    }
    try {
        return runProgram(lastIndex);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "Error: %s\n", e.what());
        return EXIT_FAILURE;
    }
}
