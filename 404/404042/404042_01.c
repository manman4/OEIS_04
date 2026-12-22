// A404042. Size of a set of primes after n iterations (Erdos problem 471).
// Q_0 = {3,5,7,11}. To form Q_{n+1}, keep Q_n and adjoin every prime
// that is a sum of three distinct members of Q_n. Here a(n) = |Q_n|.
//
// From this directory (C11, optional OpenMP, e.g. Homebrew GCC 14):
//   gcc-14 -O3 -std=c11 -Wall -Wextra -Wpedantic -Werror -fopenmp 404042_01.c -o 404042_01
//   ./404042_01 22
// The argument is the last stage (0..28, default 22). The range is a
// resource limit. Each run checks its own covering conditions and stops
// with a nonzero exit status if any check fails. No saved terms are read.
// stdout: a(0), ..., a(last) on success. Diagnostics go to stderr.
//
// Through stage 10 store the set explicitly. Thereafter represent it by
// its maximum m and the missing odd primes <= m. The prime 2 never enters.
// Neither 13 nor 17 can enter: the two smallest distinct triple sums
// from {3,5,7,11} are 15 and 19, and using any larger prime gives >= 21.
// For m >= 19 the size is pi(m) - 3 - (# missing primes from 19 to m).
#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#else
#include <time.h>
#endif

typedef long long I;
_Static_assert(SIZE_MAX >= 0xffffffffffffffffULL, "64-bit size_t required");
_Static_assert(INT_MAX >= 2147483647, "32-bit int required");
enum { LAST_STAGE = 28, DEFAULT_STAGE = 22 };

typedef struct {
    I *v;
    size_t n, cap;
} List;

static double seconds(void) {
#ifdef _OPENMP
    return omp_get_wtime();
#else
    struct timespec t;
    if (!timespec_get(&t, TIME_UTC))
        exit(EXIT_FAILURE);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
#endif
}
static void check(bool ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "check failed: %s\n", why);
        exit(EXIT_FAILURE);
    }
}
static void *alloc_array(size_t n, size_t width) {
    check(n && width <= SIZE_MAX / n, "array size");
    void *p = calloc(n, width);
    check(p != NULL, "allocation");
    return p;
}
static void append(List *a, I x) {
    if (a->n == a->cap) {
        check(a->cap <= SIZE_MAX / sizeof(I) / 2, "list size");
        size_t cap = a->cap ? 2 * a->cap : 16;
        I *v = realloc(a->v, cap * sizeof(I));
        check(v != NULL, "list allocation");
        a->cap = cap;
        a->v = v;
    }
    a->v[a->n++] = x;
}
static void release(List *a) {
    free(a->v);
    *a = (List){0};
}
static I max_i(I a, I b) { return a > b ? a : b; }
static I root(I n) {
    I r = 0;
    while ((r + 1) * (r + 1) <= n)
        ++r;
    return r;
}

// Generate all primes through floor(sqrt(limit)). For stage <=28,
// limit <= 3 * 45000000000 * 3^6, so all products fit in signed 64 bits.
static List base_primes(I limit) {
    I r = root(limit);
    List ps = {0};
    unsigned char *used = alloc_array((size_t)r + 1, 1);
    for (I p = 2; p <= r; ++p)
        if (!used[p]) {
            append(&ps, p);
            for (I j = p * p; j <= r; j += p)
                used[j] = 1;
        }
    free(used);
    return ps;
}

// At most 2*floor(sqrt(n)) distinct floor quotients, in decreasing order.
// For prime p, remove precisely the composites p*u with least factor p:
// u >= p must have survived earlier primes. Subtract j for the j primes
// below p. The smaller quotient floor(v/p) has not yet been updated.
static I pi_count(I n, const List *ps) {
    I r = root(n);
    size_t cap = (size_t)(2 * r), len = 0;
    I *v = alloc_array(cap, sizeof(I)), *s = alloc_array(cap, sizeof(I));
    for (I d = 1; d <= n; d = n / (n / d) + 1) {
        check(len < cap, "quotient count");
        v[len] = n / d;
        s[len] = v[len] - 1;
        ++len;
    }
    for (size_t j = 0; j < ps->n && ps->v[j] <= r; ++j) {
        I p = ps->v[j];
        for (size_t i = 0; i < len && v[i] >= p * p; ++i) {
            I x = v[i] / p;
            size_t k = x <= r ? len - (size_t)x : (size_t)(n / x - 1);
            check(k < len && v[k] == x, "quotient lookup");
            s[i] -= s[k] - (I)j;
        }
    }
    I result = s[0];
    free(s);
    free(v);
    return result;
}

enum { BLOCK = 1 << 19, WORKERS = 5 };
typedef struct {
    I first, last, count, gap;
} Stats;

// Sieve up to BLOCK consecutive odd numbers starting at the odd value start,
// stopping before end. Each worker uses its own buffer.
static Stats block_stats(I start, I end, const List *ps, unsigned char *buf) {
    I length = (end - start + 1) / 2;
    int n = length < BLOCK ? (int)length : BLOCK;
    memset(buf, 1, (size_t)n);
    if (start == 1)
        buf[0] = 0;
    for (size_t j = 1; j < ps->n; ++j) {
        I p = ps->v[j];
        if (p * p >= start + 2 * n)
            break;
        I x = max_i(p * p, ((start + p - 1) / p) * p);
        if (!(x & 1))
            x += p;
        for (I i = (x - start) / 2; i < n; i += p)
            buf[i] = 0;
    }
    Stats r = {0};
    for (int i = 0; i < n; ++i)
        if (buf[i]) {
            I x = start + 2 * i;
            if (!r.first)
                r.first = x;
            else
                r.gap = max_i(r.gap, x - r.last);
            ++r.count;
            r.last = x;
        }
    return r;
}
static I prime_gap(I end, const List *ps) {
    const I blocks = (end / 2 + BLOCK - 1) / BLOCK;
    Stats *stats = alloc_array((size_t)blocks, sizeof(Stats));
    unsigned char *buffers = alloc_array(WORKERS, BLOCK);
#ifdef _OPENMP
#pragma omp parallel for num_threads(WORKERS) schedule(dynamic, 8)
#endif
    for (I k = 0; k < blocks; ++k) {
        int worker = 0;
#ifdef _OPENMP
        worker = omp_get_thread_num();
#endif
        stats[k] = block_stats(2 * k * BLOCK + 1, end, ps, buffers + worker * BLOCK);
    }
    // Include prime 2 and gaps across block boundaries.
    I last = 2, count = 1, gap = 0;
    for (I k = 0; k < blocks; ++k)
        if (stats[k].count) {
            gap = max_i(gap, max_i(stats[k].gap, stats[k].first - last));
            last = stats[k].last;
            count += stats[k].count;
        }
    free(buffers);
    free(stats);
    check(gap > 0 && pi_count(end - 1, ps) == count, "segmented prime count");
    fprintf(stderr, "below %lld: primes=%lld gap=%lld\n", end, count, gap);
    return gap;
}

// Primes in the inclusive interval, except for any explicitly missing ones.
static List window(I l, I r, const List *ps, const List *skip) {
    check(l >= 2 && l <= r, "sieve interval");
    unsigned char *used = alloc_array((size_t)(r - l + 1), 1);
    for (size_t j = 0; j < ps->n; ++j) {
        I p = ps->v[j];
        if (p * p > r)
            break;
        for (I x = max_i(p * p, ((l + p - 1) / p) * p); x <= r; x += p)
            used[x - l] = 1;
    }
    if (skip)
        for (size_t j = 0; j < skip->n; ++j) {
            I x = skip->v[j];
            if (x >= l && x <= r)
                used[x - l] = 1;
        }
    List out = {0};
    for (I x = l; x <= r; ++x)
        if (!used[x - l])
            append(&out, x);
    free(used);
    return out;
}
static size_t lower(const I *v, size_t n, I x) {
    size_t l = 0;
    while (l < n) {
        size_t m = l + (n - l) / 2;
        if (v[m] < x)
            l = m + 1;
        else
            n = m;
    }
    return l;
}
static bool contains(const I *v, size_t n, I x) {
    size_t k = lower(v, n, x);
    return k < n && v[k] == x;
}
// Search a<b<c, so all three indices are distinct.
static bool three(I x, const List *q) {
    for (size_t i = q->n; i > 2;) {
        I c = q->v[--i];
        if (3 * c <= x)
            break;
        I y = x - c;
        if (y <= 0)
            continue;
        size_t j = lower(q->v, i, y);
        while (j > 1) {
            I b = q->v[--j];
            if (2 * b <= y)
                break;
            if (contains(q->v, j, y - b))
                return true;
        }
    }
    return false;
}
static bool brute(I x, const List *q) {
    for (size_t i = 0; i < q->n; ++i) {
        if (q->v[i] == x)
            return true;
        for (size_t j = 0; j < i; ++j)
            for (size_t k = 0; k < j; ++k)
                if (q->v[i] + q->v[j] + q->v[k] == x)
                    return true;
    }
    return false;
}

// Distinct unordered pairs with the same sum are disjoint. Two pairs
// suffice to avoid any prescribed third summand.
static void pairs(I d, I h, const List *a, const List *b) {
    unsigned char *hit = alloc_array((size_t)(h / 2 + 1), 1);
    for (size_t i = 0; i < a->n; ++i)
        for (size_t j = 0; j < b->n; ++j) {
            I x = a->v[i], y = b->v[j], s = x + y;
            if (s > d + h)
                break;
            if (x < y && s >= d && hit[(s - d) / 2] < 2)
                ++hit[(s - d) / 2];
        }
    for (I k = 0; k <= h / 2; ++k)
        check(hit[k] >= 2, "pair cover");
    free(hit);
}
static I direct_step(int n, I m, List *q, List *holes, const List *ps) {
    List cand = window(3, 3 * m, ps, NULL), next = {0};
    holes->n = 0;
    for (size_t i = 0; i < cand.n; ++i) {
        I p = cand.v[i];
        bool ok = contains(q->v, q->n, p) || three(p, q);
        if (n <= 6)
            check(ok == brute(p, q), "direct enumeration");
        append(ok ? &next : holes, p);
    }
    release(&cand);
    release(q);
    *q = next;
    check(q->n > 0, "empty set");
    return q->v[q->n - 1];
}

// Consecutive members of Q differ by at most gap * (1 + number of holes).
// Suppose each even number in [d,d+h] has two different pairs in Q.
// For each c in Q, at least one pair avoids c, so every odd number in
// [d+c,d+h+c] has a triple. Since h bounds the gaps, these intervals
// cover all odd numbers from d+3 to d+h+m. Taking d=m-1 and 2*m-2*h
// gives overlapping intervals, covering m+2 through 3*m-h.
static I cover_step(I m, I gap, List *holes, const List *ps) {
    // H is even. Enlarge it if the bound on gaps in Q requires it.
    check(gap > 0 && (I)holes->n + 1 <= (m / 5) / gap, "gap bound too large");
    I h = max_i(16384, gap * ((I)holes->n + 1));
    h += h % 2;
    // m > 5*h implies 2*h < m - 2*h, so the two search windows are disjoint.
    // Appending hi to lo therefore preserves the strict order required by three().
    check(m > 5 * h, "overlapping windows");
    List lo = window(3, 2 * h, ps, holes), hi = window(m - 2 * h, m, ps, holes);
    check(lo.n && hi.n && lo.v[0] == 3 && hi.v[hi.n - 1] == m, "endpoints");
    pairs(m - 1, h, &lo, &hi);
    pairs(2 * m - 2 * h, h, &hi, &hi);
    // Old holes other than 13 and 17 must have an actual witness.
    for (size_t i = 0; i < hi.n; ++i)
        append(&lo, hi.v[i]);
    for (size_t i = 0; i < holes->n; ++i) {
        I p = holes->v[i];
        if (p != 13 && p != 17)
            check(three(p, &lo), "old hole");
    }
    release(&lo);
    // Above 3*m-h every summand must exceed m-h.
    List tail = window(3 * m - h + 2, 3 * m, ps, NULL);
    holes->n = 0;
    append(holes, 13);
    append(holes, 17);
    I best = 0;
    for (size_t i = 0; i < tail.n; ++i) {
        I p = tail.v[i];
        if (three(p, &hi))
            best = p;
        else
            append(holes, p);
    }
    check(best > 3 * m - h, "empty upper tail");
    release(&tail);
    release(&hi);
    return best;
}

int main(int argc, char **argv) {
    int last = DEFAULT_STAGE;
    I terms[LAST_STAGE + 1];
    if (argc != 1) {
        check(argc == 2 && argv[1][0] >= '0' && argv[1][0] <= '9', "usage: ./404042_01 [0..28]");
        char *tail = NULL;
        errno = 0;
        long x = strtol(argv[1], &tail, 10);
        check(errno == 0 && *tail == '\0' && x >= 0 && x <= LAST_STAGE, "last stage must be 0..28");
        last = (int)x;
    }
    // Sieve bounds are budgets, not assumptions about Q. Check each input.
    // A sufficient gap-sieve range for the default run. A triple sum
    // cannot exceed three times the preceding maximum.
    I end = 45000000000LL;
    for (int i = DEFAULT_STAGE; i > last; --i)
        end = (end + 2) / 3;
    for (int i = DEFAULT_STAGE; i < last; ++i)
        end *= 3;

    if (end % 2)
        ++end;
    const I limit = max_i(1000000, 3 * end);
    fprintf(stderr, "last stage=%d, gap sieve bound=%lld\n", last, last > 10 ? end : 0LL);
    double t0 = seconds();
    List ps = base_primes(limit);
    I gap = last > 10 ? prime_gap(end, &ps) : 0;
    fprintf(stderr, "setup seconds=%.6f\n", seconds() - t0);
    List q = {0}, holes = {0};
    append(&q, 3);
    append(&q, 5);
    append(&q, 7);
    append(&q, 11);
    I m = 11;
    for (int n = 0; n <= last; ++n) {
        double t = seconds();
        if (n) {
            check(3 * m <= limit, "base prime range");
            if (n <= 10)
                m = direct_step(n, m, &q, &holes, &ps);
            else {
                check(m < end, "prime gap range");
                m = cover_step(m, gap, &holes, &ps);
            }
            while (holes.n && holes.v[holes.n - 1] > m)
                --holes.n;
        }
        I size = pi_count(m, &ps) - 1 - (I)holes.n;
        if (n <= 10)
            check(size == (I)q.n, "explicit set size");
        size_t absent = holes.n - lower(holes.v, holes.n, 19);
        terms[n] = size;
        fprintf(stderr, "n=%d a(n)=%lld max=%lld missing(>=19)=%zu seconds=%.6f\n",
                n, size, m, absent, seconds() - t);
    }
    release(&holes);
    release(&q);
    release(&ps);
    for (int n = 0; n <= last; ++n)
        check(printf("%s%lld", n ? ", " : "", terms[n]) > 0, "output");
    check(putchar('\n') != EOF && fflush(stdout) == 0, "output");
    return EXIT_SUCCESS;
}
