/*
 * A402328. Maximum size of a subset of {1,...,n} in which each positive
 * difference has at most two representations x - y.
 *
 * Requires GCC or Clang with 128-bit unsigned integer support.
 * Build:  cc -std=c11 -O3 -Wall -Wextra -Wpedantic 402328_01.c -o 402328_01
 * Run:    ./402328_01 [N]     (default 60, 1 <= N <= 70)
 *
 * Translate the interval to [0,L], L = n-1. Extending the interval cannot
 * decrease the maximum. Removing L from a subset leaves a subset of [0,L-1],
 * so the maximum can increase by at most one. A set that improves it must
 * contain both endpoints: if 0 is absent, translate the set down by one.
 * Thus it suffices to search for size a(n-1)+1 with both endpoints fixed.
 *
 * span[j] is the shortest diameter for j elements. It is recorded at the
 * first increase to j, so the search for k only uses proven spans for j < k.
 * Positions and differences are at most L <= 69. The search calls
 * interval(lo, hi) only for interior positions, so hi <= L-1 and
 * bit(hi + 1) uses at most bit 69. There are at most 68 interior points.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 70, DEFAULT_N = 60 };

typedef __uint128_t Mask;
_Static_assert(MAX_N < 128, "interval endpoints must fit in a mask");

static int span[MAX_N + 1];

static Mask bit(int i)
{
    return (Mask)1 << i;
}

/* Inclusive interval, possibly empty. */
static Mask interval(int lo, int hi)
{
    if (lo > hi)
        return 0;
    return bit(hi + 1) - bit(lo);
}

/* Split the mask for the 64-bit compiler builtins. */
static uint64_t low_word(Mask mask)
{
    return (uint64_t)(mask & UINT64_MAX);
}

static uint64_t high_word(Mask mask)
{
    return (uint64_t)(mask >> 64);
}

/* Nonzero input only. */
static int first_bit(Mask mask)
{
    const uint64_t lo = low_word(mask);
    return lo != 0 ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(high_word(mask));
}

/*
 * left contains the increasing prefix, starting at 0 and excluding L.
 * rev contains bit L-y for each y in left. once and twice mark differences
 * with multiplicity at least one and exactly two in left union {L}.
 * free_pos contains later interior positions that make no already saturated
 * difference with any chosen point. A collision within a new batch of
 * differences is checked separately.
 */
static int extend(int L, int used, int need, int first_gap,
                  Mask left, Mask rev, Mask once,
                  Mask twice, Mask free_pos)
{
    /* At x the prefix has used+1 points and [x,L] must fit need+1.
     * Reflection lets us require the last gap to be at least the first.
     * The need interior points from x onward span at least span[need]. */
    int hi = L - span[need + 1];
    if (first_gap != 0 && hi > L - first_gap - span[need])
        hi = L - first_gap - span[need];

    Mask choices = free_pos & interval(span[used + 1], hi);
    while (choices != 0) {
        const int x = first_bit(choices);
        choices &= choices - 1;
        const int gap = first_gap == 0 ? x : first_gap;
        if (x + span[need] + gap > L)
            break;  /* The left side increases with x. */

        /* The x-y for y in left are distinct. Only L-x can coincide
         * with one of them. Two new copies plus an old one is illegal. */
        const Mask from_left = rev >> (L - x);
        const Mask from_right = bit(L - x);
        const Mask doubled = from_left & from_right;
        if ((doubled & once) != 0)
            continue;
        if (need == 1)
            return 1;

        const Mask added = from_left | from_right;
        const Mask full = doubled | (added & once);
        const Mask points = left | bit(x);
        /* Future positions must exceed x. Old saturated distances from
         * x and newly saturated distances from all points are forbidden.
         * Discard positions above L before shifting to avoid overflow. */
        Mask next = free_pos & interval(x + 1, L - gap);
        next &= ~((twice & (bit(L - x + 1) - 1)) << x);
        for (Mask m = full; m != 0; m &= m - 1) {
            const int d = first_bit(m);
            next &= ~(((points & (bit(L - d + 1) - 1)) << d) | bit(L - d));
        }
        const int count = __builtin_popcountll(low_word(next))
                        + __builtin_popcountll(high_word(next));
        if (count < need - 1)
            continue;
        if (extend(L, used + 1, need - 1, gap, points, rev | from_right,
                   once | added, twice | full, next))
            return 1;
    }
    return 0;
}

static int improves(int L, int target)
{
    if (target == 2)
        return 1;  /* {0,L}, with L >= 1 */
    return extend(L, 1, target - 2, 0, bit(0), bit(L), bit(L), 0,
                  interval(1, L - 1));
}

static int parse_limit(const char *s)
{
    int n = 0;
    for (; *s != '\0'; ++s) {
        if (*s < '0' || *s > '9')
            return 0;
        n = 10 * n + (*s - '0');  /* At most 10*MAX_N + 9. */
        if (n > MAX_N)
            return 0;
    }
    return n;
}

int main(int argc, char **argv)
{
    const int limit = argc == 1 ? DEFAULT_N : argc == 2 ? parse_limit(argv[1]) : 0;
    if (limit == 0) {
        fprintf(stderr, "Usage: 402328_01 [N] (1 <= N <= %d)\n", MAX_N);
        return EXIT_FAILURE;
    }

    int best = 1;
    span[1] = 0;
    for (int n = 1; n <= limit; ++n) {
        if (n > 1 && improves(n - 1, best + 1)) {
            ++best;
            span[best] = n - 1;
        }
        if (printf("%s%d", n == 1 ? "" : ", ", best) < 0 || fflush(stdout) != 0)
            return EXIT_FAILURE;
    }
    if (putchar('\n') == EOF || fflush(stdout) != 0)
        return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
