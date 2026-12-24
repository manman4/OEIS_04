/*
 * A402328. Maximum size of a subset of {1,...,n} in which each positive
 * difference has at most two representations x - y.
 *
 * Build:  cc -std=c11 -O3 -Wall -Wextra -Wpedantic 402328_01.c -o 402328_01
 * Run:    ./402328_01 [N]     (default 60, 1 <= N <= 64)
 *
 * Translate the interval to [0,L], L = n-1. Extending the interval cannot
 * decrease the maximum. Removing L from a subset leaves a subset of [0,L-1],
 * so the maximum can increase by at most one. A set that improves it must
 * contain both endpoints: if 0 is absent, translate the set down by one.
 * Thus it suffices to search for size a(n-1)+1 with both endpoints fixed.
 *
 * span[j] is the shortest diameter for j elements. It is recorded at the
 * first increase to j, so the search for k only uses proven spans for j < k.
 * All difference and position indices lie in [0,63]. Recursion adds one
 * interior point at a time, with at most 62 interior points.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 64, DEFAULT_N = 60 };

static int span[MAX_N + 1];

static uint64_t bit(int i)
{
    return UINT64_C(1) << i;
}

/* Inclusive interval, possibly empty. */
static uint64_t interval(int lo, int hi)
{
    if (lo > hi)
        return 0;
    return (UINT64_MAX >> (63 - hi)) & ~(bit(lo) - 1);
}

/* Nonzero input only. */
static int first_bit(uint64_t mask)
{
    return __builtin_ctzll(mask);
}

/*
 * left contains the increasing prefix, starting at 0 and excluding L.
 * rev contains bit 63-y for each y in left. once and twice mark differences
 * with multiplicity at least one and exactly two in left union {L}.
 * free_pos contains later interior positions that make no already saturated
 * difference with any chosen point. A collision within a new batch of
 * differences is checked separately.
 */
static int extend(int L, int used, int need, int first_gap,
                  uint64_t left, uint64_t rev, uint64_t once,
                  uint64_t twice, uint64_t free_pos)
{
    /* At x the prefix has used+1 points and [x,L] must fit need+1.
     * Reflection lets us require the last gap to be at least the first.
     * The need interior points from x onward span at least span[need]. */
    int hi = L - span[need + 1];
    if (first_gap != 0 && hi > L - first_gap - span[need])
        hi = L - first_gap - span[need];

    uint64_t choices = free_pos & interval(span[used + 1], hi);
    while (choices != 0) {
        const int x = first_bit(choices);
        choices &= choices - 1;
        const int gap = first_gap == 0 ? x : first_gap;
        if (x + span[need] + gap > L)
            break;  /* The left side increases with x. */

        /* The x-y for y in left are distinct. Only L-x can coincide
         * with one of them. Two new copies plus an old one is illegal. */
        const uint64_t from_left = rev >> (63 - x);
        const uint64_t from_right = bit(L - x);
        const uint64_t doubled = from_left & from_right;
        if ((doubled & once) != 0)
            continue;
        if (need == 1)
            return 1;

        const uint64_t added = from_left | from_right;
        const uint64_t full = doubled | (added & once);
        const uint64_t points = left | bit(x);
        /* Future positions must exceed x. Old saturated distances from
         * x and newly saturated distances from all points are forbidden.
         * Mask before shifting to discard positions beyond bit 63. */
        uint64_t next = free_pos & interval(x + 1, L - gap);
        next &= ~((twice & (UINT64_MAX >> x)) << x);
        for (uint64_t m = full; m != 0; m &= m - 1) {
            const int d = first_bit(m);
            next &= ~(((points & (UINT64_MAX >> d)) << d) | bit(L - d));
        }
        if (__builtin_popcountll(next) < need - 1)
            continue;
        if (extend(L, used + 1, need - 1, gap, points, rev | bit(63 - x),
                   once | added, twice | full, next))
            return 1;
    }
    return 0;
}

static int improves(int L, int target)
{
    if (target == 2)
        return 1;  /* {0,L}, with L >= 1 */
    return extend(L, 1, target - 2, 0, bit(0), bit(63), bit(L), 0,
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
