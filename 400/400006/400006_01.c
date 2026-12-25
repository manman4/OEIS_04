/*
 * A400006: Number of Hamiltonian paths between two fixed opposite
 * corners of the n x n x n grid graph. The axes are labeled.
 *
 * Build: cc -O3 -std=c17 -Wall -Wextra -Wpedantic -Werror 400006_01.c -o 400006_01
 * Run:   ./400006_01 n [--stats]     (1 <= n <= 4)
 * The count goes to stdout. Optional progress goes to stderr.
 *
 * Sweep vertices in order of increasing x+y+z, breaking ties by x,y.
 * Decide each edge at its later endpoint. Give the start a virtual
 * incoming edge, so every vertex except the goal needs degree two.
 * Prohibit cycles. A prefix is then a collection of paths and isolated
 * vertices. Only vertices with a future neighbor need a frontier slot.
 *
 * A slot holds four bits:
 *     0  saturated vertex or unused slot
 *     1  the free end of the path from the virtual start
 *   2+i  paired with slot i (a self-pair denotes an isolated vertex)
 * Every free end must still be able to acquire its missing edges.
 * Saturated interior vertices can be forgotten because all future
 * degree and connectivity decisions depend only on these ends.
 * At the goal, accept only a single edge finishing the start path
 * with no remaining free ends. This gives the prescribed degrees and
 * no cycles, hence a single spanning path. Each path determines exactly
 * one sequence of choices, including when its edges are undirected.
 *
 * Count bound: a state fixes the degree at every processed vertex,
 * subtracting the virtual edge at the start. Embed the processed graph
 * in a 4 x 4 x 4 cube with degree zero elsewhere. Bound the number of
 * edge sets with any fixed degree vector (entries 0,1,2) by processing
 * its 16 rows parallel to x in lexicographic (y,z) order.
 * In a row, incoming y,z edges are already fixed. Let k be the number
 * of forward directions among y,z. For residual degrees r[0..3], the
 * number of choices for row edges and outgoing edges is
 *   sum over b1,b2,b3 in {0,1} of product_{i=0..3} C(k,r[i]-b[i]-b[i+1])
 * with b0=b4=0 and out-of-range binomials zero. A negative residual
 * is impossible. Maximizing over the 3^4 vectors gives 1,5,41 for
 * k=0,1,2 respectively. There are 1,6,9 rows of these types. Thus
 * every state count, including partial sums of nonnegative terms, is
 * <= 5^6 * 41^9 = 5115342724905640625 < 2^64.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_N = 4, VERTICES = 64, SLOTS = 14, SOURCE = 1 };
#define MAX_CAP ((size_t)1 << 25)
typedef uint64_t Word;
typedef struct { Word key, count; } Entry;
typedef struct { Entry *data; size_t cap, used; } Table;

_Static_assert(MAX_CAP <= SIZE_MAX / sizeof(Entry), "table too large");
_Static_assert(SLOTS + 1 <= 15 && 4 * SLOTS <= 64, "invalid slot layout");

static _Noreturn void fail(const char *message) {
    fprintf(stderr, "400006_01: %s\n", message);
    exit(EXIT_FAILURE);
}

static inline int tag(int slot) { return slot + 2; }

static inline int slot_shift(int slot) {
    if (slot < 0 || slot >= SLOTS) fail("invalid frontier slot");
    return 4 * slot;
}

static inline int get(Word key, int slot) {
    return (int)((key >> slot_shift(slot)) & 15);
}

static inline Word put(Word key, int slot, int value) {
    const int shift = slot_shift(slot);  /* 0..52 */
    return (key & ~(UINT64_C(15) << shift)) | ((Word)value << shift);
}

/* Multiplication modulo 2^64 is intentional in the hash only. */
static size_t hash_key(Word x) {
    x ^= x >> 30;
    x = (Word)((__uint128_t)x * UINT64_C(0xbf58476d1ce4e5b9));
    x ^= x >> 27;
    x = (Word)((__uint128_t)x * UINT64_C(0x94d049bb133111eb));
    return (size_t)(x ^ (x >> 31));
}

/* Capacities are powers of two. Positive counts distinguish occupied
 * entries, even for key zero. Compare the full key after every collision. */
static Table allocate_table(size_t cap) {
    if (cap > MAX_CAP) fail("state table capacity exceeded");
    Table t = {calloc(cap, sizeof(Entry)), cap, 0};
    if (!t.data) fail("out of memory");
    return t;
}

static void reset(Table *t, size_t hint) {
    size_t cap = 16;
    while (cap < hint) cap *= 2;
    if (t->cap < cap || t->cap > 4 * cap) {
        free(t->data);
        *t = allocate_table(cap);
    } else {
        memset(t->data, 0, t->cap * sizeof(Entry));
        t->used = 0;
    }
}

static inline Entry *bucket(Table *t, Word key) {
    const size_t mask = t->cap - 1;
    size_t i = hash_key(key) & mask;
    while (t->data[i].count && t->data[i].key != key)
        i = (i + 1) & mask;
    return &t->data[i];
}

static void grow(Table *t) {
    if (t->cap >= MAX_CAP) fail("state table capacity exceeded");
    Table bigger = allocate_table(2 * t->cap);
    for (size_t i = 0; i < t->cap; ++i) {
        const Entry e = t->data[i];
        if (e.count) *bucket(&bigger, e.key) = e;
    }
    bigger.used = t->used;
    free(t->data);
    *t = bigger;
}

static inline void add(Table *t, Word key, Word count) {
    if (4 * t->used >= 3 * t->cap) grow(t);
    Entry *e = bucket(t, key);
    if (!e->count) {
        ++t->used;
        e->key = key;
    }
    if (count > UINT64_MAX - e->count) fail("path count overflow");
    e->count += count;
}

typedef struct { int x, y, z; } Point;
typedef struct {
    int incoming, old[3], future[3];
    int slot, forward;
} Step;

static bool adjacent(Point a, Point b) {
    return abs(a.x-b.x) + abs(a.y-b.y) + abs(a.z-b.z) == 1;
}

/* 4^3 vertices at most. Each has at most three earlier neighbors.
 * A slot can be reused immediately after its last possible edge has
 * been decided. Check the width before processing any state keys. */
static int make_steps(int n, Step steps[VERTICES]) {
    Point v[VERTICES];
    int size = 0;
    for (int d = 0; d <= 3*(n-1); ++d)
        for (int x = 0; x < n; ++x)
            for (int y = 0; y < n; ++y) {
                int z = d-x-y;
                if (0 <= z && z < n) v[size++] = (Point){x,y,z};
            }

    int left[VERTICES] = {0};
    bool taken[SLOTS] = {false};
    for (int i = 0; i < size; ++i) {
        Step *s = &steps[i];
        *s = (Step){.slot = -1};
        for (int j = 0; j < i; ++j) {
            if (!adjacent(v[i], v[j])) continue;
            const int a = steps[j].slot;
            if (a < 0 || a >= SLOTS || !taken[a] || s->incoming >= 3)
                fail("invalid frontier");
            s->old[s->incoming] = a;
            s->future[s->incoming++] = --left[j];
            if (!left[j]) taken[a] = false;
        }
        for (int j = i+1; j < size; ++j)
            if (adjacent(v[i], v[j])) ++left[i];
        s->forward = left[i];
        if (s->forward) {
            int slot = 0;
            while (slot < SLOTS && taken[slot]) ++slot;
            if (slot == SLOTS) fail("frontier too wide");
            taken[slot] = true;
            s->slot = slot;
        }
    }
    return size;
}

static void advance(const Step *s, Entry e, Table *next) {
    int force = 0, end[3] = {0};
    for (int j = 0; j < s->incoming; ++j) {
        const int i = s->old[j];
        const int x = get(e.key, i);
        if (!x) continue;
        const int need = 1 + (x == tag(i));
        /* The current edge and future[j] later ones are all that remain.
         * If all are needed, the current edge is mandatory. */
        if (need > s->future[j] + 1) return;
        if (need > s->future[j]) force |= 1 << j;
        end[j] = x;
    }

    /* No incoming edges: leave an isolated vertex. */
    if (!force && s->forward >= 2)
        add(next, put(e.key, s->slot, tag(s->slot)), e.count);

    for (int j = 0; j < s->incoming; ++j) {
        const int a = s->old[j], x = end[j];
        if (!x) continue;
        /* One incoming edge: transfer its free end to the new vertex. */
        if ((force & (1 << j)) == force) {
            Word key = put(e.key, a, 0);
            if (s->forward) {
                if (x != SOURCE) key = put(key, x-2, tag(s->slot));
                add(next, put(key, s->slot, x), e.count);
            } else if (x == SOURCE && !key) {
                add(next, 0, e.count);
            }
        }
        if (!s->forward) continue;  /* the goal needs exactly one edge */

        /* Two incoming edges: splice two distinct path components.
         * For an isolated predecessor its remaining end is itself. */
        for (int k = j+1; k < s->incoming; ++k) {
            const int b = s->old[k], y = end[k];
            if (!y || x == tag(b)) continue;  /* unavailable or a cycle */
            const int mask = (1 << j) | (1 << k);
            if ((force & mask) != force) continue;
            Word key = put(put(e.key, a, 0), b, 0);
            if (x != SOURCE) key = put(key, x-2, y);
            if (y != SOURCE) key = put(key, y-2, x);
            add(next, key, e.count);
        }
    }
}

static Word solve(int n, bool stats) {
    if (n == 1) return 1;  /* the path of length zero */
    Step steps[VERTICES] = {0};
    const int size = make_steps(n, steps);
    if (size != n*n*n || size < 2 || steps[0].slot < 0) fail("invalid sweep");
    Table current = {0}, next = {0};
    reset(&current, 1);
    add(&current, put(0, steps[0].slot, SOURCE), 1);
    for (int i = 1; i < size; ++i) {
        reset(&next, current.used);
        for (size_t j = 0; j < current.cap; ++j)
            if (current.data[j].count)
                advance(&steps[i], current.data[j], &next);
        Table tmp = current;
        current = next;
        next = tmp;
        if (stats) fprintf(stderr, "%d/%d  %zu states\n", i+1, size, current.used);
    }
    Word answer = bucket(&current, 0)->count;
    free(current.data);
    free(next.data);
    return answer;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3 || (argc == 3 && strcmp(argv[2], "--stats") != 0)
        || strlen(argv[1]) != 1 || argv[1][0] < '1' || argv[1][0] > '0' + MAX_N) {
        fprintf(stderr, "Usage: ./400006_01 n [--stats]  (1 <= n <= %d)\n", MAX_N);
        return EXIT_FAILURE;
    }
    Word answer = solve(argv[1][0] - '0', argc == 3);
    if (printf("%" PRIu64 "\n", answer) < 0 || fflush(stdout) != 0)
        fail("output failed");
    return EXIT_SUCCESS;
}
