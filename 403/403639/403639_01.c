/*
 * A403639. Maximum size of S contained in {1,...,n} such that
 * y-x does not divide y for x,y in S with y-x >= 2.
 *
 * cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *   403639_01.c -o 403639_01
 * ./403639_01 [NMAX]           (default 10000, supported range 1..10000)
 *
 * Writes b403639.txt in the working directory when all terms are verified.
 * An existing b-file is accepted only if it is a regular file and its
 * contents match byte for byte. Existing paths are preserved. Publication
 * uses atomic POSIX link().
 *
 * Two vertices conflict when their difference is >= 2 and divides both.
 * All odds and the powers 2^k with k odd form an independent set. A
 * difference between two odds is even. A difference between an odd and
 * a power of two cannot be an odd divisor >= 2 of that power. For powers
 * 2^i and 2^j with i < j the difference divides both exactly when j=i+1.
 *
 * For a matching upper bound, partition the vertices into cliques. Pair
 * the positive powers of two in increasing order, leaving a singleton
 * when necessary. Put each other even in a clique rooted at an odd.
 * The greedy search chooses the even with the fewest remaining roots and
 * assigns it to the root that removes the fewest choices from other evens.
 * If no root is available, the program stops without creating a b-file.
 * It verifies each completed partition using the original definition.
 */

#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum {
    MAX_N = 10000,
    /* For odd d >= 3 there are at most MAX_N/d edges of difference d.
       Each range [2^k,2^(k+1)) contributes at most MAX_N edges. */
    MAX_EDGES = 14 * MAX_N
};

typedef struct {
    int even, odd;
    int next_even, next_odd;
    bool available;
} Edge;

/* Vertices use indices 1..MAX_N. Edge indices start at 1, with 0 as a
   sentinel. All counts and products below are bounded by MAX_EDGES or
   4*MAX_N, except for allocation and I/O sizes supplied by sizeof. */
static Edge edges[MAX_EDGES + 1];
static int edge_count;
static int from_even[MAX_N + 1], from_odd[MAX_N + 1];
static int root_of[MAX_N + 1], first_member[MAX_N + 1], next_member[MAX_N + 1];
static int choices[MAX_N + 1], heap[MAX_N + 1], position[MAX_N + 1];
static int heap_size;
static int values[MAX_N + 1];

static bool power_of_two(int x)
{
    return x > 0 && (x & (x - 1)) == 0;
}

static bool conflict(int a, int b)
{
    int hi = a > b ? a : b;
    int lo = a > b ? b : a;
    int difference = hi - lo;
    return difference >= 2 && hi % difference == 0;
}

static bool add_edge(int even, int odd)
{
    if (edge_count == MAX_EDGES)
        return false;
    int id = ++edge_count;
    edges[id] = (Edge){even, odd, from_even[even], from_odd[odd], false};
    from_even[even] = id;
    from_odd[odd] = id;
    return true;
}

static bool build_graph(int limit)
{
    for (int d = 3; d <= limit / 2; d += 2) {
        for (int even = 2 * d; even <= limit; even += 2 * d) {
            if (!add_edge(even, even - d))
                return false;
            if (even + d <= limit && !add_edge(even, even + d))
                return false;
        }
    }
    return true;
}

static bool precedes(int a, int b)
{
    return choices[a] < choices[b] || (choices[a] == choices[b] && a > b);
}

static void swap_heap(int a, int b)
{
    int saved = heap[a];
    heap[a] = heap[b];
    heap[b] = saved;
    position[heap[a]] = a;
    position[heap[b]] = b;
}

static void move_up(int index)
{
    while (index > 1 && precedes(heap[index], heap[index / 2])) {
        swap_heap(index, index / 2);
        index /= 2;
    }
}

static void move_down(int index)
{
    while (2 * index <= heap_size) {
        int child = 2 * index;
        if (child < heap_size && precedes(heap[child + 1], heap[child]))
            ++child;
        if (!precedes(heap[child], heap[index]))
            break;
        swap_heap(index, child);
        index = child;
    }
}

static int remove_first(void)
{
    int first = heap[1];
    heap[1] = heap[heap_size--];
    position[heap[1]] = 1;
    position[first] = 0;
    move_down(1);
    return first;
}

static void initialize_cover(int n)
{
    memset(position, 0, sizeof position);
    memset(first_member, 0, sizeof first_member);
    heap_size = 0;
    for (int even = 6; even <= n; even += 2) {
        if (power_of_two(even))
            continue;
        int count = 0;
        for (int id = from_even[even]; id; id = edges[id].next_even) {
            edges[id].available = edges[id].odd <= n;
            if (edges[id].available)
                ++count;
        }
        choices[even] = count;
        root_of[even] = 0;
        heap[++heap_size] = even;
        position[even] = heap_size;
    }
    for (int index = heap_size / 2; index > 0; --index)
        move_down(index);
}

static int choose_root(int even)
{
    int best = 0;
    int best_loss = MAX_N + 1;
    for (int id = from_even[even]; id; id = edges[id].next_even) {
        if (!edges[id].available)
            continue;
        int odd = edges[id].odd;
        int loss = 0;
        for (int j = from_odd[odd]; j; j = edges[j].next_odd) {
            int other = edges[j].even;
            if (position[other] && edges[j].available && !conflict(other, even))
                ++loss;
        }
        if (loss < best_loss || (loss == best_loss && odd < best)) {
            best_loss = loss;
            best = odd;
        }
    }
    return best;
}

static bool find_cover(int n)
{
    initialize_cover(n);
    while (heap_size > 0) {
        int even = remove_first();
        int odd = choose_root(even);
        if (!odd) {
            fprintf(stderr, "Could not find a clique cover at n=%d (even %d).\n",
                    n, even);
            return false;
        }
        root_of[even] = odd;
        next_member[even] = first_member[odd];
        first_member[odd] = even;
        for (int id = from_odd[odd]; id; id = edges[id].next_odd) {
            int other = edges[id].even;
            if (position[other] && edges[id].available && !conflict(other, even)) {
                edges[id].available = false;
                --choices[other];
                move_up(position[other]);
            }
        }
    }
    return true;
}

static bool verify_cover(int n, int *number_of_cliques)
{
    /* Rebuild lists from the assignment. Each non-power even occurs once. */
    memset(first_member, 0, sizeof first_member);
    for (int even = 6; even <= n; even += 2) {
        if (power_of_two(even))
            continue;
        int odd = root_of[even];
        if (odd < 1 || odd > n || odd % 2 == 0 || !conflict(odd, even))
            return false;
        for (int other = first_member[odd]; other; other = next_member[other]) {
            if (!conflict(other, even))
                return false;
        }
        next_member[even] = first_member[odd];
        first_member[odd] = even;
    }
    int cliques = 0;
    for (int odd = 1; odd <= n; odd += 2)
        ++cliques;
    /* p <= n <= 10000 while in the loop, so 2*p and 4*p fit int. */
    for (int p = 2; p <= n; p *= 4) {
        if (2 * p <= n && !conflict(p, 2 * p))
            return false;
        ++cliques;
    }
    *number_of_cliques = cliques;
    return true;
}

static int lower_bound(int n)
{
    int size = (n + 1) / 2;
    for (int p = 2; p <= n; p *= 4)
        ++size;
    return size;
}

static FILE *open_regular_for_read(const char *path)
{
    /* Nonblocking open handles FIFOs. Check the type on the opened descriptor. */
    int fd = open(path, O_RDONLY | O_NONBLOCK);
    if (fd < 0) {
        perror(path);
        return NULL;
    }
    struct stat info;
    if (fstat(fd, &info) != 0) {
        perror(path);
        close(fd);
        return NULL;
    }
    if (!S_ISREG(info.st_mode)) {
        fprintf(stderr, "%s is not a regular file.\n", path);
        close(fd);
        return NULL;
    }
    FILE *file = fdopen(fd, "rb");
    if (!file) {
        perror(path);
        close(fd);
    }
    return file;
}

static bool identical_files(const char *a, const char *b)
{
    FILE *left = open_regular_for_read(a);
    if (!left)
        return false;
    FILE *right = open_regular_for_read(b);
    if (!right) {
        fclose(left);
        return false;
    }
    int x, y;
    do {
        x = fgetc(left);
        y = fgetc(right);
    } while (x == y && x != EOF);
    bool identical = x == y && !ferror(left) && !ferror(right);
    fclose(left);
    fclose(right);
    return identical;
}

static bool save_bfile(int limit)
{
    const char path[] = "b403639.txt";
    char temporary[] = ".b403639.txt.XXXXXX";
    int fd = mkstemp(temporary);
    if (fd < 0) {
        perror("mkstemp");
        return false;
    }
    FILE *file = fdopen(fd, "w");
    bool ok = file != NULL;
    if (!file) {
        perror("fdopen");
        close(fd);
    } else {
        for (int n = 1; ok && n <= limit; ++n)
            ok = fprintf(file, "%d %d\n", n, values[n]) >= 0;
        if (ok)
            ok = fflush(file) == 0 && fsync(fd) == 0;
        if (fclose(file) != 0)
            ok = false;
        if (!ok)
            fprintf(stderr, "Could not write the temporary b-file.\n");
    }
    if (ok && link(temporary, path) != 0) {
        if (errno == EEXIST) {
            ok = identical_files(path, temporary);
            if (!ok)
                fprintf(stderr, "Could not confirm a match with existing %s. It was preserved.\n", path);
        } else {
            perror(path);
            ok = false;
        }
    }
    if (unlink(temporary) != 0) {
        perror(temporary);
        ok = false;
    }
    return ok;
}

int main(int argc, char **argv)
{
    int limit = MAX_N;
    if (argc == 2) {
        char *end;
        errno = 0;
        long parsed = strtol(argv[1], &end, 10);
        if (errno || end == argv[1] || *end || parsed < 1 || parsed > MAX_N)
            limit = 0;
        else
            limit = (int)parsed;
    }
    if (argc > 2 || limit == 0) {
        fprintf(stderr, "Usage: %s [NMAX], with 1 <= NMAX <= %d.\n",
                argv[0], MAX_N);
        return EXIT_FAILURE;
    }
    if (!build_graph(limit)) {
        fprintf(stderr, "Edge storage exhausted.\n");
        return EXIT_FAILURE;
    }
    for (int n = 1; n <= limit; ++n) {
        int upper;
        if (!find_cover(n))
            return EXIT_FAILURE;
        if (!verify_cover(n, &upper) || upper != lower_bound(n)) {
            fprintf(stderr, "Certificate check failed at n=%d.\n", n);
            return EXIT_FAILURE;
        }
        values[n] = upper;
    }
    if (!save_bfile(limit))
        return EXIT_FAILURE;
    printf("Verified n=1..%d. b403639.txt ends with %d %d.\n",
           limit, limit, values[limit]);
    return EXIT_SUCCESS;
}
