#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#define _POSIX_C_SOURCE 200809L

/*
 * A400028: maximum number of triangles in an n-vertex simple graph
 * in which every edge belongs to exactly one triangle.
 *
 * Equivalently, take the triangles as triples. They form a linear
 * 3-uniform hypergraph, and any three triples span at least seven vertices.
 * Indeed, the only way three linear triples can span at most six vertices
 * is to meet pairwise in three distinct vertices. Those intersections form
 * an extra triangle in the union graph. Conversely, any extra triangle
 * takes its edges from three different triples meeting this way.
 * This is the linear case related to
 * Erdos Problem 716 (https://www.erdosproblems.com/716).
 *
 * cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *     -pthread 400028_01.c -o 400028_01
 * CAKE_LPR="$HOME/.local/bin/cake_lpr" ./400028_01 24 8
 *
 * The full run computes a(0),...,a(NMAX). Only verified terms go to stdout.
 * When stdout and stderr share a display, print progress on separate lines
 * and print the confirmed sequence at the end or on a handled interruption.
 * Separate streams keep the incremental sequence and the detailed witnesses.
 * Use --decide N T [JOBS] to check whether a graph with exactly T triangles
 * exists. Use --erdos716 NMAX [JOBS] for the literal extremal number in
 * Problem 716. A single --decide run uses no previously computed maxima.
 * CaDiCaL and cake_lpr are found on PATH or via CADICAL and CAKE_LPR.
 * Each solver model is validated directly, and each UNSAT answer has its
 * LRAT proof checked against its own CNF. A verified witness settles the
 * existence test and stops other running cases. Otherwise an error leaves
 * the current test unresolved. SIGINT and SIGTERM stop and reap this run's
 * subprocesses, keeping the confirmed terms already written to stdout.
 *
 * Write d(v) for the number of triangles at v, and M=floor((n+3)/2).
 * The neighbors of v form exactly d(v) disjoint edges. For any triangle
 * xyz an outside vertex can be adjacent to at most one of x,y,z, so
 * d(x)+d(y)+d(z) <= M. Adding over all t triangles gives sum d(v)^2 <= M*t,
 * and sum d(v)=3*t. Cauchy-Schwarz gives 9*t <= n*M for t>0.
 *
 * Deleting a set of vertices keeps the triples disjoint from it, and the
 * union graph of these triples is still valid. With earlier maxima proved
 * in this run, each set of k vertices must meet at least t-a(n-k) triangles.
 * A degree sum bounds this number from above. Subtract duplicate incidences
 * in the fixed triangles through vertex 0 for a sharper upper bound.
 * For an edge or a triangle, the required overlap subtracts one or two,
 * respectively, from the sum of the endpoint triangle degrees.
 *
 * Enumerate sorted degree multisets, then put a vertex of maximum
 * degree D at 0. Its neighbors are ordered by the degree pairs of the
 * matching, and the rest by degree. If n_D vertices have degree D,
 * the sum of their graph degrees toward one another is at least
 * 2*D*n_D - (6*t-2*D*n_D). Some maximum-degree vertex therefore has
 * at least the ceiling of this quantity divided by n_D such neighbors.
 *
 * A triangle variable is equivalent to the three corresponding edges
 * being present. Each present edge requires one of its triangle
 * variables, and an at-most-one constraint ensures uniqueness.
 * Constraining every graph degree to 2*d(v) gives exactly t triangles.
 * Sorting adjacency columns to fixed neighbors within each equal-degree
 * block of the remaining vertices is allowed by relabeling that block.
 *
 * In the unrestricted version with three triples spanning at least seven
 * vertices, two triples that share two vertices use four vertices total.
 * Every third triple must avoid those four vertices. Such pairs can be
 * removed as disjoint components until the rest is linear. Conversely
 * adjoining each isolated pair preserves the restriction: a third triple
 * disjoint from its four vertices makes a union of size seven.
 * Thus B(n)=max(A400028(n), B(n-4)+2) when n>=4, and B(n)=A400028(n)
 * for n<4. The literal six-vertex condition of Problem 716 gives B(n)
 * for n>=6 and binomial(n,3) below six, where it is vacuous.
 */

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

enum {
    MAX_N = 32,
    MAX_EDGES = MAX_N * (MAX_N - 1) / 2,
    MAX_JOBS = 32,
    PATH_SIZE = 128
};

enum Result { ERROR = -1, IMPOSSIBLE = 0, EXISTS = 1 };

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "the signal flag must be lock-free");
static atomic_int interrupt_signal;

static void stop_on_signal(int signo)
{
    interrupt_signal = signo;
}

static bool stopping(void)
{
    return atomic_load_explicit(&interrupt_signal, memory_order_relaxed) != 0;
}

static int failure_status(void)
{
    int signo = atomic_load_explicit(&interrupt_signal, memory_order_relaxed);
    if (signo != 0) {
        fprintf(stderr, "Interrupted by signal %d\n", signo);
        return 128 + signo;
    }
    return EXIT_FAILURE;
}

typedef struct {
    int degree[MAX_N];
    int square_sum;
} Case;

typedef struct {
    Case *items;
    size_t length, capacity;
} Cases;

typedef struct {
    int high, low;
} Pair;

typedef struct {
    int n, t, limit, minimum;
    const int *previous;
    int count[MAX_N];
    Pair pairs[MAX_EDGES];
    int pair_count;
    Case current;
    Cases cases;
} Enumeration;

typedef struct {
    FILE *file;
    int variables;
    size_t clauses;
    bool failed;
} Cnf;

typedef struct {
    int n, t;
    const Case *cases;
    size_t count;
    const char *directory, *solver, *checker;
    const int *previous;
    atomic_size_t next;
    atomic_bool found, failed;
    atomic_int finished;
    pthread_mutex_t child_lock;
    pid_t children[MAX_JOBS];
    bool witness[MAX_N][MAX_N];
} Work;

typedef struct {
    Work *work;
    int id;
    char cnf[PATH_SIZE], proof[PATH_SIZE], output[PATH_SIZE];
} Worker;

static void lower(int *cell, int value)
{
    if (value < *cell)
        *cell = value;
}

static bool deletion_possible(const Enumeration *s, int D)
{
    if (s->previous == NULL)
        return true;

    /*
     * For each set size, minimize sum d(v) minus the duplicate counts
     * from the D fixed triangles. Ignore all other duplicates, which
     * can only lower the actual number of triangles the set meets.
     * The two arrays fix whether vertex 0 is omitted or selected.
     */
    const int *d = s->current.degree;
    int without[MAX_N + 1], with[MAX_N + 1];
    for (int k = 0; k <= s->n; ++k)
        without[k] = with[k] = MAX_EDGES;
    without[0] = 0;
    with[1] = D;
    int used = 1;
    const int first_other = 1 + 2 * D;
    for (int i = 1; i < first_other; i += 2) {
        /* The greater degree of the matched pair is listed first. */
        for (int k = used; k >= 0; --k) {
            lower(&without[k + 2], without[k] + d[i] + d[i + 1] - 1);
            lower(&without[k + 1], without[k] + d[i + 1]);
            lower(&with[k + 2], with[k] + d[i] + d[i + 1] - 2);
            lower(&with[k + 1], with[k] + d[i + 1] - 1);
        }
        used += 2;
    }
    for (int i = first_other; i < s->n; ++i) {
        for (int k = used; k >= 0; --k) {
            lower(&without[k + 1], without[k] + d[i]);
            lower(&with[k + 1], with[k] + d[i]);
        }
        ++used;
    }
    for (int k = 1; k <= s->n; ++k)
        if (without[k] < s->t - s->previous[s->n - k] ||
            with[k] < s->t - s->previous[s->n - k])
            return false;
    return true;
}

static bool outside_possible(const Enumeration *s, int D)
{
    /*
     * A neighbor of 0 uses its remaining d(v)-1 triangles on disjoint
     * pairs of outside vertices. For a necessary test, it can choose the
     * 2(d(v)-1) smallest positive outside degrees. Pairing the extremes
     * minimizes the largest pair sum: the smallest can be swapped into
     * the largest's pair without making either replacement pair too large.
     */
    const int *d = s->current.degree;
    int first_other = 1 + 2 * D, end = s->n;
    while (end > first_other && d[end - 1] == 0)
        --end;
    for (int v = 1; v < first_other; ++v) {
        int needed = 2 * (d[v] - 1);
        if (needed > end - first_other)
            return false;
        for (int i = 0; i < needed / 2; ++i)
            if (d[end - needed + i] + d[end - 1 - i] + d[v] > s->limit)
                return false;
    }

    /*
     * An outside vertex can meet at most one endpoint of each matched
     * pair: the matching edge already has 0 as its unique third vertex.
     * Each triangle at w uses at most one edge from w to the neighborhood.
     * Thus j matched pairs can use at most min(j,d(w)) edges to w.
     * For each j, it suffices to check the j largest pair demands.
     */
    int pairs_by_demand[MAX_N] = {0};
    for (int v = 1; v < first_other; v += 2)
        ++pairs_by_demand[d[v] + d[v + 1] - 2];
    int j = 0, demand = 0;
    for (int size = s->limit - D - 2; size >= 0; --size) {
        for (int p = 0; p < pairs_by_demand[size]; ++p) {
            ++j;
            demand += 2 * size;
            int capacity = 0;
            for (int w = first_other; w < end; ++w)
                capacity += d[w] < j ? d[w] : j;
            if (demand > capacity)
                return false;
        }
    }
    return true;
}

static bool add_case(Enumeration *s)
{
    if (s->cases.length == s->cases.capacity) {
        if (s->cases.capacity > SIZE_MAX / sizeof(Case) / 2)
            return false;
        size_t capacity = s->cases.capacity ? 2 * s->cases.capacity : 32;
        Case *items = realloc(s->cases.items, capacity * sizeof(*items));
        if (items == NULL)
            return false;
        s->cases.items = items;
        s->cases.capacity = capacity;
    }
    s->cases.items[s->cases.length++] = s->current;
    return true;
}

static bool choose_pairs(Enumeration *s, int D, int pair, int first,
                         int required)
{
    if (stopping())
        return false;
    if (pair == D) {
        if (required > 0)
            return true;
        int pos = 1 + 2 * D;
        for (int d = D; d >= 0; --d)
            for (int k = 0; k < s->count[d]; ++k)
                s->current.degree[pos++] = d;
        return !outside_possible(s, D) || !deletion_possible(s, D) ||
               add_case(s);
    }
    if (required > 2 * (D - pair))
        return true;
    for (int i = first; i < s->pair_count; ++i) {
        int a = s->pairs[i].high, b = s->pairs[i].low;
        if (s->count[a] == 0 || s->count[b] <= (a == b))
            continue;
        --s->count[a];
        --s->count[b];
        s->current.degree[1 + 2 * pair] = a;
        s->current.degree[2 + 2 * pair] = b;
        bool ok = choose_pairs(s, D, pair + 1, i,
                               required - (a == D) - (b == D));
        ++s->count[b];
        ++s->count[a];
        if (!ok)
            return false;
    }
    return true;
}

static bool split_neighborhood(Enumeration *s, int D)
{
    /* Check the smallest possible degree sum for each deletion size. */
    if (s->previous != NULL) {
        int k = 0, sum = 0;
        for (int d = s->minimum; d <= D; ++d)
            for (int i = 0; i < s->count[d]; ++i) {
                ++k;
                sum += d;
                if (sum < s->t - s->previous[s->n - k])
                    return true;
            }
    }
    int n_D = s->count[D];
    int numerator = 4 * D * n_D - 6 * s->t;
    int required = numerator > 0 ? (numerator + n_D - 1) / n_D : 0;
    if (3 * s->t > D + D * (s->limit - D) + (s->n - 1 - 2 * D) * D)
        return true;
    s->current.degree[0] = D;
    s->pair_count = 0;
    --s->count[D];
    for (int a = D; a >= 1; --a)
        for (int b = a; b >= 1; --b)
            if (s->count[a] > 0 && s->count[b] > (a == b) &&
                a + b + D <= s->limit)
                s->pairs[s->pair_count++] = (Pair){a, b};
    bool ok = choose_pairs(s, D, 0, 0, required);
    ++s->count[D];
    return ok;
}

static bool choose_degrees(Enumeration *s, int left, int sum, int squares,
                           int cap, int D)
{
    if (stopping())
        return false;
    if (left == 0) {
        s->current.square_sum = s->limit * s->t - squares;
        return sum != 0 || split_neighborhood(s, D);
    }
    if (sum > left * cap || sum < left * s->minimum)
        return true;
    /* Among left integers with total sum, balanced parts minimize squares. */
    int q = sum / left, r = sum % left;
    if ((left - r) * q * q + r * (q + 1) * (q + 1) > squares)
        return true;
    int lo = q + (r != 0);
    if (lo < s->minimum)
        lo = s->minimum;
    int hi = cap < sum ? cap : sum;
    for (int d = hi; d >= lo; --d) {
        if (d * d > squares)
            continue;
        ++s->count[d];
        bool ok = choose_degrees(s, left - 1, sum - d, squares - d * d,
                                 d, left == s->n ? d : D);
        --s->count[d];
        if (!ok)
            return false;
    }
    return true;
}

static void clause(Cnf *cnf, const int *lits, int length)
{
    ++cnf->clauses;
    if (cnf->file == NULL || cnf->failed)
        return;
    for (int i = 0; i < length; ++i)
        if (fprintf(cnf->file, "%d ", lits[i]) < 0)
            cnf->failed = true;
    if (fputs("0\n", cnf->file) == EOF)
        cnf->failed = true;
}

#define CLAUSE(cnf, ...) do { \
    const int lits_[] = {__VA_ARGS__}; \
    clause(cnf, lits_, (int)(sizeof(lits_) / sizeof(lits_[0]))); \
} while (0)

static void at_most(Cnf *cnf, const int *lits, int length, int k)
{
    if (k >= length)
        return;
    if (k == 0) {
        for (int i = 0; i < length; ++i)
            CLAUSE(cnf, -lits[i]);
        return;
    }

    /*
     * A true literal and the prefix-count indicators force the next count.
     * Indicators need only be forced in this direction. Actual prefix
     * counts extend any assignment with at most k true literals.
     */
    int previous[MAX_N] = {0};
    for (int i = 0; i < length; ++i) {
        int current[MAX_N] = {0};
        int end = i + 1 < k ? i + 1 : k;
        for (int j = 1; j <= end; ++j) {
            current[j] = ++cnf->variables;
            if (j <= i)
                CLAUSE(cnf, -previous[j], current[j]);
            if (j == 1)
                CLAUSE(cnf, -lits[i], current[j]);
            else
                CLAUSE(cnf, -lits[i], -previous[j - 1], current[j]);
        }
        if (i >= k)
            CLAUSE(cnf, -lits[i], -previous[k]);
        memcpy(previous, current, sizeof(previous));
    }
}

static void order_columns(Cnf *cnf, int a[3], int b[3], int count)
{
    int equal = 0;
    for (int i = 0; i < count; ++i) {
        if (equal != 0)
            CLAUSE(cnf, -equal, a[i], -b[i]);
        else
            CLAUSE(cnf, a[i], -b[i]);

        if (i + 1 == count)
            break;
        int next = ++cnf->variables;
        if (equal != 0) {
            CLAUSE(cnf, -equal, -a[i], -b[i], next);
            CLAUSE(cnf, -equal, a[i], b[i], next);
        } else {
            CLAUSE(cnf, -a[i], -b[i], next);
            CLAUSE(cnf, a[i], b[i], next);
        }
        equal = next;
    }
}

static void build_cnf(Cnf *cnf, const Case *instance, int n, int t,
                      const int *previous)
{
    const int *d = instance->degree;
    int D = d[0], first_other = 1 + 2 * D, M = (n + 3) / 2;
    int pair_minimum = previous == NULL ? 0 : t - previous[n - 2] + 1;
    int triangle_minimum = previous == NULL ? 0 : t - previous[n - 3] + 2;
    int edge[MAX_N][MAX_N] = {{0}};
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            edge[a][b] = edge[b][a] = ++cnf->variables;
    int edge_count = cnf->variables;

    for (int a = 1; a < first_other; ++a) {
        CLAUSE(cnf, edge[0][a]);
        for (int b = a + 1; b < first_other; ++b)
            CLAUSE(cnf, (a % 2 == 1 && b == a + 1 ? 1 : -1) * edge[a][b]);
    }
    for (int v = first_other; v < n; ++v)
        CLAUSE(cnf, -edge[0][v]);

    for (int v = first_other; v + 1 < n; ++v) {
        if (d[v] != d[v + 1])
            continue;
        int a[3], b[3], refs = D >= 2 ? 3 : 2;
        for (int i = 0; i < refs; ++i) {
            a[i] = edge[i + 1][v];
            b[i] = edge[i + 1][v + 1];
        }
        order_columns(cnf, a, b, refs);
    }

    int through[MAX_EDGES + 1][MAX_N];
    int size[MAX_EDGES + 1] = {0};
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            for (int c = b + 1; c < n; ++c) {
                int ab = edge[a][b], ac = edge[a][c], bc = edge[b][c];
                int sum = d[a] + d[b] + d[c];
                if (sum > M || sum < triangle_minimum ||
                    d[a] + d[b] < pair_minimum ||
                    d[a] + d[c] < pair_minimum ||
                    d[b] + d[c] < pair_minimum) {
                    CLAUSE(cnf, -ab, -ac, -bc);
                    continue;
                }
                int tri = ++cnf->variables;
                CLAUSE(cnf, -tri, ab);
                CLAUSE(cnf, -tri, ac);
                CLAUSE(cnf, -tri, bc);
                CLAUSE(cnf, -ab, -ac, -bc, tri);
                through[ab][++size[ab]] = tri;
                through[ac][++size[ac]] = tri;
                through[bc][++size[bc]] = tri;
            }
        }
    }
    for (int e = 1; e <= edge_count; ++e) {
        through[e][0] = -e;
        clause(cnf, through[e], size[e] + 1);
        at_most(cnf, through[e] + 1, size[e], 1);
    }
    for (int a = 1; a < n; ++a) {
        int inc[MAX_N], count = 0;
        for (int b = 0; b < n; ++b)
            if (a != b)
                inc[count++] = edge[a][b];
        at_most(cnf, inc, count, 2 * d[a]);
        for (int i = 0; i < count; ++i)
            inc[i] = -inc[i];
        at_most(cnf, inc, count, count - 2 * d[a]);
    }
}

static bool write_cnf(const char *path, const Work *w, const Case *instance,
                      int *variables)
{
    Cnf header = {0};
    build_cnf(&header, instance, w->n, w->t, w->previous);
    FILE *file = fopen(path, "w");
    if (file == NULL)
        return false;
    Cnf body = {.file = file};
    if (fprintf(file, "p cnf %d %zu\n", header.variables, header.clauses) < 0)
        body.failed = true;
    build_cnf(&body, instance, w->n, w->t, w->previous);
    bool closed = fclose(file) == 0;
    *variables = body.variables;
    return closed && !body.failed && body.variables == header.variables &&
           body.clauses == header.clauses;
}

static void check_mutex(int error, const char *operation)
{
    if (error != 0) {
        fprintf(stderr, "%s: %s\n", operation, strerror(error));
        exit(EXIT_FAILURE);
    }
}

static void stop_child(pid_t pid)
{
    /* Each spawned command owns a group whose ID is its unreaped PID. */
    if (kill(-pid, SIGKILL) != 0 && kill(pid, SIGKILL) != 0 && errno != ESRCH)
        perror("Stopping SAT subprocess");
}

/* The caller holds child_lock, which also protects reaping and registration. */
static void stop_children(const Work *w)
{
    for (int id = 0; id < MAX_JOBS; ++id)
        if (w->children[id] > 0)
            stop_child(w->children[id]);
}

static int run_program(Worker *worker, char *const argv[], const char *output)
{
    posix_spawn_file_actions_t actions;
    int rc = posix_spawn_file_actions_init(&actions);
    if (rc != 0)
        return -1;
    posix_spawnattr_t attr;
    rc = posix_spawnattr_init(&attr);
    if (rc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        return -1;
    }
    rc = posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, output,
                                         O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (rc == 0)
        rc = posix_spawnattr_setpgroup(&attr, 0);
    if (rc == 0)
        rc = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);

    Work *w = worker->work;
    pid_t pid = 0;
    if (rc == 0) {
        check_mutex(pthread_mutex_lock(&w->child_lock), "pthread_mutex_lock");
        if (!stopping() && !atomic_load(&w->found)) {
            rc = posix_spawnp(&pid, argv[0], &actions, &attr, argv, environ);
            if (rc == 0)
                w->children[worker->id] = pid;
        }
        check_mutex(pthread_mutex_unlock(&w->child_lock), "pthread_mutex_unlock");
    }
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&actions);
    if (rc != 0) {
        fprintf(stderr, "%s: %s\n", argv[0], strerror(rc));
        return -1;
    }
    if (pid == 0)
        return -1;

    /*
     * Observe the exit without reaping. Cancel and reap under the same
     * lock so a signal can never be sent to a recycled process ID.
     */
    siginfo_t info;
    int observed;
    do {
        observed = waitid(P_PID, (id_t)pid, &info, WEXITED | WNOWAIT);
    } while (observed < 0 && errno == EINTR);

    check_mutex(pthread_mutex_lock(&w->child_lock), "pthread_mutex_lock");
    int status;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, observed == 0 ? 0 : WNOHANG);
    } while (waited < 0 && errno == EINTR);
    if (waited == 0) {
        stop_child(pid);
        do {
            waited = waitpid(pid, &status, 0);
        } while (waited < 0 && errno == EINTR);
    }
    w->children[worker->id] = 0;
    check_mutex(pthread_mutex_unlock(&w->child_lock), "pthread_mutex_unlock");
    return observed == 0 && waited == pid && WIFEXITED(status) ?
           WEXITSTATUS(status) : -1;
}

static bool read_witness(const char *path, int variables, int n, int t,
                         bool graph[MAX_N][MAX_N])
{
    FILE *file = fopen(path, "r");
    if (file == NULL)
        return false;
    signed char value[MAX_EDGES + 1] = {0};
    int edges = n * (n - 1) / 2;
    char *line = NULL;
    size_t length = 0;
    bool valid = true;
    while (valid && getline(&line, &length, file) >= 0) {
        if (line[0] != 'v' || line[1] != ' ')
            continue;
        char *p = line + 1;
        while (*p == ' ' || *p == '\t')
            ++p;
        while (*p != '\n' && *p != '\r' && *p != '\0') {
            char *end;
            errno = 0;
            long literal = strtol(p, &end, 10);
            if (end == p || errno != 0 || literal < -variables ||
                literal > variables) {
                valid = false;
                break;
            }
            p = end;
            while (*p == ' ' || *p == '\t')
                ++p;
            if (literal == 0)
                break;
            long e = literal > 0 ? literal : -literal;
            if (e <= edges) {
                signed char sign = literal > 0 ? 1 : -1;
                if (value[e] != 0 && value[e] != sign) {
                    valid = false;
                    break;
                }
                value[e] = sign;
            }
        }
    }
    free(line);
    bool read_ok = !ferror(file) && feof(file);
    if (fclose(file) != 0 || !read_ok || !valid)
        return false;

    int e = 0, present = 0;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) {
            if (value[++e] == 0)
                return false;
            graph[a][b] = graph[b][a] = value[e] > 0;
            present += graph[a][b];
        }
    if (present != 3 * t)
        return false;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b) {
            if (!graph[a][b])
                continue;
            int common = 0;
            for (int c = 0; c < n; ++c)
                common += graph[a][c] && graph[b][c];
            if (common != 1)
                return false;
        }
    return true;
}

static bool checked_proof(const char *path)
{
    FILE *file = fopen(path, "r");
    if (file == NULL)
        return false;
    char *line = NULL;
    size_t size = 0;
    bool verified = false;
    while (getline(&line, &size, file) >= 0)
        if (strcmp(line, "s VERIFIED UNSAT\n") == 0 ||
            strcmp(line, "s VERIFIED UNSAT") == 0)
            verified = true;
    free(line);
    bool read_ok = !ferror(file) && feof(file);
    return fclose(file) == 0 && read_ok && verified;
}

static bool remove_if_present(const char *path)
{
    return unlink(path) == 0 || errno == ENOENT;
}

static bool clear_worker_files(const Worker *worker)
{
    bool proof = remove_if_present(worker->proof);
    bool cnf = remove_if_present(worker->cnf);
    bool output = remove_if_present(worker->output);
    return proof && cnf && output;
}

static void publish_witness(Work *w, bool graph[MAX_N][MAX_N])
{
    check_mutex(pthread_mutex_lock(&w->child_lock), "pthread_mutex_lock");
    if (!stopping() && !atomic_load(&w->found)) {
        memcpy(w->witness, graph, sizeof(w->witness));
        atomic_store(&w->found, true);
        stop_children(w);
    }
    check_mutex(pthread_mutex_unlock(&w->child_lock), "pthread_mutex_unlock");
}

static void *solve_cases(void *arg)
{
    Worker *worker = arg;
    Work *w = worker->work;
    char *solve[] = {(char *)w->solver, "--lrat", "--binary=false",
                     worker->cnf, worker->proof, NULL};
    char *check[] = {(char *)w->checker, worker->cnf, worker->proof, NULL};

    while (!stopping() && !atomic_load(&w->found) && !atomic_load(&w->failed)) {
        size_t i = atomic_fetch_add(&w->next, 1);
        if (i >= w->count)
            break;
        int variables;
        if (!write_cnf(worker->cnf, w, &w->cases[i], &variables)) {
            fprintf(stderr, "Cannot write CNF for case %zu in %s\n", i + 1, w->directory);
            atomic_store(&w->failed, true);
            break;
        }
        bool graph[MAX_N][MAX_N] = {{false}};
        int code = run_program(worker, solve, worker->output);
        if (stopping())
            break;
        if (code == 10 && read_witness(worker->output, variables, w->n, w->t, graph)) {
            publish_witness(w, graph);
            break;
        }
        if (stopping() || atomic_load(&w->found))
            break;
        bool valid = code == 20 && run_program(worker, check, worker->output) == 0 &&
                     checked_proof(worker->output);
        if (stopping() || atomic_load(&w->found))
            break;
        if (!valid || !clear_worker_files(worker)) {
            fprintf(stderr, "Case %zu could not be verified or cleaned up in %s (solver exit %d)\n",
                    i + 1, w->directory, code);
            atomic_store(&w->failed, true);
            break;
        }
    }
    atomic_fetch_add(&w->finished, 1);
    return NULL;
}

static int compare_cases(const void *left, const void *right)
{
    const Case *a = left, *b = right;
    return a->square_sum - b->square_sum;
}

static enum Result decide(int n, int t, int jobs, const char *solver,
                          const char *checker, const int *previous,
                          bool show_witness)
{
    if (stopping())
        return ERROR;
    if (t == 0)
        return EXISTS;
    if (n < 3 || t > n * ((n + 3) / 2) / 9)
        return IMPOSSIBLE;
    int minimum = previous == NULL ? 0 : t - previous[n - 1];
    Enumeration s = {.n = n, .t = t, .limit = (n + 3) / 2,
                     .minimum = minimum > 0 ? minimum : 0,
                     .previous = previous};
    int cap = (n - 1) / 2;
    if (cap > s.limit - 2)
        cap = s.limit - 2;
    bool enumerated = choose_degrees(&s, n, 3 * t, s.limit * t, cap, 0);
    if (!enumerated || stopping()) {
        if (!stopping())
            fputs("Cannot store the degree cases\n", stderr);
        free(s.cases.items);
        return ERROR;
    }
    fprintf(stderr, "n=%d, triangles=%d: %zu cases\n", n, t, s.cases.length);
    if (s.cases.length == 0) {
        free(s.cases.items);
        return IMPOSSIBLE;
    }

    /* Try more regular degree multisets first to find witnesses sooner. */
    qsort(s.cases.items, s.cases.length, sizeof(*s.cases.items), compare_cases);
    if (stopping()) {
        free(s.cases.items);
        return ERROR;
    }

    char directory[] = "/tmp/a400028.XXXXXX";
    if (mkdtemp(directory) == NULL) {
        perror(directory);
        free(s.cases.items);
        return ERROR;
    }
    Work w = {.n = n, .t = t, .cases = s.cases.items, .count = s.cases.length,
              .directory = directory, .solver = solver, .checker = checker,
              .previous = previous};
    atomic_init(&w.next, 0);
    atomic_init(&w.found, false);
    atomic_init(&w.failed, false);
    atomic_init(&w.finished, 0);
    int mutex_error = pthread_mutex_init(&w.child_lock, NULL);
    if (mutex_error != 0) {
        fprintf(stderr, "pthread_mutex_init: %s\n", strerror(mutex_error));
        free(s.cases.items);
        if (rmdir(directory) != 0)
            perror(directory);
        return ERROR;
    }
    if ((size_t)jobs > w.count)
        jobs = (int)w.count;

    pthread_t threads[MAX_JOBS];
    Worker workers[MAX_JOBS];
    int started = 0;
    for (; started < jobs && !stopping(); ++started) {
        Worker *worker = &workers[started];
        worker->work = &w;
        worker->id = started;
        /* The fixed mkdtemp template and maximum worker ID fit these buffers. */
        snprintf(worker->cnf, sizeof(worker->cnf), "%s/%d.cnf", directory, started);
        snprintf(worker->proof, sizeof(worker->proof), "%s/%d.lrat", directory, started);
        snprintf(worker->output, sizeof(worker->output), "%s/%d.out", directory, started);
        int error = pthread_create(&threads[started], NULL, solve_cases, worker);
        if (error != 0) {
            fprintf(stderr, "pthread_create: %s\n", strerror(error));
            atomic_store(&w.failed, true);
            break;
        }
    }
    /*
     * The handler only sets a flag. Stay out of a blocking join until the
     * workers finish, so this thread can stop any child blocked in a solver.
     */
    const struct timespec pause = {.tv_nsec = 20000000L};
    bool cancelled = false;
    while (atomic_load(&w.finished) < started) {
        if (stopping() && !cancelled) {
            check_mutex(pthread_mutex_lock(&w.child_lock), "pthread_mutex_lock");
            stop_children(&w);
            check_mutex(pthread_mutex_unlock(&w.child_lock), "pthread_mutex_unlock");
            cancelled = true;
        }
        (void)nanosleep(&pause, NULL);
    }
    for (int i = 0; i < started; ++i) {
        int error = pthread_join(threads[i], NULL);
        if (error != 0) {
            fprintf(stderr, "pthread_join: %s\n", strerror(error));
            exit(EXIT_FAILURE);
        }
    }
    bool found = atomic_load(&w.found);
    pthread_mutex_destroy(&w.child_lock);
    free(s.cases.items);
    bool interrupted = stopping();
    if (!found && !interrupted && atomic_load(&w.failed)) {
        fprintf(stderr, "Unresolved: n=%d, triangles=%d\n", n, t);
        return ERROR;
    }
    if (found || interrupted)
        for (int i = 0; i < started; ++i)
            if (!clear_worker_files(&workers[i]))
                fprintf(stderr, "Could not remove temporary files for worker %d in %s\n",
                        i, directory);
    if (rmdir(directory) != 0) {
        perror(directory);
        if (!found)
            return ERROR;
    }
    if (stopping())
        return ERROR;
    if (!found)
        return IMPOSSIBLE;

    if (show_witness) {
        fprintf(stderr, "Verified triangles for n=%d:", n);
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c)
                    if (w.witness[a][b] && w.witness[a][c] && w.witness[b][c])
                        fprintf(stderr, " (%d,%d,%d)", a, b, c);
        fputc('\n', stderr);
    }
    return EXISTS;
}

static bool read_int(const char *text, int low, int high, int *out)
{
    if (*text == '\0')
        return false;
    for (const char *p = text; *p != '\0'; ++p)
        if (*p < '0' || *p > '9')
            return false;
    char *end;
    errno = 0;
    long v = strtol(text, &end, 10);
    if (errno != 0 || *end != '\0' || v < low || v > high)
        return false;
    *out = (int)v;
    return true;
}

static bool shared_display(void)
{
    if (isatty(STDOUT_FILENO) && isatty(STDERR_FILENO))
        return true;

    /* A shell may merge the streams into a pipe or file instead of a tty. */
    struct stat out, log;
    return fstat(STDOUT_FILENO, &out) == 0 &&
           fstat(STDERR_FILENO, &log) == 0 &&
           out.st_ino != 0 && out.st_ino == log.st_ino && out.st_dev == log.st_dev;
}

static bool write_term(int index, int value)
{
    return printf("%s%d", index == 0 ? "" : ", ", value) >= 0;
}

int main(int argc, char **argv)
{
    /*
     * At n<=32 there are <=496 graph edges and <=4960 triples.
     * Each edge is in at most n-2 triangles. Each at-most constraint uses
     * fewer than n*n variables, and all CNFs stay below 100000 variables:
     * 496 + 4960 + 496*30 + 2*32*31*31 + 32*3 < 100000.
     * Degree enumeration uses d<=15, t<=32*17/9, and at most 32
     * vertices, so all its signed products and sums fit in int.
     */
    int n, t = 0, jobs = 1;
    bool single = argc > 1 && strcmp(argv[1], "--decide") == 0;
    bool unrestricted = argc > 1 && strcmp(argv[1], "--erdos716") == 0;
    const char *solver = getenv("CADICAL"), *checker = getenv("CAKE_LPR");
    if (solver == NULL || *solver == '\0')
        solver = "cadical";
    if (checker == NULL || *checker == '\0')
        checker = "cake_lpr";

    int narg = single || unrestricted ? 2 : 1;
    int last = single ? 4 : narg + 1;
    if (argc < last || argc > last + 1 ||
        !read_int(argv[narg], 0, MAX_N, &n) ||
        (single && !read_int(argv[3], 0, MAX_EDGES / 3, &t)) ||
        (argc == last + 1 && !read_int(argv[last], 1, MAX_JOBS, &jobs))) {
        fprintf(stderr, "Usage: %s NMAX [JOBS]\n"
                        "       %s --erdos716 NMAX [JOBS]\n"
                        "       %s --decide N T [JOBS]\n"
                        "       NMAX, N: 0..%d; T: 0..%d; JOBS: 1..%d\n",
                argv[0], argv[0], argv[0], MAX_N, MAX_EDGES / 3, MAX_JOBS);
        return EXIT_FAILURE;
    }

    /*
     * Keep child exit status waitable even if the launching process
     * ignored SIGCHLD. The cancellation registry relies on this.
     */
    struct sigaction child_action = {.sa_handler = SIG_DFL};
    if (sigemptyset(&child_action.sa_mask) != 0 ||
        sigaction(SIGCHLD, &child_action, NULL) != 0) {
        perror("Setting SIGCHLD disposition");
        return EXIT_FAILURE;
    }

    struct sigaction interrupt_action = {.sa_handler = stop_on_signal};
    if (sigemptyset(&interrupt_action.sa_mask) != 0 ||
        sigaddset(&interrupt_action.sa_mask, SIGINT) != 0 ||
        sigaddset(&interrupt_action.sa_mask, SIGTERM) != 0 ||
        sigaction(SIGINT, &interrupt_action, NULL) != 0 ||
        sigaction(SIGTERM, &interrupt_action, NULL) != 0) {
        perror("Setting interruption handlers");
        return EXIT_FAILURE;
    }
    int mask_error = pthread_sigmask(SIG_UNBLOCK, &interrupt_action.sa_mask, NULL);
    if (mask_error != 0) {
        fprintf(stderr, "pthread_sigmask: %s\n", strerror(mask_error));
        return EXIT_FAILURE;
    }

    if (single) {
        enum Result result = decide(n, t, jobs, solver, checker, NULL, true);
        if (result == ERROR || stopping())
            return failure_status();
        if (puts(result == EXISTS ? "SAT" : "UNSAT") == EOF ||
            fflush(stdout) == EOF || stopping())
            return failure_status();
        return EXIT_SUCCESS;
    }

    bool shared = shared_display(), failed = false;
    int best = 0, confirmed = 0;
    int summary[MAX_N + 1];
    int linear_values[MAX_N + 1] = {0};
    int unrestricted_values[MAX_N + 1] = {0};
    for (int v = 0; v <= n && !stopping(); ++v) {
        t = v * ((v + 3) / 2) / 9;
        /*
         * Deleting a vertex and all its triangles leaves a valid graph
         * after dropping the edges of those triangles. Each triangle
         * survives exactly v-3 deletions. An isolated vertex gives the
         * lower bound best, already established for v-1.
         */
        if (v >= 4 && v * best / (v - 3) < t)
            t = v * best / (v - 3);
        for (; t > best; --t) {
            enum Result result = decide(v, t, jobs, solver, checker, linear_values, !shared);
            if (result == ERROR) {
                failed = true;
                break;
            }
            if (result == EXISTS) {
                best = t;
                break;
            }
        }
        if (failed || stopping())
            break;
        linear_values[v] = best;
        int output = best;
        if (unrestricted) {
            if (v >= 4 && unrestricted_values[v - 4] + 2 > output)
                output = unrestricted_values[v - 4] + 2;
            unrestricted_values[v] = output;
            if (v < 6)
                output = v * (v - 1) * (v - 2) / 6;
        }
        if (stopping())
            break;
        if (shared) {
            summary[confirmed] = output;
            fprintf(stderr, "n=%d: a(n)=%d\n", v, output);
        } else if (!write_term(confirmed, output) || fflush(stdout) == EOF) {
            return failure_status();
        }
        ++confirmed;
    }
    if (shared)
        for (int i = 0; i < confirmed; ++i)
            if (!write_term(i, summary[i]))
                return failure_status();
    if (confirmed > 0 && (putchar('\n') == EOF || fflush(stdout) == EOF))
        return failure_status();
    return failed || stopping() ? failure_status() : EXIT_SUCCESS;
}
