/*
 * A403075: maximum number of edges in a simple n-vertex graph containing
 * no nonempty 3-regular subgraph. The subgraph need not be induced.
 * This is the case k = 3 of Erdos Problem 182.
 *
 * Build (no library linkage is needed):
 *   cc -O3 -std=c11 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
 *      403075_01.c -o 403075_01
 * Run: ./403075_01 [NMAX [PROCS]]
 *      NMAX in 1..32 (default 12), PROCS in 1..64 (default 8).
 * Requires nauty's geng on PATH; GENG may name a different executable.
 * Optional filter: ./403075_01 --filter < graphs.g6
 * It prints 1 for each graph having a nonempty cubic subgraph, else 0.
 *
 * Values are computed from scratch; there is no table of known answers.
 * Progress and witness graph6 strings go to stderr. Only the completed
 * prefix is printed to stdout, comma-separated, at exit. Errors and
 * interruptions return a nonzero status and never certify an incomplete n.
 * No b-file, checkpoint or temporary file is written.
 *
 * Mathematical facts used:
 * 1. A cubic subgraph has an even number of vertices, at least four, and
 *    its vertices survive iterative deletion of vertices of degree < 3.
 *    We enumerate every even subset S of that 3-core. On G[S] we search
 *    for a spanning 3-regular graph, allowing unused edges of G[S].
 * 2. In the factor search, need[v] is the unassigned degree at v.
 *    Choose v and try every need[v]-subset of its available neighbours;
 *    assign those edges and remove v. A vertex with need 0 is removed too.
 *    Too few available neighbours proves impossibility. This enumerates
 *    every completion, since every completion makes one of these choices.
 *    All recursive calls strictly reduce the active vertex set.
 * 3. The property of having no cubic subgraph is inherited by subgraphs.
 *    If a(n-1) is already exact, an admissible n-vertex m-edge graph has
 *    degree(v) >= m-a(n-1), by deleting v. Summing the deletion bounds
 *    gives (n-2)*m <= n*a(n-1), for n >= 3.
 * 4. Add a new vertex of degree two to an optimal (n-1)-vertex graph.
 *    It cannot belong to a cubic subgraph, so a(n) >= a(n-1)+2 for n >= 3.
 *    For n <= 3 every graph is admissible, hence a(n)=n*(n-1)/2.
 * 5. Search edge counts downwards between the bounds in 3 and 4. For
 *    each count, geng -d... enumerates all isomorphism classes satisfying
 *    the necessary minimum-degree bound. Its res/mod slices are disjoint
 *    and exhaustive together. A negative answer requires every slice to
 *    finish normally; one checked witness suffices for a positive answer.
 *    No connectedness or maximum-degree restriction is imposed.
 *
 * Exactness relies on geng's enumeration and this deterministic filter;
 * neither probabilistic tests nor numerical approximations are used.
 * NMAX=32 is a representation limit, not a practical runtime promise.
 * All masks use uint32_t, vertex shifts have exponent 0..31, edge counts
 * are <=496, n*a(n-1)<=15872, and scores C(d,r) with d<=31, r<=3 are
 * <=4495. Factor recursion depth <=32. A graph6 line for n<=32 has at
 * most 84 characters; buffers reserve 96. There are at most 64 workers.
 * The program invokes geng as a separate executable and incorporates no
 * geng/nauty implementation source.
 */

#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MAXN 32
#define MAXPROCS 64
#define LINECAP 96

_Static_assert(UINT32_MAX == UINT32_C(4294967295), "32-bit masks required");

typedef struct {
    int n;
    uint32_t adj[MAXN];
} Graph;

typedef struct {
    int code;                 /* 0: exhausted, 1: witness, 2: error */
    char line[LINECAP];
} Report;

typedef struct {
    pid_t pid;
    int fd;
    size_t used;
    Report report;
} Worker;

static volatile sig_atomic_t interrupted = 0;
static const char *geng_path;

static void on_signal(int sig)
{
    (void)sig;
    interrupted = 1;
}

static uint32_t bit_at(int v)
{
    return UINT32_C(1) << (unsigned int)v;
}

static uint32_t low_mask(int n)
{
    return n == MAXN ? UINT32_MAX : (UINT32_C(1) << (unsigned int)n) - 1U;
}

static int popcount(uint32_t x)
{
    return __builtin_popcount(x);
}

/* Only called with a nonzero mask. */
static int first_bit(uint32_t x)
{
    return __builtin_ctz(x);
}

static unsigned int combinations(int d, int r)
{
    const unsigned int u = (unsigned int)d;
    if (r == 1) return u;
    if (r == 2) return u * (u - 1U) / 2U;
    return u * (u - 1U) * (u - 2U) / 6U;
}

static bool factor(const Graph *g, const unsigned char need[MAXN],
                   uint32_t active);

static bool assign_edges(const Graph *g, const unsigned char need[MAXN],
                         uint32_t active, int v, uint32_t selected)
{
    unsigned char next[MAXN];
    memcpy(next, need, sizeof next);
    next[v] = 0;
    active &= ~bit_at(v);
    while (selected != 0U) {
        const int u = first_bit(selected);
        selected &= selected - 1U;
        /* Selected neighbours belong to active, so next[u] >= 1. */
        next[u] = (unsigned char)(next[u] - 1U);
        if (next[u] == 0) active &= ~bit_at(u);
    }
    return factor(g, next, active);
}

static bool factor(const Graph *g, const unsigned char need[MAXN],
                   uint32_t active)
{
    if (interrupted) return false;
    if (active == 0U) return true;
    int v = first_bit(active);
    unsigned int best = UINT_MAX;
    uint32_t scan = active;
    while (scan != 0U) {
        const int u = first_bit(scan);
        scan &= scan - 1U;
        const int d = popcount(g->adj[u] & active);
        if (d < (int)need[u]) return false;
        const unsigned int score = combinations(d, (int)need[u]);
        if (score < best) {
            best = score;
            v = u;
        }
    }
    int neighbours[MAXN];
    int count = 0;
    scan = g->adj[v] & active;
    while (scan != 0U) {
        const int u = first_bit(scan);
        scan &= scan - 1U;
        neighbours[count++] = u;
    }
    const int r = (int)need[v];
    for (int i = 0; i < count; ++i) {
        const uint32_t a = bit_at(neighbours[i]);
        if (r == 1) {
            if (assign_edges(g, need, active, v, a)) return true;
            continue;
        }
        for (int j = i + 1; j < count; ++j) {
            const uint32_t ab = a | bit_at(neighbours[j]);
            if (r == 2) {
                if (assign_edges(g, need, active, v, ab)) return true;
                continue;
            }
            for (int k = j + 1; k < count; ++k) {
                if (assign_edges(g, need, active, v,
                                 ab | bit_at(neighbours[k]))) return true;
            }
        }
    }
    return false;
}

static bool has_cubic(const Graph *g)
{
    uint32_t core = low_mask(g->n);
    bool changed;
    do {
        changed = false;
        uint32_t scan = core;
        while (scan != 0U) {
            const int v = first_bit(scan);
            scan &= scan - 1U;
            if (popcount(g->adj[v] & core) < 3) {
                core &= ~bit_at(v);
                changed = true;
            }
        }
    } while (changed);
    for (uint32_t s = core; s != 0U; s = (s - 1U) & core) {
        if (interrupted) return false;
        const int size = popcount(s);
        if (size < 4 || size % 2 != 0) continue;
        unsigned char need[MAXN] = {0};
        bool possible = true;
        uint32_t scan = s;
        while (scan != 0U) {
            const int v = first_bit(scan);
            scan &= scan - 1U;
            if (popcount(g->adj[v] & s) < 3) {
                possible = false;
                break;
            }
            need[v] = 3;
        }
        if (possible && factor(g, need, s)) return true;
    }
    return false;
}

/* Strict single-byte-order graph6, including verification of zero padding. */
static bool decode(const char *line, Graph *g)
{
    const size_t len = strlen(line);
    if (len == 0U) return false;
    const int n = (int)(unsigned char)line[0] - 63;
    if (n < 1 || n > MAXN) return false;
    const int bits = n * (n - 1) / 2;
    const size_t chunks = (size_t)((bits + 5) / 6);
    if (len != 1U + chunks) return false;
    for (size_t i = 1; i < len; ++i) {
        if ((unsigned char)line[i] < 63U ||
            (unsigned char)line[i] > 126U) return false;
    }
    if (chunks != 0U && bits % 6 != 0) {
        const unsigned int padding = (unsigned int)(6 - bits % 6);
        const unsigned int last = (unsigned int)(unsigned char)line[len - 1U] - 63U;
        if ((last & ((1U << padding) - 1U)) != 0U) return false;
    }
    memset(g, 0, sizeof *g);
    g->n = n;
    int pos = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i, ++pos) {
            const unsigned int c =
                (unsigned int)(unsigned char)line[1U + (size_t)(pos / 6)] - 63U;
            if (((c >> (unsigned int)(5 - pos % 6)) & 1U) != 0U) {
                g->adj[i] |= bit_at(j);
                g->adj[j] |= bit_at(i);
            }
        }
    }
    return true;
}

static bool requested_graph(const Graph *g, int n, int edges, int mindeg)
{
    if (g->n != n) return false;
    int twice = 0;
    for (int v = 0; v < n; ++v) {
        const int d = popcount(g->adj[v]);
        if (d < mindeg) return false;
        twice += d;
    }
    return twice == 2 * edges;
}

static bool wait_child(pid_t pid, int *status)
{
    pid_t got;
    do {
        got = waitpid(pid, status, 0);
    } while (got < 0 && errno == EINTR);
    return got == pid;
}

static void kill_generator(pid_t pid)
{
    (void)kill(pid, SIGKILL);
    int status;
    (void)wait_child(pid, &status);
}

/* A worker and its geng child share a private process group. */
static Report run_slice(int n, int edges, int mindeg, int res, int mod)
{
    Report result = {2, {0}};
    char narg[16], earg[32], darg[16], slice[32];
    (void)snprintf(narg, sizeof narg, "%d", n);
    (void)snprintf(earg, sizeof earg, "%d:%d", edges, edges);
    (void)snprintf(darg, sizeof darg, "-d%d", mindeg);
    (void)snprintf(slice, sizeof slice, "%d/%d", res, mod);
    int stream[2];
    if (pipe(stream) != 0) return result;
    const pid_t gen = fork();
    if (gen < 0) {
        (void)close(stream[0]);
        (void)close(stream[1]);
        return result;
    }
    if (gen == 0) {
        (void)close(stream[0]);
        if (dup2(stream[1], STDOUT_FILENO) < 0) _exit(126);
        if (stream[1] != STDOUT_FILENO) (void)close(stream[1]);
        execlp(geng_path, geng_path, "-q", darg, narg, earg, slice,
               (char *)NULL);
        perror("cannot execute geng");
        _exit(127);
    }
    (void)close(stream[1]);
    FILE *input = fdopen(stream[0], "r");
    if (input == NULL) {
        (void)close(stream[0]);
        kill_generator(gen);
        return result;
    }
    char line[LINECAP];
    while (fgets(line, (int)sizeof line, input) != NULL) {
        const size_t len = strlen(line);
        if (len == 0U || line[len - 1U] != '\n') {
            kill_generator(gen);
            (void)fclose(input);
            return result;
        }
        line[len - 1U] = '\0';
        Graph g;
        if (!decode(line, &g) || !requested_graph(&g, n, edges, mindeg)) {
            kill_generator(gen);
            (void)fclose(input);
            return result;
        }
        if (!has_cubic(&g)) {
            result.code = 1;
            memcpy(result.line, line, len);
            kill_generator(gen);
            (void)fclose(input);
            return result;
        }
    }
    const bool read_ok = ferror(input) == 0;
    const bool close_ok = fclose(input) == 0;
    int status;
    if (!wait_child(gen, &status)) return result;
    if (read_ok && close_ok && WIFEXITED(status) && WEXITSTATUS(status) == 0)
        result.code = 0;
    return result;
}

static bool write_all(int fd, const void *buf, size_t len)
{
    const unsigned char *p = buf;
    while (len != 0U) {
        const ssize_t put = write(fd, p, len);
        if (put < 0 && errno == EINTR) continue;
        if (put <= 0) return false;
        p += (size_t)put;
        len -= (size_t)put;
    }
    return true;
}

static void cleanup(Worker workers[MAXPROCS], int count)
{
    for (int i = 0; i < count; ++i) {
        if (workers[i].pid > 0) {
            /* Both the worker and its generator are owned by this search. */
            (void)kill(-workers[i].pid, SIGKILL);
            (void)kill(workers[i].pid, SIGKILL);
        }
        if (workers[i].fd >= 0) {
            (void)close(workers[i].fd);
            workers[i].fd = -1;
        }
    }
    for (int i = 0; i < count; ++i) {
        if (workers[i].pid > 0) {
            int status;
            (void)wait_child(workers[i].pid, &status);
            workers[i].pid = 0;
        }
    }
}

/* Returns 1 for an admissible witness, 0 for complete exhaustion, -1 on error. */
static int search_size(int n, int edges, int previous, int procs,
                       char witness[LINECAP])
{
    Worker workers[MAXPROCS];
    memset(workers, 0, sizeof workers);
    for (int i = 0; i < procs; ++i) workers[i].fd = -1;
    int started = 0;
    int answer = -1;
    const int mindeg = edges - previous;
    for (int i = 0; i < procs; ++i) {
        if (interrupted) goto done;
        int channel[2];
        if (pipe(channel) != 0) { perror("pipe"); goto done; }
        if (fcntl(channel[0], F_SETFD, FD_CLOEXEC) != 0 ||
            fcntl(channel[1], F_SETFD, FD_CLOEXEC) != 0) {
            perror("fcntl");
            (void)close(channel[0]);
            (void)close(channel[1]);
            goto done;
        }
        const pid_t pid = fork();
        if (pid < 0) {
            perror("fork");
            (void)close(channel[0]);
            (void)close(channel[1]);
            goto done;
        }
        if (pid == 0) {
            (void)close(channel[0]);
            for (int j = 0; j < started; ++j)
                if (workers[j].fd >= 0) (void)close(workers[j].fd);
            if (setpgid(0, 0) != 0) _exit(2);
            /* Parent alone handles terminal interruption and cleanup. */
            (void)signal(SIGINT, SIG_DFL);
            (void)signal(SIGTERM, SIG_DFL);
            interrupted = 0;
            Report result = run_slice(n, edges, mindeg, i, procs);
            const bool ok = write_all(channel[1], &result, sizeof result);
            (void)close(channel[1]);
            _exit(ok ? 0 : 2);
        }
        (void)close(channel[1]);
        workers[i].pid = pid;
        workers[i].fd = channel[0];
        ++started;
        if (setpgid(pid, pid) != 0 && errno != ESRCH) {
            perror("setpgid");
            goto done;
        }
    }
    int finished = 0;
    while (finished < procs && !interrupted) {
        struct pollfd fds[MAXPROCS];
        for (int i = 0; i < procs; ++i) {
            fds[i].fd = workers[i].fd;
            fds[i].events = POLLIN;
            fds[i].revents = 0;
        }
        const int ready = poll(fds, (nfds_t)procs, 100);
        if (ready < 0) {
            if (errno == EINTR) continue;
            perror("poll");
            goto done;
        }
        for (int i = 0; i < procs; ++i) {
            Worker *w = &workers[i];
            if (w->fd < 0 || fds[i].revents == 0) continue;
            if ((fds[i].revents & (POLLERR | POLLNVAL)) != 0) goto done;
            unsigned char *dest = (unsigned char *)&w->report;
            const ssize_t got = read(w->fd, dest + w->used,
                                     sizeof w->report - w->used);
            if (got < 0 && errno == EINTR) continue;
            if (got <= 0) goto done;
            w->used += (size_t)got;
            if (w->used != sizeof w->report) continue;
            (void)close(w->fd);
            w->fd = -1;
            int status;
            if (!wait_child(w->pid, &status)) goto done;
            w->pid = 0;
            if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) goto done;
            if (w->report.code == 1) {
                if (memchr(w->report.line, '\0', LINECAP) == NULL) goto done;
                Graph g;
                if (!decode(w->report.line, &g) ||
                    !requested_graph(&g, n, edges, mindeg) || has_cubic(&g))
                    goto done;
                memcpy(witness, w->report.line, LINECAP);
                answer = 1;
                goto done;
            }
            if (w->report.code != 0) goto done;
            ++finished;
        }
    }
    if (!interrupted && finished == procs) answer = 0;
done:
    cleanup(workers, started);
    return answer;
}

static bool parse_int(const char *s, int lo, int hi, int *out)
{
    if (*s == '\0') return false;
    for (const char *p = s; *p != '\0'; ++p)
        if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long value = strtol(s, &end, 10);
    if (errno != 0 || *end != '\0' || value < lo || value > hi) return false;
    *out = (int)value;
    return true;
}

static double monotonic_seconds(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0.0;
    return (double)ts.tv_sec + (double)ts.tv_nsec / 1000000000.0;
}

static int filter_stdin(void)
{
    char line[LINECAP];
    while (!interrupted && fgets(line, (int)sizeof line, stdin) != NULL) {
        const size_t len = strlen(line);
        if (len == 0U || line[len - 1U] != '\n') {
            fputs("Invalid or unterminated graph6 line.\n", stderr);
            return 2;
        }
        line[len - 1U] = '\0';
        Graph g;
        if (!decode(line, &g)) {
            fputs("Invalid graph6 (supported orders: 1..32).\n", stderr);
            return 2;
        }
        const bool cubic = has_cubic(&g);
        if (interrupted) return 130;
        if (printf("%d\n", cubic ? 1 : 0) < 0) return 2;
    }
    if (interrupted) return 130;
    return ferror(stdin) != 0 || fflush(stdout) != 0 ? 2 : 0;
}

int main(int argc, char **argv)
{
    struct sigaction action;
    memset(&action, 0, sizeof action);
    action.sa_handler = on_signal;
    if (sigemptyset(&action.sa_mask) != 0 ||
        sigaction(SIGINT, &action, NULL) != 0 ||
        sigaction(SIGTERM, &action, NULL) != 0 ||
        signal(SIGPIPE, SIG_IGN) == SIG_ERR ||
        signal(SIGCHLD, SIG_DFL) == SIG_ERR) {
        perror("signal setup");
        return 2;
    }
    if (argc == 2 && strcmp(argv[1], "--filter") == 0) return filter_stdin();
    int nmax = 12;
    int procs = 8;
    if (argc > 3 || (argc >= 2 && !parse_int(argv[1], 1, MAXN, &nmax)) ||
        (argc == 3 && !parse_int(argv[2], 1, MAXPROCS, &procs))) {
        fprintf(stderr, "Usage: %s [NMAX [PROCS]]; NMAX 1..32, PROCS 1..64.\n"
                        "       %s --filter < graphs.g6\n", argv[0], argv[0]);
        return 2;
    }
    geng_path = getenv("GENG");
    if (geng_path == NULL || *geng_path == '\0') geng_path = "geng";
    int values[MAXN + 1] = {0};
    int completed = 0;
    int exit_code = 0;
    for (int n = 1; n <= nmax; ++n) {
        if (interrupted) { exit_code = 130; break; }
        const double start = monotonic_seconds();
        int value;
        if (n <= 3) {
            value = n * (n - 1) / 2;
        } else {
            const int previous = values[n - 1];
            const int lower = previous + 2;
            const int complete = n * (n - 1) / 2;
            int upper = n * previous / (n - 2);
            if (upper > complete) upper = complete;
            value = lower;
            for (int m = upper; m > lower; --m) {
                fprintf(stderr, "n=%d: testing m=%d, min degree=%d (%d processes)\n",
                        n, m, m - previous, procs);
                char witness[LINECAP];
                const int found = search_size(n, m, previous, procs, witness);
                if (found < 0) {
                    exit_code = interrupted ? 130 : 2;
                    fprintf(stderr, "n=%d: %s; this term is not certified.\n", n,
                            interrupted ? "interrupted" : "generator/worker error");
                    break;
                }
                if (found != 0) {
                    value = m;
                    fprintf(stderr, "n=%d: witness %s\n", n, witness);
                    break;
                }
            }
            if (exit_code != 0) break;
        }
        if (interrupted) { exit_code = 130; break; }
        values[n] = value;
        completed = n;
        fprintf(stderr, "n=%d: a(n)=%d (%.3fs)\n", n, value,
                monotonic_seconds() - start);
    }
    for (int n = 1; n <= completed; ++n) {
        if (printf("%s%d", n == 1 ? "" : ", ", values[n]) < 0) return 2;
    }
    if (completed != 0 && putchar('\n') == EOF) return 2;
    if (fflush(stdout) != 0) return 2;
    return exit_code;
}
