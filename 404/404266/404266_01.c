/*
 * 404266_01.c
 *
 * A404266: a(n) = number of Hamiltonian paths between two fixed opposite corners
 *        of the 3 X 3 X n grid graph  (offset 1).
 * Writes the b-file  b404266_01.txt  ("n a(n)" lines, n = 1..N).
 * (Another output name:  -DBFILE='"bxxx.txt"'.)
 *
 * Requires a compiler with unsigned __int128 and a system with flock().
 * Build:  gcc -O2 -std=c17 -Wall -Wextra -o 404266_01 404266_01.c
 * Run:    ./404266_01 N        (1 <= N <= MAXN, default MAXN = 2000)
 *
 * ---------------------------------------------------------------------------
 * Method: frontier (transfer-matrix) DP, one vertex at a time.
 *   Vertex v = 9z + 3x + y  (x, y in 0..2, layer z = 0..n-1).
 *   s = (0,0,0) = vertex 0,  t = (2,2,n-1) = vertex 9(n-1)+8.
 *   Later neighbours of v: v+1 (y < 2), v+3 (x < 2), v+9 (next layer).
 *   When v is processed, every edge from v to a later neighbour is chosen
 *   or not.  An unprocessed vertex w adjacent to a processed u <= v-1
 *   satisfies w <= u+9 <= v+8, so the state is a window of 9 slots
 *   (slot i <-> vertex v+i) with codes
 *     0      degree 0,
 *     1      degree 2 (finished; no more edges),
 *     2      degree 1, end of the segment whose other end is s,
 *     L >= 3 degree 1; the other end of its segment is the other slot
 *            with the same label L (labels are renumbered 3,4,... in slot
 *            order, so equal states get equal keys).
 *   Rules: s gets degree exactly 1, every other processed vertex except t
 *   gets degree exactly 2, and an edge between the two ends of one segment
 *   (same label) is rejected, since it would close a cycle.  The segment
 *   containing s cannot close a cycle (deg s = 1).
 *   t is the last vertex and has no later neighbour; it is accepted iff its
 *   code is 2.  Then all vertices have degree 2 except s, t (degree 1), there
 *   is no cycle, and s, t are the ends of one segment: the chosen edges form
 *   one Hamiltonian s-t path.  Conversely a Hamiltonian s-t path determines
 *   all choices, so each path is counted exactly once.
 *
 * All n in one pass: layers 0..k-1 are processed as interior layers (edge
 * to the next layer allowed).  For n = k+1, layer k is processed from the
 * current table with no edge to layer k+1, ending at t; then layer k is
 * processed again as an interior layer to continue.
 *
 * Big numbers: counts are little-endian uint64 limbs.  One vertex step gives
 * each state at most 3 successors (choose 1 or 2 of <= 3 later neighbours),
 * so if all S counts are < 2^(64W) and S < 2^32, every new count (and the
 * answer) is < 3 * 2^32 * 2^(64W) < 2^(64(W+1)): W+1 limbs suffice.
 * W is the maximum used width, not the allocated table stride. Ignore
 * excess zero limbs and check the final carry on every addition.
 * The same "<= 3 choices per vertex" gives a(n) <= 3^(9n) < 10^(5n), which
 * is the upper bound for saved values. For a path at every n, visit the
 * nine (x,y) positions in snake order from (0,0) to (2,2), traversing
 * each full z-column in alternating directions, starting at z=0.
 *
 * Saving / resuming:
 *   - writers must share the BFILE ".lock" file (flock, LOCK_EX | LOCK_NB);
 *     the name, identity and contents are checked before replacement, but
 *     only cooperating writers exclude changes between the check and rename;
 *   - at most MAXN saved lines, all complete (end with '\n'), numbered
 *     1, 2, ... without gaps, and 1 <= a(n) < 10^(5n); otherwise the program
 *     stops and leaves the file unchanged;
 *   - always recompute through max(N, number of saved rows) to verify every
 *     saved value, even if the requested N is smaller. Print only new rows;
 *   - each new term rewrites the whole file through mkstemp + fsync + rename;
 *   - saved lines after N are kept.
 */
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE  /* flock on glibc */
#define _DARWIN_C_SOURCE /* flock on macOS */
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#ifndef BFILE
#define BFILE "b404266_01.txt"
#endif
#ifndef MAXN
#define MAXN 2000
#endif

#if MAXN < 1 || MAXN > INT_MAX
#error "MAXN must be a positive int"
#endif

typedef uint64_t u64;
__extension__ typedef unsigned __int128 u128;

static void die(const char *m) {
    fprintf(stderr, "error: %s\n", m);
    exit(1);
}

static size_t mul_size(size_t a, size_t b) {
    if (b && a > SIZE_MAX / b) die("size overflow");
    return a * b;
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1);
    if (!q) die("out of memory");
    return q;
}

static void *xcalloc(size_t n, size_t s) {
    void *p = calloc(n ? n : 1, s ? s : 1);
    if (!p) die("out of memory");
    return p;
}

/* ---------------------------------------------------------------- big numbers */

/* d += s. The input stride may include unused high limbs. */
static void big_add(u64 *d, int Wd, const u64 *s, int Ws) {
    while (Ws > Wd && s[Ws - 1] == 0) --Ws;
    if (Ws > Wd) die("count overflow (input does not fit destination)");
    u64 c = 0;
    int i = 0;
    for (; i < Ws; i++) {
        u128 x = (u128)d[i] + s[i] + c;
        d[i] = (u64)x;
        c = (u64)(x >> 64);
    }
    for (; c && i < Wd; i++) {
        u128 x = (u128)d[i] + c;
        d[i] = (u64)x;
        c = (u64)(x >> 64);
    }
    if (c) die("count overflow (internal: limb bound violated)");
}

static int big_width(const u64 *x, int W) {
    while (W > 0 && x[W - 1] == 0) W--;
    return W;
}

/* decimal string (malloc'ed) */
static char *big_dec(const u64 *x, int W) {
    const u64 B = 10000000000000000000ULL; /* 10^19 */
    W = big_width(x, W);
    if (W == 0) {
        char *s = xmalloc(2);
        strcpy(s, "0");
        return s;
    }
    u64 *t = xmalloc(mul_size((size_t)W, sizeof *t));
    memcpy(t, x, (size_t)W * sizeof *t);
    size_t nch = 0, cap = (size_t)W * 2 + 2; /* 2^64 < 10^(2*19) */
    u64 *ch = xmalloc(mul_size(cap, sizeof *ch));
    while (W > 0) {
        u64 rem = 0;
        for (int i = W - 1; i >= 0; i--) {
            u128 cur = ((u128)rem << 64) | t[i];
            t[i] = (u64)(cur / B);
            rem = (u64)(cur % B);
        }
        if (nch >= cap) die("internal: decimal buffer");
        ch[nch++] = rem;
        W = big_width(t, W);
    }
    if (!nch) die("internal: missing decimal chunk");
    size_t len = nch * 19 + 1;
    char *s = xmalloc(len), *p = s;
    p += sprintf(p, "%" PRIu64, ch[nch - 1]);
    for (size_t i = nch - 1; i > 0; --i) p += sprintf(p, "%019" PRIu64, ch[i - 1]);
    free(t);
    free(ch);
    return s;
}

/* --------------------------------------------------------------- state table */

typedef struct {
    u64 *key;       /* keys of the states, n entries            */
    u64 *cnt;       /* counts, n * W limbs                      */
    uint32_t *slot; /* hash: 0 = empty, else state index + 1    */
    size_t n, cap, hcap; /* hcap is a power of 2, load <= 50%   */
    int W;
} Tab;

static void tab_init(Tab *t, int W) {
    t->W = W;
    t->n = 0;
    t->cap = 1024;
    t->hcap = 4096;
    t->key = xmalloc(mul_size(t->cap, sizeof *t->key));
    t->cnt = xmalloc(mul_size(mul_size(t->cap, (size_t)W), sizeof *t->cnt));
    t->slot = xcalloc(t->hcap, sizeof *t->slot);
}

static void tab_free(Tab *t) {
    free(t->key);
    free(t->cnt);
    free(t->slot);
    t->key = t->cnt = NULL;
    t->slot = NULL;
}

/* The hash uses the low 64 bits of each full-width product. */
static size_t hash64(u64 x) {
    x ^= x >> 31;
    x = (u64)((u128)x * 0x7fb5d329728ea185ULL);
    x ^= x >> 27;
    x = (u64)((u128)x * 0x81dadef4bc2dd44dULL);
    x ^= x >> 33;
    return (size_t)x;
}

static void tab_rehash(Tab *t) {
    t->hcap = mul_size(t->hcap, 2);
    free(t->slot);
    t->slot = xcalloc(t->hcap, sizeof *t->slot);
    for (size_t i = 0; i < t->n; i++) {
        size_t h = hash64(t->key[i]) & (t->hcap - 1);
        while (t->slot[h]) h = (h + 1) & (t->hcap - 1);
        t->slot[h] = (uint32_t)(i + 1);
    }
}

/* pointer to the count of state k (new states start at 0) */
static u64 *tab_get(Tab *t, u64 k) {
    size_t h = hash64(k) & (t->hcap - 1);
    while (t->slot[h]) {
        size_t i = t->slot[h] - 1;
        if (t->key[i] == k) return t->cnt + i * (size_t)t->W;
        h = (h + 1) & (t->hcap - 1);
    }
    if (t->n >= UINT32_MAX - 1) die("too many states");
    if (t->n == t->cap) {
        t->cap = mul_size(t->cap, 2);
        t->key = xrealloc(t->key, mul_size(t->cap, sizeof *t->key));
        t->cnt = xrealloc(t->cnt, mul_size(mul_size(t->cap, (size_t)t->W), sizeof *t->cnt));
    }
    size_t i = t->n++;
    t->key[i] = k;
    u64 *c = t->cnt + i * (size_t)t->W;
    memset(c, 0, (size_t)t->W * sizeof *c);
    if (mul_size(t->n, 2) > t->hcap) {
        tab_rehash(t);
    } else {
        t->slot[h] = (uint32_t)(i + 1);
    }
    return c;
}

static int tab_used_width(const Tab *t) {
    int w = 1;
    for (size_t i = 0; i < t->n; i++) {
        int x = big_width(t->cnt + i * (size_t)t->W, t->W);
        if (x > w) w = x;
    }
    return w;
}

/* ---------------------------------------------------------------- one step */

enum { EMPTY = 0, DONE = 1, SPATH = 2 };

static int partner(const uint8_t *a, int i) {
    for (int j = 0; j < 10; j++)
        if (j != i && a[j] == a[i]) return j;
    die("internal: label without partner");
    return -1;
}

/* add edge between slots i and j; 0 if not allowed (degree 3 or cycle) */
static int add_edge(uint8_t *a, int i, int j, uint8_t *fresh) {
    uint8_t ci = a[i], cj = a[j];
    if (ci == DONE || cj == DONE) return 0;
    if (ci == EMPTY && cj == EMPTY) {
        a[i] = a[j] = (*fresh)++;
        return 1;
    }
    if (ci == EMPTY) { a[i] = cj; a[j] = DONE; return 1; }
    if (cj == EMPTY) { a[j] = ci; a[i] = DONE; return 1; }
    if (ci == cj) return 0; /* both ends of one segment: cycle */
    int pi = ci >= 3 ? partner(a, i) : -1;
    int pj = cj >= 3 ? partner(a, j) : -1;
    a[i] = a[j] = DONE;
    if (ci == SPATH) a[pj] = SPATH;
    else if (cj == SPATH) a[pi] = SPATH;
    else a[pj] = ci;
    return 1;
}

/* key of slots 1..9 (they become slots 0..8); checks the invariants */
static u64 encode_shift(const uint8_t *a) {
    uint8_t map[16] = {0}, seen[16] = {0}, next = 3;
    int ns = 0;
    u64 k = 0;
    for (int i = 0; i < 9; i++) {
        uint8_t c = a[i + 1];
        if (c >= 16) die("internal: label range");
        if (c == SPATH) ns++;
        if (c >= 3) {
            seen[c]++;
            if (!map[c]) map[c] = next++;
            c = map[c];
        }
        k |= (u64)c << (4 * i);
    }
    for (int c = 3; c < 16; c++)
        if (seen[c] != 0 && seen[c] != 2) die("internal: unpaired label");
    if (ns > 1) die("internal: two ends of the s-segment");
    return k;
}

static void decode(u64 k, uint8_t *a) {
    for (int i = 0; i < 9; i++) a[i] = (uint8_t)((k >> (4 * i)) & 15);
    a[9] = EMPTY;
}

/*
 * Process the vertex at position pos (0..8) of its layer.
 * final: the layer is the last one (no edge to the next layer).
 * is_s:  the vertex is s.  In a final layer, pos 8 is t: the counts of the
 * accepted states are added to ans (out unused).
 */
static void step(const Tab *in, Tab *out, int pos, int final, int is_s, u64 *ans, int ansW) {
    int nb[3], nn = 0;
    if (pos % 3 < 2) nb[nn++] = 1;
    if (pos / 3 < 2) nb[nn++] = 3;
    if (!final) nb[nn++] = 9;
    int is_t = final && pos == 8;
    uint8_t a[10], b[10];
    for (size_t i = 0; i < in->n; i++) {
        const u64 *c = in->cnt + i * (size_t)in->W;
        decode(in->key[i], a);
        if (is_t) {
            if (a[0] == SPATH) big_add(ans, ansW, c, in->W);
            continue;
        }
        if (is_s) {
            if (a[0] != EMPTY) die("internal: s already touched");
            for (int p = 0; p < nn; p++) {
                memcpy(b, a, sizeof b);
                b[nb[p]] = SPATH;
                b[0] = DONE;
                big_add(tab_get(out, encode_shift(b)), out->W, c, in->W);
            }
            continue;
        }
        int need = a[0] == EMPTY ? 2 : a[0] == DONE ? 0 : 1;
        if (need == 0) {
            big_add(tab_get(out, encode_shift(a)), out->W, c, in->W);
        } else if (need == 1) {
            for (int p = 0; p < nn; p++) {
                uint8_t fresh = 8;
                memcpy(b, a, sizeof b);
                if (add_edge(b, 0, nb[p], &fresh) && b[0] == DONE)
                    big_add(tab_get(out, encode_shift(b)), out->W, c, in->W);
            }
        } else {
            for (int p = 0; p < nn; p++)
                for (int q = p + 1; q < nn; q++) {
                    uint8_t fresh = 8;
                    memcpy(b, a, sizeof b);
                    if (add_edge(b, 0, nb[p], &fresh) && add_edge(b, 0, nb[q], &fresh) && b[0] == DONE)
                        big_add(tab_get(out, encode_shift(b)), out->W, c, in->W);
                }
        }
    }
}

/* a(k+1): layer k processed as the last layer, starting from cur */
static char *finish(const Tab *cur, int k) {
    const Tab *src = cur;
    Tab t[2];
    int which = 0;
    for (int pos = 0; pos < 8; pos++) {
        Tab *dst = &t[which];
        tab_init(dst, tab_used_width(src) + 1);
        step(src, dst, pos, 1, k == 0 && pos == 0, NULL, 0);
        if (src != cur) tab_free((Tab *)src);
        src = dst;
        which ^= 1;
    }
    int W = tab_used_width(src) + 1;
    u64 *ans = xcalloc((size_t)W, sizeof *ans);
    step(src, NULL, 8, 1, 0, ans, W);
    tab_free((Tab *)src);
    char *s = big_dec(ans, W);
    free(ans);
    return s;
}

/* --------------------------------------------------------------- b-file I/O */

typedef struct {
    char **v; /* v[i] = decimal a(i+1) */
    size_t n, cap;
} Lines;

static void lines_push(Lines *L, char *s) {
    if (L->n == L->cap) {
        L->cap = L->cap ? mul_size(L->cap, 2) : 64;
        L->v = xrealloc(L->v, mul_size(L->cap, sizeof *L->v));
    }
    L->v[L->n++] = s;
}

/* 1 <= a(n) < 10^(5n): nonzero digit first, at most 5n digits */
static int value_ok(const char *s, size_t len, size_t n) {
    if (len == 0 || s[0] < '1' || s[0] > '9') return 0;
    for (size_t i = 0; i < len; i++)
        if (s[i] < '0' || s[i] > '9') return 0;
    return n <= SIZE_MAX / 5 && len <= 5 * n;
}

static void take_lock(void) {
    int fd = open(BFILE ".lock", O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0644);
    if (fd < 0) {
        perror(BFILE ".lock");
        die("cannot open the lock file");
    }
    struct stat st;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_nlink != 1)
        die(BFILE ".lock is not a regular file with one link");
    if (flock(fd, LOCK_EX | LOCK_NB)) {
        if (errno == EWOULDBLOCK) die("another process is using " BFILE);
        perror("flock");
        die("cannot lock");
    }
    /* fd stays open (and locked) until the program exits */
}

/* Keep the verified prefix for bytewise comparison and atomic rewrites.
 * A missing file and an empty regular file are distinct snapshots. */
typedef struct {
    char *data;
    size_t len;
    dev_t dev;
    ino_t ino;
    int exists;
} Snapshot;

static int same_file(const Snapshot *old, const struct stat *st) {
    return S_ISREG(st->st_mode) && st->st_nlink == 1 &&
           st->st_dev == old->dev && st->st_ino == old->ino &&
           st->st_size >= 0 && (uintmax_t)st->st_size == old->len;
}

/* No fatal exits here: the caller may need to remove a temporary file. */
static int unchanged(const Snapshot *old) {
    struct stat st;
    if (!old->exists) return lstat(BFILE, &st) < 0 && errno == ENOENT;
    int fd = open(BFILE, O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) return 0;
    size_t pos = 0;
    int ok = fstat(fd, &st) == 0 && same_file(old, &st);
    while (ok && pos < old->len) {
        char block[32768];
        size_t n = old->len - pos;
        if (n > sizeof block) n = sizeof block;
        ssize_t r = read(fd, block, n);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0 || memcmp(block, old->data + pos, (size_t)r)) {
            ok = 0;
            break;
        }
        pos += (size_t)r;
    }
    if (close(fd) < 0) return 0;
    return ok && lstat(BFILE, &st) == 0 && same_file(old, &st);
}

static void read_saved(Lines *L, Snapshot *old) {
    int fd = open(BFILE, O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) {
        if (errno == ENOENT) return;
        perror(BFILE);
        die("cannot open " BFILE " (a symbolic link is refused)");
    }
    struct stat st;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_nlink != 1)
        die(BFILE " is not a regular file with one link");
    /* At most 10 index digits, one space, 5*n digits and a newline. */
    const u64 max_bytes = 12ULL * MAXN + 5ULL * ((u64)MAXN * (MAXN + 1ULL) / 2);
    if (st.st_size < 0 || (uintmax_t)st.st_size > max_bytes ||
        (uintmax_t)st.st_size >= SIZE_MAX) die(BFILE " is too large");
    size_t size = (size_t)st.st_size, got = 0;
    char *buf = xmalloc(size + 1);
    while (got < size) {
        size_t chunk = size - got;
        if (chunk > 65536) chunk = 65536;
        ssize_t r = read(fd, buf + got, chunk);
        if (r < 0) {
            if (errno == EINTR) continue;
            perror(BFILE);
            die("read error");
        }
        if (r == 0) die("unexpected end of " BFILE);
        got += (size_t)r;
    }
    if (close(fd) < 0) die("close failed while reading " BFILE);
    *old = (Snapshot){buf, size, st.st_dev, st.st_ino, 1};
    if (!unchanged(old)) die(BFILE " changed while reading; refusing to continue");
    size_t p = 0;
    while (p < got) {
        char *nl = memchr(buf + p, '\n', got - p);
        if (!nl) die("incomplete last line of " BFILE "; file left unchanged");
        if (L->n >= MAXN) die("too many saved rows in " BFILE);
        size_t e = (size_t)(nl - buf), n = L->n + 1;
        char want[32];
        int wl = snprintf(want, sizeof want, "%zu ", n);
        if (wl <= 0 || (size_t)wl >= sizeof want || e - p < (size_t)wl ||
            memcmp(buf + p, want, (size_t)wl) != 0) {
            fprintf(stderr, "line %zu of " BFILE " does not start with \"%zu \"\n", n, n);
            die("saved file is invalid; it was not changed");
        }
        size_t vs = p + (size_t)wl, vl = e - vs;
        if (!value_ok(buf + vs, vl, n)) {
            fprintf(stderr, "line %zu of " BFILE ": value is not an integer in 1..10^(5n)-1\n", n);
            die("saved file is invalid; it was not changed");
        }
        char *s = xmalloc(vl + 1);
        memcpy(s, buf + vs, vl);
        s[vl] = 0;
        lines_push(L, s);
        p = e + 1;
    }
}

/* Only one new row is appended per call. Until rename succeeds, old->len
 * still describes exactly the bytes that should be present on disk. */
static void save(Snapshot *old, size_t n, const char *value) {
    char prefix[32];
    int k = snprintf(prefix, sizeof prefix, "%zu ", n);
    if (k < 1 || (size_t)k >= sizeof prefix) die("invalid index");
    size_t digits = strlen(value);
    if (digits > SIZE_MAX - (size_t)k - 1) die("row too long");
    size_t row = (size_t)k + digits + 1;
    if (old->len > SIZE_MAX - row) die("b-file too large");
    size_t len = old->len + row;
    old->data = xrealloc(old->data, len);
    memcpy(old->data + old->len, prefix, (size_t)k);
    memcpy(old->data + old->len + (size_t)k, value, digits);
    old->data[len - 1] = '\n';
    struct stat st;
    char tmpl[] = BFILE ".tmpXXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) {
        perror("mkstemp");
        die("cannot create a temporary file");
    }
    FILE *f = fdopen(fd, "w");
    if (!f) {
        close(fd);
        unlink(tmpl);
        die("fdopen failed");
    }
    int ok = fchmod(fd, 0644) == 0;
    if (ok && fwrite(old->data, 1, len, f) != len) ok = 0;
    if (ok && fflush(f)) ok = 0;
    if (ok && fsync(fileno(f))) ok = 0;
    if (ok && (fstat(fd, &st) || st.st_size < 0 || (uintmax_t)st.st_size != len)) ok = 0;
    if (fclose(f)) ok = 0;
    if (!ok) {
        unlink(tmpl);
        die("writing the temporary file failed; " BFILE " was not changed");
    }
    if (!unchanged(old)) {
        unlink(tmpl);
        die(BFILE " changed or could not be verified; refusing to replace it");
    }
    if (rename(tmpl, BFILE)) {
        perror("rename");
        unlink(tmpl);
        die("rename failed; " BFILE " was not changed");
    }
    *old = (Snapshot){old->data, len, st.st_dev, st.st_ino, 1};
    /* make the rename durable (best effort) */
    char dir[sizeof BFILE + 2];
    strcpy(dir, BFILE);
    char *sl = strrchr(dir, '/');
    if (sl) sl[sl == dir] = 0; else strcpy(dir, ".");
    int dfd = open(dir, O_RDONLY | O_CLOEXEC);
    if (dfd >= 0) {
        fsync(dfd);
        close(dfd);
    }
}

/* ------------------------------------------------------------------- main */

static void usage(FILE *f) {
    fprintf(f,
            "usage: 404266_01 N\n"
            "  a(n) = number of Hamiltonian paths between two fixed opposite corners\n"
            "  of the 3 X 3 X n grid graph, n = 1..N  (1 <= N <= %d).\n"
            "  Writes \"n a(n)\" lines to " BFILE "; saved terms are recomputed and checked.\n",
            MAXN);
}

int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) {
        usage(stdout);
        return 0;
    }
    if (argc != 2) {
        usage(stderr);
        return 1;
    }
    const char *arg = argv[1];
    char *end;
    errno = 0;
    long N = strtol(arg, &end, 10);
    if (arg[0] < '0' || arg[0] > '9' || errno || *end || N < 1 || N > MAXN) {
        fprintf(stderr, "N must be an integer in 1..%d\n", MAXN);
        return 1;
    }

    take_lock();
    Lines L = {0};
    Snapshot old = {0};
    read_saved(&L, &old);
    const long last = (long)L.n > N ? (long)L.n : N;
    if (L.n) fprintf(stderr, "%zu saved terms; recomputing from n = 1 to check them\n", L.n);

    clock_t t0 = clock();
    Tab cur;
    tab_init(&cur, 1);
    *tab_get(&cur, 0) = 1; /* empty window before s */
    for (long k = 0; k < last; k++) {
        long n = k + 1;
        char *s = finish(&cur, (int)k);
        if (!value_ok(s, strlen(s), (size_t)n)) die("internal: computed value out of range");
        if ((size_t)n <= L.n) {
            if (strcmp(s, L.v[n - 1]) != 0) {
                fprintf(stderr, "a(%ld): saved %s, computed %s\n", n, L.v[n - 1], s);
                die("saved value differs; " BFILE " was not changed");
            }
            free(s);
            fprintf(stderr, "n = %ld: matches the saved value\n", n);
        } else {
            save(&old, (size_t)n, s);
            if (printf("%ld %s\n", n, s) < 0 || fflush(stdout)) die("writing to stdout failed");
            free(s);
        }
        fprintf(stderr, "  [n = %ld: %zu states, %d limbs, %.1f s]\n", n, cur.n, cur.W,
                (double)(clock() - t0) / CLOCKS_PER_SEC);
        if (n == last) break;
        for (int pos = 0; pos < 9; pos++) {
            Tab nt;
            tab_init(&nt, tab_used_width(&cur) + 1);
            step(&cur, &nt, pos, 0, k == 0 && pos == 0, NULL, 0);
            tab_free(&cur);
            cur = nt;
        }
    }
    if (!unchanged(&old)) die(BFILE " changed or could not be verified at completion");
    free(old.data);
    tab_free(&cur);
    for (size_t i = 0; i < L.n; i++) free(L.v[i]);
    free(L.v);
    return 0;
}
