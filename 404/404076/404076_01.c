/*
 * 404076_01.c
 *
 * a(n) = number of 3-dimensional plasma partitions of 2*n+7  (offset 0).
 * Writes the b-file  b404076.txt  ("n a(n)" lines, n = 0..N).
 *
 * ---------------------------------------------------------------------------
 * Definitions
 *
 * A d-dimensional symmetric shape is a finite nonempty set S of cells in Z^d
 * that is invariant under every reflection x_i -> -x_i and is a down-set in
 * (|x_1|,...,|x_d|).  S is determined by its part in the closed orthant,
 * which is a d-dimensional partition pi; a cell of pi with k nonzero
 * coordinates stands for 2^k cells of S.  So |S| is odd.
 * A d-dimensional plasma partition is such an S, not a single cell, whose
 * 2d tips are single cells (for every axis, the cells with maximal |x_i| are
 * only the axis cells).  For d = 2 the row lengths of S are exactly the
 * plasma partitions of A095913.
 *
 * Lemma 1.  plasma partitions of volume 2n+2d+1  <->  symmetric shapes of
 *           volume 2n+1.
 *   Proof: remove the d positive-axis tip cells from pi (each has weight 2 in
 *   S).  They are corners of pi, distinct and different from the origin,
 *   so the result is a nonempty d-dim partition.  Conversely adding one cell
 *   at the end of every positive axis of any pi creates single-cell tips.
 * So for d = 3:  a(n) = C(n) := #{symmetric 3D shapes of volume 2n+1}.
 *
 * ---------------------------------------------------------------------------
 * Counting C(n)
 *
 * Slice pi by c (height): layers L0 ⊇ L1 ⊇ ... ⊇ L_{H-1}, all nonempty
 * 2D partitions.  For a 2D partition L put
 *     e(L) = 2|L| - L_1 - L'_1 = (L_1 - 1) + sum_{i>=2} (2 L_i - 1),
 * then the 2D shape of L has 2e(L)+1 cells, the layer c = 0 counts once and
 * every layer c >= 1 twice, hence
 *     (|S|-1)/2 = e(L0) + sum_{c>=1} (2 e(L_c) + 1).
 * Generating functions in q:
 *   F(mu) = sum over chains mu = L1 ⊇ L2 ⊇ ... (length >= 1) of
 *           q^{sum (2e+1)}
 *         = q^{s(mu)} (1 + S(mu)),  s(mu) = 2e(mu)+1,
 *   S(mu) = sum_{nonempty kappa ⊆ mu} F(kappa)   (kappa = mu included),
 *   U(mu) = sum_{lambda ⊇ mu} q^{e(lambda)},
 *   sum_n C(n) q^n = U((1)) + sum_{mu nonempty} F(mu) U(mu).
 * U((1)) = sum over all nonempty lambda = omega(q) (A053253).
 *
 * Truncation to degree N:  F(mu) U(mu) starts at degree 3e(mu)+1, so only
 * mu with 3e(mu)+1 <= N are needed, and e(kappa) < e(mu) for kappa ⊊ mu,
 * so the set of needed mu is closed under taking sub-partitions.
 *
 * S at degree k is a zeta transform over Young's lattice of F at degree k.
 * F(mu)[k] = [k = s] + S(mu)[k-s] uses only degrees < k, so we go degree by
 * degree.  Zeta transform, row by row (j = 1,2,...):
 *   Z_j(mu) = Z_{j-1}(mu) + [mu_j > mu_{j+1}] Z_j(mu - e_j),
 *   Z_0 = F,  Z_inf = S,
 * where Z_j(mu) sums F(kappa) over kappa ⊆ mu with kappa_i = mu_i (i > j).
 * Done in place with mu in increasing size.
 *
 * U(mu) by rows of lambda (lambda_i >= mu_i, l = length(mu)):
 *   rows after row l form a partition with parts <= lambda_l, each part j
 *   giving q^{2j-1}:  T(v) = prod_{j=1..v} 1/(1-q^{2j-1});
 *   row i >= 2 gives q^{2 lambda_i - 1}, row 1 gives q^{lambda_1 - 1}.
 *
 * Coefficients are nonnegative. All coefficient additions and products
 * use checked unsigned 128-bit arithmetic. For N <= 375 a bound on a(N)
 * is obtained by ignoring the containment constraints between the axes,
 * the three coordinate faces and the positive interior. For each interior
 * slice area r, all slices of this area are identical by nesting. Allow
 * one arbitrary partition of r repeated any positive number of times.
 * Thus an upper bound is the coefficient of q^375 in
 *   (1-q)^(-3) prod_{r>=1} (1-q^(2r))^(-3)
 *              * prod_{r>=1} (1 + p(r) q^(4r)/(1-q^(4r))),
 * where p counts ordinary partitions. Truncating and multiplying gives
 * 596184672184861516382135415607 < 2^99. The bound is nondecreasing.
 * Stored S(mu)[k] injects into shapes of index k+3e(mu)+1 by taking
 * L0=L1=mu and appending the chain. Each needed partial zeta sum is
 * bounded by S. U counts central layers, and the tail and row buffers
 * count partitions into odd parts, bounded by p(375) < 2^61.
 * Monotonicity a(n) <= a(n+1) (proved: add a cell at the end of the positive
 * x-axis of pi; this is injective) is used only as a sanity check.
 *
 * ---------------------------------------------------------------------------
 * Checked: n = 0..60 agree with a direct enumeration of plane partitions
 * (independent program plasma3d.c), counting both the plasma solids of
 * volume 2n+7 and all symmetric shapes of volume 2n+1.
 *
 * Usage:  ./404076_01 N        computes a(0..N), writes b404076.txt
 *         ./404076_01 --estimate N  reports array sizes without file I/O
 * Build:  gcc -O2 -std=c17 -o 404076_01 404076_01.c
 *         -DMAXMEM_MB=... sets the heap array budget in MiB (default
 *         8192). It excludes allocator overhead, stack, static data and
 *         system buffers. It is not a limit on process RSS.
 *
 * The whole range a(0..N) is computed in one pass (the cost is dominated by
 * the largest n), so there is no resume: rerun with a larger N.  If
 * b404076.txt exists, its lines n <= N must agree with the new values (else
 * the program stops and leaves the file unchanged). A file that already
 * covers 0..N is not replaced. Existing files must be nonempty and consist
 * of complete newline-terminated rows. Extensions preserve rwx permissions.
 */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

#ifndef MAXMEM_MB
#define MAXMEM_MB 8192
#endif
/* For N=375, EMAX=124 and the concatenated rows occupy 3983521358
 * bytes. At 376 they need 4341801400 bytes, beyond uint32_t offsets.
 * The memory budget may restrict N further. */
#define NMAX 375
#define EBOUND ((NMAX - 1) / 3)
#define MIB ((size_t)1048576)
_Static_assert(sizeof(size_t) >= 8, "requires 64-bit size_t");
_Static_assert(MAXMEM_MB >= 0 && MAXMEM_MB <= SIZE_MAX / MIB, "invalid MAXMEM_MB");

__extension__ typedef unsigned __int128 u128;

static const char *BFILE = "b404076.txt";
static const char *LOCKF = "b404076.txt.lock";

static _Noreturn void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(1);
}
static _Noreturn void die_errno(const char *msg) {
    fprintf(stderr, "error: %s: %s\n", msg, strerror(errno));
    exit(1);
}
static u128 add(u128 a, u128 b) {
    u128 r;
    if (__builtin_add_overflow(a, b, &r)) die("128-bit overflow");
    return r;
}
static u128 mul(u128 a, u128 b) {
    u128 r;
    if (__builtin_mul_overflow(a, b, &r)) die("128-bit overflow");
    return r;
}
static void *xcalloc(size_t n, size_t sz) {
    if (n == 0) n = 1; /* keep an addressable slot even for empty tables */
    if (n > SIZE_MAX / sz) die("array size overflow");
    void *p = calloc(n, sz);
    if (!p) die("out of memory");
    return p;
}
static void u128_str(u128 x, char *buf) { /* buf >= 41 bytes */
    char t[41];
    int i = 0;
    do { t[i++] = (char)('0' + (int)(x % 10)); x /= 10; } while (x);
    for (int j = 0; j < i; j++) buf[j] = t[i - 1 - j];
    buf[i] = 0;
}

/* ------------------------------------------------------------------ */
/* partitions mu with 3e(mu)+1 <= N, indexed in increasing size         */

static int N, EMAX;
static size_t np = 0;              /* number of partitions incl. empty  */
static uint32_t *poff;             /* offset into pparts                */
static uint8_t *plen;              /* number of rows                    */
static uint16_t *pe;               /* e(mu)                             */
static uint8_t *pparts;
static size_t pparts_n = 0;

/* Preflight the same partition family without enumerating it. For first
 * row w, the tail uses parts <= w of cost 2*j-1. A corner corresponds to
 * a distinct part size. While including arbitrary copies of w, count only
 * smaller distinct sizes, then count w once for the mandatory top row.
 * For the next iteration, exactly count[d-cost] tails contain w.
 *
 * At EBOUND the maxima are 179121864 partitions including empty,
 * 3983521358 rows, 1135098685 corners. All counts are monotone in EMAX.
 * Each tail is a partition into odd parts of d <= 124. At any d there
 * are at most p(125) = 3163127352 tails, each of length <= 124 and
 * with at most that many corners. The number of stored coefficients
 * is at most NMAX times the partition count.
 * All size arithmetic below fits in 64 bits. */
struct plan {
    size_t parts, rows, pairs, slots, hash, bytes;
};
static struct plan plan;

static size_t nonzero(size_t n) { return n ? n : 1; }

static void preflight(void) {
    size_t count[EBOUND + 1] = {1}, rows[EBOUND + 1] = {0}, corners[EBOUND + 1] = {0};
    plan.parts = 1; /* empty partition */
    for (int w = 1; w <= EMAX + 1; ++w) {
        int cost = 2*w-1;
        for (int d = cost; d <= EMAX; ++d) {
            count[d] += count[d-cost];
            rows[d] += rows[d-cost] + count[d-cost];
            corners[d] += corners[d-cost];
        }
        for (int d = 0; d+w-1 <= EMAX; ++d) {
            int e = d+w-1;
            plan.parts += count[d];
            plan.rows += rows[d] + count[d];
            plan.pairs += corners[d] + count[d];
            plan.slots += count[d] * (size_t)(N-3*e-1);
        }
        for (int d = cost; d <= EMAX; ++d) corners[d] += count[d-cost];
    }
    if (plan.parts > UINT32_MAX / 4 || plan.rows > UINT32_MAX)
        die("partition index or row offset out of range");
    plan.hash = 1;
    while (plan.hash < 4 * plan.parts) plan.hash *= 2;

    /* Count exactly the live heap arrays in each phase, including the
     * one-element placeholders used by xcalloc for zero-length arrays. */
    size_t common = plan.parts * (sizeof *poff + sizeof *plen + sizeof *pe
                                  + sizeof(size_t) + sizeof(int))
                    + nonzero(plan.rows) * sizeof *pparts;
    size_t edges = 2 * nonzero(plan.pairs) * sizeof(uint32_t);
    size_t series = nonzero(plan.slots) * sizeof(u128);
    size_t build = edges + plan.hash * sizeof(uint32_t);
    size_t zeta = edges + series + plan.parts * sizeof(u128);
    size_t finish = series + (3 * (size_t)(N+2) + 2) * (size_t)(N+1) * sizeof(u128);
    size_t peak = build > zeta ? build : zeta;
    plan.bytes = common + (peak > finish ? peak : finish);
    fprintf(stderr, "N=%d: %zu partitions, %zu rows, %zu corner pairs, "
            "%zu series slots, peak arrays %zu bytes (%.2f MiB), budget %zu MiB\n",
            N, plan.parts, plan.rows, plan.pairs, plan.slots, plan.bytes,
            (double)plan.bytes / MIB, (size_t)MAXMEM_MB);
}

static void push_part(const uint8_t *a, int len, int e) {
    if (np >= plan.parts || (size_t)len > plan.rows - pparts_n)
        die("internal: partition preflight mismatch");
    poff[np] = (uint32_t)pparts_n;
    plen[np] = (uint8_t)len;
    pe[np] = (uint16_t)e;
    if (len) memcpy(pparts + pparts_n, a, (size_t)len);
    pparts_n += (size_t)len;
    np++;
}

/* partitions of total size `size`, rows a[0..len-1] chosen, rem left */
static uint8_t gen_a[NMAX + 2];
static void gen(int len, int rem, int maxp, int e) {
    if (rem == 0) { push_part(gen_a, len, e); return; }
    for (int p = (rem < maxp ? rem : maxp); p >= 1; p--) {
        int ne = e + (len == 0 ? p - 1 : 2 * p - 1);
        /* every further part q adds 2q-1 >= q, so e grows by >= rem-p */
        if (ne + (rem - p) > EMAX) continue;
        gen_a[len] = (uint8_t)p;
        gen(len + 1, rem - p, p, ne);
    }
}

/* hash table: partition -> index */
static size_t hsz;
static uint32_t *htab; /* stores index+1, 0 = empty */
/* Only hashing uses products reduced modulo 2^64. */
static uint64_t hash_parts(const uint8_t *a, int len) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)len;
    for (int i = 0; i < len; i++) { h ^= a[i]; h = (uint64_t)((u128)h * 1099511628211ULL); }
    h ^= h >> 29; h = (uint64_t)((u128)h * 0xbf58476d1ce4e5b9ULL); h ^= h >> 32;
    return h;
}
static void hput(size_t idx) {
    uint64_t h = hash_parts(pparts + poff[idx], plen[idx]) & (hsz - 1);
    while (htab[h]) h = (h + 1) & (hsz - 1);
    htab[h] = (uint32_t)(idx + 1);
}
static size_t hget(const uint8_t *a, int len) {
    uint64_t h = hash_parts(a, len) & (hsz - 1);
    while (htab[h]) {
        size_t i = htab[h] - 1;
        if (plen[i] == len && memcmp(pparts + poff[i], a, (size_t)len) == 0) return i;
        h = (h + 1) & (hsz - 1);
    }
    die("internal: sub-partition not found");
    return 0;
}

/* ------------------------------------------------------------------ */
/* T(v) = prod_{j=1..v} 1/(1-q^{2j-1}) mod q^{N+1}, v = 0..N+1           */
static u128 *Ttab; /* (N+2) x (N+1) */
#define T(v, d) Ttab[(size_t)(v) * (size_t)(N + 1) + (size_t)(d)]

static u128 *Pbuf, *Cbuf; /* (N+2) x (N+1) work buffers */
#define PB(v, d) Pbuf[(size_t)(v) * (size_t)(N + 1) + (size_t)(d)]
#define CB(v, d) Cbuf[(size_t)(v) * (size_t)(N + 1) + (size_t)(d)]

/* U(mu) = sum_{lambda ⊇ mu} q^{e(lambda)} up to degree D, into out[0..D] */
static void compute_U(const uint8_t *m, int l, int D, u128 *out) {
    for (int d = 0; d <= D; d++) out[d] = 0;
    int vin = (D + 1) / 2; /* rows i >= 2: 2v-1 <= D */
    if (l == 1) {
        for (int v = m[0]; v <= D + 1; v++) {
            int tv = v <= N + 1 ? v : N + 1;
            for (int d = v - 1; d <= D; d++) out[d] = add(out[d], T(tv, d - (v - 1)));
        }
        return;
    }
    if (m[l - 1] > vin) return;
    /* row l: CB(v) = q^{2v-1} T(v); PB = prefix sums over v */
    int lo = m[l - 1];
    for (int v = lo; v <= vin; v++) {
        for (int d = 0; d <= D; d++) {
            u128 c = (d >= 2 * v - 1) ? T(v, d - (2 * v - 1)) : 0;
            PB(v, d) = (v == lo) ? c : add(PB(v - 1, d), c);
        }
    }
    for (int i = l - 2; i >= 1; i--) { /* rows l-1 .. 2 (0-based i) */
        int lo2 = m[i];
        if (lo2 > vin) return;
        for (int v = lo2; v <= vin; v++)
            for (int d = 0; d <= D; d++)
                CB(v, d) = (d >= 2 * v - 1) ? PB(v, d - (2 * v - 1)) : 0;
        for (int v = lo2; v <= vin; v++)
            for (int d = 0; d <= D; d++)
                PB(v, d) = (v == lo2) ? CB(v, d) : add(PB(v - 1, d), CB(v, d));
    }
    /* top row: q^{v-1} * PB(min(v, vin)) */
    for (int v = m[0]; v <= D + 1; v++) {
        int pv = v <= vin ? v : vin;
        for (int d = v - 1; d <= D; d++) out[d] = add(out[d], PB(pv, d - (v - 1)));
    }
}

/* ------------------------------------------------------------------ */

static int parse_int(const char *s, long lo, long hi, long *out) {
    if (!*s) return 0;
    for (const char *p = s; *p; p++) if (*p < '0' || *p > '9') return 0;
    errno = 0;
    char *end;
    long v = strtol(s, &end, 10);
    if (errno || *end || v < lo || v > hi) return 0;
    *out = v;
    return 1;
}

static void usage(FILE *stream, const char *prog) {
    fprintf(stream, "usage: %s [--estimate] N\n"
           "  computes a(0..N) of A404076 (3-dimensional plasma partitions of 2n+7)\n"
           "  and writes %s (lines n > N already in the file are kept).\n"
           "  --estimate: report required heap array sizes only.\n"
           "  0 <= N <= %d\n", prog, BFILE, NMAX);
}

/* Check every line, but retain only the prefix that can be recomputed.
 * Any malformed input, even in the suffix, must stop the replacement. */
static long nold;
static u128 oldv[NMAX + 1];
static struct stat original;

static void read_old(void) {
    int fd = open(BFILE, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) {
        if (errno == ENOENT) return;
        die_errno("open b404076.txt");
    }
    if (fstat(fd, &original) != 0) die_errno("fstat b404076.txt");
    if (!S_ISREG(original.st_mode) || original.st_nlink != 1)
        die("b404076.txt is not a regular file with one link");
    FILE *f = fdopen(fd, "r");
    if (!f) die_errno("fdopen");
    char line[256];
    u128 previous = 0;
    for (;;) {
        size_t len = 0;
        int ch;
        while ((ch = fgetc(f)) != EOF && ch != '\n') {
            if (ch == 0 || len == sizeof line - 1)
                die("b404076.txt: invalid or overlong line; file left unchanged");
            line[len++] = (char)ch;
        }
        if (ch == EOF) {
            if (ferror(f)) die("read error on b404076.txt");
            if (len) die("b404076.txt: missing final newline; file left unchanged");
            break;
        }
        line[len] = 0;
        char *sp = strchr(line, ' ');
        if (!sp) die("b404076.txt: bad line; file left unchanged");
        *sp = 0;
        long n;
        if (!parse_int(line, 0, 1000000, &n) || n != nold)
            die("b404076.txt: index not consecutive from 0; file left unchanged");
        const char *v = sp + 1;
        if (!*v || strlen(v) > 39) die("b404076.txt: bad value; file left unchanged");
        u128 x = 0;
        for (const char *p = v; *p; p++) {
            if (*p < '0' || *p > '9') die("b404076.txt: bad value; file left unchanged");
            x = add(mul(x, 10), (u128)(*p - '0'));
        }
        if (x < 1 || x < previous)
            die("b404076.txt: expected positive nondecreasing values; file left unchanged");
        previous = x;
        if (n <= N) oldv[n] = x;
        ++nold;
    }
    if (fclose(f) != 0) die_errno("close b404076.txt");
    if (!nold) die("b404076.txt: empty file; file left unchanged");
}

static void write_new(const u128 *a) {
    if (nold > N) return; /* never rewrite a complete or longer file */
    char tmpl[] = "b404076.txt.tmpXXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) die_errno("mkstemp");
    FILE *f = fdopen(fd, "w");
    if (!f) { int err = errno; close(fd); unlink(tmpl); errno = err; die_errno("fdopen"); }
    char buf[48];
    int bad = 0;
    for (long n = 0; n <= N; n++) {
        u128_str(a[n], buf);
        if (fprintf(f, "%ld %s\n", n, buf) < 0) { bad = 1; break; }
    }
    if (!bad && fflush(f) != 0) bad = 1;
    if (!bad && nold && fchmod(fd, original.st_mode & 0777) != 0) bad = 1;
    if (!bad && fsync(fd) != 0) bad = 1;
    if (fclose(f) != 0) bad = 1;
    if (bad) { unlink(tmpl); die("writing temporary file failed; b404076.txt unchanged"); }
    /* Reject path replacement or edits during a long calculation. The lock
     * covers cooperating writers from read_old through this rename. */
    struct stat now;
    if (lstat(BFILE, &now) == 0) {
        if (!nold || !S_ISREG(now.st_mode) || now.st_nlink != 1 ||
            now.st_dev != original.st_dev || now.st_ino != original.st_ino ||
            now.st_size != original.st_size || now.st_mode != original.st_mode ||
#ifdef __APPLE__
            now.st_ctimespec.tv_nsec != original.st_ctimespec.tv_nsec ||
#else
            now.st_ctim.tv_nsec != original.st_ctim.tv_nsec ||
#endif
            now.st_ctime != original.st_ctime) {
            unlink(tmpl);
            die("b404076.txt changed during computation; file left unchanged");
        }
    } else if (nold || errno != ENOENT) {
        unlink(tmpl);
        die("cannot confirm b404076.txt state; file left unchanged");
    }
    if (rename(tmpl, BFILE) != 0) {
        int err = errno;
        unlink(tmpl);
        errno = err;
        die_errno("rename");
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) { usage(stdout, argv[0]); return 0; }
    long Nl;
    int estimate = argc == 3 && !strcmp(argv[1], "--estimate");
    if ((!estimate && argc != 2) || !parse_int(argv[argc-1], 0, NMAX, &Nl)) { usage(stderr, argv[0]); return 2; }
    N = (int)Nl;
    EMAX = (N - 1) / 3; /* need 3e+1 <= N ; for N = 0 no mu needed */
    if (N == 0) EMAX = -1;

    preflight();
    if (estimate) return 0;
    if (plan.bytes > (size_t)MAXMEM_MB * MIB)
        die("heap array budget exceeded before allocation (see -DMAXMEM_MB)");

    /* lock */
    int lfd = open(LOCKF, O_RDWR | O_CREAT | O_NOFOLLOW, 0644);
    if (lfd < 0) die_errno("open lock file");
    struct stat lst;
    if (fstat(lfd, &lst) != 0) die_errno("fstat lock file");
    if (!S_ISREG(lst.st_mode) || lst.st_nlink != 1) die("lock file is not a regular file with one link");
    if (flock(lfd, LOCK_EX | LOCK_NB) != 0) die("another instance is running (lock held)");

    read_old();

    /* --- partitions --- */
    poff = xcalloc(plan.parts, sizeof *poff);
    plen = xcalloc(plan.parts, sizeof *plen);
    pe = xcalloc(plan.parts, sizeof *pe);
    pparts = xcalloc(plan.rows, sizeof *pparts);
    push_part(gen_a, 0, 0); /* empty partition, index 0 */
    for (int s = 1; s <= EMAX + 1; s++) gen(0, s, s, 0);
    if (np != plan.parts || pparts_n != plan.rows)
        die("internal: partition count mismatch");
    hsz = plan.hash;
    htab = xcalloc(hsz, sizeof *htab);
    for (size_t i = 0; i < np; i++) hput(i);

    /* storage for S(mu)[1..N-3e-1] */
    size_t *soff = xcalloc(np, sizeof *soff);
    int *slen = xcalloc(np, sizeof *slen);
    size_t stot = 0;
    for (size_t i = 1; i < np; i++) {
        int L = N - 3 * pe[i] - 1;
        slen[i] = L > 0 ? L : 0;
        soff[i] = stot;
        stot += (size_t)slen[i];
    }
    /* corner pairs (j, mu, mu - e_j) grouped by row j */
    int LMAX = 0;
    for (size_t i = 0; i < np; i++) if (plen[i] > LMAX) LMAX = plen[i];
    size_t jcnt[EBOUND + 3] = {0};
    for (size_t i = 1; i < np; i++) {
        const uint8_t *a = pparts + poff[i];
        for (int j = 0; j < plen[i]; j++)
            if (j == plen[i] - 1 || a[j] > a[j + 1]) jcnt[j + 1]++;
    }
    size_t npairs = 0;
    for (int j = 0; j <= LMAX + 1; j++) { size_t c = jcnt[j]; jcnt[j] = npairs; npairs += c; }
    if (stot != plan.slots || npairs != plan.pairs)
        die("internal: series or corner count mismatch");

    uint32_t *pa = xcalloc(npairs, sizeof *pa), *pb = xcalloc(npairs, sizeof *pb);
    {
        size_t pos[EBOUND + 3];
        memcpy(pos, jcnt, ((size_t)LMAX + 2) * sizeof *pos);
        uint8_t tmp[NMAX + 2];
        for (size_t i = 1; i < np; i++) { /* i increasing = size increasing */
            const uint8_t *a = pparts + poff[i];
            int l = plen[i];
            for (int j = 0; j < l; j++) {
                if (!(j == l - 1 || a[j] > a[j + 1])) continue;
                memcpy(tmp, a, (size_t)l);
                tmp[j]--;
                int l2 = (tmp[l - 1] == 0) ? l - 1 : l;
                size_t k = pos[j + 1]++;
                pa[k] = (uint32_t)i;
                pb[k] = (uint32_t)hget(tmp, l2);
                if (pe[pb[k]] >= pe[i] && pb[k] != 0) die("internal: e not decreasing");
            }
        }
    }
    free(htab);
    u128 *S = xcalloc(stot, sizeof *S);
    u128 *Z = xcalloc(np, sizeof *Z);

    /* --- degree by degree: F at degree k, zeta -> S at degree k --- */
    for (int k = 1; k <= N - 1; k++) {
        Z[0] = 0;
        for (size_t i = 1; i < np; i++) {
            int s = 2 * pe[i] + 1;
            u128 f = (k == s) ? 1 : 0;
            int t = k - s;
            if (t >= 1 && t <= slen[i]) f = add(f, S[soff[i] + (size_t)t - 1]);
            Z[i] = f;
        }
        for (int j = 1; j <= LMAX; j++)
            for (size_t q = jcnt[j]; q < jcnt[j + 1]; q++)
                if (slen[pa[q]] >= k) Z[pa[q]] = add(Z[pa[q]], Z[pb[q]]);
        for (size_t i = 1; i < np; i++)
            if (k <= slen[i]) S[soff[i] + (size_t)k - 1] = Z[i];
        if (k % 20 == 0) fprintf(stderr, "  S: degree %d/%d\n", k, N - 1);
    }

    free(Z); free(pa); free(pb);

    /* --- answer --- */
    Ttab = xcalloc((size_t)(N + 2) * (size_t)(N + 1), sizeof *Ttab);
    Pbuf = xcalloc((size_t)(N + 2) * (size_t)(N + 1), sizeof *Pbuf);
    Cbuf = xcalloc((size_t)(N + 2) * (size_t)(N + 1), sizeof *Cbuf);
    T(0, 0) = 1;
    for (int v = 1; v <= N + 1; v++) {
        int p = 2 * v - 1;
        for (int d = 0; d <= N; d++) {
            u128 x = T(v - 1, d);
            if (d >= p) x = add(x, T(v, d - p));
            T(v, d) = x;
        }
    }
    u128 *ans = xcalloc((size_t)N + 1, sizeof *ans);
    u128 *U = xcalloc((size_t)N + 1, sizeof *U);
    {
        uint8_t one = 1;
        compute_U(&one, 1, N, U); /* all nonempty lambda: omega(q) */
        for (int n = 0; n <= N; n++) ans[n] = U[n];
    }
    for (size_t i = 1; i < np; i++) {
        int e = pe[i], s = 2 * e + 1, D = N - s;
        if (D < e) continue;
        compute_U(pparts + poff[i], plen[i], D, U);
        for (int k = s; k <= N - e; k++) {
            u128 f = (k == s) ? 1 : 0;
            int t = k - s;
            if (t >= 1) {
                if (t > slen[i]) die("internal: S too short");
                f = add(f, S[soff[i] + (size_t)t - 1]);
            }
            if (!f) continue;
            for (int n = k + e; n <= N; n++) ans[n] = add(ans[n], mul(f, U[n - k]));
        }
        if (i % 100000 == 0) fprintf(stderr, "  U: %zu/%zu\n", i, np);
    }

    free(Ttab); free(Pbuf); free(Cbuf); free(U);
    free(S); free(soff); free(slen);
    free(poff); free(plen); free(pe); free(pparts);

    /* sanity checks: a(0) = 1, nondecreasing (proved) */
    if (ans[0] != 1) die("sanity check failed: a(0) != 1");
    for (int n = 1; n <= N; n++) if (ans[n] < ans[n - 1]) die("sanity check failed: not nondecreasing");
    /* agree with existing file */
    for (long n = 0; n < nold && n <= N; n++)
        if (oldv[n] != ans[n]) {
            fprintf(stderr, "error: a(%ld) differs from b404076.txt; file left unchanged\n", n);
            free(ans);
            close(lfd);
            return 1;
        }

    write_new(ans);
    char buf[48];
    for (int n = 0; n <= N; n++) {
        u128_str(ans[n], buf);
        if (printf("%d %s\n", n, buf) < 0) die("printf failed");
    }
    free(ans);
    close(lfd);
    if (fflush(stdout) != 0) die("fflush failed");
    return 0;
}
