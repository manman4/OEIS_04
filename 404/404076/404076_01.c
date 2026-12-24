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
 * All quantities are sums of nonnegative integers, kept in unsigned
 * __int128 with overflow checks (abort on overflow).
 * Monotonicity a(n) <= a(n+1) (proved: add a cell at the end of the positive
 * x-axis of pi; this is injective) is used only as a sanity check.
 *
 * ---------------------------------------------------------------------------
 * Checked: n = 0..60 agree with a direct enumeration of plane partitions
 * (independent program plasma3d.c), counting both the plasma solids of
 * volume 2n+7 and all symmetric shapes of volume 2n+1.
 *
 * Usage:  ./404076_01 N        computes a(0..N), writes b404076.txt
 * Build:  gcc -O2 -std=c17 -o 404076_01 404076_01.c
 *         (-DMAXMEM_MB=... to change the memory limit, default 8192)
 *
 * The whole range a(0..N) is computed in one pass (the cost is dominated by
 * the largest n), so there is no resume: rerun with a larger N.  If
 * b404076.txt exists, its lines n <= N must agree with the new values (else
 * the program stops and leaves the file unchanged); its lines n > N are kept.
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
#define NMAX 700 /* parts and e must fit in uint8_t / uint16_t */

__extension__ typedef unsigned __int128 u128;

static const char *BFILE = "b404076.txt";
static const char *LOCKF = "b404076.txt.lock";

static void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(1);
}
static void die_errno(const char *msg) {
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
    if (n == 0) n = 1;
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
static size_t np = 0, npcap = 0;   /* number of partitions incl. empty  */
static uint32_t *poff;             /* offset into pparts                */
static uint8_t *plen;              /* number of rows                    */
static uint16_t *pe;               /* e(mu)                             */
static uint8_t *pparts;
static size_t pparts_n = 0, pparts_cap = 0;

static void push_part(const uint8_t *a, int len, int e) {
    if (np == npcap) {
        npcap = npcap ? 2 * npcap : 1024;
        poff = realloc(poff, npcap * sizeof *poff);
        plen = realloc(plen, npcap * sizeof *plen);
        pe = realloc(pe, npcap * sizeof *pe);
        if (!poff || !plen || !pe) die("out of memory");
    }
    if (pparts_n + (size_t)len > pparts_cap) {
        pparts_cap = pparts_cap ? 2 * pparts_cap : 65536;
        while (pparts_n + (size_t)len > pparts_cap) pparts_cap *= 2;
        pparts = realloc(pparts, pparts_cap);
        if (!pparts) die("out of memory");
    }
    if (pparts_n > UINT32_MAX - 256) die("too many partitions");
    poff[np] = (uint32_t)pparts_n;
    plen[np] = (uint8_t)len;
    pe[np] = (uint16_t)e;
    memcpy(pparts + pparts_n, a, (size_t)len);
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
static uint64_t hash_parts(const uint8_t *a, int len) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)len;
    for (int i = 0; i < len; i++) { h ^= a[i]; h *= 1099511628211ULL; }
    h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32;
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
    int plo = lo;
    for (int i = l - 2; i >= 1; i--) { /* rows l-1 .. 2 (0-based i) */
        int lo2 = m[i];
        if (lo2 > vin) return;
        for (int v = lo2; v <= vin; v++)
            for (int d = 0; d <= D; d++)
                CB(v, d) = (d >= 2 * v - 1) ? PB(v, d - (2 * v - 1)) : 0;
        for (int v = lo2; v <= vin; v++)
            for (int d = 0; d <= D; d++)
                PB(v, d) = (v == lo2) ? CB(v, d) : add(PB(v - 1, d), CB(v, d));
        plo = lo2;
    }
    (void)plo;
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

static void usage(const char *prog) {
    printf("usage: %s N\n"
           "  computes a(0..N) of A404076 (3-dimensional plasma partitions of 2n+7)\n"
           "  and writes %s (lines n > N already in the file are kept).\n"
           "  0 <= N <= %d\n", prog, BFILE, NMAX);
}

/* existing b-file */
static long nold = 0;      /* lines 0..nold-1 present */
static u128 *oldv = NULL;

static void read_old(void) {
    int fd = open(BFILE, O_RDONLY | O_NOFOLLOW);
    if (fd < 0) {
        if (errno == ENOENT) return;
        die_errno("open b404076.txt");
    }
    struct stat st;
    if (fstat(fd, &st) != 0) die_errno("fstat b404076.txt");
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1) die("b404076.txt is not a regular file with one link");
    FILE *f = fdopen(fd, "r");
    if (!f) die_errno("fdopen");
    size_t cap = 0;
    char line[256];
    for (;;) {
        if (!fgets(line, sizeof line, f)) break;
        size_t L = strlen(line);
        if (L == 0 || line[L - 1] != '\n') break; /* incomplete last line: ignored */
        line[L - 1] = 0;
        char *sp = strchr(line, ' ');
        if (!sp) die("b404076.txt: bad line (no space); file left unchanged");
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
        if (x < 1) die("b404076.txt: a(n) < 1; file left unchanged");
        if (nold > 0 && x < oldv[nold - 1]) die("b404076.txt: not nondecreasing; file left unchanged");
        if ((size_t)nold == cap) {
            cap = cap ? 2 * cap : 1024;
            oldv = realloc(oldv, cap * sizeof *oldv);
            if (!oldv) die("out of memory");
        }
        oldv[nold++] = x;
    }
    if (ferror(f)) die("read error on b404076.txt");
    fclose(f);
}

static void write_new(const u128 *a) {
    struct stat st;
    if (lstat(BFILE, &st) == 0) {
        if (!S_ISREG(st.st_mode) || st.st_nlink != 1) die("b404076.txt is not a regular file; not replaced");
    } else if (errno != ENOENT) die_errno("lstat b404076.txt");
    char tmpl[] = "b404076.txt.tmpXXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) die_errno("mkstemp");
    FILE *f = fdopen(fd, "w");
    if (!f) { unlink(tmpl); die_errno("fdopen"); }
    long last = (nold - 1 > N) ? nold - 1 : N;
    char buf[48];
    int bad = 0;
    for (long n = 0; n <= last; n++) {
        u128_str(n <= N ? a[n] : oldv[n], buf);
        if (fprintf(f, "%ld %s\n", n, buf) < 0) { bad = 1; break; }
    }
    if (!bad && fflush(f) != 0) bad = 1;
    if (!bad && fsync(fd) != 0) bad = 1;
    if (fclose(f) != 0) bad = 1;
    if (bad) { unlink(tmpl); die("writing temporary file failed; b404076.txt unchanged"); }
    if (rename(tmpl, BFILE) != 0) { unlink(tmpl); die_errno("rename"); }
}

int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) { usage(argv[0]); return 0; }
    long Nl;
    if (argc != 2 || !parse_int(argv[1], 0, NMAX, &Nl)) { usage(argv[0]); return 2; }
    N = (int)Nl;
    EMAX = (N - 1) / 3; /* need 3e+1 <= N ; for N = 0 no mu needed */
    if (N == 0) EMAX = -1;

    /* lock */
    int lfd = open(LOCKF, O_RDWR | O_CREAT | O_NOFOLLOW, 0644);
    if (lfd < 0) die_errno("open lock file");
    struct stat lst;
    if (fstat(lfd, &lst) != 0) die_errno("fstat lock file");
    if (!S_ISREG(lst.st_mode) || lst.st_nlink != 1) die("lock file is not a regular file with one link");
    if (flock(lfd, LOCK_EX | LOCK_NB) != 0) die("another instance is running (lock held)");

    read_old();

    /* --- partitions --- */
    push_part(gen_a, 0, 0); /* empty partition, index 0 */
    for (int s = 1; s <= EMAX + 1; s++) gen(0, s, s, 0);
    if (np > UINT32_MAX / 4) die("too many partitions");
    hsz = 1;
    while (hsz < 4 * np) hsz <<= 1; /* load <= 25% */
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
    size_t *jcnt = xcalloc((size_t)LMAX + 2, sizeof *jcnt);
    for (size_t i = 1; i < np; i++) {
        const uint8_t *a = pparts + poff[i];
        for (int j = 0; j < plen[i]; j++)
            if (j == plen[i] - 1 || a[j] > a[j + 1]) jcnt[j + 1]++;
    }
    size_t npairs = 0;
    for (int j = 0; j <= LMAX + 1; j++) { size_t c = jcnt[j]; jcnt[j] = npairs; npairs += c; }
    double mem = (double)stot * sizeof(u128) + (double)npairs * 8 + (double)np * (sizeof(u128) + 32) +
                 (double)hsz * 4 + 3.0 * (N + 2) * (N + 1) * sizeof(u128);
    fprintf(stderr, "N=%d: %zu partitions, %zu corner pairs, about %.0f MB\n", N, np, npairs, mem / 1048576.0);
    if (mem / 1048576.0 > MAXMEM_MB) die("memory limit exceeded (raise -DMAXMEM_MB)");

    uint32_t *pa = xcalloc(npairs, sizeof *pa), *pb = xcalloc(npairs, sizeof *pb);
    {
        size_t *pos = xcalloc((size_t)LMAX + 2, sizeof *pos);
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
        free(pos);
    }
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

    /* sanity checks: a(0) = 1, nondecreasing (proved) */
    if (ans[0] != 1) die("sanity check failed: a(0) != 1");
    for (int n = 1; n <= N; n++) if (ans[n] < ans[n - 1]) die("sanity check failed: not nondecreasing");
    /* agree with existing file */
    for (long n = 0; n < nold && n <= N; n++)
        if (oldv[n] != ans[n]) {
            fprintf(stderr, "error: a(%ld) differs from b404076.txt; file left unchanged\n", n);
            return 1;
        }
    if (nold - 1 > N && oldv[N + 1] < ans[N]) die("existing line N+1 smaller than a(N); file left unchanged");

    write_new(ans);
    char buf[48];
    for (int n = 0; n <= N; n++) {
        u128_str(ans[n], buf);
        if (printf("%d %s\n", n, buf) < 0) die("printf failed");
    }
    if (fflush(stdout) != 0) die("fflush failed");
    return 0;
}
