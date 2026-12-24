/*
 * 404077_01.c
 *
 * a(n) = number of 4-dimensional plasma partitions of 2*n+9  (offset 0).
 * Extends b404077.txt through N, preserving any longer verified prefix.
 *
 * ---------------------------------------------------------------------------
 * Remove both tips of each of the four labeled axes and take absolute
 * coordinates. The result is a nonempty finite order ideal. Reflecting
 * across coordinate hyperplanes and extending each axis at both ends
 * reverses the construction. A nonzero point with j positive coordinates
 * contributes 2^(j-1) to n. Extending the first axis alone is an injection
 * into the shapes for n+1.
 *
 * Notation:
 *   a(n) = C4(n) = #{symmetric 4D shapes of volume 2n+1}       (tip lemma)
 *   2D partition nu (Young diagram, rows nu_1 >= nu_2 >= ...):
 *       e2(nu) = (nu_1 - 1) + sum_{i>=2} (2 nu_i - 1)
 *   3D partition (plane partition) L, layers L_0 ⊇ L_1 ⊇ ... (2D):
 *       e3(L)  = e2(L_0) + sum_{c>=1} (2 e2(L_c) + 1)
 *   4D partition, 3D layers M_0 ⊇ M_1 ⊇ ...:
 *       e4     = e3(M_0) + sum_{d>=1} (2 e3(M_d) + 1),   a(n) = #{e4 = n}.
 *
 * Generating functions (all truncated at q^N):
 *   F3(k) = sum over chains k = M_1 ⊇ M_2 ⊇ ... of q^{sum (2e3+1)}
 *         = q^{2e3(k)+1} (1 + sum_{nonempty k' ⊆ k} F3(k')),
 *   U3(k) = sum_{L ⊇ k} q^{e3(L)}                     (3D, superset sum),
 *   sum_n a(n) q^n = U3(o) + sum_{k} F3(k) U3(k),     o = single cell
 *   (first term: no layer M_1; second: M_1 = k, M_0 = L ⊇ k).
 * F3(k) U3(k) starts at q^{3e3(k)+1}, so only the set
 *   K = {plane partitions k : 3 e3(k) + 1 <= N}
 * is needed (closed under nonempty sub-partitions). F3 on K uses
 * degree-by-degree zeta transforms over the plane partition positions.
 *
 * In F3(k) U3(k), U3(k) is needed only up to q^{N-2e3(k)-1}, i.e.
 * for L ⊇ k with
 *   extra(L) := e3(L) - e3(k) <= delta := N - 3e3(k) - 1.
 * With the layers of L (2D partitions l_c ⊇ k_c, h = number of layers of k):
 *   extra = [e2(l_0)-e2(k_0)] + sum_{c=1}^{h-1} 2[e2(l_c)-e2(k_c)]
 *           + sum_{c>=h} (2 e2(l_c)+1),          every bracket >= 0.
 * Layers c >= h form an arbitrary chain below l_{h-1}:
 *   T2(nu) = 1 + sum_{nonempty nu' ⊆ nu} F2(nu'),
 *   F2(nu) = q^{2e2(nu)+1} T2(nu)                 (2D analogue of F3),
 * computed once for all 2D partitions with 2e2+1 <= N (zeta over rows).
 * The bottom layer is summed with
 *   U2'(rho) = sum_{l ⊇ rho} q^{e2(l)-e2(rho)}     (row DP, as in 404076),
 * so, relative to q^{e3(k)}:
 *   h = 1:  U3rel = U2'(k_0) + sum_{nu} q^{2e2(nu)+1+x} T2(nu) U2'(k_0 ∪ nu),
 *   h >= 2: g_{h-1}(nu) = q^{2(e2(nu)-e2(k_{h-1}))} T2(nu),   nu ⊇ k_{h-1},
 *           g_c(nu) = q^{2(e2(nu)-e2(k_c))} sum_{nu' ⊆ nu, nu' ⊇ k_{c+1}} g_{c+1}(nu'),
 *                                                     nu ⊇ k_c, c = h-2..1,
 *           U3rel = sum_{nu ⊇ k_1} q^x g_1(nu) U2'(k_0 ∪ nu),
 *   where x = e2(k_0 ∪ nu) - e2(k_0)  (l_0 ⊇ k_0 and l_0 ⊇ l_1 = nu).
 * The states nu ⊇ k_c with 2(e2(nu)-e2(k_c)) <= delta are generated
 * explicitly; for most k, delta is small and so are these sets.
 * The sum over nu' ⊆ nu (nu' ⊇ k_{c+1}) is done by mapping nu' to
 * nu' ∪ k_c and a zeta transform over rows with lower bound k_c:
 *   Z_j(nu) = Z_{j-1}(nu) + [nu_j > max(nu_{j+1}, k_{c,j})] Z_j(nu - e_j).
 *
 * Symmetry: transposing a plane partition (a <-> b) preserves e3, F3 and
 * U3, so U3 is computed only for the smaller of k, k^T (order: length of
 * the encoding, then bytes) and counted twice when k != k^T.
 *
 * Bounds for N <= 160. Let P count ordinary partitions, and define
 * D(A)(t) = product_{i>=1} (1 - [t^i]A(t) * t^i)^(-1), R=D(P), S=D(R).
 * Relax nesting of nonempty layers to nonincreasing layer sizes. For each
 * size i there are at most [t^i]A choices per layer, hence the geometric
 * factor in D. Thus R and S bound 3D and 4D ideals by ordinary volume.
 * Ignoring projections between different sets of positive coordinates
 * gives B(a,b,c,d) = (1-t)^(-a) P(t^2)^b R(t^4)^c S(t^8)^d, with counts
 * a,b,c,d of the allowed supports of sizes 1,2,3,4. Free axes make these
 * bounds nondecreasing. The following are coefficients of t^160:
 *   B(1,3,3,1) = 8815361461656736468   (positive fourth-axis layers)
 *   B(3,3,1,0) =  761350190391147415   (central 3D layer)
 *   B(4,6,4,1) = 13289301525279689307533563 (answer bound, fits in u128).
 * Reproduce D(A) starting at f=1: for i=1..160 and j=i..160 in increasing
 * order, add A[i]*f[j-i] to f[j]. Truncate all products at degree 160.
 *
 * F3 and its zeta sums count chains of positive fourth-axis layers.
 * Zeta sweeps add each subshape once, increasing positions in row-major
 * order and increasing size within a position. Partial sums are subsets.
 * F2 and T2 count chains of positive third-axis layers through degree N.
 * Each g counts such a chain with the mandatory costs subtracted. Even
 * before shifting, adding back the costs of just the layers counted
 * gives absolute degree <= delta+e3(k) <= N. After relabeling, these
 * chains use a subset of the supports in B(1,3,3,1). U3rel uses
 * B(3,3,1,0). U2rel has e2(rho)+b <= N, and its intermediate row tails
 * are partitions into odd parts of total weight <= N. Hence these
 * nonnegative counts, including products summed into U3rel, fit in u64.
 * Only the final aggregation, including the transpose factor, uses u128.
 *
 * Size bounds on a 64-bit host: e2 <= 79 in the tables, so at most 80
 * cells. Summing B(2,1,0,0) through 79 bounds the number of
 * nonempty states by 18840980. At a positive layer, 2e2(base)+1 <= e3(k),
 * so 2e2(nu)+1 <= e3(k)+delta <= N. All local sets are subsets of
 * the global table. Thus 32-bit byte offsets suffice.
 * In K, e3 <= 53 gives <= 54 cells, encoding length <= 109. If all three
 * axes are present, remove one mandatory point per axis in the bound:
 * sum B(3,3,1,0) through 50 = 2557116256. Otherwise use at most 3 times
 * the sum of B(2,1,0,0) through 53 (=852497). Hence |K| < 2^32.
 * Each K state has <= 54 corners and <= 159 stored coefficients. Even
 * doubled allocation capacities and byte sizes fit in 64-bit size_t.
 * Large inputs can still require substantial memory and time.
 *
 * Usage: ./404077_01 N   (0 <= N <= 160)
 * Build: cc -O3 -std=c17 -Wall -Wextra -Wpedantic -Werror 404077_01.c -o 404077_01
 *
 * Print 0..N on stdout, progress on stderr. Recompute through the larger
 * of N and the last saved index. Verify every saved value and recheck the
 * file under the lock before replacing or keeping it. Never shorten it.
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
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define NMAX 160 /* parts, heights, rows fit in uint8_t; e fits in uint16_t */
#define VMAX (2 * NMAX + 4)

typedef uint64_t u64;
typedef __uint128_t u128;
_Static_assert(SIZE_MAX >= UINT64_MAX, "requires 64-bit size_t");

static const char *BFILE = "b404077.txt";
static const char *LOCKF = "b404077.txt.lock";

static _Noreturn void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(1);
}
static _Noreturn void die_errno(const char *msg) {
    fprintf(stderr, "error: %s: %s\n", msg, strerror(errno));
    exit(1);
}
static inline u64 add(u64 a, u64 b) {
    u64 r;
    if (__builtin_add_overflow(a, b, &r)) die("64-bit overflow");
    return r;
}
static inline u64 mul(u64 a, u64 b) {
    u64 r;
    if (__builtin_mul_overflow(a, b, &r)) die("64-bit overflow");
    return r;
}
static inline u128 add128(u128 a, u128 b) {
    u128 r;
    if (__builtin_add_overflow(a, b, &r)) die("128-bit overflow");
    return r;
}
static inline u128 mul128(u128 a, u128 b) {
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
static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n ? n : 1);
    if (!p) die("out of memory");
    return p;
}
static uint64_t hash_bytes(const uint8_t *p, size_t L) {
    /* Only hashing uses multiplication modulo 2^64. */
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)L;
    for (size_t i = 0; i < L; i++) { h ^= p[i]; h = (uint64_t)((u128)h * 1099511628211ULL); }
    h ^= h >> 29; h = (uint64_t)((u128)h * 0xbf58476d1ce4e5b9ULL); h ^= h >> 32;
    return h;
}
static int e2_of(const uint8_t *p, int len) {
    if (len == 0) return -1;
    int e = p[0] - 1;
    for (int i = 1; i < len; i++) e += 2 * p[i] - 1;
    return e;
}

static int N;
static time_t t_start;

/* ================================================================== */
/* A. global 2D partitions with 2e2+1 <= N: F2, S2 (T2 = 1 + S2)        */

static size_t n2 = 0, n2cap = 0;
static uint32_t *p2off;
static uint8_t *p2len;
static uint16_t *p2e, *p2sz;
static uint8_t *p2parts;
static size_t p2parts_n = 0, p2parts_cap = 0;
static int E2MAX;

static void p2_push(const uint8_t *a, int len, int e) {
    if (n2 == n2cap) {
        n2cap = n2cap ? 2 * n2cap : 1024;
        p2off = xrealloc(p2off, n2cap * sizeof *p2off);
        p2len = xrealloc(p2len, n2cap * sizeof *p2len);
        p2e = xrealloc(p2e, n2cap * sizeof *p2e);
        p2sz = xrealloc(p2sz, n2cap * sizeof *p2sz);
    }
    if (p2parts_n + (size_t)len > p2parts_cap) {
        p2parts_cap = p2parts_cap ? 2 * p2parts_cap : 65536;
        while (p2parts_n + (size_t)len > p2parts_cap) p2parts_cap *= 2;
        p2parts = xrealloc(p2parts, p2parts_cap);
    }
    if (p2parts_n > UINT32_MAX - 1024) die("too many 2D partitions");
    p2off[n2] = (uint32_t)p2parts_n;
    p2len[n2] = (uint8_t)len;
    p2e[n2] = (uint16_t)e;
    int s = 0;
    for (int i = 0; i < len; i++) s += a[i];
    p2sz[n2] = (uint16_t)s;
    if (len > 0) memcpy(p2parts + p2parts_n, a, (size_t)len);
    p2parts_n += (size_t)len;
    n2++;
}
static uint8_t g2a[NMAX + 4];
static void gen2(int len, int rem, int maxp, int e) {
    if (rem == 0) { p2_push(g2a, len, e); return; }
    for (int p = (rem < maxp ? rem : maxp); p >= 1; p--) {
        int ne = e + (len == 0 ? p - 1 : 2 * p - 1);
        if (ne + (rem - p) > E2MAX) continue; /* further parts q add 2q-1 >= q */
        g2a[len] = (uint8_t)p;
        gen2(len + 1, rem - p, p, ne);
    }
}
static size_t h2sz;
static uint32_t *h2tab;
static void h2put(size_t i) {
    uint64_t h = hash_bytes(p2parts + p2off[i], p2len[i]) & (h2sz - 1);
    while (h2tab[h]) h = (h + 1) & (h2sz - 1);
    h2tab[h] = (uint32_t)(i + 1);
}
static size_t h2get(const uint8_t *a, int len) {
    uint64_t h = hash_bytes(a, (size_t)len) & (h2sz - 1);
    while (h2tab[h]) {
        size_t i = h2tab[h] - 1;
        if (p2len[i] == len && memcmp(p2parts + p2off[i], a, (size_t)len) == 0) return i;
        h = (h + 1) & (h2sz - 1);
    }
    die("internal: 2D partition not in global table");
    return 0;
}
static size_t *s2off;
static u64 *S2;
static int L2(size_t i) { return N - 2 * p2e[i] - 1; } /* S2(i)[1..L2] stored */
/* T2(nu)[k], 0 <= k <= L2(nu) */
static inline u64 T2val(size_t i, int k) {
    if (k == 0) return 1;
    return S2[s2off[i] + (size_t)k - 1];
}
static size_t *ord2; /* indices of nonempty 2D partitions sorted by e2 */

static void build_2d(void) {
    E2MAX = N ? (N - 1) / 2 : -1;
    p2_push(g2a, 0, 0); /* empty, index 0 */
    for (int s = 1; s <= E2MAX + 1; s++) gen2(0, s, s, 0);
    h2sz = 1;
    while (h2sz < 2 * n2) h2sz <<= 1;
    h2tab = xcalloc(h2sz, sizeof *h2tab);
    /* The empty sentinel alone has no allocated parts when N = 0. */
    if (N > 0) {
        for (size_t i = 0; i < n2; i++) h2put(i);
    }
    /* corner pairs by row j (1-based), mu in increasing size (= index) */
    int LM = 0;
    for (size_t i = 0; i < n2; i++) if (p2len[i] > LM) LM = p2len[i];
    size_t *jc = xcalloc((size_t)LM + 2, sizeof *jc);
    for (size_t i = 1; i < n2; i++) {
        const uint8_t *a = p2parts + p2off[i];
        for (int j = 0; j < p2len[i]; j++)
            if (j == p2len[i] - 1 || a[j] > a[j + 1]) jc[j + 1]++;
    }
    size_t np = 0;
    for (int j = 0; j <= LM + 1; j++) { size_t c = jc[j]; jc[j] = np; np += c; }
    uint32_t *pa = xcalloc(np, sizeof *pa), *pb = xcalloc(np, sizeof *pb);
    size_t *pos = xcalloc((size_t)LM + 2, sizeof *pos);
    memcpy(pos, jc, ((size_t)LM + 2) * sizeof *pos);
    uint8_t tmp[NMAX + 4];
    for (size_t i = 1; i < n2; i++) {
        const uint8_t *a = p2parts + p2off[i];
        int l = p2len[i];
        for (int j = 0; j < l; j++) {
            if (!(j == l - 1 || a[j] > a[j + 1])) continue;
            memcpy(tmp, a, (size_t)l);
            tmp[j]--;
            int l2 = tmp[l - 1] == 0 ? l - 1 : l;
            size_t k = pos[j + 1]++;
            pa[k] = (uint32_t)i;
            pb[k] = (uint32_t)h2get(tmp, l2);
        }
    }
    free(pos);
    s2off = xcalloc(n2, sizeof *s2off);
    size_t tot = 0;
    for (size_t i = 1; i < n2; i++) { s2off[i] = tot; tot += (size_t)(L2(i) > 0 ? L2(i) : 0); }
    S2 = xcalloc(tot, sizeof *S2);
    u64 *Z = xcalloc(n2, sizeof *Z);
    for (int k = 1; k <= N - 1; k++) {
        Z[0] = 0;
        for (size_t i = 1; i < n2; i++) {
            if (k > L2(i)) { Z[i] = 0; continue; }
            int s = 2 * p2e[i] + 1;
            u64 f = (k == s) ? 1 : 0;
            if (k - s >= 1) f = add(f, S2[s2off[i] + (size_t)(k - s) - 1]);
            Z[i] = f;
        }
        for (int j = 1; j <= LM; j++)
            for (size_t q = jc[j]; q < jc[j + 1]; q++)
                if (k <= L2(pa[q])) Z[pa[q]] = add(Z[pa[q]], Z[pb[q]]);
        for (size_t i = 1; i < n2; i++)
            if (k <= L2(i)) S2[s2off[i] + (size_t)k - 1] = Z[i];
    }
    free(Z); free(pa); free(pb); free(jc);
    /* order by e2 */
    ord2 = xcalloc(n2, sizeof *ord2);
    size_t *c = xcalloc((size_t)(E2MAX + 3), sizeof *c);
    for (size_t i = 1; i < n2; i++) c[p2e[i] + 1]++;
    for (int e = 1; e <= E2MAX + 2; e++) c[e] += c[e - 1];
    for (size_t i = 1; i < n2; i++) ord2[c[p2e[i]]++] = i;
    free(c);
}

/* ================================================================== */
/* B. U2'(rho) = sum_{l ⊇ rho} q^{e2(l)-e2(rho)} mod q^{b+1}            */

static u64 *Tl;  /* Tl[v][d] = prod_{j<=v} 1/(1-q^{2j-1}), v = 0..N+1 */
#define TL(v, d) Tl[(size_t)((v) <= N + 1 ? (v) : N + 1) * (size_t)(N + 1) + (size_t)(d)]
static u64 *Pb, *Cb; /* VMAX x (N+1) */
#define PB(v, d) Pb[(size_t)(v) * (size_t)(N + 1) + (size_t)(d)]
#define CB(v, d) Cb[(size_t)(v) * (size_t)(N + 1) + (size_t)(d)]

static void build_tail(void) {
    Tl = xcalloc((size_t)(N + 2) * (size_t)(N + 1), sizeof *Tl);
    Tl[0] = 1;
    for (int v = 1; v <= N + 1; v++) {
        int p = 2 * v - 1;
        for (int d = 0; d <= N; d++) {
            u64 x = Tl[(size_t)(v - 1) * (size_t)(N + 1) + (size_t)d];
            if (d >= p) x = add(x, Tl[(size_t)v * (size_t)(N + 1) + (size_t)(d - p)]);
            Tl[(size_t)v * (size_t)(N + 1) + (size_t)d] = x;
        }
    }
    Pb = xcalloc((size_t)VMAX * (size_t)(N + 1), sizeof *Pb);
    Cb = xcalloc((size_t)VMAX * (size_t)(N + 1), sizeof *Cb);
}

static void U2rel(const uint8_t *rho, int l, int b, u64 *out) {
    for (int d = 0; d <= b; d++) out[d] = 0;
    if (b < 0) return;
    int hb = b / 2;
    if (l == 1) {
        for (int t = 0; t <= b; t++)
            for (int d = t; d <= b; d++) out[d] = add(out[d], TL(rho[0] + t, d - t));
        return;
    }
    /* bottom row l (index l-1) */
    int lo = rho[l - 1], hi = lo + hb;
    if (hi >= VMAX) die("internal: VMAX");
    for (int v = lo; v <= hi; v++) {
        int sh = 2 * (v - lo);
        for (int d = 0; d <= b; d++) {
            u64 c = d >= sh ? TL(v, d - sh) : 0;
            PB(v, d) = (v == lo) ? c : add(PB(v - 1, d), c);
        }
    }
    int phi = hi;
    for (int i = l - 2; i >= 1; i--) {
        int lo2 = rho[i], hi2 = lo2 + hb;
        if (hi2 >= VMAX) die("internal: VMAX");
        for (int v = lo2; v <= hi2; v++) {
            int sh = 2 * (v - lo2), pv = v <= phi ? v : phi;
            for (int d = 0; d <= b; d++) CB(v, d) = d >= sh ? PB(pv, d - sh) : 0;
        }
        for (int v = lo2; v <= hi2; v++)
            for (int d = 0; d <= b; d++) PB(v, d) = (v == lo2) ? CB(v, d) : add(PB(v - 1, d), CB(v, d));
        phi = hi2;
    }
    for (int t = 0; t <= b; t++) {
        int v = rho[0] + t, pv = v <= phi ? v : phi;
        for (int d = t; d <= b; d++) out[d] = add(out[d], PB(pv, d - t));
    }
}

/* ================================================================== */
/* C. K: plane partitions with 3e3+1 <= N, F3                         */

static size_t nK = 0, nKcap = 0;
static u64 *koff;
static uint16_t *ke, *ksz;
static uint8_t *kenc;
static size_t kenc_n = 0, kenc_cap = 0;
static int g_r;
static uint8_t g_len[NMAX + 2];
static uint8_t g_h[NMAX + 2][NMAX + 2];
static int WMAX;

static size_t enc_len(const uint8_t *p) {
    size_t r = p[0], L = 1 + r;
    for (size_t a = 0; a < r; a++) L += p[1 + a];
    return L;
}
static void decode(const uint8_t *p, int *r, uint8_t *len, uint8_t h[][NMAX + 2]) {
    *r = p[0];
    const uint8_t *q = p + 1 + *r;
    for (int a = 0; a < *r; a++) {
        len[a] = p[1 + a];
        for (int b = 0; b < len[a]; b++) h[a][b] = *q++;
    }
}
static size_t encode(int r, const uint8_t *len, uint8_t h[][NMAX + 2], uint8_t *out) {
    size_t L = 0;
    out[L++] = (uint8_t)r;
    for (int a = 0; a < r; a++) out[L++] = len[a];
    for (int a = 0; a < r; a++)
        for (int b = 0; b < len[a]; b++) out[L++] = h[a][b];
    return L;
}
static void k_push(int w, int cells) {
    if (nK >= UINT32_MAX) die("too many states in K");
    if (nK == nKcap) {
        nKcap = nKcap ? 2 * nKcap : 4096;
        koff = xrealloc(koff, nKcap * sizeof *koff);
        ke = xrealloc(ke, nKcap * sizeof *ke);
        ksz = xrealloc(ksz, nKcap * sizeof *ksz);
    }
    size_t need = 1 + (size_t)g_r;
    for (int a = 0; a < g_r; a++) need += g_len[a];
    if (kenc_n + need > kenc_cap) {
        kenc_cap = kenc_cap ? 2 * kenc_cap : 1 << 16;
        while (kenc_n + need > kenc_cap) kenc_cap *= 2;
        kenc = xrealloc(kenc, kenc_cap);
    }
    koff[nK] = kenc_n;
    ke[nK] = (uint16_t)((w - 1) / 2);
    ksz[nK] = (uint16_t)cells;
    encode(g_r, g_len, g_h, kenc + kenc_n);
    kenc_n += need;
    nK++;
}
static void genK(int a, int b, int w, int cells) {
    int lim = INT_MAX;
    if (a > 0) lim = (b < g_len[a - 1]) ? g_h[a - 1][b] : 0;
    if (b > 0 && g_h[a][b - 1] < lim) lim = g_h[a][b - 1];
    int m = (a > 0 ? 2 : 1) * (b > 0 ? 2 : 1);
    if (b == 0) {
        g_r = a;
        if (a > 0) k_push(w, cells);
    } else {
        g_len[a] = (uint8_t)b;
        if (a + 1 <= NMAX) genK(a + 1, 0, w, cells);
    }
    if (b > NMAX) return;
    for (int t = 1; t <= lim; t++) {
        int nw = w + m * (2 * t - 1);
        if (nw > WMAX) break;
        g_h[a][b] = (uint8_t)t;
        genK(a, b + 1, nw, cells + t);
    }
}
static size_t hKsz;
static uint32_t *hKtab;
static void hKput(size_t idx) {
    const uint8_t *p = kenc + koff[idx];
    uint64_t h = hash_bytes(p, enc_len(p)) & (hKsz - 1);
    while (hKtab[h]) h = (h + 1) & (hKsz - 1);
    hKtab[h] = (uint32_t)(idx + 1);
}
static size_t hKget(const uint8_t *p, size_t L) {
    uint64_t h = hash_bytes(p, L) & (hKsz - 1);
    while (hKtab[h]) {
        size_t i = hKtab[h] - 1;
        const uint8_t *q = kenc + koff[i];
        if (enc_len(q) == L && memcmp(p, q, L) == 0) return i;
        h = (h + 1) & (hKsz - 1);
    }
    die("internal: element of K not found");
    return 0;
}
static size_t *s3off;
static u64 *S3;
static int L3(size_t i) { return N - 3 * ke[i] - 1; } /* S3(i)[1..L3] */
static inline u64 F3val(size_t i, int k) {          /* valid for k <= N - e3 */
    int s = 2 * ke[i] + 1;
    if (k < s) return 0;
    u64 f = (k == s) ? 1 : 0;
    if (k - s >= 1) {
        if (k - s > L3(i)) die("internal: S3 too short");
        f = add(f, S3[s3off[i] + (size_t)(k - s) - 1]);
    }
    return f;
}

static void build_K(void) {
    if (N < 1) return;
    WMAX = 2 * ((N - 1) / 3) + 1;
    genK(0, 0, 0, 0);
    u64 *o2 = xcalloc(nK, sizeof *o2);
    uint16_t *e2 = xcalloc(nK, sizeof *e2);
    size_t *c = xcalloc((size_t)N + 3, sizeof *c);
    for (size_t i = 0; i < nK; i++) c[ksz[i] + 1]++;
    for (int s = 1; s <= N + 2; s++) c[s] += c[s - 1];
    for (size_t i = 0; i < nK; i++) { size_t j = c[ksz[i]]++; o2[j] = koff[i]; e2[j] = ke[i]; }
    free(c); free(koff); free(ke); free(ksz);
    koff = o2; ke = e2; ksz = NULL;
    hKsz = 1;
    while (hKsz < 2 * nK) hKsz <<= 1;
    hKtab = xcalloc(hKsz, sizeof *hKtab);
    for (size_t i = 0; i < nK; i++) hKput(i);

    const size_t P = (size_t)(N + 2) * (size_t)(N + 2);
    size_t *gcnt = xcalloc(P + 1, sizeof *gcnt);
    static uint8_t hh[NMAX + 2][NMAX + 2], ll[NMAX + 2];
    int r;
    for (size_t i = 0; i < nK; i++) {
        decode(kenc + koff[i], &r, ll, hh);
        for (int a = 0; a < r; a++)
            for (int b = 0; b < ll[a]; b++) {
                int s1 = (a + 1 < r && b < ll[a + 1]) ? hh[a + 1][b] : 0;
                int s2 = (b + 1 < ll[a]) ? hh[a][b + 1] : 0;
                if (hh[a][b] > s1 && hh[a][b] > s2) gcnt[(size_t)a * (size_t)(N + 2) + (size_t)b + 1]++;
            }
    }
    for (size_t t = 1; t <= P; t++) gcnt[t] += gcnt[t - 1];
    size_t npairs = gcnt[P];
    uint32_t *pa = xcalloc(npairs, sizeof *pa), *pb = xcalloc(npairs, sizeof *pb);
    size_t *pos = xcalloc(P + 1, sizeof *pos);
    memcpy(pos, gcnt, (P + 1) * sizeof *pos);
    static uint8_t buf[2 * NMAX * NMAX + 16];
    for (size_t i = 0; i < nK; i++) {
        decode(kenc + koff[i], &r, ll, hh);
        for (int a = 0; a < r; a++)
            for (int b = 0; b < ll[a]; b++) {
                int s1 = (a + 1 < r && b < ll[a + 1]) ? hh[a + 1][b] : 0;
                int s2 = (b + 1 < ll[a]) ? hh[a][b + 1] : 0;
                if (!(hh[a][b] > s1 && hh[a][b] > s2)) continue;
                size_t k = pos[(size_t)a * (size_t)(N + 2) + (size_t)b]++;
                pa[k] = (uint32_t)i;
                if (r == 1 && ll[0] == 1 && hh[0][0] == 1) { pb[k] = UINT32_MAX; continue; }
                hh[a][b]--;
                int r2 = r;
                uint8_t l2[NMAX + 2];
                memcpy(l2, ll, (size_t)r);
                if (hh[a][b] == 0) { l2[a] = (uint8_t)b; if (b == 0) r2 = a; }
                size_t L = encode(r2, l2, hh, buf);
                hh[a][b]++;
                size_t j = hKget(buf, L);
                if (j >= i || ke[j] >= ke[i]) die("internal: sub-partition order");
                pb[k] = (uint32_t)j;
            }
    }
    free(pos); free(gcnt);
    s3off = xcalloc(nK, sizeof *s3off);
    size_t tot = 0;
    for (size_t i = 0; i < nK; i++) { s3off[i] = tot; tot += (size_t)(L3(i) > 0 ? L3(i) : 0); }
    S3 = xcalloc(tot, sizeof *S3);
    u64 *Z = xcalloc(nK, sizeof *Z);
    for (int k = 1; k <= N - 1; k++) {
        for (size_t i = 0; i < nK; i++) {
            if (k > L3(i)) { Z[i] = 0; continue; }
            int s = 2 * ke[i] + 1;
            u64 f = (k == s) ? 1 : 0;
            if (k - s >= 1) f = add(f, S3[s3off[i] + (size_t)(k - s) - 1]);
            Z[i] = f;
        }
        for (size_t q = 0; q < npairs; q++) {
            uint32_t x = pa[q];
            if (k > L3(x) || pb[q] == UINT32_MAX) continue;
            Z[x] = add(Z[x], Z[pb[q]]);
        }
        for (size_t i = 0; i < nK; i++)
            if (k <= L3(i)) S3[s3off[i] + (size_t)k - 1] = Z[i];
    }
    free(Z); free(pa); free(pb); free(hKtab); hKtab = NULL;
}

/* ================================================================== */
/* D. U3rel(k) by layers                                                 */

/* a set of 2D partitions nu ⊇ base with 2(e2(nu)-e2(base)) <= delta     */
typedef struct {
    size_t n, cap;
    uint32_t *off;
    uint8_t *len;
    uint16_t *x;    /* e2(nu) - e2(base) */
    uint16_t *sz;
    uint8_t *parts;
    size_t pn, pcap;
    /* hash */
    size_t hsz;
    uint32_t *htab;
    /* series, (delta+1) per element */
    u64 *ser;
    /* order by size */
    uint32_t *ord;
} PSet;

static PSet SS[NMAX + 2]; /* one per layer index */
static const uint8_t *gb_base;
static int gb_blen, gb_B;
static uint8_t gb_a[NMAX + 4];
static PSet *gb_set;

static void ps_push(PSet *S, const uint8_t *a, int len, int x) {
    if (S->n == S->cap) {
        S->cap = S->cap ? 2 * S->cap : 256;
        S->off = xrealloc(S->off, S->cap * sizeof *S->off);
        S->len = xrealloc(S->len, S->cap * sizeof *S->len);
        S->x = xrealloc(S->x, S->cap * sizeof *S->x);
        S->sz = xrealloc(S->sz, S->cap * sizeof *S->sz);
    }
    if (S->pn + (size_t)len > S->pcap) {
        S->pcap = S->pcap ? 2 * S->pcap : 4096;
        while (S->pn + (size_t)len > S->pcap) S->pcap *= 2;
        S->parts = xrealloc(S->parts, S->pcap);
    }
    if (S->pn > UINT32_MAX - 1024) die("too many states");
    S->off[S->n] = (uint32_t)S->pn;
    S->len[S->n] = (uint8_t)len;
    S->x[S->n] = (uint16_t)x;
    int s = 0;
    for (int i = 0; i < len; i++) s += a[i];
    S->sz[S->n] = (uint16_t)s;
    memcpy(S->parts + S->pn, a, (size_t)len);
    S->pn += (size_t)len;
    S->n++;
}
/* rows i, previous row value prev, extra so far */
static void gen_ge(int i, int prev, int x) {
    int lower = i < gb_blen ? gb_base[i] : 0;
    if (lower == 0) ps_push(gb_set, gb_a, i, x); /* may stop here */
    if (i > NMAX) return;
    for (int v = (lower > 0 ? lower : 1); v <= prev; v++) {
        int cost;
        if (i == 0) cost = v - lower;
        else if (lower > 0) cost = 2 * (v - lower);
        else cost = 2 * v - 1;
        if (x + cost > gb_B) break;
        gb_a[i] = (uint8_t)v;
        gen_ge(i + 1, v, x + cost);
    }
}
static void ps_build(PSet *S, const uint8_t *base, int blen, int B, int delta) {
    S->n = 0; S->pn = 0;
    gb_base = base; gb_blen = blen; gb_B = B; gb_set = S;
    gen_ge(0, 255, 0);
    /* hash */
    size_t need = 1;
    while (need < 2 * S->n) need <<= 1;
    if (need > S->hsz) { free(S->htab); S->htab = xcalloc(need, sizeof *S->htab); S->hsz = need; }
    else memset(S->htab, 0, S->hsz * sizeof *S->htab);
    for (size_t i = 0; i < S->n; i++) {
        uint64_t h = hash_bytes(S->parts + S->off[i], S->len[i]) & (S->hsz - 1);
        while (S->htab[h]) h = (h + 1) & (S->hsz - 1);
        S->htab[h] = (uint32_t)(i + 1);
    }
    S->ser = xrealloc(S->ser, S->n * (size_t)(delta + 1) * sizeof *S->ser);
    memset(S->ser, 0, S->n * (size_t)(delta + 1) * sizeof *S->ser);
    /* order by size */
    S->ord = xrealloc(S->ord, S->n * sizeof *S->ord);
    int maxs = 0;
    for (size_t i = 0; i < S->n; i++) if (S->sz[i] > maxs) maxs = S->sz[i];
    size_t *c = xcalloc((size_t)maxs + 2, sizeof *c);
    for (size_t i = 0; i < S->n; i++) c[S->sz[i] + 1]++;
    for (int s = 1; s <= maxs + 1; s++) c[s] += c[s - 1];
    for (size_t i = 0; i < S->n; i++) S->ord[c[S->sz[i]]++] = (uint32_t)i;
    free(c);
}
static size_t ps_find(const PSet *S, const uint8_t *a, int len) {
    uint64_t h = hash_bytes(a, (size_t)len) & (S->hsz - 1);
    while (S->htab[h]) {
        size_t i = S->htab[h] - 1;
        if (S->len[i] == len && memcmp(S->parts + S->off[i], a, (size_t)len) == 0) return i;
        h = (h + 1) & (S->hsz - 1);
    }
    return SIZE_MAX;
}
/* in-place zeta over S (all elements ⊇ base): ser(nu) <- sum_{rho ⊆ nu, rho in S} ser(rho) */
static void ps_zeta(PSet *S, const uint8_t *base, int blen, int delta) {
    int maxl = 0;
    for (size_t i = 0; i < S->n; i++) if (S->len[i] > maxl) maxl = S->len[i];
    uint8_t tmp[NMAX + 4];
    for (int j = 0; j < maxl; j++) {
        for (size_t t = 0; t < S->n; t++) {
            size_t i = S->ord[t];
            int l = S->len[i];
            if (j >= l) continue;
            const uint8_t *a = S->parts + S->off[i];
            int nxt = j + 1 < l ? a[j + 1] : 0;
            int lb = j < blen ? base[j] : 0;
            if (!(a[j] > nxt && a[j] > lb)) continue;
            memcpy(tmp, a, (size_t)l);
            tmp[j]--;
            int l2 = tmp[l - 1] == 0 ? l - 1 : l;
            size_t c = ps_find(S, tmp, l2);
            if (c == SIZE_MAX) die("internal: zeta child missing");
            u64 *dst = S->ser + i * (size_t)(delta + 1), *src = S->ser + c * (size_t)(delta + 1);
            for (int d = 0; d <= delta; d++) dst[d] = add(dst[d], src[d]);
        }
    }
}

static uint8_t lay[NMAX + 2][NMAX + 2]; /* layers of k: lay[c][row] */
static int laylen[NMAX + 2], laye2[NMAX + 2];
static u64 *ubuf, *rbuf;

/* union (rowwise max) */
static int punion(const uint8_t *a, int la, const uint8_t *b, int lb, uint8_t *out) {
    int l = la > lb ? la : lb;
    for (int i = 0; i < l; i++) {
        int x = i < la ? a[i] : 0, y = i < lb ? b[i] : 0;
        out[i] = (uint8_t)(x > y ? x : y);
    }
    return l;
}

/* res[0..delta] = U3rel for the 3D partition given by its layers */
static void U3rel(int h, int delta, u64 *res) {
    for (int d = 0; d <= delta; d++) res[d] = 0;
    uint8_t rho[NMAX + 4];
    const uint8_t *k0 = lay[0];
    int l0 = laylen[0], e0 = laye2[0];
    if (h == 1) {
        U2rel(k0, l0, delta, ubuf);
        for (int d = 0; d <= delta; d++) res[d] = add(res[d], ubuf[d]);
        for (size_t t = 0; t < n2 - 1; t++) {
            size_t i = ord2[t];
            int s = 2 * p2e[i] + 1;
            if (s > delta) break;
            int lr = punion(k0, l0, p2parts + p2off[i], p2len[i], rho);
            int base = s + e2_of(rho, lr) - e0;
            if (base > delta) continue;
            int b = delta - base;
            U2rel(rho, lr, b, ubuf);
            for (int j = 0; j <= b; j++) {
                u64 tv = T2val(i, j);
                if (!tv) continue;
                for (int k = 0; j + k <= b; k++)
                    if (ubuf[k]) res[base + j + k] = add(res[base + j + k], mul(tv, ubuf[k]));
            }
        }
        return;
    }
    int B = delta / 2;
    /* top layer h-1 */
    PSet *S = &SS[h - 1];
    ps_build(S, lay[h - 1], laylen[h - 1], B, delta);
    for (size_t i = 0; i < S->n; i++) {
        const uint8_t *a = S->parts + S->off[i];
        size_t gi = h2get(a, S->len[i]);
        int sh = 2 * S->x[i];
        u64 *g = S->ser + i * (size_t)(delta + 1);
        for (int d = sh; d <= delta; d++) {
            if (d - sh > L2(gi)) die("internal: T2 too short");
            g[d] = T2val(gi, d - sh);
        }
    }
    for (int c = h - 2; c >= 1; c--) {
        PSet *Sc = &SS[c], *Sn = &SS[c + 1];
        ps_build(Sc, lay[c], laylen[c], B, delta);
        for (size_t i = 0; i < Sn->n; i++) {
            u64 *g = Sn->ser + i * (size_t)(delta + 1);
            int lr = punion(Sn->parts + Sn->off[i], Sn->len[i], lay[c], laylen[c], rho);
            size_t j = ps_find(Sc, rho, lr);
            if (j == SIZE_MAX) continue; /* beyond the budget: g = 0 mod q^{delta+1} */
            u64 *acc = Sc->ser + j * (size_t)(delta + 1);
            for (int d = 0; d <= delta; d++) acc[d] = add(acc[d], g[d]);
        }
        ps_zeta(Sc, lay[c], laylen[c], delta);
        for (size_t i = 0; i < Sc->n; i++) { /* multiply by q^{2x} */
            int sh = 2 * Sc->x[i];
            u64 *g = Sc->ser + i * (size_t)(delta + 1);
            if (!sh) continue;
            for (int d = delta; d >= 0; d--) g[d] = d >= sh ? g[d - sh] : 0;
        }
    }
    PSet *S1 = &SS[1];
    for (size_t i = 0; i < S1->n; i++) {
        u64 *g = S1->ser + i * (size_t)(delta + 1);
        int m = 0;
        while (m <= delta && !g[m]) m++;
        if (m > delta) continue;
        int lr = punion(k0, l0, S1->parts + S1->off[i], S1->len[i], rho);
        int x = e2_of(rho, lr) - e0;
        if (x + m > delta) continue;
        int b = delta - x - m;
        U2rel(rho, lr, b, ubuf);
        for (int j = m; j <= delta - x; j++) {
            if (!g[j]) continue;
            for (int k = 0; x + j + k <= delta; k++)
                if (ubuf[k]) res[x + j + k] = add(res[x + j + k], mul(g[j], ubuf[k]));
        }
    }
}

/* encoding of the transpose of the plane partition with encoding p */
static size_t transpose_enc(const uint8_t *p, uint8_t *out) {
    static uint8_t hh[NMAX + 2][NMAX + 2], ll[NMAX + 2], th[NMAX + 2][NMAX + 2], tl[NMAX + 2];
    int r;
    decode(p, &r, ll, hh);
    int tr = ll[0];
    for (int b = 0; b < tr; b++) {
        int L = 0;
        while (L < r && ll[L] > b) { th[b][L] = hh[L][b]; L++; }
        tl[b] = (uint8_t)L;
    }
    return encode(tr, tl, th, out);
}

/* layers of the plane partition with encoding p */
static int set_layers(const uint8_t *p) {
    static uint8_t hh[NMAX + 2][NMAX + 2], ll[NMAX + 2];
    int r;
    decode(p, &r, ll, hh);
    int H = hh[0][0];
    for (int c = 0; c < H; c++) {
        int rows = 0;
        for (int a = 0; a < r; a++) {
            int L = 0;
            while (L < ll[a] && hh[a][L] > c) L++;
            if (!L) break;
            lay[c][a] = (uint8_t)L;
            rows = a + 1;
        }
        laylen[c] = rows;
        laye2[c] = e2_of(lay[c], rows);
    }
    return H;
}

/* ================================================================== */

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
           "  computes a(0..N) of A404077 (4-dimensional plasma partitions of 2n+9)\n"
           "  and verifies all existing rows of %s before extending it.\n"
           "  0 <= N <= %d\n", prog, BFILE, NMAX);
}
/* At most 3 index digits, a space, 39 decimal digits and a newline. */
enum { MAX_ROW = 44 };
typedef struct {
    int rows;
    mode_t mode;
    u128 values[NMAX + 1];
} Saved;

static int print_row(FILE *f, int n, u128 value) {
    char buf[40];
    char *p = buf + sizeof buf;
    *--p = '\0';
    do {
        *--p = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    return fprintf(f, "%d %s\n", n, p);
}

static void read_saved(Saved *s) {
    s->rows = 0;
    s->mode = 0;
    int fd = open(BFILE, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) {
        if (errno == ENOENT) return;
        die_errno("open b404077.txt");
    }
    struct stat st;
    if (fstat(fd, &st) != 0) die_errno("fstat b404077.txt");
    if (!S_ISREG(st.st_mode) || st.st_nlink != 1)
        die("expected a regular b-file with one link");
    if (st.st_size > (NMAX + 1) * MAX_ROW) die("oversized b-file");
    s->mode = st.st_mode & 0777;
    FILE *f = fdopen(fd, "r");
    if (!f) die_errno("fdopen b-file");
    for (;;) {
        int ch = fgetc(f);
        if (ch == EOF) break;
        if (s->rows > NMAX) die("b-file index exceeds NMAX");
        char key[5];
        int len = snprintf(key, sizeof key, "%d ", s->rows);
        if (len <= 0 || (size_t)len >= sizeof key) die("internal: index width");
        for (int i = 0; i < len; i++) {
            if (ch != key[i]) die("invalid or nonconsecutive b-file index");
            ch = fgetc(f);
        }
        if (ch < '1' || ch > '9') die("missing or noncanonical b-file value");
        u128 x = 0;
        while (ch >= '0' && ch <= '9') {
            u128 y;
            if (__builtin_mul_overflow(x, 10, &y) ||
                __builtin_add_overflow(y, (unsigned)(ch - '0'), &x))
                die("b-file value exceeds 128 bits");
            ch = fgetc(f);
        }
        if (ch != '\n') die("invalid or incomplete b-file row");
        if (s->rows && x < s->values[s->rows - 1]) die("decreasing b-file value");
        s->values[s->rows++] = x;
    }
    if (ferror(f)) die("read error on b-file");
    if (fclose(f) != 0) die_errno("close b-file");
    if (!s->rows) die("empty b-file");
}

static char tmpname[] = "b404077.txt.tmpXXXXXX";
static int pending;
static void discard_temp(void) {
    if (pending) unlink(tmpname);
}

static void save_or_verify(const u128 *a, const Saved *saved) {
    const int extend = saved->rows < N + 1;
    if (extend) {
        if (atexit(discard_temp) != 0) die("cannot register temporary file cleanup");
        int fd = mkstemp(tmpname);
        if (fd < 0) die_errno("mkstemp");
        pending = 1;
        FILE *f = fdopen(fd, "w");
        if (!f) die_errno("fdopen temporary file");
        for (int n = 0; n <= N; n++)
            if (print_row(f, n, a[n]) < 0) die_errno("write temporary file");
        if (fflush(f) != 0) die_errno("flush temporary file");
        if (saved->rows && fchmod(fd, saved->mode) != 0) die_errno("restore permissions");
        if (fsync(fd) != 0) die_errno("sync temporary file");
        if (fclose(f) != 0) die_errno("close temporary file");
    }

    /* All cooperating writers must hold the same stable lock. Recheck
       even when no output rows need to be added. */
    Saved current;
    read_saved(&current);
    if (current.rows != saved->rows || current.mode != saved->mode ||
        memcmp(current.values, saved->values, (size_t)saved->rows * sizeof *a))
        die("b-file changed during computation");
    if (!extend) return;
    if (rename(tmpname, BFILE) != 0) die_errno("replace b-file");
    pending = 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) { usage(argv[0]); return 0; }
    long Nl;
    if (argc != 2 || !parse_int(argv[1], 0, NMAX, &Nl)) { usage(argv[0]); return 2; }
    const int requested = (int)Nl;
    t_start = time(NULL);

    int lfd = open(LOCKF, O_RDWR | O_CREAT | O_NOFOLLOW, 0644);
    if (lfd < 0) die_errno("open lock file");
    struct stat lst;
    if (fstat(lfd, &lst) != 0) die_errno("fstat lock file");
    if (!S_ISREG(lst.st_mode) || lst.st_nlink != 1) die("lock file is not a regular file with one link");
    if (flock(lfd, LOCK_EX | LOCK_NB) != 0) die("another instance is running (lock held)");
    Saved saved;
    read_saved(&saved);
    N = requested > saved.rows - 1 ? requested : saved.rows - 1;

    build_2d();
    build_tail();
    fprintf(stderr, "N=%d: %zu 2D partitions (F2, T2 done, %ld s)\n", N, n2 - 1, (long)(time(NULL) - t_start));
    build_K();
    fprintf(stderr, "  |K| = %zu (F3 done, %ld s)\n", nK, (long)(time(NULL) - t_start));

    u128 ans[NMAX + 1] = {0};
    ubuf = xcalloc((size_t)N + 1, sizeof *ubuf);
    rbuf = xcalloc((size_t)N + 1, sizeof *rbuf);

    /* U3(o): all nonempty 3D layers M_0 alone */
    lay[0][0] = 1; laylen[0] = 1; laye2[0] = 0;
    U3rel(1, N, rbuf);
    for (int n = 0; n <= N; n++) ans[n] = rbuf[n];

    static uint8_t tbuf[2 * NMAX * NMAX + 16];
    for (size_t i = 0; i < nK; i++) {
        const uint8_t *p = kenc + koff[i];
        size_t L = enc_len(p), LT = transpose_enc(p, tbuf);
        /* any fixed total order works: by length, then bytes */
        int cmpv = L < LT ? -1 : L > LT ? 1 : memcmp(p, tbuf, L);
        if (cmpv > 0) continue;       /* its transpose is handled instead */
        u128 mult = cmpv < 0 ? 2 : 1;  /* k and k^T */
        int H = set_layers(p);
        int e = ke[i];
        int chk = laye2[0];
        for (int c = 1; c < H; c++) chk += 2 * laye2[c] + 1;
        if (chk != e) die("internal: e3 by layers");
        int delta = N - 3 * e - 1;
        if (delta < 0) continue;
        U3rel(H, delta, rbuf);
        int s = 2 * e + 1;
        for (int k = s; k <= N - e; k++) {
            u128 f = F3val(i, k);
            if (!f) continue;
            f = mul128(f, mult);
            for (int j = 0; e + j + k <= N; j++)
                if (rbuf[j]) ans[e + j + k] = add128(ans[e + j + k], mul128(f, rbuf[j]));
        }
        if ((i + 1) % 100000 == 0)
            fprintf(stderr, "  k %zu/%zu (%ld s)\n", i + 1, nK, (long)(time(NULL) - t_start));
    }
    fprintf(stderr, "  done (%ld s)\n", (long)(time(NULL) - t_start));

    if (ans[0] != 1) die("sanity check failed: a(0) != 1");
    for (int n = 1; n <= N; n++) if (ans[n] < ans[n - 1]) die("sanity check failed: not nondecreasing");
    for (int n = 0; n < saved.rows; n++) {
        if (saved.values[n] != ans[n]) {
            fprintf(stderr, "error: a(%d) differs from %s; file left unchanged\n", n, BFILE);
            return 1;
        }
    }
    {
        struct rusage ru;
        if (getrusage(RUSAGE_SELF, &ru) == 0)
            fprintf(stderr, "  max RSS %ld (KB on Linux, bytes on macOS)\n", (long)ru.ru_maxrss);
    }
    save_or_verify(ans, &saved);
    for (int n = 0; n <= requested; n++)
        if (print_row(stdout, n, ans[n]) < 0) die("printf failed");
    if (fflush(stdout) != 0) die("fflush failed");
    if (close(lfd) != 0) die_errno("close lock");
    return 0;
}
