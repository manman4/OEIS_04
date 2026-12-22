// A403993. Largest k such that every simple graph with n edges has a
// subgraph with k edges and no cycle of length 4 (Erdos Problem 1008).
//
// Write b(G) for the maximum number of edges in a C4-free subgraph of G.
// M(T) is the largest edge count of a host G with b(G) <= T. Deleting
// edges preserves this bound, so a(n) = min{T : M(T) >= n}. Adding a
// disjoint edge gives M(T+1) >= M(T)+1, justifying the last output row.
// Gluing components at a vertex preserves b(G), since cycles cannot
// cross the join. A connected extremizer has at most T+1 vertices by
// its spanning tree. In the search T is a bound, not necessarily b(G).
// Deleting a non-isolated vertex lowers the bound by one: any C4-free
// subgraph of the remainder can be extended by one incident edge.
//
// macOS with Homebrew GCC 14 and nauty 2.9.3, from the source directory:
//   N=$(brew --prefix nauty)
//   g++-14 -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -fopenmp -DMAXN=32 -DWORDSIZE=32 -DUSE_TLS -isystem "$N/include/nauty" 403993_01.cpp -L"$N/lib" -lnautyTW1 -o 403993_01
//   OMP_NUM_THREADS=4 ./403993_01 21 1
// Usage: ./403993_01 [Tmax] [sec]
// Tmax is in 1..25 (default 21). Output: n a(n) for n=1..M(Tmax)+1
// on stdout, progress on stderr. No saved terms of A403993 are read.
// sec is a nonnegative, finite time budget per optional pruning run
// (default 1, zero skips these runs). Checked between batches of work.
// Incomplete runs never tighten bounds. The main search has no deadline.
#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <optional>
#include <random>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <omp.h>
extern "C" {
#include "nauty.h"
}
using namespace std;
typedef uint32_t u32;
typedef unsigned long long u64;
constexpr int X = 26;
constexpr int maxEdges = X * (X - 1) / 2;
static_assert(WORDSIZE == 32 && MAXN >= X && HAVE_TLS, "Use the 32-bit TLS build of nauty");
static_assert(sizeof(unsigned) == 4 && sizeof(size_t) >= 8,
              "requires 32-bit unsigned and 64-bit size_t");
struct Gr {
    array<u32, X> a;
    int m;
};
struct Key {
    array<u32, X> k;
    bool operator==(const Key &o) const { return k == o.k; }
};
struct KH {
    size_t operator()(const Key &x) const {
        u64 h = 1469598103934665603ULL;
        for (u32 v : x.k) {
            h ^= v; // Hash arithmetic modulo 2^64. Equality compares every row.
            h = static_cast<u64>(static_cast<__uint128_t>(h) * 0x9E3779B97F4A7C15ULL);
            h ^= h >> 29;
        }
        return h;
    }
};
static void canon(const u32 *a, int n, u32 *out) {
    graph g[X], c[X];
    int lab[X], ptn[X], orb[X];
    static thread_local DEFAULTOPTIONS_GRAPH(op);
    statsblk st;
    op.getcanon = TRUE;
    for (int i = 0; i < n; i++) {
        g[i] = 0;
        for (u32 s = a[i]; s; s &= s - 1)
            g[i] |= bit[__builtin_ctz(s)];
    }
    densenauty(g, lab, ptn, orb, &op, &st, 1, n, c);
    if (st.errstatus) {
        fprintf(stderr, "nauty failed (%d)\n", st.errstatus);
        std::abort();
    }
    for (int i = 0; i < X; i++)
        out[i] = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (c[i] & bit[j])
                out[i] |= 1u << j;
}
// A006855 on 1..26 vertices, with EXK[0]=0. These are clique bounds,
// independent of the terms of A403993 computed below.
static constexpr int EXK[] = {0,  0,  1,  3,  4,  6,  7,  9,  11, 13, 16, 18, 21, 24,
                              27, 30, 33, 36, 39, 42, 46, 50, 52, 56, 59, 63, 67};
struct Sol {
    int N;
    u32 adj[X + 1], ch[X + 1];
    int R[X + 2], best, goal, K0;
    u32 tw[X + 1];
    // twins inside the suffix K0.. : some optimal solution has non-increasing outside masks along each run of twins
    void twins() {
        u32 suf = ~((1u << K0) - 1), A[X + 1];
        for (int i = K0; i < N; i++) {
            A[i] = adj[i] & suf;
            tw[i] = 0;
        }
        for (int i = K0; i < N;) {
            int j = i + 1;
            if (j < N && A[j] == A[i])
                while (j < N && A[j] == A[i])
                    j++;
            else
                while (j < N && (A[j] | 1u << j) == (A[i] | 1u << i))
                    j++;
            u32 cl = 0;
            for (int q = i; q < j; q++)
                cl |= 1u << q;
            for (int q = i + 1; q < j; q++)
                tw[q] = ~cl;
            i = j;
        }
    }

    bool dfs(int v, int cur) {
        if (v >= 2 && v > K0 + 1 && tw[v - 1] && (ch[v - 1] & tw[v - 1]) > (ch[v - 2] & tw[v - 1]))
            return false;
        if (v == N) {
            if (cur > best)
                best = cur;
            return best >= goal;
        }
        if (cur + R[v] <= best)
            return false;
        // At most one two-edge path per unordered pair. Distributing
        // the remaining degree sum evenly minimizes the number of paths.
        {
            int V = N - K0, P = 0, D = 2 * (best + 1);
            for (int i = K0; i < v; i++) {
                int d = __builtin_popcount(ch[i]);
                P += d * (d - 1) / 2;
                D -= d;
            }
            int q = N - v;
            if (D > 0) {
                int a = D / q, r = D % q;
                if (P + (q - r) * (a * (a - 1) / 2) + r * (a * (a + 1) / 2) > V * (V - 1) / 2)
                    return false;
            }
        }
        return pick(v, adj[v] & ~((2u << v) - 1), cur);
    }
    bool pick(int v, u32 c, int cur) {
        if (cur + __builtin_popcount(c) + R[v + 1] <= best)
            return false;
        if (!c)
            return dfs(v + 1, cur);
        int w = __builtin_ctz(c);
        u32 c2 = c & (c - 1);
        bool ok = true;
        for (u32 s = ch[w] & ~(1u << v); s; s &= s - 1)
            if (ch[__builtin_ctz(s)] & ch[v] & ~(1u << w)) {
                ok = false;
                break;
            }
        if (ok) {
            ch[v] |= 1u << w;
            ch[w] |= 1u << v;
            if (pick(v, c2, cur + 1))
                return true;
            ch[v] &= ~(1u << w);
            ch[w] &= ~(1u << v);
        }
        return pick(v, c2, cur);
    }
    void doll(int lo, int u1) {
        if (N < 1 || N > X || lo < 0 || lo > N)
            std::abort();
        int U[X + 3];
        U[1] = u1;
        for (int k = 1; k < N; k++)
            U[k + 1] = U[k] - ((adj[k] & ~((2u << k) - 1)) ? 1 : 0);
        // R[k] is the optimum for each suffix k >= lo. The bound U[k]
        // drops by one when vertex k has a neighbor in the next suffix.
        R[N] = 0;
        if (N)
            R[N - 1] = 0;
        for (int k = N - 2; k >= lo; k--) {
            u32 c = adj[k] & ~((2u << k) - 1);
            int d = __builtin_popcount(c);
            best = R[k + 1];
            goal = min(min(best + d, EXK[N - k]), k ? U[k] : 99);
            R[k] = 99;
            memset(ch, 0, sizeof ch);
            K0 = k;
            twins();
            if (d && best < goal)
                pick(k, c, 0);
            R[k] = best;
        }
    }
};
// order by degree, twins consecutive
static void order(const u32 *a, int n, int *ord) {
    int o[X];
    for (int i = 0; i < n; i++)
        o[i] = i;
    stable_sort(o, o + n,
                [&](int x, int y) { return __builtin_popcount(a[x]) < __builtin_popcount(a[y]); });
    u32 done = 0;
    int k = 0;
    for (int i = 0; i < n; i++) {
        int x = o[i];
        if (done >> x & 1)
            continue;
        ord[k++] = x;
        done |= 1u << x;
        for (int j = i + 1; j < n; j++) {
            int y = o[j];
            if (done >> y & 1)
                continue;
            if (a[x] == a[y] || (a[x] | 1u << x) == (a[y] | 1u << y)) {
                ord[k++] = y;
                done |= 1u << y;
            }
        }
    }
}
struct FG {
    int n, ord[X];
    u32 a[X], back[X];
    int deg[X];
};
static FG prep(const u32 *a, int n) {
    FG g;
    memset(&g, 0, sizeof g);
    g.n = n;
    for (int i = 0; i < n; i++) {
        g.a[i] = a[i];
        g.deg[i] = __builtin_popcount(a[i]);
    }
    u32 done = 0;
    for (int k = 0; k < n; k++) {
        int b = -1, bs = -1;
        for (int i = 0; i < n; i++)
            if (!(done >> i & 1)) {
                int s = __builtin_popcount(g.a[i] & done) * 100 + g.deg[i];
                if (s > bs)
                    bs = s, b = i;
            }
        g.ord[k] = b;
        g.back[k] = g.a[b] & done;
        done |= 1u << b;
    }
    return g;
}
// all C4-free graphs with n vertices and e edges up to isomorphism (delete a vertex of minimum degree)
static const vector<Key> &c4free(int n, int e) {
    static map<pair<int, int>, vector<Key>> memo;
    auto it = memo.find({n, e});
    if (it != memo.end())
        return it->second;
    vector<Key> r;
    unordered_set<Key, KH> seen;
    if (n == 1) {
        if (e == 0) {
            Key k;
            k.k.fill(0);
            r.push_back(k);
        }
    } else if (e >= 0 && e <= EXK[n])
        for (int d = 0; d <= 2 * e / n; d++) {
            const vector<Key> &P = c4free(n - 1, e - d);
            for (auto &p : P) {
                u32 conf[X];
                for (int i = 0; i < n - 1; i++) {
                    conf[i] = 0;
                    for (u32 q = p.k[i]; q; q &= q - 1)
                        conf[i] |= p.k[__builtin_ctz(q)];
                    conf[i] &= ~(1u << i);
                }
                for (u32 S = 0; S < (1u << (n - 1)); S++)
                    if (__builtin_popcount(S) == d) {
                        bool ok = true;
                        for (u32 q = S; q && ok; q &= q - 1)
                            if (conf[__builtin_ctz(q)] & S)
                                ok = false;
                        if (!ok)
                            continue;
                        u32 b[X] = {0};
                        for (int i = 0; i < n - 1; i++)
                            b[i] = p.k[i] | ((S >> i & 1) << (n - 1));
                        b[n - 1] = S;
                        Key k;
                        canon(b, n, k.k.data());
                        if (seen.insert(k).second)
                            r.push_back(k);
                    }
            }
        }
    return memo[{n, e}] = r;
}
static const vector<FG> &extremal(int n, int e) {
    static map<pair<int, int>, vector<FG>> memo;
    auto it = memo.find({n, e});
    if (it != memo.end())
        return it->second;
    vector<FG> r;
    for (auto &k : c4free(n, e))
        r.push_back(prep(k.k.data(), n));
    return memo[{n, e}] = r;
}
struct Emb {
    const FG *F;
    const u32 *b;
    int img[X];
    u32 dg[X + 1];
    bool go(int k, u32 fr) {
        if (k == F->n)
            return true;
        int x = F->ord[k];
        u32 c = fr & dg[F->deg[x]];
        for (u32 s = F->back[k]; s; s &= s - 1)
            c &= b[img[__builtin_ctz(s)]];
        for (; c; c &= c - 1) {
            int w = __builtin_ctz(c);
            img[x] = w;
            if (go(k + 1, fr & ~(1u << w)))
                return true;
        }
        return false;
    }
    bool run(const FG &f, const u32 *B, int n) {
        if (n < 1 || n > X || f.n != n)
            std::abort();
        F = &f;
        b = B;
        for (int d = 0; d <= n; d++) {
            dg[d] = 0;
            for (int i = 0; i < n; i++)
                if (__builtin_popcount(B[i]) >= d)
                    dg[d] |= 1u << i;
        }
        return go(0, (1u << n) - 1);
    }
};
static vector<FG> EXF[13];                // extremal C4-free graphs for n=10,11,12
static int exBlock(const u32 *a, int n) { // exact, memoized on the isomorphism class
    static unordered_map<Key, int, KH> memo;
    Key k;
    canon(a, n, k.k.data());
    k.k[X - 1] = n;
    int r = -1;
#pragma omp critical(blk)
    {
        auto it = memo.find(k);
        if (it != memo.end())
            r = it->second;
    }
    if (r >= 0)
        return r;
    int u = EXK[n];
    if (n >= 10 && n <= 12) {
        Emb em;
        bool f = false;
        for (auto &F : EXF[n])
            if (em.run(F, a, n)) {
                f = true;
                break;
            }
        if (f)
            r = u;
        else
            u--;
    }
    if (r < 0) {
        int ord[X];
        order(a, n, ord);
        Sol s;
        s.N = n;
        for (int i = 0; i < n; i++) {
            s.adj[i] = 0;
            for (int j = 0; j < n; j++)
                if (a[ord[i]] >> ord[j] & 1)
                    s.adj[i] |= 1u << j;
        }
        s.doll(0, u);
        r = s.R[0];
    }
#pragma omp critical(blk)
    memo[k] = r;
    return r;
}
// sum of ex over the blocks (a C4 lies in one block); -1 if G is a single block on all its vertices
struct Blk {
    int n, t, tot;
    const u32 *a;
    int num[X], low[X];
    vector<pair<int, int>> st;
    bool single;
    void close(int v, int w) {
        u32 V = 0;
        vector<pair<int, int>> E;
        while (1) {
            auto e = st.back();
            st.pop_back();
            E.push_back(e);
            V |= 1u << e.first | 1u << e.second;
            if (e.first == v && e.second == w)
                break;
        }
        int c = __builtin_popcount(V);
        if (c == n) {
            single = true;
            return;
        }
        if (c == 2) {
            tot++;
            return;
        }
        int id[X], q = 0;
        for (int i = 0; i < n; i++)
            if (V >> i & 1)
                id[i] = q++;
        u32 b[X] = {0};
        for (auto &e : E) {
            b[id[e.first]] |= 1u << id[e.second];
            b[id[e.second]] |= 1u << id[e.first];
        }
        tot += exBlock(b, c);
    }
    void dfs(int v, int p) {
        num[v] = low[v] = ++t;
        for (u32 s = a[v]; s; s &= s - 1) {
            int w = __builtin_ctz(s);
            if (w == p)
                continue;
            if (!num[w]) {
                st.push_back({v, w});
                dfs(w, v);
                low[v] = min(low[v], low[w]);
                if (low[w] >= num[v])
                    close(v, w);
            } else if (num[w] < num[v]) {
                st.push_back({v, w});
                low[v] = min(low[v], num[w]);
            }
        }
    }
    int run(const u32 *A, int N) {
        n = N;
        a = A;
        t = tot = 0;
        single = false;
        memset(num, 0, sizeof num);
        st.clear();
        for (int i = 0; i < n; i++)
            if (!num[i])
                dfs(i, -1);
        return single ? -1 : tot;
    }
};
struct Kill {
    int need;
    u32 conf[X];
};
static bool mis(const u32 *conf, u32 S, int need) {
    if (need <= 0)
        return true;
    if (__builtin_popcount(S) < need)
        return false;
    int v = __builtin_ctz(S);
    if (mis(conf, S & ~(1u << v) & ~conf[v], need - 1))
        return true;
    if (!(conf[v] & S))
        return false;
    return mis(conf, S & ~(1u << v), need);
}
static Kill mk(const u32 *F, int n, int T) {
    Kill k{};
    int e = 0;
    for (int i = 0; i < n; i++) {
        k.conf[i] = 0;
        for (u32 s = F[i]; s; s &= s - 1)
            k.conf[i] |= F[__builtin_ctz(s)];
        k.conf[i] &= ~(1u << i);
        e += __builtin_popcount(F[i]);
    }
    k.need = T + 1 - e / 2;
    return k;
}
array<int, X> M{};
map<pair<int, int>, vector<Gr>> L;
static int N0, N1, TT, MM, DM = 0;
static int cap[X + 2][32][X + 2];
// Allow all edge counts on X vertices, including the complete graph.
static signed char fm[X + 2][32][maxEdges + 1][X + 2];
using Clock = chrono::steady_clock;
struct Budget {
    optional<double> seconds;
    Clock::time_point start = Clock::now();
    bool expired() const {
        return seconds && chrono::duration<double>(Clock::now() - start).count() >= *seconds;
    }
};
// can a graph (n vertices, bound T, m edges, min degree d) still grow, adding min-degree vertices, to a target?
static bool feas(int n, int T, int m, int d) {
    if (n > N1 || T > TT || m > n * (n - 1) / 2 || d >= n)
        return false;
    if (2 * m < n * d)
        return false;
    if (T == TT && n >= N0 && m >= MM && d >= DM)
        return true;
    if (m > cap[n][T][d])
        return false;
    if (n == N1)
        return false;
    signed char &r = fm[n][T][m][d];
    if (r)
        return r == 1;
    bool ok = feas(n + 1, T, m, 0);
    for (int e = 1; e <= min(n, d + 1) && !ok; e++)
        ok = feas(n + 1, T + 1, m + e, e);
    r = ok ? 1 : 2;
    return ok;
}
static bool build(int n, int T, const Budget &budget) {
    auto &out = L[{n, T}];
    if (n == 1) {
        out.push_back(Gr{});
        return true;
    }
    auto p0 = L.find({n - 1, T});
    if (p0 != L.end())
        for (auto &g : p0->second)
            if (feas(n, T, g.m, 0)) {
                Gr h = g;
                canon(g.a.data(), n, h.a.data());
                out.push_back(h);
            }
    auto p1 = L.find({n - 1, T - 1});
    if (p1 == L.end() || p1->second.empty())
        return true;
    const auto &P = p1->second;
    constexpr int SH = 256;
    array<unordered_set<Key, KH>, SH> seen;
    array<mutex, SH> locks;
    atomic<bool> aborted{false};
    // feas() writes to fm. Compute each row once on the calling thread
    // before workers look up the allowed degrees for a parent edge count.
    const auto allowed = [&] {
        array<u32, maxEdges + 1> rows{};
        array<bool, maxEdges + 1> ready{};
        for (const auto &parent : P) {
            int m = parent.m;
            if (ready[m])
                continue;
            ready[m] = true;
            for (int d = 1; d < n; d++)
                if (feas(n, T, m + d, d))
                    rows[m] |= 1u << d;
        }
        return rows;
    }();
    int N = n - 1;
    vector<FG> FL;
    if ((n >= 10 && n <= 12 && T + 1 == EXK[n]) || (n == 12 && T + 1 == EXK[n] - 1))
        FL = extremal(n, T + 1);
#pragma omp parallel
    {
        vector<Gr> loc;
        mt19937 rng(12345 + omp_get_thread_num());
#pragma omp for schedule(dynamic, 1)
        for (ptrdiff_t index = 0; index < static_cast<ptrdiff_t>(P.size()); ++index) {
            const size_t pi = static_cast<size_t>(index);
            if (aborted.load(memory_order_relaxed))
                continue;
            if (budget.expired()) {
                aborted.store(true, memory_order_relaxed);
                continue;
            }
            // Relabel by increasing degree so that the dense suffix comes last.
            u32 a[X] = {0};
            {
                int ord[X];
                const Gr &g = P[pi];
                order(g.a.data(), N, ord);
                for (int i = 0; i < N; i++)
                    for (int j = 0; j < N; j++)
                        if (g.a[ord[i]] >> ord[j] & 1)
                            a[i] |= 1u << j;
            }
            int mH = P[pi].m;
            int mind = 99;
            for (int i = 0; i < N; i++)
                mind = min(mind, __builtin_popcount(a[i]));
            int dlo = 1, dhi = min(N, mind + 1);
            if (dlo > dhi)
                continue;
            Sol s;
            bool ready = false;
            vector<Kill> K;
            vector<pair<int, int>> E;
            for (int i = 0; i < N; i++)
                for (int j = i + 1; j < N; j++)
                    if (a[i] >> j & 1)
                        E.push_back({i, j});
            for (int r = 0; r < 40; r++) {
                shuffle(E.begin(), E.end(), rng);
                u32 F[X] = {0};
                for (auto &e : E) {
                    int x = e.first, y = e.second;
                    bool ok = true;
                    for (u32 q = F[x]; q && ok; q &= q - 1)
                        if (F[__builtin_ctz(q)] & F[y])
                            ok = false;
                    if (ok) {
                        F[x] |= 1u << y;
                        F[y] |= 1u << x;
                    }
                }
                K.push_back(mk(F, N, T));
            }
            sort(K.begin(), K.end(), [](const Kill &x, const Kill &y) { return x.need < y.need; });
            for (int d = dlo; d <= dhi; d++) {
                if (!(allowed[mH] & (1u << d)))
                    continue;
                u32 low = 0;
                for (int i = 0; i < N; i++)
                    if (__builtin_popcount(a[i]) < d)
                        low |= 1u << i; // these must be in S
                for (u32 S = (1u << d) - 1; S < (1u << N);) {
                    u32 cS = S;
                    {
                        u32 c = 1u << __builtin_ctz(S), r = S + c;
                        S = (((r ^ S) >> 2) / c) | r;
                    }
                    if (low & ~cS)
                        continue;
                    bool bad = false;
                    for (size_t k = 0; k < K.size(); k++)
                        if (mis(K[k].conf, cS, K[k].need)) {
                            bad = true;
                            if (k > 3)
                                swap(K[k], K[k / 2]);
                            break;
                        }
                    if (bad)
                        continue;
                    u32 b[X] = {0};
                    for (int i = 0; i < N; i++)
                        b[i] = a[i] | ((cS >> i & 1) << N);
                    b[N] = cS;
                    Key key;
                    canon(b, n, key.k.data());
                    size_t h = KH()(key) >> 56;
                    bool nw;
                    {
                        lock_guard<mutex> guard(locks[h]);
                        nw = seen[h].insert(key).second;
                    }
                    if (!nw)
                        continue;
                    {
                        Blk B;
                        int e = B.run(b, n);
                        if (e >= 0) {
                            if (e <= T) {
                                loc.push_back({key.k, mH + d});
                            }
                            continue;
                        }
                    }
                    if (!FL.empty()) {
                        Emb em;
                        bool f = false;
                        for (auto &F : FL)
                            if (em.run(F, b, n)) {
                                f = true;
                                u32 I[X] = {0};
                                for (int x = 0; x < n; x++)
                                    for (int y = 0; y < n; y++)
                                        if (F.a[x] >> y & 1 && em.img[x] != N && em.img[y] != N)
                                            I[em.img[x]] |= 1u << em.img[y];
                                K.push_back(mk(I, N, T));
                                if (K.size() > 4)
                                    swap(K.back(), K[K.size() / 4]);
                                break;
                            }
                        if (f)
                            continue;
                        loc.push_back({key.k, mH + d});
                        continue;
                    }
                    if (!ready) {
                        ready = true;
                        s.N = n;
                        s.adj[0] = 0;
                        for (int i = 0; i < N; i++)
                            s.adj[i + 1] = a[i] << 1;
                        s.doll(2, T - 1);
                        s.R[1] = min(min(T - 1, EXK[N]), s.R[2] + __builtin_popcount(s.adj[1]));
                    }
                    s.adj[0] = cS << 1;
                    for (int i = 0; i < N; i++)
                        s.adj[i + 1] = (a[i] << 1) | (cS >> i & 1);
                    memset(s.ch, 0, sizeof s.ch);
                    s.K0 = 0;
                    s.twins();
                    s.best = T;
                    s.goal = T + 1;
                    s.R[0] = 99;
                    bool f = T + 1 <= EXK[n] && s.pick(0, cS << 1, 0);
                    if (f) {
                        u32 F[X];
                        for (int i = 0; i < N; i++)
                            F[i] = s.ch[i + 1] >> 1;
                        K.push_back(mk(F, N, T));
                        if (K.size() > 4)
                            swap(K.back(), K[K.size() / 4]);
                        continue;
                    }
                    loc.push_back({key.k, mH + d});
                }
            }
        }
#pragma omp critical
        {
            out.insert(out.end(), loc.begin(), loc.end());
        }
    }
    return !aborted.load();
}

static double TS;
static void props() { // caps from vertex deletion
    for (int n = 2; n <= X; n++)
        for (int T = 0; T < 32; T++)
            for (int d = 0; d < n; d++) {
                int c = -1;
                if (d == 0) {
                    for (int e = 0; e < n - 1; e++)
                        c = max(c, (int)cap[n - 1][T][e]);
                } else if (T >= 1)
                    for (int e = d - 1; e < n - 1; e++)
                        if (cap[n - 1][T - 1][e] >= 0)
                            c = max(c, cap[n - 1][T - 1][e] + d);
                if (2 * c < n * d)
                    c = -1;
                if (c < cap[n][T][d])
                    cap[n][T][d] = c;
            }
}
static bool run(int n0, int n1, int T, int m, optional<double> seconds, vector<Gr> &res) {
    N0 = n0;
    N1 = n1;
    TT = T;
    MM = m;
    memset(fm, 0, sizeof fm);
    L.clear();
    res.clear();
    const Budget budget{seconds};
    for (int n = 1; n <= n1; n++)
        for (int t = 0; t <= T; t++) {
            bool any = false;
            for (int d = 0; d < n && !any; d++)
                for (int q = n * d / 2; q <= n * (n - 1) / 2 && !any; q++)
                    any = feas(n, t, q, d);
            if (!any)
                continue;
            if (budget.expired() || !build(n, t, budget)) {
                res.clear();
                return false;
            }
            if (!seconds && T >= 17)
                fprintf(stderr, "   n=%d T=%d: %zu %.1fs\n", n, t, L[{n, t}].size(),
                        omp_get_wtime() - TS);
            if (t == T && n >= n0)
                for (auto &g : L[{n, t}])
                    if (g.m >= m)
                        res.push_back(g);
        }
    return true;
}
static bool parseLimit(string_view text, int &value) {
    if (text.empty())
        return false;
    auto last = text.data() + text.size();
    auto result = from_chars(text.data(), last, value);
    return result.ec == errc{} && result.ptr == last;
}

// Some macOS versions of libc++ do not provide floating-point from_chars.
static bool parseSeconds(const char *arg, double &value) {
    string_view text(arg);
    if (text.empty() || text.find_first_not_of("0123456789.eE+-") != string_view::npos)
        return false;
    char *end = nullptr;
    errno = 0;
    value = strtod(arg, &end);
    return errno == 0 && end == arg + text.size() && isfinite(value) && value >= 0;
}

int main(int argc, char **argv) {
    int Tmax = 21;
    double bud = 1;
    if (argc > 3 || (argc >= 2 && !parseLimit(argv[1], Tmax)) || Tmax < 1 || Tmax >= X ||
        (argc == 3 && !parseSeconds(argv[2], bud))) {
        fprintf(stderr, "Usage: 403993_01 [Tmax: 1..25] [sec: finite, nonnegative]\n");
        return EXIT_FAILURE;
    }
    nauty_check(WORDSIZE, 1, X, NAUTYVERSIONID);
    for (int n = 10; n <= 12; n++)
        EXF[n] = extremal(n, EXK[n]);
    const double t0 = omp_get_wtime();
    TS = t0;
    for (int n = 1; n <= X; n++)
        for (int T = 0; T < 32; T++)
            for (int d = 0; d <= X; d++)
                cap[n][T][d] = d < n ? n * (n - 1) / 2 : -1;
    for (int d = 0; d <= X; d++)
        cap[1][0][d] = d ? -1 : 0;
    M[0] = 0;
    vector<Gr> res;
    for (int T = 1; T <= Tmax; T++) {
        int lb = T == 1 ? 1 : 0;
        for (int i = 1; i < T; i++)
            lb = max(lb, M[i] + M[T - i]);
        for (int k = 2; k <= 13; k++)
            if (EXK[k] <= T)
                lb = max(lb, k * (k - 1) / 2);
        for (int t = 0; t < T; t++)
            for (int n = 1; n <= X; n++)
                for (int d = 0; d < n; d++)
                    cap[n][t][d] = min((int)cap[n][t][d], M[t]);
        props();
        int top = min(T + 1, X), target = lb + 1;
        for (int n = 7; bud > 0 && n < top; n++)
            for (int t = n - 1; t < T; t++) { // tighten caps on intermediate states
                if (t >= EXK[n])
                    continue; // K_n itself is allowed
                int floor_ = 999, mx = -1;
                auto scan = [&]() {
                    N0 = 2;
                    N1 = top;
                    TT = T;
                    MM = target;
                    DM = target - M[T - 1];
                    memset(fm, 0, sizeof fm);
                    floor_ = 999;
                    mx = -1;
                    for (int d = 0; d < n; d++)
                        for (int q = n * d / 2; q <= n * (n - 1) / 2; q++)
                            if (feas(n, t, q, d)) {
                                floor_ = min(floor_, q);
                                mx = max(mx, q);
                            }
                };
                static map<pair<int, int>, int> doneTo;
                while (1) {
                    scan();
                    if (mx < 0)
                        break;
                    auto it = doneTo.find({n, t});
                    int tm = mx;
                    if (it != doneTo.end())
                        tm = min(tm, it->second - 1);
                    if (tm < floor_)
                        break;
                    DM = 0;
                    if (!run(n, n, t, tm, bud, res))
                        break;
                    int best[X + 2];
                    for (int d = 0; d < n; d++)
                        best[d] = tm - 1;
                    for (auto &g : res) {
                        int md = 99;
                        for (int i = 0; i < n; i++)
                            md = min(md, __builtin_popcount(g.a[i]));
                        best[md] = max((int)best[md], (int)g.m);
                    }
                    for (int d = 0; d < n; d++)
                        cap[n][t][d] = min(cap[n][t][d], best[d]);
                    doneTo[{n, t}] = tm;
                    props();
                }
            }
        // Any non-isolated vertex of a qualifying host has degree >= DM:
        // its deletion leaves at most M[T-1] edges. A connected host suffices.
        DM = target - M[T - 1];
        if (!run(2, top, T, target, nullopt, res)) {
            fprintf(stderr, "Incomplete search at T=%d. No value certified for this step.\n", T);
            return EXIT_FAILURE;
        }
        M[T] = lb;
        for (auto &g : res)
            M[T] = max(M[T], (int)g.m);
        fprintf(stderr, "M(%d)=%d %.1fs\n", T, M[T], omp_get_wtime() - t0);
        for (int n = M[T - 1] + 1; n <= M[T]; n++)
            if (printf("%d %d\n", n, T) < 0)
                return EXIT_FAILURE;
        if (fflush(stdout) || ferror(stdout))
            return EXIT_FAILURE;
    }
    if (printf("%d %d\n", M[Tmax] + 1, Tmax + 1) < 0 || fflush(stdout) || ferror(stdout))
        return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
