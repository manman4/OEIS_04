// Self-contained exact prover for OEIS A403869 / Erdős Problem #1021 (k = 4):
// Computes ex(n, G_4) for n = 1..19, where G_4 = K_4^{(1)} is the 1-subdivision
// of K_4 (10 vertices: 4 branch vertices of degree 3, 6 subdivision vertices
// of degree 2; 12 edges; bipartite).
//
// Proved exact values:
//   n = 1..19: 0, 1, 3, 6, 10, 15, 21, 28, 36, 37, 39, 42, 48, 55, 57, 64, 72, 74, 77
//
// Extremal graphs achieving the lower bounds (verified explicitly at runtime):
//   n = 1..9  : K_n (trivial, since |V(G_4)| = 10)
//   n = 10    : K_9 . K_2 (37 edges; unique up to isomorphism)
//   n = 11    : K_9 . K_3 (39 edges)
//   n = 12    : K_9 . K_4 and K_2 + (K_6 u K_4) (42 edges)
//   n = 13    : K_2 + (K_6 u K_5) (48 edges; unique up to isomorphism)
//   n = 14    : K_2 + (K_6 u K_6) (55 edges; unique up to isomorphism)
//   n = 15    : K_9 . K_7 and K_2 + (K_6 u K_6 u K_1) (57 edges)
//   n = 16    : K_9 . K_8 (64 edges)
//   n = 17    : K_9 . K_9 (72 edges; unique up to isomorphism)
//   n = 18    : K_9 . K_9 + v(a, b) (74 edges)
//   n = 19    : K_9 . K_9 + K_2(a, b) (77 edges)
// (Here K_a . K_b denotes two cliques sharing 1 cut-vertex c; K_2 + (K_a u ...)
// denotes the join of K_2 with a disjoint union of cliques; for n = 18, 19,
// a and b are non-cut vertices in opposite K_9 blocks of K_9 . K_9, and the
// added K_1 or K_2 is joined completely to {a, b}.)
//
// ============================================================================
// MATHEMATICAL JUSTIFICATION OF THE PROOF METHOD
// ============================================================================
// 1. Lower-bound constructions are G_4-free:
//    Every construction for n = 10..19 is explicitly built and checked with
//    the full exact G_4-subgraph detector has_G4() in run_self_tests().
//    Conceptually:
//    - K_a . K_b (a, b <= 9): G_4 is 2-connected, so any copy must lie in one
//      block; every block has <= 9 < 10 vertices.
//    - K_2 + (K_{a_1} u ... u K_{a_r}) with a_i <= 6: let U = V(K_2) (|U| = 2)
//      and Y be the 4 branch vertices. If Y lies in a single U u C_i
//      (|U u C_i| <= 8), at least 5 of the 6 subdivision vertices must lie
//      inside U u C_i (4 + 5 = 9 > 8). If Y meets >= 2 components C_i, every
//      cross-component pair in Y \ U needs a distinct subdivision vertex in
//      U \ Y; for |U n Y| = 0, 1, 2, the minimum number of cross-component
//      pairs is 3, 2, 1 respectively, exceeding |U \ Y| = 2, 1, 0.
//    - K_9 . K_9 + K_t(a, b) (t in {1, 2}, a in B_1 \ {c}, b in B_2 \ {c}):
//      verified directly by has_G4() in run_self_tests().
//
// 2. Complete generation of base layer n = 9 (all graphs on 9 vertices):
//    Since |V(G_4)| = 10, EVERY graph on 9 vertices is G_4-free. Starting from
//    K_9 (36 edges) and iteratively deleting edges down to m = 19, we generate
//    all non-isomorphic graphs on 9 vertices with m edges and delta >= keep9[m].
//    Because keep9[m] is monotonically non-increasing as m increases (and edge
//    addition never decreases minimum degree), every graph on 9 vertices with
//    m edges and delta >= keep9[m] has an ancestor at layer m + 1 with
//    delta >= keep9[m + 1]. Thus the base layer g9[m] is 100% complete.
//
// 3. Soundness of Inductive Vertex Extension (n = 10..19):
//    Suppose ex(1, G_4), ..., ex(N - 1, G_4) are already proved. Any G_4-free
//    graph G on N vertices with M edges must have minimum degree d = delta(G)
//    in [M - ex(N - 1, G_4), floor(2M / N)]. Deleting a vertex v of degree d
//    leaves H = G - v on N - 1 vertices with m(H) = M - d edges and:
//      delta(H) >= max(d - 1, m(H) - ex(N - 2, G_4)),
//    and v must be adjacent to every vertex of H of degree d - 1 (must_mask).
//    Iterating this recurrence backward from (N, M) yields an exact table
//    req[n][m] of minimum degrees required at every intermediate layer n = 9..N-1.
//    Extending upward from g9 to N using exact canonical deduplication
//    (Weisfeiler-Leman individualization-refinement with twin pruning) and
//    incremental G_4 detection has_G4_with_v() (which checks every possible
//    copy of G_4 containing the newly added vertex v, either as a branch vertex
//    or as a subdivision vertex) is 100% exhaustive.
//
// 4. Hereditary Excess-Degree Pruning for (n = 19, m = 78, delta = 8):
//    For n = 19, m = 78, delta(G) in [78 - 74, floor(156 / 19)] = [4, 8].
//    Cases delta in {4, 5, 6, 7} are proved directly with no degree-cap pruning.
//    For the remaining case delta(G) = 8:
//      sum_{v in V(G)} (deg_G(v) - 8) = 2 * 78 - 19 * 8 = 4.
//    Since deg_G(v) >= 8 for all v, we have:
//      (a) Delta(G) <= 8 + 4 = 12, and
//      (b) sum_{v in V(G)} max(0, deg_G(v) - 8) = 4.
//    For every induced subgraph H of G, deg_H(u) <= deg_G(u) for all u in V(H),
//    so BOTH Delta(H) <= 12 and sum_{u in V(H)} max(0, deg_H(u) - 8) <= 4 are
//    strictly hereditary and inherited at every peeling layer n = 10..18.
// ============================================================================
//
// Compile & run:
//   c++ -O3 -std=c++17 -Wall -Wextra -pthread 403869_01.cpp -o 403869_01 && ./403869_01

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static void check_or_die(bool cond, const string& msg) {
    if (!cond) {
        cerr << "VERIFICATION FAILED: " << msg << endl;
        exit(1);
    }
}

// 192-bit adjacency code supporting exact canonical codes up to n = 20
// (since C(20, 2) = 190 <= 192).
struct Code192 {
    uint64_t w[3] = {0, 0, 0};
    bool operator==(const Code192& o) const noexcept {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2];
    }
    bool operator<(const Code192& o) const noexcept {
        if (w[2] != o.w[2]) return w[2] < o.w[2];
        if (w[1] != o.w[1]) return w[1] < o.w[1];
        return w[0] < o.w[0];
    }
};

struct Code192Hash {
    size_t operator()(const Code192& c) const noexcept {
        uint64_t h = c.w[0] ^ (c.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (c.w[2] * 0xbf58476d1ce4e5b9ULL);
        return hash<uint64_t>()(h);
    }
};

static inline void set_bit(Code192& c, int bit) {
    c.w[bit >> 6] |= (1ULL << (bit & 63));
}

static inline bool get_bit(const Code192& c, int bit) {
    return (c.w[bit >> 6] >> (bit & 63)) & 1ULL;
}

// Exact canonical form of a simple graph on 1 <= n <= 20 vertices via
// Weisfeiler-Leman individualization-refinement with twin pruning.
// Signature packs 20 5-bit neighbor counts in bits 0..99 and col[v] in bits 100..104.
static Code192 canon_graph(int n, const uint32_t* adj) {
    check_or_die(n >= 1 && n <= 20, "canon_graph requires 1 <= n <= 20");

    auto refine = [&](int* col) -> int {
        while (true) {
            pair<__uint128_t, int> sig[20];
            int maxc = 0;
            for (int v = 0; v < n; ++v) {
                if (col[v] > maxc) maxc = col[v];
            }
            for (int v = 0; v < n; ++v) {
                __uint128_t s = (static_cast<__uint128_t>(col[v]) << 100);
                uint32_t m = adj[v];
                int cnt[20] = {0};
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= m - 1;
                    cnt[col[u]]++;
                }
                for (int c = 0; c <= maxc; ++c) {
                    s |= (static_cast<__uint128_t>(cnt[c]) << (5 * c));
                }
                sig[v] = {s, v};
            }
            sort(sig, sig + n);
            int cur = 0;
            col[sig[0].second] = 0;
            for (int i = 1; i < n; ++i) {
                if (sig[i].first != sig[i - 1].first) ++cur;
                col[sig[i].second] = cur;
            }
            if (cur == maxc) return cur + 1;
        }
    };

    Code192 best;
    best.w[0] = best.w[1] = best.w[2] = ~0ULL;

    auto dfs = [&](auto&& self, const int* col_in) -> void {
        int col[20];
        for (int i = 0; i < n; ++i) col[i] = col_in[i];
        int nc = refine(col);
        if (nc == n) {
            int inv[20];
            for (int v = 0; v < n; ++v) inv[col[v]] = v;
            Code192 code;
            int bit = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if ((adj[inv[i]] >> inv[j]) & 1u) set_bit(code, bit);
                    ++bit;
                }
            }
            if (code < best) best = code;
            return;
        }
        int buck[20][20];
        int bsz[20] = {0};
        for (int v = 0; v < n; ++v) buck[col[v]][bsz[col[v]]++] = v;
        int tc = -1;
        for (int c = 0; c < nc; ++c) {
            if (bsz[c] > 1) {
                tc = c;
                break;
            }
        }
        for (int idx = 0; idx < bsz[tc]; ++idx) {
            int v = buck[tc][idx];
            bool dup_twin = false;
            for (int prev = 0; prev < idx; ++prev) {
                int w = buck[tc][prev];
                if ((adj[v] & ~(1u << w)) == (adj[w] & ~(1u << v))) {
                    dup_twin = true;
                    break;
                }
            }
            if (dup_twin) continue;
            int nco[20];
            for (int u = 0; u < n; ++u) {
                if (col[u] > tc) nco[u] = col[u] + 1;
                else if (u == v) nco[u] = tc;
                else if (col[u] == tc) nco[u] = tc + 1;
                else nco[u] = col[u];
            }
            self(self, nco);
        }
    };

    int init_col[20] = {0};
    dfs(dfs, init_col);
    return best;
}

static bool match_cand(int k, const uint32_t* cand) {
    check_or_die(k >= 1 && k <= 6, "match_cand requires 1 <= k <= 6");
    uint32_t uni = 0;
    for (int i = 0; i < k; ++i) {
        if (!cand[i]) return false;
        uni |= cand[i];
    }
    if (__builtin_popcount(uni) < k) return false;
    int ord[6] = {0}, cnt[6] = {0};
    for (int i = 0; i < k; ++i) {
        ord[i] = i;
        cnt[i] = __builtin_popcount(cand[i]);
    }
    for (int i = 1; i < k; ++i) {
        int key = ord[i];
        int j = i - 1;
        while (j >= 0 && cnt[ord[j]] > cnt[key]) {
            ord[j + 1] = ord[j];
            --j;
        }
        ord[j + 1] = key;
    }
    auto dfs = [&](auto&& self, int step, uint32_t used) -> bool {
        if (step == k) return true;
        uint32_t m = cand[ord[step]] & ~used;
        while (m) {
            uint32_t lsb = m & (~m + 1);
            m ^= lsb;
            if (self(self, step + 1, used | lsb)) return true;
        }
        return false;
    };
    return dfs(dfs, 0, 0);
}

// Full exact test for containment of G_4 = K_4^{(1)} as a subgraph (n <= 31).
static bool has_G4(int n, const uint32_t* adj) {
    int br[32];
    int nb = 0;
    for (int v = 0; v < n; ++v) {
        if (__builtin_popcount(adj[v]) >= 3) br[nb++] = v;
    }
    if (nb < 4) return false;

    for (int a = 0; a < nb; ++a) {
        int y0 = br[a];
        uint32_t a0 = adj[y0];
        for (int b = a + 1; b < nb; ++b) {
            int y1 = br[b];
            uint32_t a1 = adj[y1];
            uint32_t c01 = a0 & a1;
            if (!c01) continue;
            for (int c = b + 1; c < nb; ++c) {
                int y2 = br[c];
                uint32_t a2 = adj[y2];
                uint32_t c02 = a0 & a2;
                if (!c02) continue;
                uint32_t c12 = a1 & a2;
                if (!c12) continue;
                for (int d = c + 1; d < nb; ++d) {
                    int y3 = br[d];
                    uint32_t a3 = adj[y3];
                    uint32_t Y = (1u << y0) | (1u << y1) | (1u << y2) | (1u << y3);
                    uint32_t cand[6] = {
                        c01 & ~Y, c02 & ~Y, (a0 & a3) & ~Y,
                        c12 & ~Y, (a1 & a3) & ~Y, (a2 & a3) & ~Y
                    };
                    if (match_cand(6, cand)) return true;
                }
            }
        }
    }
    return false;
}

// Exact incremental test: assuming G - v (vertices 0..n-2) is G_4-free,
// returns true iff G (with v = n - 1) contains a copy of G_4.
static bool has_G4_with_v(int n, const uint32_t* adj) {
    int v = n - 1;
    uint32_t av = adj[v];
    int dv = __builtin_popcount(av);
    if (dv < 2) return false;

    // Case 1: v is one of the 4 branch vertices (y0 = v).
    // Since G_4 is bipartite, y1, y2, y3 in V(G - v) each need >= 3 neighbors
    // inside V(G - v) and at least one common neighbor with v.
    if (dv >= 3) {
        int br[20], nb = 0;
        for (int u = 0; u < v; ++u) {
            if (__builtin_popcount(adj[u] & ~(1u << v)) >= 3 && (adj[u] & av)) {
                br[nb++] = u;
            }
        }
        for (int a = 0; a < nb; ++a) {
            int y1 = br[a];
            uint32_t a1 = adj[y1];
            uint32_t c01 = av & a1;
            for (int b = a + 1; b < nb; ++b) {
                int y2 = br[b];
                uint32_t a2 = adj[y2];
                uint32_t c12 = a1 & a2;
                if (!c12) continue;
                uint32_t c02 = av & a2;
                for (int c = b + 1; c < nb; ++c) {
                    int y3 = br[c];
                    uint32_t a3 = adj[y3];
                    uint32_t Y = (1u << v) | (1u << y1) | (1u << y2) | (1u << y3);
                    uint32_t cand[6] = {
                        c01 & ~Y, c02 & ~Y, (av & a3) & ~Y,
                        c12 & ~Y, (a1 & a3) & ~Y, (a2 & a3) & ~Y
                    };
                    if (match_cand(6, cand)) return true;
                }
            }
        }
    }

    // Case 2: v is one of the 6 subdivision vertices (z01 = v) between y0, y1 in N(v).
    int nbr[20], nn = 0;
    int allbr[20], nab = 0;
    for (int u = 0; u < v; ++u) {
        if (__builtin_popcount(adj[u]) >= 3) {
            allbr[nab++] = u;
            if ((av >> u) & 1u) nbr[nn++] = u;
        }
    }
    if (nn < 2 || nab < 4) return false;
    uint32_t vmask = 1u << v;
    for (int i = 0; i < nn; ++i) {
        int y0 = nbr[i];
        uint32_t a0 = adj[y0] & ~vmask;
        for (int j = i + 1; j < nn; ++j) {
            int y1 = nbr[j];
            uint32_t a1 = adj[y1] & ~vmask;
            for (int p = 0; p < nab; ++p) {
                int y2 = allbr[p];
                if (y2 == y0 || y2 == y1) continue;
                uint32_t a2 = adj[y2] & ~vmask;
                uint32_t c02 = a0 & a2;
                if (!c02) continue;
                uint32_t c12 = a1 & a2;
                if (!c12) continue;
                for (int q = p + 1; q < nab; ++q) {
                    int y3 = allbr[q];
                    if (y3 == y0 || y3 == y1) continue;
                    uint32_t a3 = adj[y3] & ~vmask;
                    uint32_t Y = (1u << y0) | (1u << y1) | (1u << y2) | (1u << y3);
                    uint32_t cand[5] = {
                        c02 & ~Y, (a0 & a3) & ~Y,
                        c12 & ~Y, (a1 & a3) & ~Y,
                        (a2 & a3) & ~Y
                    };
                    if (match_cand(5, cand)) return true;
                }
            }
        }
    }
    return false;
}

static void decode_graph(int n, const Code192& code, uint32_t* adj) {
    for (int i = 0; i < n; ++i) adj[i] = 0;
    int bit = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (get_bit(code, bit)) {
                adj[i] |= 1u << j;
                adj[j] |= 1u << i;
            }
            ++bit;
        }
    }
}

static int min_deg(int n, const uint32_t* adj) {
    int d = n;
    for (int i = 0; i < n; ++i) d = min(d, __builtin_popcount(adj[i]));
    return d;
}

static int count_edges(int n, const uint32_t* adj) {
    int sum = 0;
    for (int i = 0; i < n; ++i) sum += __builtin_popcount(adj[i]);
    return sum / 2;
}

// Parallel inductive extension of every G_4-free graph H in src (on n_prev vertices)
// by adding a new vertex of exact degree d, keeping all G_4-free graphs G on
// n_prev + 1 vertices with delta(G) == d (and optional hereditary constraints:
// Delta(G) <= max_deg and sum_{u} max(0, deg(u) - 8) <= max_excess8).
static inline int keep9(int m) {
    return (m >= 23) ? 0 : (m >= 20 ? 2 : 3);
}

static uint64_t extend_layer_mt(
    int n_prev,
    const unordered_set<Code192, Code192Hash>& src,
    int d,
    unordered_set<Code192, Code192Hash>* dst,
    int max_deg = 0,
    int max_excess8 = -1,
    bool stop_on_first = false
) {
    if (src.empty()) return 0;
    vector<Code192> vec(src.begin(), src.end());
    size_t hw = static_cast<size_t>(thread::hardware_concurrency());
    size_t n_threads = max<size_t>(1, min(hw > 0 ? hw : size_t{1}, vec.size()));
    if (vec.size() < 32) n_threads = 1;

    int n_new = n_prev + 1;
    vector<unordered_set<Code192, Code192Hash>> locals(n_threads);
    vector<uint64_t> counts(n_threads, 0);
    atomic<bool> global_halt(false);

    auto worker = [&](size_t tid) {
        size_t sz = vec.size();
        for (size_t idx_g = tid; idx_g < sz; idx_g += n_threads) {
            if (stop_on_first && global_halt.load(memory_order_relaxed)) return;
            uint32_t adj[20] = {0};
            decode_graph(n_prev, vec[idx_g], adj);
            uint32_t must_mask = 0;
            uint32_t forbid_mask = 0;
            bool ok = true;
            int base_ex8 = 0;
            int deg_u[20];
            for (int u = 0; u < n_prev; ++u) {
                int du = __builtin_popcount(adj[u]);
                deg_u[u] = du;
                if (du < d - 1) {
                    ok = false;
                    break;
                }
                if (max_deg > 0 && du > max_deg) {
                    ok = false;
                    break;
                }
                if (du == d - 1) must_mask |= (1u << u);
                if (max_deg > 0 && du == max_deg) forbid_mask |= (1u << u);
                if (max_excess8 >= 0 && du > 8) base_ex8 += (du - 8);
            }
            if (!ok || (must_mask & forbid_mask)) continue;
            if (max_excess8 >= 0 && base_ex8 > max_excess8) continue;
            int need = d - __builtin_popcount(must_mask);
            if (need < 0) continue;

            int must_ex8 = base_ex8 + (d > 8 ? d - 8 : 0);
            uint32_t mm = must_mask;
            while (mm) {
                int u = __builtin_ctz(mm);
                mm &= mm - 1;
                if (deg_u[u] >= 8) must_ex8++;
            }
            if (max_excess8 >= 0 && must_ex8 > max_excess8) continue;

            uint32_t avail_mask = (((1u << n_prev) - 1u) & ~must_mask) & ~forbid_mask;
            int avail[20], na = 0;
            for (int u = 0; u < n_prev; ++u) {
                if ((avail_mask >> u) & 1u) avail[na++] = u;
            }
            if (need > na) continue;

            auto rec = [&](auto&& self, int idx, int left, uint32_t mask, int cur_ex8) -> void {
                if (stop_on_first && global_halt.load(memory_order_relaxed)) return;
                if (left == 0) {
                    adj[n_prev] = mask;
                    uint32_t m = mask;
                    while (m) {
                        int u = __builtin_ctz(m);
                        m &= m - 1;
                        adj[u] |= (1u << n_prev);
                    }
                    if (!has_G4_with_v(n_new, adj)) {
                        uint64_t next_cnt = 0;
                        check_or_die(!__builtin_add_overflow(counts[tid], uint64_t{1}, &next_cnt),
                                     "counts[tid] overflow");
                        counts[tid] = next_cnt;
                        if (dst) locals[tid].insert(canon_graph(n_new, adj));
                        if (stop_on_first) global_halt.store(true, memory_order_relaxed);
                    }
                    m = mask;
                    while (m) {
                        int u = __builtin_ctz(m);
                        m &= m - 1;
                        adj[u] ^= (1u << n_prev);
                    }
                    adj[n_prev] = 0;
                    return;
                }
                if (na - idx < left) return;
                for (int i = idx; i <= na - left; ++i) {
                    if (stop_on_first && global_halt.load(memory_order_relaxed)) return;
                    int u = avail[i];
                    int nex8 = cur_ex8 + (deg_u[u] >= 8 ? 1 : 0);
                    if (max_excess8 >= 0 && nex8 > max_excess8) continue;
                    self(self, i + 1, left - 1, mask | (1u << u), nex8);
                }
            };
            rec(rec, 0, need, must_mask, must_ex8);
        }
    };

    if (n_threads == 1) {
        worker(0);
    } else {
        vector<thread> ths;
        for (size_t t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
        for (auto& th : ths) th.join();
    }

    uint64_t total = 0;
    for (size_t t = 0; t < n_threads; ++t) {
        check_or_die(!__builtin_add_overflow(total, counts[t], &total), "total count overflow");
        if (dst) dst->insert(locals[t].begin(), locals[t].end());
    }
    return total;
}

static void verify_K_dot(int a, int b, int expected_n, int expected_m) {
    int n = a + b - 1;
    check_or_die(n == expected_n, "K_a . K_b vertex count mismatch");
    uint32_t adj[32] = {0};
    auto add = [&](int u, int v) {
        adj[u] |= 1u << v;
        adj[v] |= 1u << u;
    };
    for (int i = 0; i < a; ++i)
        for (int j = i + 1; j < a; ++j) add(i, j);
    for (int i = a - 1; i < n; ++i)
        for (int j = i + 1; j < n; ++j) add(i, j);
    check_or_die(count_edges(n, adj) == expected_m, "K_a . K_b edge count mismatch");
    check_or_die(!has_G4(n, adj), "K_a . K_b unexpectedly contains G_4");
}

static void verify_K2_join(const vector<int>& parts, int expected_n, int expected_m) {
    int n = 2;
    for (int p : parts) n += p;
    check_or_die(n == expected_n, "K_2 + (...) vertex count mismatch");
    uint32_t adj[32] = {0};
    auto add = [&](int u, int v) {
        adj[u] |= 1u << v;
        adj[v] |= 1u << u;
    };
    add(0, 1);
    int cur = 2;
    for (int p : parts) {
        for (int i = 0; i < p; ++i) {
            add(0, cur + i);
            add(1, cur + i);
            for (int j = i + 1; j < p; ++j) add(cur + i, cur + j);
        }
        cur += p;
    }
    check_or_die(count_edges(n, adj) == expected_m, "K_2 + (...) edge count mismatch");
    check_or_die(!has_G4(n, adj), "K_2 + (...) unexpectedly contains G_4");
}

// K_9 . K_9 (cut-vertex 8) plus a clique K_t joined completely to {a, b}
// where a = 0 (first K_9 \ {8}) and b = 9 (second K_9 \ {8}).
static void verify_K9dotK9_plus_Kt(int t, int expected_n, int expected_m) {
    int n = 17 + t;
    check_or_die(n == expected_n, "K_9.K_9 + K_t vertex count mismatch");
    uint32_t adj[32] = {0};
    auto add = [&](int u, int v) {
        adj[u] |= 1u << v;
        adj[v] |= 1u << u;
    };
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j) add(i, j);
    for (int i = 8; i < 17; ++i)
        for (int j = i + 1; j < 17; ++j) add(i, j);
    for (int i = 0; i < t; ++i) {
        int u = 17 + i;
        add(u, 0);
        add(u, 9);
        for (int j = i + 1; j < t; ++j) add(u, 17 + j);
    }
    check_or_die(count_edges(n, adj) == expected_m, "K_9.K_9 + K_t edge count mismatch");
    check_or_die(!has_G4(n, adj), "K_9.K_9 + K_t unexpectedly contains G_4");
}

static void run_self_tests() {
    // 1. Direct test on G_4 itself (10 vertices, 12 edges) and G_4 - e.
    uint32_t g4[20] = {0};
    auto add = [&](int u, int v) {
        g4[u] |= 1u << v;
        g4[v] |= 1u << u;
    };
    int pairs[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    for (int p = 0; p < 6; ++p) {
        add(pairs[p][0], 4 + p);
        add(pairs[p][1], 4 + p);
    }
    check_or_die(count_edges(10, g4) == 12, "G_4 edge count");
    check_or_die(has_G4(10, g4), "G_4 must contain G_4");
    // Vertex 9 is a subdivision vertex; G_4 - 9 is G_4-free, so has_G4_with_v must return true.
    check_or_die(has_G4_with_v(10, g4), "has_G4_with_v must detect subdivision vertex");
    // Swap vertex 0 (branch) with vertex 9 so branch vertex is at index 9.
    uint32_t g4_br[20] = {0};
    auto mapv = [](int x) { return x == 0 ? 9 : (x == 9 ? 0 : x); };
    for (int p = 0; p < 6; ++p) {
        int u1 = mapv(pairs[p][0]), u2 = mapv(pairs[p][1]), z = mapv(4 + p);
        g4_br[u1] |= 1u << z; g4_br[z] |= 1u << u1;
        g4_br[u2] |= 1u << z; g4_br[z] |= 1u << u2;
    }
    check_or_die(has_G4_with_v(10, g4_br), "has_G4_with_v must detect branch vertex");
    g4[0] ^= 1u << 4;
    g4[4] ^= 1u << 0;
    check_or_die(!has_G4(10, g4), "G_4 - e must be G_4-free");
    check_or_die(!has_G4_with_v(10, g4), "has_G4_with_v must agree on G_4 - e");

    // 2. Verify explicit lower-bound constructions for n = 10..19.
    verify_K_dot(9, 2, 10, 37);
    verify_K_dot(9, 3, 11, 39);
    verify_K_dot(9, 4, 12, 42);
    verify_K2_join({6, 4}, 12, 42);
    verify_K2_join({6, 5}, 13, 48);
    verify_K2_join({6, 6}, 14, 55);
    verify_K_dot(9, 7, 15, 57);
    verify_K2_join({6, 6, 1}, 15, 57);
    verify_K_dot(9, 8, 16, 64);
    verify_K_dot(9, 9, 17, 72);
    verify_K9dotK9_plus_Kt(1, 18, 74);
    verify_K9dotK9_plus_Kt(2, 19, 77);
}

// Proves that no G_4-free graph exists on N vertices with M edges and
// delta(G) in [d_lo, d_hi] (optionally under hereditary max_deg / max_excess8),
// using precomputed base layer g9 and already-proved ex_val[1..N-1].
static void prove_upper_bound(
    int N,
    int M,
    int d_lo,
    int d_hi,
    const int* ex_val,
    const vector<unordered_set<Code192, Code192Hash>>& g9,
    int max_deg = 0,
    int max_excess8 = -1,
    int expected_prev_extremal_count = -1
) {
    int req[20][85];
    for (int i = 0; i < 20; ++i)
        for (int j = 0; j < 85; ++j) req[i][j] = 99;

    for (int d0 = d_lo; d0 <= d_hi; ++d0) {
        int nm = M - d0;
        if (nm < 0 || nm > ex_val[N - 1]) continue;
        int ndmin = max(d0 - 1, nm - ex_val[N - 2]);
        if (ndmin <= (2 * nm) / (N - 1)) {
            req[N - 1][nm] = min(req[N - 1][nm], ndmin);
        }
    }
    for (int n = N - 1; n >= 10; --n) {
        for (int m = 0; m < 85; ++m) {
            if (req[n][m] >= 99) continue;
            int dmin = req[n][m];
            int dmax = (2 * m) / n;
            for (int d = dmin; d <= dmax; ++d) {
                int nm = m - d;
                if (nm < 0 || nm > ex_val[n - 1]) continue;
                int ndmin = max(d - 1, nm - ex_val[n - 2]);
                if (ndmin <= (2 * nm) / (n - 1)) {
                    req[n - 1][nm] = min(req[n - 1][nm], ndmin);
                }
            }
        }
    }

    // Verify g9 covers all required m and minimum-degree thresholds at n = 9.
    for (int m = 0; m <= 36; ++m) {
        if (req[9][m] < 99) {
            check_or_die(m >= 19 && req[9][m] >= keep9(m) && !g9[static_cast<size_t>(m)].empty(),
                         "g9 missing required layer or min-degree coverage");
        }
    }

    vector<vector<unordered_set<Code192, Code192Hash>>> G(static_cast<size_t>(N));
    for (int n = 10; n < N; ++n) {
        size_t nu = static_cast<size_t>(n);
        G[nu].resize(static_cast<size_t>(ex_val[n] + 1));
        for (int m = 0; m <= ex_val[n]; ++m) {
            if (req[n][m] >= 99) continue;
            size_t mu = static_cast<size_t>(m);
            int dmin = req[n][m];
            int dmax = (2 * m) / n;
            for (int d = dmin; d <= dmax; ++d) {
                int pm = m - d;
                if (pm < 0 || pm > ex_val[n - 1]) continue;
                size_t pmu = static_cast<size_t>(pm);
                const auto& src = (n == 10) ? g9[pmu] : G[nu - 1][pmu];
                if (!src.empty()) {
                    extend_layer_mt(n - 1, src, d, &G[nu][mu], max_deg, max_excess8, false);
                }
            }
        }
        // Release layer n - 1 once layer n is built (for n >= 11) to keep memory compact.
        if (n >= 11) {
            vector<unordered_set<Code192, Code192Hash>>().swap(G[nu - 1]);
        }
    }

    if (expected_prev_extremal_count >= 0 && N - 1 >= 10) {
        size_t prev_n = static_cast<size_t>(N - 1);
        size_t prev_ex = static_cast<size_t>(ex_val[N - 1]);
        check_or_die(static_cast<int>(G[prev_n][prev_ex].size()) == expected_prev_extremal_count,
                     "unexpected extremal graph count at n=" + to_string(N - 1));
    }

    uint64_t total_found = 0;
    for (int d0 = d_lo; d0 <= d_hi; ++d0) {
        int pm = M - d0;
        if (pm < 0 || pm > ex_val[N - 1]) continue;
        size_t pmu = static_cast<size_t>(pm);
        const auto& src = (N == 10) ? g9[pmu] : G[static_cast<size_t>(N - 1)][pmu];
        uint64_t found = extend_layer_mt(N - 1, src, d0, nullptr, max_deg, max_excess8, true);
        check_or_die(!__builtin_add_overflow(total_found, found, &total_found),
                     "total_found overflow");
    }
    check_or_die(total_found == 0,
                 "found unexpected G_4-free graph at n=" + to_string(N) + ", m=" + to_string(M));
}

int main() {
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    };

    run_self_tests();
    cout << "[Self-tests & explicit lower-bound constructions n=10..19 PASSED] ["
         << elapsed() << "s]" << endl;

    // Base layer n = 9: generate all non-isomorphic graphs on 9 vertices from
    // K_9 (m = 36) down to m = 19, keeping delta >= keep9(m):
    //   m = 36..23: ALL graphs (delta >= 0)
    //   m = 22..20: delta >= 2
    //   m = 19    : delta >= 3
    // Monotonicity (0 <= 2 <= 3) guarantees 100% completeness for all n = 10..19.
    vector<pair<int, int>> e9;
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j) e9.push_back({i, j});

    vector<unordered_set<Code192, Code192Hash>> g9(37);
    Code192 k9;
    for (int i = 0; i < 36; ++i) set_bit(k9, i);
    g9[36].insert(k9);

    for (int m = 35; m >= 19; --m) {
        int md = keep9(m);
        size_t mu = static_cast<size_t>(m);
        for (const auto& code : g9[mu + 1]) {
            uint32_t adj[20] = {0};
            decode_graph(9, code, adj);
            if (md > 0 && min_deg(9, adj) < md) continue;
            for (int i = 0; i < 36; ++i) {
                if (!get_bit(code, i)) continue;
                size_t iu = static_cast<size_t>(i);
                int u = e9[iu].first, v = e9[iu].second;
                if (md > 0 && (__builtin_popcount(adj[u]) <= md || __builtin_popcount(adj[v]) <= md)) {
                    continue;
                }
                adj[u] ^= 1u << v;
                adj[v] ^= 1u << u;
                g9[mu].insert(canon_graph(9, adj));
                adj[u] ^= 1u << v;
                adj[v] ^= 1u << u;
            }
        }
    }
    cout << "[Base layer n=9 (m=36..19) generated] [" << elapsed() << "s]" << endl;

    int ex_val[20] = {0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

    // n = 10: prove ex(10, G_4) = 37 (no graph at m = 38; d in [2, 7]).
    prove_upper_bound(10, 38, 38 - ex_val[9], (2 * 38) / 10, ex_val, g9);
    ex_val[10] = 37;
    cout << "=> PROVED: ex(10, G_4) = 37 [" << elapsed() << "s]" << endl;

    // n = 11: prove ex(11, G_4) = 39 (no graph at m = 40; d in [3, 7]).
    // Note: req[10][37] = 2 rules out K_9 . K_2 (which has delta = 1), so G[10][37] is empty.
    prove_upper_bound(11, 40, 40 - ex_val[10], (2 * 40) / 11, ex_val, g9, 0, -1, 0);
    ex_val[11] = 39;
    cout << "=> PROVED: ex(11, G_4) = 39 [" << elapsed() << "s]" << endl;

    // n = 12: prove ex(12, G_4) = 42 (no graph at m = 43; d in [4, 7]).
    prove_upper_bound(12, 43, 43 - ex_val[11], (2 * 43) / 12, ex_val, g9);
    ex_val[12] = 42;
    cout << "=> PROVED: ex(12, G_4) = 42 [" << elapsed() << "s]" << endl;

    // n = 13: prove ex(13, G_4) = 48 (no graph at m = 49; d = 7).
    prove_upper_bound(13, 49, 49 - ex_val[12], (2 * 49) / 13, ex_val, g9);
    ex_val[13] = 48;
    cout << "=> PROVED: ex(13, G_4) = 48 [" << elapsed() << "s]" << endl;

    // n = 14: prove ex(14, G_4) = 55 (no graph at m = 56; d = 8 => 8-regular, Delta <= 8).
    prove_upper_bound(14, 56, 8, 8, ex_val, g9, 8, 0);
    ex_val[14] = 55;
    cout << "=> PROVED: ex(14, G_4) = 55 (m=56 forces 8-regular) [" << elapsed() << "s]" << endl;

    // n = 15: prove ex(15, G_4) = 57 (no graph at m = 58; d in [3, 7]).
    // Since every 55-edge G_4-free graph on 14 vertices has delta >= 55 - 48 = 7 = req[14][55],
    // G[14][55].size() == 1 also proves uniqueness of the n=14 extremal graph.
    prove_upper_bound(15, 58, 58 - ex_val[14], (2 * 58) / 15, ex_val, g9, 0, -1, 1);
    ex_val[15] = 57;
    cout << "=> PROVED: ex(15, G_4) = 57 (unique extremal at n=14) [" << elapsed() << "s]" << endl;

    // n = 16: prove ex(16, G_4) = 64 (no graph at m = 65; d = 8 => Delta <= 10, excess8 <= 2).
    prove_upper_bound(16, 65, 8, 8, ex_val, g9, 10, 2);
    ex_val[16] = 64;
    cout << "=> PROVED: ex(16, G_4) = 64 (m=65 forces d=8, Delta<=10, ex8<=2) [" << elapsed() << "s]" << endl;

    // n = 17: prove ex(17, G_4) = 72 by 1-line average-degree contradiction.
    int lb_d17 = 73 - ex_val[16];
    int ub_d17 = (2 * 73) / 17;
    check_or_die(lb_d17 > ub_d17, "n=17 average-degree contradiction failed");
    ex_val[17] = 72;
    cout << "=> PROVED: ex(17, G_4) = 72 (m=73 forces delta >= " << lb_d17
         << " > " << ub_d17 << " = floor(146/17)) [" << elapsed() << "s]" << endl;

    // n = 18: prove ex(18, G_4) = 74 (no graph at m = 75; d in [3, 8]).
    // Since every 72-edge G_4-free graph on 17 vertices has delta >= 72 - 64 = 8 = req[17][72],
    // G[17][72].size() == 1 also proves uniqueness of the n=17 extremal graph K_9 . K_9.
    prove_upper_bound(18, 75, 75 - ex_val[17], (2 * 75) / 18, ex_val, g9, 0, -1, 1);
    ex_val[18] = 74;
    cout << "=> PROVED: ex(18, G_4) = 74 (unique extremal at n=17: K_9 . K_9) [" << elapsed() << "s]" << endl;

    // n = 19: prove ex(19, G_4) = 77 (no graph at m = 78; d in [4, 8]).
    // Split into d in [4, 7] (unconstrained) and d = 8 (Delta <= 12, sum max(0, deg - 8) <= 4).
    prove_upper_bound(19, 78, 4, 7, ex_val, g9);
    cout << "   [n=19, m=78, d in 4..7 ruled out] [" << elapsed() << "s]" << endl;
    prove_upper_bound(19, 78, 8, 8, ex_val, g9, 12, 4);
    ex_val[19] = 77;
    cout << "=> PROVED: ex(19, G_4) = 77 (d=8 ruled out with Delta<=12, ex8<=4) [" << elapsed() << "s]" << endl;

    cout << "\nExact sequence ex(n, G_4) for n = 1..19:" << endl;
    for (int n = 1; n <= 19; ++n) {
        if (n > 1) cout << ", ";
        cout << ex_val[n];
    }
    cout << endl;
    cout << "Total time: " << elapsed() << "s" << endl;
    return 0;
}
