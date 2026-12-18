// OEIS A403799, the Erdős–Gyárfás function f(n, 4, 5) (Erdős Problem 136).
// The goal is to minimize the number of edge colors of K_n subject to each
// K_4 seeing at least five distinct colors.
//
// By default, verify a(4)..a(15) and print all twelve terms on the last line.
//   - n = 4..13: verify explicit colorings and prove lower bounds by
//     double counting (n = 6..8), the cherry lemma (n = 9..12), and the
//     equality case of that lemma (n = 13). For n = 4,5, five colors are
//     required by the definition.
//   - n = 14: enumerate STS(15), check the 15 root choices of each of the
//     80 representatives, and verify the 13-color construction. Compare
//     the orbit–stabilizer sum to the known labeled count (A030128(15)).
//   - n = 15: generate and verify a 14-coloring, then exclude 13 colors over
//     all t = 3..7 and B = 30..35. The t = 3 filters for B = 30 and B = 31
//     pass surviving packings to the general exact-cover solver. Candidate
//     colorings reconstructed from its covers are checked against the K_4
//     condition, stopping at the first violation.
//
// Build from this file's directory with a compiler supporting C++17,
// threads, __uint128_t, and bit builtins. No data files are needed.
//   clang++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
//           -pthread 403799_01.cpp -o 403799_01
//   ./403799_01 --threads 8
//   ./403799_01 --help
// --timeout applies cooperatively to the n = 15 stage. Zero means unlimited.
// --verify-counts compares two packing counts for t = 3..6 in a separate run.

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

// ============================================================================
// Part 1: Exact verification of a(4..13) = 5, 5, 5, 7, 7, 8, 9, 10, 11, 12
// ============================================================================

namespace n4_to_13 {

using Mat = std::vector<std::vector<int>>;

int comb_int(int n, int r) {
    if (r < 0 || r > n) return 0;
    if (r > n - r) r = n - r;
    int64_t res = 1;
    for (int i = 1; i <= r; ++i) res = res * (n - r + i) / i;
    return static_cast<int>(res);
}

Mat build_from_matchings(size_t n, const std::vector<std::vector<std::pair<size_t, size_t>>>& matchings) {
    Mat col(n, std::vector<int>(n, -1));
    for (size_t c = 0; c < matchings.size(); ++c) {
        for (const auto& e : matchings[c]) {
            if (col[e.first][e.second] != -1) std::abort();
            col[e.first][e.second] = col[e.second][e.first] = static_cast<int>(c);
        }
    }
    for (size_t i = 0; i < n; ++i)
        for (size_t j = i + 1; j < n; ++j)
            if (col[i][j] == -1) std::abort();
    return col;
}

Mat build_gk12() {
    std::vector<std::vector<std::pair<size_t, size_t>>> matchings(11);
    for (size_t i = 0; i < 11; ++i) {
        matchings[i].push_back({11, i});
        for (size_t d = 1; d <= 5; ++d) {
            size_t u = (i + 11 - d) % 11;
            size_t v = (i + d) % 11;
            matchings[i].push_back({u, v});
        }
    }
    return build_from_matchings(12, matchings);
}

bool verify_coloring(size_t n, int k, const Mat& col, int& used_out, int& k4_out) {
    if (n < 4 || n > 13 || k < 1 || k > std::numeric_limits<unsigned>::digits || col.size() < n)
        return false;
    for (size_t i = 0; i < n; ++i)
        if (col[i].size() < n) return false;

    unsigned used_mask = 0;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            int c = col[i][j];
            if (c != col[j][i] || c < 0 || c >= k) return false;
            used_mask |= (1u << static_cast<unsigned>(c));
        }
    }
    int k4_cnt = 0;
    for (size_t a = 0; a < n; ++a)
        for (size_t b = a + 1; b < n; ++b)
            for (size_t c = b + 1; c < n; ++c)
                for (size_t d = c + 1; d < n; ++d) {
                    unsigned m = (1u << static_cast<unsigned>(col[a][b])) |
                                 (1u << static_cast<unsigned>(col[a][c])) |
                                 (1u << static_cast<unsigned>(col[a][d])) |
                                 (1u << static_cast<unsigned>(col[b][c])) |
                                 (1u << static_cast<unsigned>(col[b][d])) |
                                 (1u << static_cast<unsigned>(col[c][d]));
                    if (__builtin_popcount(m) < 5) return false;
                    ++k4_cnt;
                }
    if (k4_cnt != comb_int(static_cast<int>(n), 4)) return false;
    used_out = __builtin_popcount(used_mask);
    k4_out = k4_cnt;
    return true;
}

int min_q_sum_for_nk(int n, int k) {
    constexpr int INF = 1000000000;
    int E = comb_int(n, 2);
    std::vector<int> min_q(static_cast<size_t>(E + 1), INF);
    for (int b = 0; b <= n / 3; ++b) {
        for (int a = 0; a <= (n - 3 * b) / 2; ++a) {
            int e = a + 2 * b;
            int q = (n - 4) * b + comb_int(e, 2);
            if (e <= E && q < min_q[static_cast<size_t>(e)]) {
                min_q[static_cast<size_t>(e)] = q;
            }
        }
    }
    std::vector<std::vector<int>> dp(static_cast<size_t>(k + 1),
                                     std::vector<int>(static_cast<size_t>(E + 1), INF));
    dp[0][0] = 0;
    for (int c = 0; c < k; ++c) {
        for (int s = 0; s <= E; ++s) {
            if (dp[static_cast<size_t>(c)][static_cast<size_t>(s)] == INF) continue;
            for (int e = 0; e <= E; ++e) {
                int q = min_q[static_cast<size_t>(e)];
                if (q == INF || s + e > E) continue;
                int nv = dp[static_cast<size_t>(c)][static_cast<size_t>(s)] + q;
                if (nv < dp[static_cast<size_t>(c + 1)][static_cast<size_t>(s + e)]) {
                    dp[static_cast<size_t>(c + 1)][static_cast<size_t>(s + e)] = nv;
                }
            }
        }
    }
    return dp[static_cast<size_t>(k)][static_cast<size_t>(E)];
}

bool prove_all() {
    auto t0 = std::chrono::steady_clock::now();
    const Mat COL_6_5 = {
        {0, 3, 4, 1, 2, 0},
        {3, 0, 1, 0, 4, 2},
        {4, 1, 0, 2, 0, 3},
        {1, 0, 2, 0, 3, 4},
        {2, 4, 0, 3, 0, 1},
        {0, 2, 3, 4, 1, 0}
    };
    const Mat COL_8_7 = {
        {0, 5, 0, 1, 6, 4, 2, 3},
        {5, 0, 3, 6, 2, 0, 4, 1},
        {0, 3, 0, 2, 4, 1, 5, 6},
        {1, 6, 2, 0, 0, 5, 3, 4},
        {6, 2, 4, 0, 0, 3, 1, 5},
        {4, 0, 1, 5, 3, 0, 6, 2},
        {2, 4, 5, 3, 1, 6, 0, 0},
        {3, 1, 6, 4, 5, 2, 0, 0}
    };
    const Mat COL_9_8 = {
        {0, 3, 2, 5, 2, 6, 1, 7, 4},
        {3, 0, 5, 4, 6, 7, 0, 2, 6},
        {2, 5, 0, 6, 0, 3, 3, 1, 7},
        {5, 4, 6, 0, 3, 1, 2, 7, 0},
        {2, 6, 0, 3, 0, 5, 7, 4, 1},
        {6, 7, 3, 1, 5, 0, 4, 0, 2},
        {1, 0, 3, 2, 7, 4, 0, 6, 5},
        {7, 2, 1, 7, 4, 0, 6, 0, 3},
        {4, 6, 7, 0, 1, 2, 5, 3, 0}
    };
    const Mat COL_10_9 = build_from_matchings(10, {
        {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}},
        {{0, 2}, {1, 4}, {3, 6}, {5, 8}, {7, 9}},
        {{0, 3}, {1, 5}, {2, 7}, {4, 9}, {6, 8}},
        {{0, 4}, {1, 3}, {2, 8}, {5, 7}, {6, 9}},
        {{0, 5}, {1, 2}, {3, 9}, {4, 6}, {7, 8}},
        {{0, 6}, {1, 8}, {2, 4}, {3, 7}, {5, 9}},
        {{0, 7}, {1, 9}, {2, 6}, {3, 5}, {4, 8}},
        {{0, 8}, {1, 7}, {2, 9}, {3, 4}, {5, 6}},
        {{0, 9}, {1, 6}, {2, 5}, {3, 8}, {4, 7}}
    });
    const Mat COL_11_10 = {
        {0, 0, 7, 2, 5, 4, 1, 8, 6, 3, 9},
        {0, 0, 8, 6, 4, 9, 5, 3, 1, 7, 2},
        {7, 8, 0, 0, 6, 6, 7, 4, 3, 2, 5},
        {2, 6, 0, 0, 9, 5, 8, 7, 3, 1, 4},
        {5, 4, 6, 9, 0, 1, 3, 0, 2, 7, 8},
        {4, 9, 6, 5, 1, 0, 2, 5, 8, 0, 3},
        {1, 5, 7, 8, 3, 2, 0, 6, 4, 9, 0},
        {8, 3, 4, 7, 0, 5, 6, 0, 9, 2, 1},
        {6, 1, 3, 3, 2, 8, 4, 9, 0, 5, 7},
        {3, 7, 2, 1, 7, 0, 9, 2, 5, 0, 6},
        {9, 2, 5, 4, 8, 3, 0, 1, 7, 6, 0}
    };
    const Mat COL_12_11 = build_gk12();
    const Mat COL_13_12 = {
        {0, 6, 8, 3, 5, 11, 5, 7, 9, 2, 10, 1, 0},
        {6, 0, 11, 8, 0, 1, 1, 3, 2, 3, 2, 4, 7},
        {8, 11, 0, 2, 9, 5, 7, 2, 10, 6, 1, 11, 8},
        {3, 8, 2, 0, 1, 7, 11, 0, 9, 4, 6, 10, 5},
        {5, 0, 9, 1, 0, 3, 4, 6, 7, 8, 11, 2, 10},
        {11, 1, 5, 7, 3, 0, 10, 8, 6, 2, 8, 0, 9},
        {5, 1, 7, 11, 4, 10, 0, 9, 8, 6, 0, 3, 2},
        {7, 3, 2, 0, 6, 8, 9, 0, 1, 10, 4, 5, 11},
        {9, 2, 10, 9, 7, 6, 8, 1, 0, 0, 5, 8, 4},
        {2, 3, 6, 4, 8, 2, 6, 10, 0, 0, 9, 9, 1},
        {10, 2, 1, 6, 11, 8, 0, 4, 5, 9, 0, 7, 3},
        {1, 4, 11, 10, 2, 0, 3, 5, 8, 9, 7, 0, 6},
        {0, 7, 8, 5, 10, 9, 2, 11, 4, 1, 3, 6, 0}
    };

    struct Case { size_t n; int k; const Mat* mat; };
    const std::array<Case, 10> cases = {{
        {4, 5, &COL_6_5}, {5, 5, &COL_6_5}, {6, 5, &COL_6_5},
        {7, 7, &COL_8_7}, {8, 7, &COL_8_7}, {9, 8, &COL_9_8},
        {10, 9, &COL_10_9}, {11, 10, &COL_11_10}, {12, 11, &COL_12_11},
        {13, 12, &COL_13_12}
    }};

    std::cout << "=== [n = 4..13] Upper & Lower Bound Verifications ===\n";
    for (const auto& cs : cases) {
        int used = 0, k4s = 0;
        if (!verify_coloring(cs.n, cs.k, *cs.mat, used, k4s)) {
            std::cerr << "ERROR: coloring verification failed for n=" << cs.n << "\n";
            return false;
        }
        std::cout << "  n=" << std::setw(2) << cs.n << ", k=" << std::setw(2) << cs.k
                  << ": upper bound VERIFIED (" << used << " colors, all " << k4s
                  << " K_4s >= 5 colors)\n";
    }

    // Lower bounds: n=4,5 trivial; n=6,7,8 double-counting DP; n=9..12 injection; n=13 equality
    const std::array<std::pair<int, int>, 3> dp_cases = {{{6, 4}, {7, 6}, {8, 6}}};
    for (const auto& dc : dp_cases) {
        int mq = min_q_sum_for_nk(dc.first, dc.second);
        int c4 = comb_int(dc.first, 4);
        if (mq <= c4) {
            std::cerr << "ERROR: double-counting bound failed for n=" << dc.first << "\n";
            return false;
        }
        std::cout << "  n=" << std::setw(2) << dc.first << ", k=" << std::setw(2) << dc.second
                  << ": lower bound PROVED (min sum q(G_c) = " << mq << " > " << c4 << " = C("
                  << dc.first << ",4))\n";
    }
    for (int n = 9; n <= 12; ++n) {
        int E = comb_int(n, 2);
        if (6 * n <= E) return false;
        std::cout << "  n=" << std::setw(2) << n << ", k=" << std::setw(2) << (n - 2)
                  << ": lower bound PROVED (6*" << n << " = " << (6 * n)
                  << " > " << E << " = C(" << n << ",2))\n";
    }
    // n = 13, k = 11 equality refutation
    int sol_cnt = 0, sol_m = -1;
    for (int b = 0; b <= 13; ++b)
        for (int m = 0; m <= 13; ++m)
            if (3 * b + 5 * m == 13) { ++sol_cnt; sol_m = m; }
    if (6 * 13 != comb_int(13, 2) || sol_cnt != 1 || 3 * 26 + 5 * 13 != 11 * 13 || 11 * sol_m == 13) {
        return false;
    }
    std::cout << "  n=13, k=11: lower bound PROVED (equality forces (b_c,m_c)=(1,2) for all 11 colors => sum m_c=22 != 13)\n";
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "CERTIFIED: a(4..13) = 5, 5, 5, 7, 7, 8, 9, 10, 11, 12 in "
              << std::chrono::duration<double>(t1 - t0).count() << "s\n\n" << std::flush;
    return true;
}

} // namespace n4_to_13

// ============================================================================
// Part 2: Exact self-contained proof of a(14) = 13
// ============================================================================

namespace n14 {

constexpr size_t N15 = 15;
constexpr size_t B15 = 35;

using STS15 = std::array<std::array<uint8_t, 3>, B15>;
using CanonKey = std::array<uint16_t, B15>;
using ThirdTable = std::array<std::array<uint8_t, N15>, N15>;

ThirdTable build_third(const STS15& sts) {
    ThirdTable third{};
    for (auto& row : third) row.fill(255);
    for (const auto& blk : sts) {
        uint8_t a = blk[0], b = blk[1], c = blk[2];
        third[a][b] = third[b][a] = c;
        third[a][c] = third[c][a] = b;
        third[b][c] = third[c][b] = a;
    }
    return third;
}

struct CanonResult {
    CanonKey key;
    uint64_t aut_size;
};

CanonKey encode_sts(const ThirdTable& third, const std::array<uint8_t, N15>& perm) {
    std::array<uint8_t, N15> inv{};
    for (size_t i = 0; i < N15; ++i) inv[perm[i]] = static_cast<uint8_t>(i);
    CanonKey key{};
    size_t idx = 0;
    for (size_t a = 0; a < N15; ++a) {
        for (size_t b = a + 1; b < N15; ++b) {
            uint8_t c = inv[third[perm[a]][perm[b]]];
            if (b < c) {
                key[idx++] = static_cast<uint16_t>((a << 8) | (b << 4) | c);
            }
        }
    }
    return key;
}

std::array<uint32_t, N15> pasch_point_counts(const STS15& sts, const ThirdTable& third) {
    std::array<uint32_t, N15> cnt{};
    for (size_t i = 0; i < B15; ++i) {
        for (size_t j = i + 1; j < B15; ++j) {
            uint8_t shared = 255;
            uint8_t u1 = 255, u2 = 255, v1 = 255, v2 = 255;
            for (uint8_t x : sts[i]) {
                bool in_j = (x == sts[j][0] || x == sts[j][1] || x == sts[j][2]);
                if (in_j) shared = x;
                else if (u1 == 255) u1 = x;
                else u2 = x;
            }
            if (shared == 255) continue;
            for (uint8_t y : sts[j]) {
                if (y != shared) {
                    if (v1 == 255) v1 = y;
                    else v2 = y;
                }
            }
            uint8_t w1 = third[u1][v1], w2 = third[u2][v2];
            if (w1 == w2) {
                cnt[shared]++; cnt[u1]++; cnt[u2]++; cnt[v1]++; cnt[v2]++; cnt[w1]++;
            }
            uint8_t w3 = third[u1][v2], w4 = third[u2][v1];
            if (w3 == w4) {
                cnt[shared]++; cnt[u1]++; cnt[u2]++; cnt[v1]++; cnt[v2]++; cnt[w3]++;
            }
        }
    }
    return cnt;
}

CanonResult canonicalize_sts15(const STS15& sts) {
    auto third = build_third(sts);
    auto pinv = pasch_point_counts(sts, third);
    auto sorted_pinv = pinv;
    std::sort(sorted_pinv.begin(), sorted_pinv.end());
    uint32_t min_pinv0 = sorted_pinv[0];
    uint32_t min_pinv1 = sorted_pinv[1];

    bool has_best = false;
    CanonKey best_key{};
    uint64_t best_count = 0;
    std::array<uint8_t, N15> perm{};

    auto dfs = [&](auto&& self, size_t filled, uint16_t used_mask) -> void {
        if (filled == N15) {
            CanonKey k = encode_sts(third, perm);
            if (!has_best || k < best_key) {
                best_key = k;
                best_count = 1;
                has_best = true;
            } else if (k == best_key) {
                ++best_count;
            }
            return;
        }
        for (size_t a = 0; a < filled; ++a) {
            for (size_t b = a + 1; b < filled; ++b) {
                uint8_t w = third[perm[a]][perm[b]];
                if (!((used_mask >> w) & 1u)) {
                    perm[filled] = w;
                    self(self, filled + 1, static_cast<uint16_t>(used_mask | (1u << w)));
                    return;
                }
            }
        }
        for (size_t v = 0; v < N15; ++v) {
            if ((used_mask >> v) & 1u) continue;
            if (filled == 0 && pinv[v] != min_pinv0) continue;
            if (filled == 1 && pinv[v] != min_pinv1) continue;
            perm[filled] = static_cast<uint8_t>(v);
            self(self, filled + 1, static_cast<uint16_t>(used_mask | (1u << v)));
        }
    };

    dfs(dfs, 0, 0);
    return {best_key, best_count};
}

std::vector<std::pair<STS15, uint64_t>> enumerate_all_sts15() {
    const std::vector<std::vector<size_t>> cycle_types = {
        {12}, {8, 4}, {6, 6}, {4, 4, 4}
    };

    std::set<CanonKey> seen;
    std::vector<std::pair<STS15, uint64_t>> result;

    for (const auto& ctype : cycle_types) {
        std::array<uint16_t, N15> adj{};
        STS15 cur{};
        size_t nb = 0;

        auto add_block = [&](size_t a, size_t b, size_t c) {
            cur[nb++] = {static_cast<uint8_t>(a), static_cast<uint8_t>(b), static_cast<uint8_t>(c)};
            adj[a] |= static_cast<uint16_t>((1u << b) | (1u << c));
            adj[b] |= static_cast<uint16_t>((1u << a) | (1u << c));
            adj[c] |= static_cast<uint16_t>((1u << a) | (1u << b));
        };
        auto rem_block = [&](size_t a, size_t b, size_t c) {
            --nb;
            adj[a] &= static_cast<uint16_t>(~((1u << b) | (1u << c)));
            adj[b] &= static_cast<uint16_t>(~((1u << a) | (1u << c)));
            adj[c] &= static_cast<uint16_t>(~((1u << a) | (1u << b)));
        };

        for (size_t i = 0; i < 7; ++i) {
            add_block(0, 2 * i + 1, 2 * i + 2);
        }

        size_t base_pair = 1;
        for (size_t len : ctype) {
            size_t k = len / 2;
            for (size_t j = 0; j < k; ++j) {
                size_t p_cur = base_pair + j;
                size_t p_nxt = base_pair + ((j + 1) % k);
                size_t u = 2 * p_cur + 1;
                size_t v = 2 * p_nxt + 2;
                if (u > v) std::swap(u, v);
                add_block(1, u, v);
            }
            base_pair += k;
        }

        constexpr uint16_t FULL15 = (1u << N15) - 1u;
        auto bt = [&](auto&& self) -> void {
            if (nb == B15) {
                auto cr = canonicalize_sts15(cur);
                if (seen.insert(cr.key).second) {
                    result.push_back({cur, cr.aut_size});
                }
                return;
            }
            size_t best_u = N15, best_v = N15;
            uint16_t best_cand = 0;
            int best_cnt = 100;
            for (size_t u = 2; u < N15; ++u) {
                uint16_t free_u = static_cast<uint16_t>(FULL15 ^ (adj[u] | static_cast<uint16_t>(1u << u)));
                uint16_t rem_v = static_cast<uint16_t>(free_u & ~((1u << (u + 1)) - 1u));
                while (rem_v) {
                    size_t v = static_cast<size_t>(__builtin_ctz(rem_v));
                    rem_v &= static_cast<uint16_t>(rem_v - 1u);
                    uint16_t cand = static_cast<uint16_t>(free_u & ~(adj[v] | static_cast<uint16_t>(1u << v)));
                    int cnt = __builtin_popcount(cand);
                    if (cnt == 0) return;
                    if (cnt < best_cnt) {
                        best_cnt = cnt;
                        best_u = u;
                        best_v = v;
                        best_cand = cand;
                        if (cnt == 1) goto chosen;
                    }
                }
            }
        chosen:
            if (best_u == N15) return;
            while (best_cand) {
                size_t w = static_cast<size_t>(__builtin_ctz(best_cand));
                best_cand &= static_cast<uint16_t>(best_cand - 1u);
                add_block(best_u, best_v, w);
                self(self);
                rem_block(best_u, best_v, w);
            }
        };

        bt(bt);
    }

    return result;
}

struct Cand310 {
    uint32_t cherry_mask; // 3 bits in [0..27]
    uint32_t base_mask;   // 2 bits in [0..27]
    uint16_t miss_bit;    // 1 bit in [0..13]
};

bool check_rooted_n14_k12(const STS15& sts, size_t root, uint64_t& total_cands_out) {
    std::array<uint8_t, N15> map14{};
    uint8_t idx14 = 0;
    for (size_t i = 0; i < N15; ++i) {
        map14[i] = (i == root) ? 255 : idx14++;
    }

    std::array<uint16_t, 28> tri_vmask{};
    std::array<uint16_t, 7> match_vmask{};
    size_t nt = 0, nm = 0;
    for (const auto& blk : sts) {
        if (blk[0] == root || blk[1] == root || blk[2] == root) {
            uint16_t mm = 0;
            for (uint8_t x : blk) if (x != root) mm |= static_cast<uint16_t>(1u << map14[x]);
            match_vmask[nm++] = mm;
        } else {
            uint16_t tm = 0;
            for (uint8_t x : blk) tm |= static_cast<uint16_t>(1u << map14[x]);
            tri_vmask[nt++] = tm;
        }
    }
    if (nt != 28 || nm != 7) std::abort();

    constexpr uint16_t ALL14 = (1u << 14) - 1u;
    std::vector<Cand310> cands;
    for (size_t a = 0; a < 28; ++a) {
        uint16_t ma = tri_vmask[a];
        for (size_t b = a + 1; b < 28; ++b) {
            uint16_t mb = tri_vmask[b];
            if (ma & mb) continue;
            uint16_t mab = static_cast<uint16_t>(ma | mb);
            for (size_t c = b + 1; c < 28; ++c) {
                uint16_t mc = tri_vmask[c];
                if (mab & mc) continue;
                uint16_t rem5 = static_cast<uint16_t>(ALL14 ^ (mab | mc));
                size_t d1 = 28, d2 = 28, cnt_in = 0;
                for (size_t t = 0; t < 28; ++t) {
                    if ((tri_vmask[t] & rem5) == tri_vmask[t]) {
                        if (cnt_in == 0) d1 = t;
                        else if (cnt_in == 1) d2 = t;
                        ++cnt_in;
                    }
                }
                if (cnt_in != 2) continue;
                uint16_t inter = static_cast<uint16_t>(tri_vmask[d1] & tri_vmask[d2]);
                if (__builtin_popcount(inter) != 1) continue;
                cands.push_back({
                    (1u << a) | (1u << b) | (1u << c),
                    (1u << d1) | (1u << d2),
                    inter
                });
            }
        }
    }
    total_cands_out += cands.size();
    if (cands.size() < 8) return false;

    std::array<std::vector<size_t>, 14> by_miss{};
    for (size_t i = 0; i < cands.size(); ++i) {
        size_t v = static_cast<size_t>(__builtin_ctz(cands[i].miss_bit));
        by_miss[v].push_back(i);
    }

    auto check_uncovered_ok = [&](uint32_t used_base, uint16_t used_miss) -> bool {
        uint32_t uncov = ((1u << 28) - 1u) ^ used_base;
        while (uncov) {
            size_t t = static_cast<size_t>(__builtin_ctz(uncov));
            uncov &= uncov - 1u;
            if ((tri_vmask[t] & static_cast<uint16_t>(~used_miss)) == 0) {
                return false;
            }
        }
        return true;
    };

    auto check_z3_tail = [&](uint32_t used_cherry) -> bool {
        uint32_t rem_ch = ((1u << 28) - 1u) ^ used_cherry;
        uint16_t vcover = 0;
        while (rem_ch) {
            size_t t = static_cast<size_t>(__builtin_ctz(rem_ch));
            rem_ch &= rem_ch - 1u;
            uint16_t vm = tri_vmask[t];
            if (vcover & vm) return false;
            vcover |= vm;
        }
        uint16_t rem2 = static_cast<uint16_t>(ALL14 ^ vcover);
        for (size_t i = 0; i < 7; ++i) {
            if (match_vmask[i] == rem2) return true;
        }
        return false;
    };

    bool found = false;
    auto dfs = [&](auto&& self, size_t depth, size_t start_v,
                   uint32_t used_ch, uint32_t used_ba, uint16_t used_miss) -> void {
        if (found) return;
        if (depth == 8) {
            if (check_z3_tail(used_ch)) {
                found = true;
                return;
            }
        }
        if (depth == 9) {
            found = true;
            return;
        }
        size_t need = (depth < 8) ? (8 - depth) : 1;
        for (size_t v = start_v; v <= 14 - need; ++v) {
            if ((used_miss >> v) & 1u) continue;
            for (size_t ci : by_miss[v]) {
                const auto& cd = cands[ci];
                if ((used_ch & cd.cherry_mask) || (used_ba & cd.base_mask)) continue;
                uint32_t n_ba = used_ba | cd.base_mask;
                uint16_t n_ms = static_cast<uint16_t>(used_miss | cd.miss_bit);
                if (!check_uncovered_ok(n_ba, n_ms)) continue;
                self(self, depth + 1, v + 1, used_ch | cd.cherry_mask, n_ba, n_ms);
                if (found) return;
            }
        }
    };

    dfs(dfs, 0, 0, 0, 0, 0);
    return found;
}


int run() {
    std::cout << "=== [n = 14] Self-Contained Proof of a(14) = 13 ===\n";

    auto t0 = std::chrono::steady_clock::now();

    auto all_sts = enumerate_all_sts15();
    auto t1 = std::chrono::steady_clock::now();

    constexpr uint64_t FACT15 = 1307674368000ULL;
    constexpr uint64_t KNOWN_LABELED_STS15 = 60281712691200ULL;
    uint64_t labeled_sum = 0;
    for (const auto& item : all_sts) {
        uint64_t aut = item.second;
        if (aut == 0 || FACT15 % aut != 0) {
            std::cerr << "ERROR: invalid automorphism group size " << aut << "\n";
            return 1;
        }
        labeled_sum += FACT15 / aut;
    }

    double dt_enum = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "STS(15) enumeration: " << all_sts.size() << " non-isomorphic classes in "
              << dt_enum << "s\n";
    std::cout << "Orbit-Stabilizer labeled sum: " << labeled_sum
              << " (expected " << KNOWN_LABELED_STS15 << ")\n";
    if (all_sts.size() != 80 || labeled_sum != KNOWN_LABELED_STS15) {
        std::cerr << "ERROR: STS(15) enumeration verification FAILED!\n";
        return 1;
    }

    uint64_t total_cands = 0;
    int survivors = 0;
    for (size_t s = 0; s < all_sts.size(); ++s) {
        for (size_t r = 0; r < N15; ++r) {
            if (check_rooted_n14_k12(all_sts[s].first, r, total_cands)) {
                ++survivors;
                std::cout << "SURVIVOR: STS #" << s << " root=" << r << "\n";
            }
        }
    }
    auto t2 = std::chrono::steady_clock::now();
    double dt_check = std::chrono::duration<double>(t2 - t1).count();

    // Direct verification of upper bound GK_14 (13 colors on Z_13 U {inf})
    std::array<std::array<uint8_t, 14>, 14> gk14{};
    for (size_t i = 0; i < 13; ++i) {
        gk14[i][13] = gk14[13][i] = static_cast<uint8_t>(i);
        for (size_t j = i + 1; j < 13; ++j) {
            uint8_t col = static_cast<uint8_t>(((i + j) * 7) % 13); // (i+j)/2 mod 13
            gk14[i][j] = gk14[j][i] = col;
        }
    }
    size_t bad_k4 = 0, total_k4 = 0;
    for (size_t a = 0; a < 14; ++a)
        for (size_t b = a + 1; b < 14; ++b)
            for (size_t c = b + 1; c < 14; ++c)
                for (size_t d = c + 1; d < 14; ++d) {
                    ++total_k4;
                    uint32_t mask = (1u << gk14[a][b]) | (1u << gk14[a][c]) | (1u << gk14[a][d]) |
                                    (1u << gk14[b][c]) | (1u << gk14[b][d]) | (1u << gk14[c][d]);
                    if (__builtin_popcount(mask) < 5) ++bad_k4;
                }

    std::cout << "Rooted STS(15) checked: " << (all_sts.size() * N15)
              << ", total (3,1,0) candidates: " << total_cands
              << ", survivors: " << survivors
              << " in " << dt_check << "s\n";
    std::cout << "GK_14 upper-bound check: " << total_k4 << " K_4s checked, "
              << bad_k4 << " violations (13 colors)\n";
    if (survivors == 0 && bad_k4 == 0) {
        std::cout << "CERTIFIED: a(14) = f(14, 4, 5) = 13.\n";
        return 0;
    }
    return 2;

}

} // namespace n14

// ============================================================================
// Part 3: Exact self-contained proof of a(15) = 14
// ============================================================================

namespace n15 {

constexpr size_t N = 15;
constexpr uint16_t FULL15 = (1u << N) - 1u;
constexpr size_t NUM5 = 3003; // C(15, 5)

using Tri = std::array<uint8_t, 3>;
using PClass = std::array<Tri, 5>;

inline unsigned eid_of(size_t u, size_t v) {
    if (u > v) std::swap(u, v);
    return static_cast<unsigned>(u * (2 * N - 1 - u) / 2 + (v - u - 1));
}

inline int pop128(__uint128_t x) {
    return __builtin_popcountll(static_cast<unsigned long long>(x)) +
           __builtin_popcountll(static_cast<unsigned long long>(x >> 64));
}

inline size_t ctz128(__uint128_t x) {
    unsigned long long lo = static_cast<unsigned long long>(x);
    if (lo) return static_cast<size_t>(__builtin_ctzll(lo));
    return 64 + static_cast<size_t>(__builtin_ctzll(static_cast<unsigned long long>(x >> 64)));
}

inline __uint128_t tri_emask(const Tri& t) {
    return (__uint128_t(1) << eid_of(t[0], t[1])) |
           (__uint128_t(1) << eid_of(t[0], t[2])) |
           (__uint128_t(1) << eid_of(t[1], t[2]));
}

inline uint16_t tri_vmask(const Tri& t) {
    return static_cast<uint16_t>((1u << t[0]) | (1u << t[1]) | (1u << t[2]));
}

enum class ColoringCheck { malformed, too_few_colors, valid };

template <size_t K>
ColoringCheck verify_k15_coloring(const std::array<std::array<uint8_t, N>, N>& col) {
    static_assert(K > 0 && K <= std::numeric_limits<unsigned>::digits);
    // Check all edges before shifting by a color or rejecting a K_4.
    for (size_t a = 0; a < N; ++a)
        for (size_t b = a + 1; b < N; ++b)
            if (col[a][b] >= K || col[a][b] != col[b][a]) return ColoringCheck::malformed;

    for (size_t a = 0; a < N; ++a)
        for (size_t b = a + 1; b < N; ++b)
            for (size_t c = b + 1; c < N; ++c)
                for (size_t d = c + 1; d < N; ++d) {
                    unsigned m = (1u << col[a][b]) | (1u << col[a][c]) | (1u << col[a][d]) |
                                 (1u << col[b][c]) | (1u << col[b][d]) | (1u << col[c][d]);
                    if (__builtin_popcount(m) < 5) return ColoringCheck::too_few_colors;
                }
    return ColoringCheck::valid;
}

// ============================================================================
// Precomputed 5-subset partition table for ultra-fast B = 30 solver
// ============================================================================

struct Table5 {
    std::array<uint16_t, 32768> id5{};
    std::array<uint16_t, NUM5> mask5{};
    // Canonical unordered 3-partitions of FULL15 into three 5-subsets (s1 < s2 < s3): 126,126 total
    std::array<uint32_t, NUM5 + 1> s1_start{};
    std::vector<std::pair<uint16_t, uint16_t>> pair23;

    void init() {
        id5.fill(0xFFFFu);
        uint16_t cnt = 0;
        for (uint16_t m = 0; m <= FULL15; ++m) {
            if (__builtin_popcount(m) == 5) {
                id5[m] = cnt;
                mask5[cnt] = m;
                ++cnt;
            }
        }
        if (cnt != NUM5) std::abort();
        pair23.clear();
        pair23.reserve(126126);
        for (size_t s1 = 0; s1 < NUM5; ++s1) {
            s1_start[s1] = static_cast<uint32_t>(pair23.size());
            uint16_t rem10 = static_cast<uint16_t>(FULL15 ^ mask5[s1]);
            std::array<uint8_t, 10> vs{};
            size_t vi = 0;
            uint16_t tmp = rem10;
            while (tmp) {
                vs[vi++] = static_cast<uint8_t>(__builtin_ctz(tmp));
                tmp &= static_cast<uint16_t>(tmp - 1u);
            }
            uint16_t b0 = static_cast<uint16_t>(1u << vs[0]);
            for (size_t a = 1; a < 10; ++a)
                for (size_t b = a + 1; b < 10; ++b)
                    for (size_t c = b + 1; c < 10; ++c)
                        for (size_t d = c + 1; d < 10; ++d) {
                            uint16_t m2 = static_cast<uint16_t>(
                                b0 | (1u << vs[a]) | (1u << vs[b]) | (1u << vs[c]) | (1u << vs[d]));
                            uint16_t m3 = static_cast<uint16_t>(rem10 ^ m2);
                            uint16_t s2 = id5[m2];
                            uint16_t s3 = id5[m3];
                            if (s2 > s3) std::swap(s2, s3);
                            if (s1 < s2) {
                                pair23.push_back({s2, s3});
                            }
                        }
        }
        s1_start[NUM5] = static_cast<uint32_t>(pair23.size());
        if (pair23.size() != 126126) std::abort();
    }
};

Table5 G_TAB5;

// ============================================================================
// Stage 1: Exact isomorphism classification of t edge-disjoint 5K_3 classes
// ============================================================================

struct CanonKeyT {
    uint8_t pair_type;
    std::vector<std::array<uint16_t, 5>> rest;
    bool operator<(const CanonKeyT& o) const {
        if (pair_type != o.pair_type) return pair_type < o.pair_type;
        return rest < o.rest;
    }
};

constexpr std::array<uint8_t, 5> CANON_Z0 = {
    (1u << 0) | (1u << 1),
    (1u << 1) | (1u << 2),
    (1u << 2) | (1u << 3),
    (1u << 3) | (1u << 4),
    (1u << 4) | (1u << 0)
};
constexpr std::array<uint8_t, 5> CANON_Z1 = {
    (1u << 0) | (1u << 1),
    (1u << 0) | (1u << 1),
    (1u << 2) | (1u << 3),
    (1u << 3) | (1u << 4),
    (1u << 4) | (1u << 2)
};

using VidTable = std::array<std::array<std::array<uint8_t, 5>, 5>, 2>;

void build_canonical_pairs(std::array<PClass, 2>& base_p0,
                           std::array<PClass, 2>& base_p1,
                           VidTable& vid_of) {
    for (uint8_t type = 0; type < 2; ++type) {
        uint8_t vid = 0;
        std::array<size_t, 5> cnt0{}, cnt1{};
        for (size_t r = 0; r < 5; ++r) {
            for (size_t c = 0; c < 5; ++c) {
                bool is_zero = (type == 0)
                    ? (c == r || c == (r + 1) % 5)
                    : ((r < 2) ? (c < 2) : (c == r || c == 2 + ((r - 2 + 1) % 3)));
                if (is_zero) {
                    vid_of[type][r][c] = 255;
                } else {
                    vid_of[type][r][c] = vid;
                    base_p0[type][r][cnt0[r]++] = vid;
                    base_p1[type][c][cnt1[c]++] = vid;
                    ++vid;
                }
            }
        }
    }
}

CanonKeyT canonicalize_t(const std::vector<PClass>& pcs, const VidTable& vid_of) {
    const size_t T = pcs.size();
    bool has_best = false;
    CanonKeyT best{};

    for (size_t ia = 0; ia < T; ++ia) {
        for (size_t ib = 0; ib < T; ++ib) {
            if (ia == ib) continue;
            const PClass& qa = pcs[ia];
            const PClass& qb = pcs[ib];

            std::array<uint8_t, N> row_of{}, col_of{};
            std::array<uint8_t, 5> zmask{};
            zmask.fill(0x1Fu);
            for (size_t r = 0; r < 5; ++r)
                for (uint8_t v : qa[r]) row_of[v] = static_cast<uint8_t>(r);
            for (size_t c = 0; c < 5; ++c)
                for (uint8_t v : qb[c]) col_of[v] = static_cast<uint8_t>(c);
            for (size_t v = 0; v < N; ++v)
                zmask[row_of[v]] &= static_cast<uint8_t>(~(1u << col_of[v]));

            uint8_t ptype = 0;
            for (size_t i = 0; i < 5; ++i)
                for (size_t j = i + 1; j < 5; ++j)
                    if (zmask[i] == zmask[j]) ptype = 1;
            if (has_best && ptype > best.pair_type) continue;

            std::array<uint8_t, 5> pc = {0, 1, 2, 3, 4};
            const auto& target_z = (ptype == 0) ? CANON_Z0 : CANON_Z1;
            do {
                std::array<uint8_t, 5> inv_pc{};
                for (uint8_t cc = 0; cc < 5; ++cc) inv_pc[pc[cc]] = cc;
                std::array<uint8_t, 5> tz{};
                for (size_t r = 0; r < 5; ++r) {
                    uint8_t m = 0;
                    for (size_t c = 0; c < 5; ++c)
                        if ((zmask[r] >> c) & 1u) m |= static_cast<uint8_t>(1u << inv_pc[c]);
                    tz[r] = m;
                }

                auto emit = [&](const std::array<uint8_t, 5>& pr) {
                    CanonKeyT key;
                    key.pair_type = ptype;
                    key.rest.reserve(T - 2);
                    for (size_t ic = 0; ic < T; ++ic) {
                        if (ic == ia || ic == ib) continue;
                        std::array<uint16_t, 5> tm{};
                        for (size_t t = 0; t < 5; ++t) {
                            uint16_t mask = 0;
                            for (uint8_t v : pcs[ic][t]) {
                                uint8_t nv = vid_of[ptype][pr[row_of[v]]][inv_pc[col_of[v]]];
                                mask |= static_cast<uint16_t>(1u << nv);
                            }
                            tm[t] = mask;
                        }
                        std::sort(tm.begin(), tm.end());
                        key.rest.push_back(tm);
                    }
                    std::sort(key.rest.begin(), key.rest.end());
                    if (!has_best || key < best) {
                        best = std::move(key);
                        has_best = true;
                    }
                };

                std::array<uint8_t, 5> pr{};
                bool ok = true;
                if (ptype == 0) {
                    uint8_t used = 0;
                    for (uint8_t cr = 0; cr < 5; ++cr) {
                        uint8_t found = 255;
                        for (uint8_t r = 0; r < 5; ++r) {
                            if (!((used >> r) & 1u) && tz[r] == target_z[cr]) { found = r; break; }
                        }
                        if (found == 255) { ok = false; break; }
                        used |= static_cast<uint8_t>(1u << found);
                        pr[found] = cr;
                    }
                    if (ok) emit(pr);
                } else {
                    std::array<uint8_t, 2> r01{};
                    size_t c01 = 0;
                    uint8_t used = 0;
                    for (uint8_t r = 0; r < 5; ++r) {
                        if (tz[r] == target_z[0]) {
                            if (c01 < 2) r01[c01] = r;
                            ++c01;
                            used |= static_cast<uint8_t>(1u << r);
                        }
                    }
                    if (c01 != 2) ok = false;
                    for (uint8_t cr = 2; ok && cr < 5; ++cr) {
                        uint8_t found = 255;
                        for (uint8_t r = 0; r < 5; ++r) {
                            if (!((used >> r) & 1u) && tz[r] == target_z[cr]) { found = r; break; }
                        }
                        if (found == 255) { ok = false; break; }
                        used |= static_cast<uint8_t>(1u << found);
                        pr[found] = cr;
                    }
                    if (ok) {
                        pr[r01[0]] = 0; pr[r01[1]] = 1; emit(pr);
                        pr[r01[0]] = 1; pr[r01[1]] = 0; emit(pr);
                    }
                }
            } while (std::next_permutation(pc.begin(), pc.end()));
        }
    }
    return best;
}

std::vector<PClass> find_edge_disjoint_pclasses(const std::array<uint16_t, N>& used_adj) {
    std::vector<PClass> out;
    PClass cur{};
    auto bt = [&](auto&& self, size_t idx, uint16_t rem) -> void {
        if (idx == 5) { out.push_back(cur); return; }
        size_t a = static_cast<size_t>(__builtin_ctz(rem));
        uint16_t avail_b = static_cast<uint16_t>(rem & ~(used_adj[a] | static_cast<uint16_t>(1u << a)));
        while (avail_b) {
            size_t b = static_cast<size_t>(__builtin_ctz(avail_b));
            avail_b &= static_cast<uint16_t>(avail_b - 1u);
            uint16_t avail_c = static_cast<uint16_t>(avail_b & ~used_adj[b]);
            while (avail_c) {
                size_t c = static_cast<size_t>(__builtin_ctz(avail_c));
                avail_c &= static_cast<uint16_t>(avail_c - 1u);
                cur[idx] = {static_cast<uint8_t>(a), static_cast<uint8_t>(b), static_cast<uint8_t>(c)};
                self(self, idx + 1, static_cast<uint16_t>(rem ^ ((1u << a) | (1u << b) | (1u << c))));
            }
        }
    };
    bt(bt, 0, FULL15);
    return out;
}

std::array<uint16_t, N> build_used_adj(const std::vector<PClass>& pcs) {
    std::array<uint16_t, N> used_adj{};
    for (const auto& pc : pcs) {
        for (const auto& t : pc) {
            used_adj[t[0]] |= static_cast<uint16_t>((1u << t[1]) | (1u << t[2]));
            used_adj[t[1]] |= static_cast<uint16_t>((1u << t[0]) | (1u << t[2]));
            used_adj[t[2]] |= static_cast<uint16_t>((1u << t[0]) | (1u << t[1]));
        }
    }
    return used_adj;
}

// ============================================================================
// Stage 2B: General component-partition exact-cover solver
// ============================================================================

struct Component {
    uint16_t vmask;
    uint8_t d3;
    uint8_t u_cnt;
    uint8_t x_cnt;
    uint8_t kind;          // 0=cherry, 1=outside, 2=marked_star, 3=unmarked_star
    uint8_t center_or_idx;
    __uint128_t cmask;
    uint64_t base_tmask;
};

struct CompactRow {
    __uint128_t cmask;
    uint8_t d;
    uint8_t u_cnt;
    uint8_t x_cnt;
};

struct FullRowInfo {
    __uint128_t cmask;
    uint8_t d;
    uint8_t u_cnt;
    uint8_t x_cnt;
    uint64_t cherry_extra_mask;
    uint64_t base_tmask;
    uint32_t out_emask;
    std::array<uint8_t, 35> base_center;
};

struct SolverWorkspace {
    std::array<std::vector<Component>, N> comps_by_lo;
    std::vector<CompactRow> rows;
    std::array<std::vector<uint32_t>, 80> col_rows;

    SolverWorkspace() {
        for (auto& v : comps_by_lo) v.reserve(256);
        rows.reserve(4096);
        for (auto& v : col_rows) v.reserve(256);
    }
};



bool reconstruct_and_verify(const std::vector<PClass>& pcs,
                            const std::array<Tri, 35>& tris,
                            const std::array<std::pair<uint8_t, uint8_t>, 15>& out_edges,
                            size_t B, size_t r,
                            uint8_t max_d,
                            const std::array<std::vector<Component>, N>& comps_by_lo,
                            const std::vector<CompactRow>& rows,
                            const std::array<uint32_t, 13>& picked,
                            size_t rem_colors) {
    const size_t T = pcs.size();
    const uint8_t max_d3 = static_cast<uint8_t>(3 * max_d);
    std::vector<std::vector<FullRowInfo>> matches(rem_colors);
    std::array<const Component*, 15> chosen{};

    auto gen = [&](auto&& self, uint16_t used_v, __uint128_t cm,
                   uint8_t d3, uint8_t uc, uint8_t xc, size_t depth) -> void {
        if (used_v == FULL15) {
            if (d3 % 3 != 0) return;
            uint8_t d = static_cast<uint8_t>(d3 / 3);
            if (d < 1 || d > max_d) return;
            for (size_t ci = 0; ci < rem_colors; ++ci) {
                const auto& tgt = rows[picked[ci]];
                if (cm == tgt.cmask && d == tgt.d && uc == tgt.u_cnt && xc == tgt.x_cnt) {
                    FullRowInfo info{};
                    info.cmask = cm; info.d = d; info.u_cnt = uc; info.x_cnt = xc;
                    info.base_center.fill(255);
                    for (size_t i = 0; i < depth; ++i) {
                        const Component* cp = chosen[i];
                        if (cp->kind == 0) info.cherry_extra_mask |= (1ULL << cp->center_or_idx);
                        else if (cp->kind == 1) info.out_emask |= (1u << cp->center_or_idx);
                        else {
                            info.base_tmask |= cp->base_tmask;
                            uint64_t m = cp->base_tmask;
                            while (m) {
                                size_t b = static_cast<size_t>(__builtin_ctzll(m));
                                m &= m - 1ULL;
                                info.base_center[b] = cp->center_or_idx;
                            }
                        }
                    }
                    matches[ci].push_back(info);
                }
            }
            return;
        }
        size_t lo = static_cast<size_t>(__builtin_ctz(static_cast<unsigned>(FULL15 ^ used_v)));
        for (const auto& cp : comps_by_lo[lo]) {
            if (used_v & cp.vmask) continue;
            uint8_t nd3 = static_cast<uint8_t>(d3 + cp.d3);
            uint8_t nuc = static_cast<uint8_t>(uc + cp.u_cnt);
            uint8_t nxc = static_cast<uint8_t>(xc + cp.x_cnt);
            if (nd3 > max_d3 || nuc > r || nxc > r) continue;
            chosen[depth] = &cp;
            self(self, static_cast<uint16_t>(used_v | cp.vmask), cm | cp.cmask,
                 nd3, nuc, nxc, depth + 1);
        }
    };
    gen(gen, 0, 0, 0, 0, 0, 0);

    std::array<size_t, 13> idx{};
    bool ok_found = false;
    auto check_combo = [&](auto&& self, size_t ci) -> void {
        if (ok_found) return;
        if (ci == rem_colors) {
            std::array<std::array<uint8_t, N>, N> col{};
            for (auto& rc : col) rc.fill(255);
            std::array<uint8_t, 35> ch_col{}, ba_col{}, center_of{};
            ch_col.fill(255); ba_col.fill(255); center_of.fill(255);
            for (size_t p = 0; p < T; ++p)
                for (size_t j = 0; j < 5; ++j)
                    ch_col[5 * p + j] = static_cast<uint8_t>(p);
            for (size_t c = 0; c < rem_colors; ++c) {
                uint8_t color_id = static_cast<uint8_t>(T + c);
                const auto& rw = matches[c][idx[c]];
                uint64_t cm_ex = rw.cherry_extra_mask;
                while (cm_ex) {
                    size_t j = static_cast<size_t>(__builtin_ctzll(cm_ex));
                    cm_ex &= cm_ex - 1ULL;
                    ch_col[5 * T + j] = color_id;
                }
                uint64_t bm = rw.base_tmask;
                while (bm) {
                    size_t j = static_cast<size_t>(__builtin_ctzll(bm));
                    bm &= bm - 1ULL;
                    ba_col[j] = color_id;
                    center_of[j] = rw.base_center[j];
                }
                uint32_t om = rw.out_emask;
                while (om) {
                    size_t j = static_cast<size_t>(__builtin_ctz(om));
                    om &= om - 1u;
                    col[out_edges[j].first][out_edges[j].second] = color_id;
                    col[out_edges[j].second][out_edges[j].first] = color_id;
                }
            }
            for (size_t i = 0; i < B; ++i) {
                const uint8_t v = center_of[i];
                if (v >= N || std::find(tris[i].begin(), tris[i].end(), v) == tris[i].end()) {
                    std::cerr << "ERROR: exact cover produced an invalid triangle center.\n";
                    std::abort();
                }
                uint8_t x = 255, y = 255;
                for (uint8_t u : tris[i]) {
                    if (u != v) { if (x == 255) x = u; else y = u; }
                }
                col[v][x] = col[x][v] = ch_col[i];
                col[v][y] = col[y][v] = ch_col[i];
                col[x][y] = col[y][x] = ba_col[i];
            }
            const auto result = verify_k15_coloring<13>(col);
            if (result == ColoringCheck::malformed) {
                std::cerr << "ERROR: exact cover produced an incomplete or invalid coloring.\n";
                std::abort();
            }
            ok_found = result == ColoringCheck::valid;
            return;
        }
        for (size_t k = 0; k < matches[ci].size(); ++k) {
            idx[ci] = k;
            self(self, ci + 1);
            if (ok_found) return;
        }
    };
    check_combo(check_combo, 0);
    return ok_found;
}

bool solve_packing(const std::vector<PClass>& pcs,
                   const std::vector<Tri>& extra_tris,
                   SolverWorkspace& ws,
                   uint64_t& exact_covers_found,
                   uint64_t& prefiltered_out,
                   const std::atomic<bool>& stop_flag) {
    if (stop_flag.load(std::memory_order_relaxed)) return false;
    const size_t T = pcs.size();
    const size_t s = extra_tris.size();
    const size_t B = 5 * T + s;
    if (B < 30 || B > 35) return false;
    const size_t r = B - 30;
    const size_t W = 105 - 3 * B;
    const size_t rem_colors = 13 - T;
    const uint8_t max_d = static_cast<uint8_t>(10 - (rem_colors - 1));
    const uint8_t max_d3 = static_cast<uint8_t>(3 * max_d);

    std::array<Tri, 35> tris{};
    std::array<uint16_t, 35> t_vmask{};
    __uint128_t tri_edges_all = 0;
    size_t ti = 0;
    for (const auto& pc : pcs) {
        for (const auto& t : pc) {
            tris[ti] = t;
            t_vmask[ti] = tri_vmask(t);
            tri_edges_all |= tri_emask(t);
            ++ti;
        }
    }
    for (const auto& t : extra_tris) {
        tris[ti] = t;
        t_vmask[ti] = tri_vmask(t);
        tri_edges_all |= tri_emask(t);
        ++ti;
    }

    std::array<std::pair<uint8_t, uint8_t>, 15> out_edges{};
    size_t wi = 0;
    for (size_t u = 0; u < N; ++u) {
        for (size_t v = u + 1; v < N; ++v) {
            if (!((tri_edges_all >> eid_of(u, v)) & 1)) {
                out_edges[wi++] = {static_cast<uint8_t>(u), static_cast<uint8_t>(v)};
            }
        }
    }
    if (wi != W) std::abort();

    (void)prefiltered_out;

    const size_t COL_CH = B;
    const size_t COL_OUT = B + s;
    const size_t COL_MARK = B + s + W;
    const size_t NUM_COLS = B + s + W + N;
    const __uint128_t ALL_COLS = (__uint128_t(1) << NUM_COLS) - 1;

    for (auto& v : ws.comps_by_lo) v.clear();

    // 1. Extra cherry triangles
    for (size_t j = 0; j < s; ++j) {
        uint16_t vm = t_vmask[5 * T + j];
        size_t lo = static_cast<size_t>(__builtin_ctz(vm));
        ws.comps_by_lo[lo].push_back({
            vm, 0, 0, 0, 0, static_cast<uint8_t>(j),
            (__uint128_t(1) << (COL_CH + j)), 0
        });
    }

    // 2. Outside edges
    for (size_t j = 0; j < W; ++j) {
        uint16_t vm = static_cast<uint16_t>((1u << out_edges[j].first) | (1u << out_edges[j].second));
        size_t lo = static_cast<size_t>(__builtin_ctz(vm));
        ws.comps_by_lo[lo].push_back({
            vm, 1, 0, 0, 1, static_cast<uint8_t>(j),
            (__uint128_t(1) << (COL_OUT + j)), 0
        });
    }

    // 3. Stars at each vertex v
    std::array<size_t, 7> inc{};
    for (size_t v = 0; v < N; ++v) {
        size_t inc_n = 0;
        for (size_t i = 0; i < B; ++i) {
            if ((t_vmask[i] >> v) & 1u) inc[inc_n++] = i;
        }
        if (r >= 1 && 2 <= max_d3) {
            ws.comps_by_lo[v].push_back({
                static_cast<uint16_t>(1u << v), 2, 1, 0, 3, static_cast<uint8_t>(v),
                0, 0
            });
        }
        const size_t max_k_marked = std::min<size_t>({inc_n, 2 + r, static_cast<size_t>(1u + max_d3), 7});
        const size_t max_k_unmarked = (r >= 1 && max_d3 >= 3)
            ? std::min<size_t>({inc_n, r, static_cast<size_t>(max_d3 - 2u), 7}) : 0;
        const size_t max_k = std::max(max_k_marked, max_k_unmarked);

        auto star_dfs = [&](auto&& self, size_t pos, size_t k, uint16_t vm,
                            __uint128_t bcm, uint64_t btm) -> void {
            if (k >= 1) {
                size_t lo = static_cast<size_t>(__builtin_ctz(vm));
                if (k >= 2 && k - 2 <= r && k - 1 <= max_d3) {
                    ws.comps_by_lo[lo].push_back({
                        vm, static_cast<uint8_t>(k - 1), 0, static_cast<uint8_t>(k - 2),
                        2, static_cast<uint8_t>(v),
                        bcm | (__uint128_t(1) << (COL_MARK + v)), btm
                    });
                }
                if (r >= 1 && k <= r && k + 2 <= max_d3) {
                    ws.comps_by_lo[lo].push_back({
                        vm, static_cast<uint8_t>(k + 2), 1, static_cast<uint8_t>(k),
                        3, static_cast<uint8_t>(v),
                        bcm, btm
                    });
                }
            }
            if (k == max_k) return;
            for (size_t idx = pos; idx < inc_n; ++idx) {
                size_t t_idx = inc[idx];
                uint16_t base_vm = static_cast<uint16_t>(t_vmask[t_idx] ^ (1u << v));
                if (vm & base_vm) continue;
                self(self, idx + 1, k + 1, static_cast<uint16_t>(vm | base_vm),
                     bcm | (__uint128_t(1) << t_idx), btm | (1ULL << t_idx));
            }
        };
        star_dfs(star_dfs, 0, 0, static_cast<uint16_t>(1u << v), 0, 0);
    }

    // Generate compact color rows
    ws.rows.clear();
    auto gen_rows = [&](auto&& self, uint16_t used_v, __uint128_t cm,
                        uint8_t d3, uint8_t uc, uint8_t xc) -> void {
        if (used_v == FULL15) {
            if (d3 % 3 != 0) return;
            uint8_t d = static_cast<uint8_t>(d3 / 3);
            if (d < 1 || d > max_d) return;
            if (T == 7) {
                // In t=7 (B=35, 6 remaining colors), each color has e <= 7 base edges,
                // e == 7 leaves one vertex outside the matching, so p <= 1 and x >= 5.
                // The total x is 5. The five other colors together have at most
                // 7 + 4*6 base edges, so this color has at least 35 - 31 = 4.
                const __uint128_t base_mask = (__uint128_t(1) << 35) - 1;
                if (pop128(cm & base_mask) < 4) return;
            }
            ws.rows.push_back({cm, d, uc, xc});
            return;
        }
        size_t lo = static_cast<size_t>(__builtin_ctz(static_cast<unsigned>(FULL15 ^ used_v)));
        for (const auto& cp : ws.comps_by_lo[lo]) {
            if (used_v & cp.vmask) continue;
            uint8_t nd3 = static_cast<uint8_t>(d3 + cp.d3);
            uint8_t nuc = static_cast<uint8_t>(uc + cp.u_cnt);
            uint8_t nxc = static_cast<uint8_t>(xc + cp.x_cnt);
            if (nd3 > max_d3 || nuc > r || nxc > r) continue;
            self(self, static_cast<uint16_t>(used_v | cp.vmask), cm | cp.cmask, nd3, nuc, nxc);
        }
    };
    gen_rows(gen_rows, 0, 0, 0, 0, 0);

    if (ws.rows.size() < rem_colors) return false;

    std::sort(ws.rows.begin(), ws.rows.end(), [](const CompactRow& a, const CompactRow& b) {
        if (a.d != b.d) return a.d < b.d;
        if (a.cmask != b.cmask) return a.cmask < b.cmask;
        if (a.u_cnt != b.u_cnt) return a.u_cnt < b.u_cnt;
        return a.x_cnt < b.x_cnt;
    });
    ws.rows.erase(std::unique(ws.rows.begin(), ws.rows.end(), [](const CompactRow& a, const CompactRow& b) {
        return a.cmask == b.cmask && a.d == b.d && a.u_cnt == b.u_cnt && a.x_cnt == b.x_cnt;
    }), ws.rows.end());
    if (ws.rows.size() < rem_colors) return false;

    for (size_t c = 0; c < NUM_COLS; ++c) ws.col_rows[c].clear();
    for (uint32_t i = 0; i < static_cast<uint32_t>(ws.rows.size()); ++i) {
        __uint128_t m = ws.rows[i].cmask;
        while (m) {
            size_t c = ctz128(m);
            m ^= (__uint128_t(1) << c);
            ws.col_rows[c].push_back(i);
        }
    }
    for (size_t c = 0; c < NUM_COLS; ++c) {
        if (ws.col_rows[c].empty()) return false;
    }

    std::array<uint32_t, 13> picked{};
    bool valid_coloring_found = false;

    auto ec_dfs = [&](auto&& self, __uint128_t covered, size_t rem_c,
                      int rem_d, int rem_u, int rem_x) -> void {
        if (valid_coloring_found || stop_flag.load(std::memory_order_relaxed)) return;
        if (covered == ALL_COLS) {
            if (rem_c == 0 && rem_d == 0 && rem_u == 0 && rem_x == 0) {
                ++exact_covers_found;
                if (reconstruct_and_verify(pcs, tris, out_edges, B, r, max_d,
                                           ws.comps_by_lo, ws.rows, picked, rem_colors)) {
                    valid_coloring_found = true;
                }
            }
            return;
        }
        if (rem_c == 0 || rem_d < static_cast<int>(rem_c)) return;
        int max_d_now = rem_d - static_cast<int>(rem_c - 1);

        __uint128_t uncov = ALL_COLS ^ covered;
        size_t best_col = NUM_COLS;
        size_t best_cnt = ws.rows.size() + 1;
        __uint128_t tmp = uncov;
        while (tmp) {
            size_t c = ctz128(tmp);
            tmp ^= (__uint128_t(1) << c);
            size_t cnt = 0;
            for (uint32_t ri : ws.col_rows[c]) {
                const auto& rw = ws.rows[ri];
                if (rw.d > max_d_now) break;
                if ((rw.cmask & covered) == 0 && rw.u_cnt <= rem_u && rw.x_cnt <= rem_x) {
                    ++cnt;
                    if (cnt >= best_cnt) break;
                }
            }
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_col = c;
                if (cnt == 1) break;
            }
        }
        if (best_col == NUM_COLS) return;

        for (uint32_t ri : ws.col_rows[best_col]) {
            const auto& rw = ws.rows[ri];
            if (rw.d > max_d_now) break;
            if ((rw.cmask & covered) != 0) continue;
            if (rw.u_cnt > rem_u || rw.x_cnt > rem_x) continue;
            picked[rem_colors - rem_c] = ri;
            self(self, covered | rw.cmask, rem_c - 1,
                 rem_d - rw.d, rem_u - rw.u_cnt, rem_x - rw.x_cnt);
            if (valid_coloring_found) return;
        }
    };

    ec_dfs(ec_dfs, 0, rem_colors, 10, static_cast<int>(r), static_cast<int>(r));
    return valid_coloring_found;
}

// ============================================================================
// Stage 2C: 64-packing bit-parallel exact solver for t = 3, B = 30
// ============================================================================

struct Batch30Solver {
    static constexpr size_t BATCH_MAX = 64;
    static constexpr size_t NUM_COLS75 = 75;
    static constexpr __uint128_t ALL75 = (__uint128_t(1) << NUM_COLS75) - 1;

    struct Row5 { uint16_t s1, s2, s3; };

    // Per-system precomputed data (3 fixed parallel classes = 15 triangles)
    std::vector<PClass> cur_pcs;
    std::array<uint16_t, 15> fixed_vm{};
    __uint128_t fixed_em = 0;
    std::array<std::array<uint8_t, 3>, 15> inc_fixed{};
    std::array<std::pair<uint16_t, __uint128_t>, 45> fixed_bowties{};

    // Reusable batch buffers
    size_t count = 0;
    std::array<std::array<Tri, 15>, BATCH_MAX> b_extra{};
    std::array<std::array<uint16_t, 15>, BATCH_MAX> b_extra_vm{};
    std::array<std::array<uint16_t, 15>, BATCH_MAX> b_out_vm{};
    std::array<std::array<uint8_t, 15>, BATCH_MAX> b_inc_ex_cnt{};
    std::array<std::array<std::array<uint8_t, 5>, 15>, BATCH_MAX> b_inc_ex{};
    std::array<uint64_t, NUM5> avail5{};
    std::array<std::vector<Row5>, BATCH_MAX> rows5{};

    // Per-packing exact-cover buffers
    uint32_t cur_stamp = 0;
    std::array<uint32_t, NUM5> stamp{};
    std::array<uint8_t, NUM5> blk_cnt{};
    std::array<std::array<__uint128_t, 8>, NUM5> blk_cm{};
    std::vector<__uint128_t> ec_rows;
    std::array<std::vector<uint32_t>, NUM_COLS75> col_rows75;

    Batch30Solver() {
        for (auto& v : rows5) v.reserve(512);
        ec_rows.reserve(1024);
        for (auto& v : col_rows75) v.reserve(64);
    }

    void reset_system(const std::vector<PClass>& pcs) {
        cur_pcs = pcs;
        count = 0;
        fixed_em = 0;
        std::array<uint8_t, 15> fcnt{};
        size_t ti = 0;
        for (size_t p = 0; p < 3; ++p) {
            for (const auto& tr : pcs[p]) {
                uint16_t vm = tri_vmask(tr);
                fixed_vm[ti] = vm;
                fixed_em |= tri_emask(tr);
                for (uint8_t v : tr) inc_fixed[v][fcnt[v]++] = static_cast<uint8_t>(ti);
                ++ti;
            }
        }
        size_t fi = 0;
        for (size_t v = 0; v < 15; ++v) {
            for (size_t a = 0; a < 3; ++a) {
                uint8_t ta = inc_fixed[v][a];
                for (size_t b = a + 1; b < 3; ++b) {
                    uint8_t tb = inc_fixed[v][b];
                    uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[ta] | fixed_vm[tb])];
                    __uint128_t cm = (__uint128_t(1) << ta) | (__uint128_t(1) << tb) |
                                     (__uint128_t(1) << (60 + v));
                    fixed_bowties[fi++] = {s, cm};
                }
            }
        }
        if (fi != 45) std::abort();
    }

    void add_packing(const std::vector<Tri>& extra) {
        const size_t k = count++;
        __uint128_t em = fixed_em;
        b_inc_ex_cnt[k].fill(0);
        for (size_t j = 0; j < 15; ++j) {
            const Tri& tr = extra[j];
            b_extra[k][j] = tr;
            uint16_t vm = tri_vmask(tr);
            b_extra_vm[k][j] = vm;
            em |= tri_emask(tr);
            for (uint8_t v : tr) {
                uint8_t c = b_inc_ex_cnt[k][v]++;
                b_inc_ex[k][v][c] = static_cast<uint8_t>(j);
            }
        }
        size_t wi = 0;
        for (size_t u = 0; u < N; ++u) {
            for (size_t v = u + 1; v < N; ++v) {
                if (!((em >> eid_of(u, v)) & 1)) {
                    b_out_vm[k][wi++] = static_cast<uint16_t>((1u << u) | (1u << v));
                }
            }
        }
        if (wi != 15) std::abort();
    }

    bool flush(SolverWorkspace& ws,
               uint64_t& exact_covers_found,
               uint64_t& prefiltered_out,
               const std::atomic<bool>& stop_flag) {
        if (count == 0) return false;
        const size_t K = count;
        count = 0;
        if (stop_flag.load(std::memory_order_relaxed)) return false;

        avail5.fill(0);
        const uint64_t all_k_mask = (K == 64) ? ~0ULL : ((1ULL << K) - 1ULL);
        for (const auto& fb : fixed_bowties) {
            avail5[fb.first] |= all_k_mask;
        }

        for (size_t k = 0; k < K; ++k) {
            const uint64_t bit = 1ULL << k;
            rows5[k].clear();
            // (fixed, extra) and (extra, extra) bowties
            for (size_t v = 0; v < 15; ++v) {
                const uint8_t ec = b_inc_ex_cnt[k][v];
                for (uint8_t ei = 0; ei < ec; ++ei) {
                    uint16_t evm = b_extra_vm[k][b_inc_ex[k][v][ei]];
                    for (size_t fi = 0; fi < 3; ++fi) {
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[inc_fixed[v][fi]] | evm)];
                        avail5[s] |= bit;
                    }
                    for (uint8_t ej = static_cast<uint8_t>(ei + 1); ej < ec; ++ej) {
                        uint16_t evm2 = b_extra_vm[k][b_inc_ex[k][v][ej]];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(evm | evm2)];
                        avail5[s] |= bit;
                    }
                }
            }
            // (extra_j, out_w) pairs
            for (size_t j = 0; j < 15; ++j) {
                uint16_t ev = b_extra_vm[k][j];
                for (size_t w = 0; w < 15; ++w) {
                    uint16_t ov = b_out_vm[k][w];
                    if ((ev & ov) == 0) {
                        avail5[G_TAB5.id5[static_cast<uint16_t>(ev | ov)]] |= bit;
                    }
                }
            }
        }

        // 64-way bit-parallel scan over all 126,126 canonical 5-subset 3-partitions
        for (size_t s1 = 0; s1 < NUM5; ++s1) {
            uint64_t a1 = avail5[s1];
            if (!a1) continue;
            const uint32_t beg = G_TAB5.s1_start[s1];
            const uint32_t end = G_TAB5.s1_start[s1 + 1];
            for (uint32_t idx = beg; idx < end; ++idx) {
                uint16_t s2 = G_TAB5.pair23[idx].first;
                uint64_t a12 = a1 & avail5[s2];
                if (!a12) continue;
                uint16_t s3 = G_TAB5.pair23[idx].second;
                uint64_t m = a12 & avail5[s3];
                while (m) {
                    unsigned k = static_cast<unsigned>(__builtin_ctzll(m));
                    m &= m - 1ULL;
                    rows5[k].push_back({static_cast<uint16_t>(s1), s2, s3});
                }
            }
        }

        // Per-packing exact cover on the discovered 3-partitions
        for (size_t k = 0; k < K; ++k) {
            if (stop_flag.load(std::memory_order_relaxed)) return false;
            // A 5-set contains at most two packed triangles: three would
            // leave one edge of K_5, but the leftover degrees must all be even.
            // With two triangles, the pair outside either triangle is an edge
            // of the other, so only their bowtie is possible. With one
            // triangle, only its pair with the two remaining vertices is
            // possible. Each 5-set thus gives at most one ordinary block,
            // and the 10 colors must use distinct 5-set partitions.
            if (rows5[k].size() < 10) {
                ++prefiltered_out;
                continue;
            }
            ++cur_stamp;
            if (cur_stamp == 0) { stamp.fill(0); cur_stamp = 1; }
            auto add_blk = [&](uint16_t s, __uint128_t cm) {
                if (stamp[s] != cur_stamp) {
                    stamp[s] = cur_stamp;
                    blk_cnt[s] = 0;
                }
                if (blk_cnt[s] >= 8) std::abort();
                blk_cm[s][blk_cnt[s]++] = cm;
            };

            for (const auto& fb : fixed_bowties) add_blk(fb.first, fb.second);
            for (size_t v = 0; v < 15; ++v) {
                const uint8_t ec = b_inc_ex_cnt[k][v];
                const __uint128_t mv = (__uint128_t(1) << (60 + v));
                for (uint8_t ei = 0; ei < ec; ++ei) {
                    uint8_t ej_id = b_inc_ex[k][v][ei];
                    uint16_t evm = b_extra_vm[k][ej_id];
                    __uint128_t em1 = (__uint128_t(1) << (15 + ej_id)) | mv;
                    for (size_t fi = 0; fi < 3; ++fi) {
                        uint8_t ft = inc_fixed[v][fi];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[ft] | evm)];
                        add_blk(s, em1 | (__uint128_t(1) << ft));
                    }
                    for (uint8_t ej = static_cast<uint8_t>(ei + 1); ej < ec; ++ej) {
                        uint8_t ej2 = b_inc_ex[k][v][ej];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(evm | b_extra_vm[k][ej2])];
                        add_blk(s, em1 | (__uint128_t(1) << (15 + ej2)));
                    }
                }
            }
            for (size_t j = 0; j < 15; ++j) {
                uint16_t ev = b_extra_vm[k][j];
                __uint128_t chm = (__uint128_t(1) << (30 + j));
                for (size_t w = 0; w < 15; ++w) {
                    uint16_t ov = b_out_vm[k][w];
                    if ((ev & ov) == 0) {
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(ev | ov)];
                        add_blk(s, chm | (__uint128_t(1) << (45 + w)));
                    }
                }
            }

            ec_rows.clear();
            __uint128_t union_cols = 0;
            for (const auto& r5 : rows5[k]) {
                const uint8_t c1 = blk_cnt[r5.s1];
                const uint8_t c2 = blk_cnt[r5.s2];
                const uint8_t c3 = blk_cnt[r5.s3];
                for (uint8_t i1 = 0; i1 < c1; ++i1) {
                    __uint128_t m1 = blk_cm[r5.s1][i1];
                    for (uint8_t i2 = 0; i2 < c2; ++i2) {
                        __uint128_t m12 = m1 | blk_cm[r5.s2][i2];
                        for (uint8_t i3 = 0; i3 < c3; ++i3) {
                            __uint128_t m123 = m12 | blk_cm[r5.s3][i3];
                            ec_rows.push_back(m123);
                            union_cols |= m123;
                        }
                    }
                }
            }

            if (union_cols != ALL75 || ec_rows.size() < 10) {
                ++prefiltered_out;
                continue;
            }

            // Deduplicate identical 75-bit column masks (e.g. regrouped (extra+out) pairs)
            std::sort(ec_rows.begin(), ec_rows.end());
            ec_rows.erase(std::unique(ec_rows.begin(), ec_rows.end()), ec_rows.end());
            const size_t R = ec_rows.size();
            if (R < 10) {
                ++prefiltered_out;
                continue;
            }

            bool has_ec = false;
            if (R <= 512) {
                const size_t W = (R + 63) / 64;
                std::array<std::array<uint64_t, 8>, NUM_COLS75> col_bits{};
                for (size_t ri = 0; ri < R; ++ri) {
                    const size_t wd = ri >> 6;
                    const uint64_t bt = 1ULL << (ri & 63u);
                    __uint128_t m = ec_rows[ri];
                    while (m) {
                        size_t c = ctz128(m);
                        m ^= (__uint128_t(1) << c);
                        col_bits[c][wd] |= bt;
                    }
                }
                std::array<uint64_t, 8> init_avail{};
                for (size_t w = 0; w < W; ++w) init_avail[w] = ~0ULL;
                if (R % 64 != 0) init_avail[W - 1] = (1ULL << (R % 64)) - 1ULL;

                auto dfs_bits = [&](auto&& self, __uint128_t covered, size_t rem_c,
                                    const std::array<uint64_t, 8>& avail) -> void {
                    if (has_ec) return;
                    if (covered == ALL75) {
                        if (rem_c == 0) has_ec = true;
                        return;
                    }
                    if (rem_c == 0) return;
                    __uint128_t uncov = ALL75 ^ covered;
                    size_t best_c = NUM_COLS75;
                    size_t best_cnt = R + 1;
                    __uint128_t tmp = uncov;
                    while (tmp) {
                        size_t c = ctz128(tmp);
                        tmp ^= (__uint128_t(1) << c);
                        size_t cnt = 0;
                        for (size_t w = 0; w < W; ++w) {
                            cnt += static_cast<size_t>(__builtin_popcountll(avail[w] & col_bits[c][w]));
                        }
                        if (cnt == 0) return;
                        if (cnt < best_cnt) {
                            best_cnt = cnt;
                            best_c = c;
                            if (cnt == 1) break;
                        }
                    }
                    if (best_c == NUM_COLS75) return;
                    for (size_t w = 0; w < W; ++w) {
                        uint64_t cand = avail[w] & col_bits[best_c][w];
                        while (cand) {
                            size_t ri = (w << 6) + static_cast<size_t>(__builtin_ctzll(cand));
                            cand &= cand - 1ULL;
                            std::array<uint64_t, 8> next_av = avail;
                            __uint128_t cm = ec_rows[ri];
                            while (cm) {
                                size_t cc = ctz128(cm);
                                cm ^= (__uint128_t(1) << cc);
                                for (size_t ww = 0; ww < W; ++ww) next_av[ww] &= ~col_bits[cc][ww];
                            }
                            self(self, covered | ec_rows[ri], rem_c - 1, next_av);
                            if (has_ec) return;
                        }
                    }
                };
                dfs_bits(dfs_bits, 0, 10, init_avail);
            } else {
                // Fallback for R > 512 (rare): directly verify via full solver
                has_ec = true;
            }

            if (has_ec) {
                // Rare exact-cover hit: run full solver + K_4 verification
                std::vector<Tri> ex_vec(b_extra[k].begin(), b_extra[k].end());
                uint64_t dummy_pf = 0;
                if (solve_packing(cur_pcs, ex_vec, ws, exact_covers_found, dummy_pf, stop_flag)) {
                    return true;
                }
            }
        }
        return false;
    }
};

// ============================================================================
// Stage 2D: 64-packing bit-parallel exact solver for t = 3, B = 31
// ============================================================================

struct Batch31Solver {
    static constexpr size_t BATCH_MAX = 64;
    static constexpr size_t NUM_COLS74 = 74; // 31 base + 16 cherry + 12 out + 15 mark
    static constexpr __uint128_t ALL74 = (__uint128_t(1) << NUM_COLS74) - 1;

    struct Row5 { uint16_t s1, s2, s3; };
    struct Row74 {
        __uint128_t cm;
        uint8_t ux; // bit0 = x, bit1 = u
        bool operator<(const Row74& o) const {
            if (cm != o.cm) return cm < o.cm;
            return ux < o.ux;
        }
        bool operator==(const Row74& o) const { return cm == o.cm && ux == o.ux; }
    };

    std::vector<PClass> cur_pcs;
    std::array<uint16_t, 15> fixed_vm{};
    __uint128_t fixed_em = 0;
    std::array<std::array<uint8_t, 3>, 15> inc_fixed{};
    std::array<std::pair<uint16_t, __uint128_t>, 45> fixed_bowties{};

    size_t count = 0;
    std::array<std::array<Tri, 16>, BATCH_MAX> b_extra{};
    std::array<std::array<uint16_t, 16>, BATCH_MAX> b_extra_vm{};
    std::array<std::array<uint16_t, 12>, BATCH_MAX> b_out_vm{};
    std::array<std::array<uint8_t, 15>, BATCH_MAX> b_inc_ex_cnt{};
    std::array<std::array<std::array<uint8_t, 5>, 15>, BATCH_MAX> b_inc_ex{};
    std::array<uint64_t, NUM5> avail5{};
    std::array<std::vector<Row5>, BATCH_MAX> rows5{};

    uint32_t cur_stamp = 0;
    std::array<uint32_t, NUM5> stamp{};
    std::array<uint8_t, NUM5> blk_cnt{};
    std::array<std::array<__uint128_t, 8>, NUM5> blk_cm{};
    std::vector<Row74> ec_rows;

    Batch31Solver() {
        for (auto& v : rows5) v.reserve(512);
        ec_rows.reserve(1024);
    }

    void reset_system(const std::vector<PClass>& pcs) {
        cur_pcs = pcs;
        count = 0;
        fixed_em = 0;
        std::array<uint8_t, 15> fcnt{};
        size_t ti = 0;
        for (size_t p = 0; p < 3; ++p) {
            for (const auto& tr : pcs[p]) {
                uint16_t vm = tri_vmask(tr);
                fixed_vm[ti] = vm;
                fixed_em |= tri_emask(tr);
                for (uint8_t v : tr) inc_fixed[v][fcnt[v]++] = static_cast<uint8_t>(ti);
                ++ti;
            }
        }
        size_t fi = 0;
        for (size_t v = 0; v < 15; ++v) {
            for (size_t a = 0; a < 3; ++a) {
                uint8_t ta = inc_fixed[v][a];
                for (size_t b = a + 1; b < 3; ++b) {
                    uint8_t tb = inc_fixed[v][b];
                    uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[ta] | fixed_vm[tb])];
                    __uint128_t cm = (__uint128_t(1) << ta) | (__uint128_t(1) << tb) |
                                     (__uint128_t(1) << (59 + v));
                    fixed_bowties[fi++] = {s, cm};
                }
            }
        }
        if (fi != 45) std::abort();
    }

    void add_packing(const std::vector<Tri>& extra) {
        const size_t k = count++;
        __uint128_t em = fixed_em;
        b_inc_ex_cnt[k].fill(0);
        for (size_t j = 0; j < 16; ++j) {
            const Tri& tr = extra[j];
            b_extra[k][j] = tr;
            uint16_t vm = tri_vmask(tr);
            b_extra_vm[k][j] = vm;
            em |= tri_emask(tr);
            for (uint8_t v : tr) {
                uint8_t c = b_inc_ex_cnt[k][v]++;
                b_inc_ex[k][v][c] = static_cast<uint8_t>(j);
            }
        }
        size_t wi = 0;
        for (size_t u = 0; u < N; ++u) {
            for (size_t v = u + 1; v < N; ++v) {
                if (!((em >> eid_of(u, v)) & 1)) {
                    b_out_vm[k][wi++] = static_cast<uint16_t>((1u << u) | (1u << v));
                }
            }
        }
        if (wi != 12) std::abort();
    }

    bool flush(SolverWorkspace& ws,
               uint64_t& exact_covers_found,
               uint64_t& prefiltered_out,
               const std::atomic<bool>& stop_flag) {
        if (count == 0) return false;
        const size_t K = count;
        count = 0;
        if (stop_flag.load(std::memory_order_relaxed)) return false;

        avail5.fill(0);
        const uint64_t all_k_mask = (K == 64) ? ~0ULL : ((1ULL << K) - 1ULL);
        for (const auto& fb : fixed_bowties) avail5[fb.first] |= all_k_mask;

        for (size_t k = 0; k < K; ++k) {
            const uint64_t bit = 1ULL << k;
            rows5[k].clear();
            for (size_t v = 0; v < 15; ++v) {
                const uint8_t ec = b_inc_ex_cnt[k][v];
                for (uint8_t ei = 0; ei < ec; ++ei) {
                    uint16_t evm = b_extra_vm[k][b_inc_ex[k][v][ei]];
                    for (size_t fi = 0; fi < 3; ++fi) {
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[inc_fixed[v][fi]] | evm)];
                        avail5[s] |= bit;
                    }
                    for (uint8_t ej = static_cast<uint8_t>(ei + 1); ej < ec; ++ej) {
                        uint16_t evm2 = b_extra_vm[k][b_inc_ex[k][v][ej]];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(evm | evm2)];
                        avail5[s] |= bit;
                    }
                }
            }
            for (size_t j = 0; j < 16; ++j) {
                uint16_t ev = b_extra_vm[k][j];
                for (size_t w = 0; w < 12; ++w) {
                    uint16_t ov = b_out_vm[k][w];
                    if ((ev & ov) == 0) {
                        avail5[G_TAB5.id5[static_cast<uint16_t>(ev | ov)]] |= bit;
                    }
                }
            }
        }

        for (size_t s1 = 0; s1 < NUM5; ++s1) {
            uint64_t a1 = avail5[s1];
            if (!a1) continue;
            const uint32_t beg = G_TAB5.s1_start[s1];
            const uint32_t end = G_TAB5.s1_start[s1 + 1];
            for (uint32_t idx = beg; idx < end; ++idx) {
                uint16_t s2 = G_TAB5.pair23[idx].first;
                uint64_t a12 = a1 & avail5[s2];
                if (!a12) continue;
                uint16_t s3 = G_TAB5.pair23[idx].second;
                uint64_t m = a12 & avail5[s3];
                while (m) {
                    unsigned k = static_cast<unsigned>(__builtin_ctzll(m));
                    m &= m - 1ULL;
                    rows5[k].push_back({static_cast<uint16_t>(s1), s2, s3});
                }
            }
        }

        for (size_t k = 0; k < K; ++k) {
            if (stop_flag.load(std::memory_order_relaxed)) return false;
            // The totals of u and x are both 1. At most two colors have
            // nonzero u or x, so at least eight use ordinary partitions.
            // As in B = 30, each such partition specifies at most one row.
            if (rows5[k].size() < 8) {
                ++prefiltered_out;
                continue;
            }
            ++cur_stamp;
            if (cur_stamp == 0) { stamp.fill(0); cur_stamp = 1; }
            auto add_blk = [&](uint16_t s, __uint128_t cm) {
                if (stamp[s] != cur_stamp) {
                    stamp[s] = cur_stamp;
                    blk_cnt[s] = 0;
                }
                if (blk_cnt[s] >= 8) std::abort();
                blk_cm[s][blk_cnt[s]++] = cm;
            };

            for (const auto& fb : fixed_bowties) add_blk(fb.first, fb.second);
            for (size_t v = 0; v < 15; ++v) {
                const uint8_t ec = b_inc_ex_cnt[k][v];
                const __uint128_t mv = (__uint128_t(1) << (59 + v));
                for (uint8_t ei = 0; ei < ec; ++ei) {
                    uint8_t ej_id = b_inc_ex[k][v][ei];
                    uint16_t evm = b_extra_vm[k][ej_id];
                    __uint128_t em1 = (__uint128_t(1) << (15 + ej_id)) | mv;
                    for (size_t fi = 0; fi < 3; ++fi) {
                        uint8_t ft = inc_fixed[v][fi];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(fixed_vm[ft] | evm)];
                        add_blk(s, em1 | (__uint128_t(1) << ft));
                    }
                    for (uint8_t ej = static_cast<uint8_t>(ei + 1); ej < ec; ++ej) {
                        uint8_t ej2 = b_inc_ex[k][v][ej];
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(evm | b_extra_vm[k][ej2])];
                        add_blk(s, em1 | (__uint128_t(1) << (15 + ej2)));
                    }
                }
            }
            for (size_t j = 0; j < 16; ++j) {
                uint16_t ev = b_extra_vm[k][j];
                __uint128_t chm = (__uint128_t(1) << (31 + j));
                for (size_t w = 0; w < 12; ++w) {
                    uint16_t ov = b_out_vm[k][w];
                    if ((ev & ov) == 0) {
                        uint16_t s = G_TAB5.id5[static_cast<uint16_t>(ev | ov)];
                        add_blk(s, chm | (__uint128_t(1) << (47 + w)));
                    }
                }
            }

            ec_rows.clear();
            __uint128_t union_cols = 0;

            // 1. (u=0, x=0) rows from rows5[k]
            for (const auto& r5 : rows5[k]) {
                const uint8_t c1 = blk_cnt[r5.s1];
                const uint8_t c2 = blk_cnt[r5.s2];
                const uint8_t c3 = blk_cnt[r5.s3];
                for (uint8_t i1 = 0; i1 < c1; ++i1) {
                    __uint128_t m1 = blk_cm[r5.s1][i1];
                    for (uint8_t i2 = 0; i2 < c2; ++i2) {
                        __uint128_t m12 = m1 | blk_cm[r5.s2][i2];
                        for (uint8_t i3 = 0; i3 < c3; ++i3) {
                            __uint128_t m123 = m12 | blk_cm[r5.s3][i3];
                            ec_rows.push_back({m123, 0});
                            union_cols |= m123;
                        }
                    }
                }
            }

            // 2. (u=0, x=1) rows: marked 3-star (7v) + extra_tri (3v) + active5 (5v)
            std::array<uint16_t, 31> all_vm{};
            for (size_t i = 0; i < 15; ++i) all_vm[i] = fixed_vm[i];
            for (size_t j = 0; j < 16; ++j) all_vm[15 + j] = b_extra_vm[k][j];

            for (size_t v = 0; v < 15; ++v) {
                std::array<uint8_t, 7> inc{};
                size_t deg = 0;
                for (size_t fi = 0; fi < 3; ++fi) inc[deg++] = inc_fixed[v][fi];
                for (uint8_t ei = 0; ei < b_inc_ex_cnt[k][v]; ++ei)
                    inc[deg++] = static_cast<uint8_t>(15 + b_inc_ex[k][v][ei]);
                const __uint128_t mv = (__uint128_t(1) << (59 + v));
                for (size_t a = 0; a < deg; ++a) {
                    uint8_t ta = inc[a];
                    uint16_t vma = all_vm[ta];
                    for (size_t b = a + 1; b < deg; ++b) {
                        uint8_t tb = inc[b];
                        uint16_t vmab = static_cast<uint16_t>(vma | all_vm[tb]);
                        for (size_t c = b + 1; c < deg; ++c) {
                            uint8_t tc = inc[c];
                            uint16_t m7 = static_cast<uint16_t>(vmab | all_vm[tc]);
                            __uint128_t cm7 = mv | (__uint128_t(1) << ta) |
                                              (__uint128_t(1) << tb) | (__uint128_t(1) << tc);
                            for (size_t j = 0; j < 16; ++j) {
                                uint16_t ev = b_extra_vm[k][j];
                                if (m7 & ev) continue;
                                uint16_t rem5 = static_cast<uint16_t>(FULL15 ^ (m7 | ev));
                                uint16_t s = G_TAB5.id5[rem5];
                                if (stamp[s] == cur_stamp) {
                                    __uint128_t cm10 = cm7 | (__uint128_t(1) << (31 + j));
                                    for (uint8_t ib = 0; ib < blk_cnt[s]; ++ib) {
                                        __uint128_t full_cm = cm10 | blk_cm[s][ib];
                                        ec_rows.push_back({full_cm, 1});
                                        union_cols |= full_cm;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 3. (u=1, x=0): isolated v (1v) + 3 disjoint extra_tris (9v) + active5 (5v)
            // 4. (u=1, x=1): 1 base_tri (3v) + 4 disjoint extra_tris (12v)
            for (size_t j1 = 0; j1 < 16; ++j1) {
                uint16_t m1 = b_extra_vm[k][j1];
                __uint128_t c1 = (__uint128_t(1) << (31 + j1));
                for (size_t j2 = j1 + 1; j2 < 16; ++j2) {
                    uint16_t ev2 = b_extra_vm[k][j2];
                    if (m1 & ev2) continue;
                    uint16_t m12 = static_cast<uint16_t>(m1 | ev2);
                    __uint128_t c12 = c1 | (__uint128_t(1) << (31 + j2));
                    for (size_t j3 = j2 + 1; j3 < 16; ++j3) {
                        uint16_t ev3 = b_extra_vm[k][j3];
                        if (m12 & ev3) continue;
                        uint16_t m123 = static_cast<uint16_t>(m12 | ev3);
                        __uint128_t c123 = c12 | (__uint128_t(1) << (31 + j3));
                        uint16_t rem6 = static_cast<uint16_t>(FULL15 ^ m123);
                        // (u=1, x=0)
                        uint16_t tmp6 = rem6;
                        while (tmp6) {
                            uint16_t vbit = static_cast<uint16_t>(tmp6 & static_cast<uint16_t>(-tmp6));
                            tmp6 ^= vbit;
                            uint16_t s = G_TAB5.id5[static_cast<uint16_t>(rem6 ^ vbit)];
                            if (stamp[s] == cur_stamp) {
                                for (uint8_t ib = 0; ib < blk_cnt[s]; ++ib) {
                                    __uint128_t full_cm = c123 | blk_cm[s][ib];
                                    ec_rows.push_back({full_cm, 2});
                                    union_cols |= full_cm;
                                }
                            }
                        }
                        // (u=1, x=1)
                        for (size_t j4 = j3 + 1; j4 < 16; ++j4) {
                            uint16_t ev4 = b_extra_vm[k][j4];
                            if (m123 & ev4) continue;
                            uint16_t rem3 = static_cast<uint16_t>(rem6 ^ ev4);
                            for (size_t t = 0; t < 31; ++t) {
                                if (all_vm[t] == rem3) {
                                    __uint128_t full_cm = c123 | (__uint128_t(1) << (31 + j4)) |
                                                          (__uint128_t(1) << t);
                                    ec_rows.push_back({full_cm, 3});
                                    union_cols |= full_cm;
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if (union_cols != ALL74 || ec_rows.size() < 10) {
                ++prefiltered_out;
                continue;
            }

            std::sort(ec_rows.begin(), ec_rows.end());
            ec_rows.erase(std::unique(ec_rows.begin(), ec_rows.end()), ec_rows.end());
            const size_t R = ec_rows.size();
            if (R < 10) {
                ++prefiltered_out;
                continue;
            }

            bool has_ec = false;
            if (R <= 512) {
                const size_t W = (R + 63) / 64;
                std::array<std::array<uint64_t, 8>, NUM_COLS74> col_bits{};
                std::array<uint64_t, 8> mask_u0{};
                std::array<uint64_t, 8> mask_x0{};
                for (size_t ri = 0; ri < R; ++ri) {
                    const size_t wd = ri >> 6;
                    const uint64_t bt = 1ULL << (ri & 63u);
                    if ((ec_rows[ri].ux & 2u) == 0) mask_u0[wd] |= bt;
                    if ((ec_rows[ri].ux & 1u) == 0) mask_x0[wd] |= bt;
                    __uint128_t m = ec_rows[ri].cm;
                    while (m) {
                        size_t c = ctz128(m);
                        m ^= (__uint128_t(1) << c);
                        col_bits[c][wd] |= bt;
                    }
                }
                std::array<uint64_t, 8> init_avail{};
                for (size_t w = 0; w < W; ++w) init_avail[w] = ~0ULL;
                if (R % 64 != 0) init_avail[W - 1] = (1ULL << (R % 64)) - 1ULL;

                auto dfs_bits = [&](auto&& self, __uint128_t covered, size_t rem_c,
                                    uint8_t rem_u, uint8_t rem_x,
                                    const std::array<uint64_t, 8>& avail) -> void {
                    if (has_ec) return;
                    if (covered == ALL74) {
                        if (rem_c == 0 && rem_u == 0 && rem_x == 0) has_ec = true;
                        return;
                    }
                    if (rem_c == 0) return;
                    __uint128_t uncov = ALL74 ^ covered;
                    size_t best_c = NUM_COLS74;
                    size_t best_cnt = R + 1;
                    __uint128_t tmp = uncov;
                    while (tmp) {
                        size_t c = ctz128(tmp);
                        tmp ^= (__uint128_t(1) << c);
                        size_t cnt = 0;
                        for (size_t w = 0; w < W; ++w) {
                            cnt += static_cast<size_t>(__builtin_popcountll(avail[w] & col_bits[c][w]));
                        }
                        if (cnt == 0) return;
                        if (cnt < best_cnt) {
                            best_cnt = cnt;
                            best_c = c;
                            if (cnt == 1) break;
                        }
                    }
                    if (best_c == NUM_COLS74) return;
                    for (size_t w = 0; w < W; ++w) {
                        uint64_t cand = avail[w] & col_bits[best_c][w];
                        while (cand) {
                            size_t ri = (w << 6) + static_cast<size_t>(__builtin_ctzll(cand));
                            cand &= cand - 1ULL;
                            const uint8_t ux = ec_rows[ri].ux;
                            const uint8_t nu = static_cast<uint8_t>(rem_u - ((ux >> 1) & 1u));
                            const uint8_t nx = static_cast<uint8_t>(rem_x - (ux & 1u));
                            std::array<uint64_t, 8> next_av = avail;
                            if (ux & 2u) {
                                for (size_t ww = 0; ww < W; ++ww) next_av[ww] &= mask_u0[ww];
                            }
                            if (ux & 1u) {
                                for (size_t ww = 0; ww < W; ++ww) next_av[ww] &= mask_x0[ww];
                            }
                            __uint128_t cm = ec_rows[ri].cm;
                            while (cm) {
                                size_t cc = ctz128(cm);
                                cm ^= (__uint128_t(1) << cc);
                                for (size_t ww = 0; ww < W; ++ww) next_av[ww] &= ~col_bits[cc][ww];
                            }
                            self(self, covered | ec_rows[ri].cm, rem_c - 1, nu, nx, next_av);
                            if (has_ec) return;
                        }
                    }
                };
                dfs_bits(dfs_bits, 0, 10, 1, 1, init_avail);
            } else {
                has_ec = true;
            }

            if (has_ec) {
                std::vector<Tri> ex_vec(b_extra[k].begin(), b_extra[k].end());
                uint64_t dummy_pf = 0;
                if (solve_packing(cur_pcs, ex_vec, ws, exact_covers_found, dummy_pf, stop_flag)) {
                    return true;
                }
            }
        }
        return false;
    }
};

// ============================================================================
// Stage 3: Tomita color-ordered enumeration of extra-triangle packings
// ============================================================================

template <typename Callback>
void enumerate_packings_tomita(const std::vector<Tri>& rtris,
                               size_t min_k, size_t max_k,
                               const std::atomic<bool>& stop_flag,
                               Callback&& on_packing) {
    const size_t M = rtris.size();
    if (M < min_k) return;
    if (M > 128) std::abort();

    std::vector<__uint128_t> emask(M);
    for (size_t i = 0; i < M; ++i) emask[i] = tri_emask(rtris[i]);

    std::vector<__uint128_t> non_nbr(M, 0);
    for (size_t i = 0; i < M; ++i) {
        __uint128_t m = 0;
        for (size_t j = 0; j < M; ++j) {
            if (i != j && (emask[i] & emask[j]) == 0) m |= (__uint128_t(1) << j);
        }
        non_nbr[i] = m;
    }

    std::vector<Tri> cur;
    cur.reserve(max_k);

    auto dfs = [&](auto&& self, __uint128_t cand) -> void {
        if (stop_flag.load(std::memory_order_relaxed)) return;
        if (cur.size() >= min_k && cur.size() <= max_k) {
            on_packing(cur);
        }
        if (cur.size() == max_k || cand == 0) return;

        size_t need = (cur.size() < min_k) ? (min_k - cur.size()) : 1;
        if (static_cast<size_t>(pop128(cand)) < need) return;

        std::array<uint8_t, 128> order{};
        std::array<uint8_t, 128> color{};
        size_t k = 0;
        uint8_t cnum = 0;
        __uint128_t rem = cand;
        while (rem) {
            ++cnum;
            __uint128_t avail = rem;
            while (avail) {
                size_t v = ctz128(avail);
                rem ^= (__uint128_t(1) << v);
                avail &= ~(non_nbr[v] | (__uint128_t(1) << v));
                order[k] = static_cast<uint8_t>(v);
                color[k] = cnum;
                ++k;
            }
        }

        for (size_t i = k; i-- > 0;) {
            if (cur.size() + color[i] < min_k) break;
            if (stop_flag.load(std::memory_order_relaxed)) return;
            size_t v = order[i];
            cand ^= (__uint128_t(1) << v);
            cur.push_back(rtris[v]);
            self(self, cand & non_nbr[v]);
            cur.pop_back();
        }
    };

    __uint128_t all_m = (M == 128) ? ~__uint128_t(0) : ((__uint128_t(1) << M) - 1);
    dfs(dfs, all_m);
}

std::vector<Tri> get_residual_triangles(const std::array<uint16_t, N>& used_adj) {
    std::vector<Tri> rtris;
    for (size_t a = 0; a < N; ++a)
        for (size_t b = a + 1; b < N; ++b) {
            if ((used_adj[a] >> b) & 1u) continue;
            for (size_t c = b + 1; c < N; ++c) {
                if (((used_adj[a] >> c) & 1u) || ((used_adj[b] >> c) & 1u)) continue;
                rtris.push_back({static_cast<uint8_t>(a), static_cast<uint8_t>(b), static_cast<uint8_t>(c)});
            }
        }
    return rtris;
}

// ============================================================================
// Stage 0: Upper bound a(15) <= 14 (tabu search + direct 1,365-K_4 verifier)
// ============================================================================

bool prove_upper_bound_k14(const std::atomic<bool>& stop_flag) {
    auto t0 = std::chrono::steady_clock::now();
    constexpr size_t K = 14;
    constexpr size_t M_EDGES = N * (N - 1) / 2;                      // 105
    constexpr size_t Q_K4 = N * (N - 1) * (N - 2) * (N - 3) / 24;    // 1365

    auto k4_pen = [](int distinct) -> int {
        return (distinct < 5) ? (5 - distinct) : 0;
    };

    std::array<std::array<size_t, N>, N> edge_id{};
    {
        size_t idx = 0;
        for (size_t i = 0; i < N; ++i) {
            edge_id[i][i] = M_EDGES;
            for (size_t j = i + 1; j < N; ++j) {
                edge_id[i][j] = edge_id[j][i] = idx++;
            }
        }
    }

    std::array<std::array<size_t, 6>, Q_K4> k4_edges{};
    std::array<std::vector<size_t>, M_EDGES> edge_k4{};
    {
        size_t qi = 0;
        for (size_t a = 0; a < N; ++a)
            for (size_t b = a + 1; b < N; ++b)
                for (size_t c = b + 1; c < N; ++c)
                    for (size_t d = c + 1; d < N; ++d) {
                        std::array<size_t, 6> es = {
                            edge_id[a][b], edge_id[a][c], edge_id[a][d],
                            edge_id[b][c], edge_id[b][d], edge_id[c][d]
                        };
                        k4_edges[qi] = es;
                        for (size_t e : es) edge_k4[e].push_back(qi);
                        ++qi;
                    }
    }

    std::mt19937_64 rng(20261218ULL);
    std::array<uint8_t, M_EDGES> col{};
    std::array<std::array<uint8_t, K>, Q_K4> q_cnt{};
    std::array<int, Q_K4> q_dist{};
    std::array<std::array<int, K>, M_EDGES> tabu{};

    constexpr int MAX_RESTARTS = 100;
    constexpr int MAX_ITERS = 30000;

    for (int restart = 0; restart < MAX_RESTARTS; ++restart) {
        for (size_t e = 0; e < M_EDGES; ++e) {
            col[e] = static_cast<uint8_t>(rng() % K);
            tabu[e].fill(0);
        }
        int energy = 0;
        for (size_t q = 0; q < Q_K4; ++q) {
            q_cnt[q].fill(0);
            int d = 0;
            for (size_t e : k4_edges[q]) {
                uint8_t c = col[e];
                if (q_cnt[q][c] == 0) ++d;
                ++q_cnt[q][c];
            }
            q_dist[q] = d;
            energy += k4_pen(d);
        }
        int best_energy = energy;

        for (int iter = 1; iter <= MAX_ITERS && energy > 0; ++iter) {
            if (stop_flag.load(std::memory_order_relaxed)) return false;
            std::array<bool, M_EDGES> in_bad{};
            for (size_t q = 0; q < Q_K4; ++q) {
                if (q_dist[q] < 5) {
                    for (size_t e : k4_edges[q]) in_bad[e] = true;
                }
            }

            int best_delta = 1000000000;
            size_t best_e = M_EDGES;
            uint8_t best_c = 0;
            uint64_t ties = 0;

            for (size_t e = 0; e < M_EDGES; ++e) {
                if (!in_bad[e]) continue;
                uint8_t old_c = col[e];
                for (uint8_t new_c = 0; new_c < K; ++new_c) {
                    if (new_c == old_c) continue;
                    int delta = 0;
                    for (size_t q : edge_k4[e]) {
                        int d = q_dist[q];
                        int nd = d;
                        if (q_cnt[q][old_c] == 1) --nd;
                        if (q_cnt[q][new_c] == 0) ++nd;
                        delta += k4_pen(nd) - k4_pen(d);
                    }
                    bool is_tabu = (tabu[e][new_c] >= iter);
                    if (is_tabu && energy + delta >= best_energy) continue;
                    if (delta < best_delta) {
                        best_delta = delta;
                        best_e = e;
                        best_c = new_c;
                        ties = 1;
                    } else if (delta == best_delta) {
                        ++ties;
                        if (rng() % ties == 0) {
                            best_e = e;
                            best_c = new_c;
                        }
                    }
                }
            }

            if (best_e == M_EDGES) break;
            uint8_t old_c = col[best_e];
            col[best_e] = best_c;
            energy += best_delta;
            for (size_t q : edge_k4[best_e]) {
                if (--q_cnt[q][old_c] == 0) --q_dist[q];
                if (q_cnt[q][best_c]++ == 0) ++q_dist[q];
            }
            int tenure = 7 + static_cast<int>(rng() % 11);
            tabu[best_e][old_c] = iter + tenure;
            if (energy < best_energy) best_energy = energy;
        }

        if (energy == 0) {
            std::array<std::array<uint8_t, N>, N> mat{};
            for (size_t i = 0; i < N; ++i) {
                mat[i][i] = 255;
                for (size_t j = i + 1; j < N; ++j) {
                    mat[i][j] = mat[j][i] = col[edge_id[i][j]];
                }
            }
            if (verify_k15_coloring<K>(mat) != ColoringCheck::valid) {
                std::cerr << "ERROR: direct 14-coloring verification failed!\n";
                return false;
            }
            auto t1 = std::chrono::steady_clock::now();
            std::cout << "[Upper Bound] FOUND valid 14-coloring of K_15 on restart " << restart
                      << " in " << std::chrono::duration<double>(t1 - t0).count()
                      << "s (all " << Q_K4 << " K_4s verified >= 5 colors; a(15) <= 14).\n"
                      << std::flush;
            return true;
        }
    }
    std::cerr << "ERROR: no 14-coloring found within restart budget!\n";
    return false;
}

// ============================================================================
// Stage 3B: Independent packing-count cross-check via independence polynomial
//   I(G, x) = I(G - v, x) + x * I(G - N[v], x) with connected-component
//   factorization, completely independent of Tomita enumeration.
// ============================================================================

struct U128Hash {
    size_t operator()(__uint128_t x) const noexcept {
        uint64_t lo = static_cast<uint64_t>(x);
        uint64_t hi = static_cast<uint64_t>(x >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return static_cast<size_t>(lo);
    }
};

std::vector<__uint128_t> count_packings_indep_poly(const std::vector<Tri>& rtris, size_t max_k,
                                                 const std::atomic<bool>& stop_flag) {
    const size_t M = rtris.size();
    std::vector<__uint128_t> zero(max_k + 1, 0);
    zero[0] = 1;
    if (M == 0) return zero;
    if (M > 128) std::abort();

    std::vector<__uint128_t> emask(M);
    for (size_t i = 0; i < M; ++i) emask[i] = tri_emask(rtris[i]);

    std::vector<__uint128_t> adj(M, 0);
    for (size_t i = 0; i < M; ++i) {
        __uint128_t m = 0;
        for (size_t j = 0; j < M; ++j) {
            if (i != j && (emask[i] & emask[j]) != 0) m |= (__uint128_t(1) << j);
        }
        adj[i] = m;
    }

    using Poly = std::vector<__uint128_t>;
    auto mul_poly = [max_k](const Poly& a, const Poly& b) -> Poly {
        size_t lim = std::min(max_k, a.size() + b.size() - 2);
        Poly res(lim + 1, 0);
        for (size_t i = 0; i < a.size(); ++i) {
            if (a[i] == 0) continue;
            size_t jmax = std::min(b.size() - 1, lim - i);
            for (size_t j = 0; j <= jmax; ++j) {
                res[i + j] += a[i] * b[j];
            }
        }
        return res;
    };

    auto path_poly = [max_k](size_t len) -> Poly {
        Poly p0 = {1};
        if (len == 0) return p0;
        Poly p1 = {1, 1};
        if (len == 1) return p1;
        for (size_t n = 2; n <= len; ++n) {
            size_t sz = std::min(max_k + 1, std::max(p1.size(), p0.size() + 1));
            Poly pn(sz, 0);
            for (size_t i = 0; i < p1.size(); ++i) pn[i] += p1[i];
            for (size_t i = 0; i < p0.size() && i + 1 < sz; ++i) pn[i + 1] += p0[i];
            p0 = std::move(p1);
            p1 = std::move(pn);
        }
        return p1;
    };

    std::unordered_map<__uint128_t, Poly, U128Hash> memo;
    memo.reserve(4096);

    auto solve_graph = [&](auto&& self, __uint128_t mask) -> Poly {
        if (stop_flag.load(std::memory_order_relaxed)) return {};
        if (mask == 0) return {1};

        // Decompose into connected components
        Poly acc = {1};
        __uint128_t rem = mask;
        while (rem) {
            size_t start = ctz128(rem);
            __uint128_t comp = (__uint128_t(1) << start);
            __uint128_t frontier = comp;
            while (frontier) {
                size_t u = ctz128(frontier);
                frontier ^= (__uint128_t(1) << u);
                __uint128_t nbrs = adj[u] & rem & ~comp;
                comp |= nbrs;
                frontier |= nbrs;
            }
            rem ^= comp;

            Poly cp;
            size_t sz = static_cast<size_t>(pop128(comp));
            if (sz == 1) {
                cp = {1, 1};
            } else if (sz == 2) {
                cp = {1, 2};
            } else {
                auto it = memo.find(comp);
                if (it != memo.end()) {
                    cp = it->second;
                } else {
                    size_t best_v = 0;
                    int max_deg = -1;
                    int min_deg = 1000;
                    __uint128_t tmp = comp;
                    while (tmp) {
                        size_t u = ctz128(tmp);
                        tmp ^= (__uint128_t(1) << u);
                        int deg = pop128(adj[u] & comp);
                        if (deg > max_deg) { max_deg = deg; best_v = u; }
                        if (deg < min_deg) { min_deg = deg; }
                    }
                    if (min_deg == static_cast<int>(sz) - 1) {
                        // Complete graph K_sz
                        cp = {1, static_cast<__uint128_t>(sz)};
                    } else if (max_deg <= 2) {
                        // Connected graph with max_deg <= 2 is a path (min_deg == 1) or cycle (min_deg == 2)
                        if (min_deg == 1) {
                            cp = path_poly(sz);
                        } else {
                            Poly a = path_poly(sz - 1);
                            Poly b = path_poly(sz - 3);
                            size_t rsz = std::min(max_k + 1, std::max(a.size(), b.size() + 1));
                            cp.assign(rsz, 0);
                            for (size_t i = 0; i < a.size(); ++i) cp[i] += a[i];
                            for (size_t i = 0; i < b.size() && i + 1 < rsz; ++i) cp[i + 1] += b[i];
                        }
                    } else {
                        __uint128_t vbit = (__uint128_t(1) << best_v);
                        Poly p_excl = self(self, comp ^ vbit);
                        if (p_excl.empty()) return {};
                        Poly p_incl = self(self, comp & ~(vbit | adj[best_v]));
                        if (p_incl.empty()) return {};
                        size_t rsz = std::min(max_k + 1, std::max(p_excl.size(), p_incl.size() + 1));
                        cp.assign(rsz, 0);
                        for (size_t i = 0; i < p_excl.size(); ++i) cp[i] += p_excl[i];
                        for (size_t i = 0; i < p_incl.size() && i + 1 < rsz; ++i) cp[i + 1] += p_incl[i];
                    }
                    memo.emplace(comp, cp);
                }
            }
            acc = mul_poly(acc, cp);
        }
        return acc;
    };

    __uint128_t all_m = (M == 128) ? ~__uint128_t(0) : ((__uint128_t(1) << M) - 1);
    Poly p = solve_graph(solve_graph, all_m);
    if (!p.empty()) p.resize(max_k + 1, 0);
    return p;
}

constexpr unsigned MAX_THREADS = 256;
constexpr std::array<size_t, 8> EXPECTED_REPS = {0, 0, 0, 251, 13933, 9719, 49, 7};

struct Options {
    bool upper_only = false;
    bool run_t6 = false, run_t5 = false, run_t4 = false, run_t3 = false;
    bool count_only = false, verify_counts = false;
    unsigned num_threads = std::clamp(std::thread::hardware_concurrency(), 1u, MAX_THREADS);
    size_t max_reps = 0;
    size_t min_b = 30, max_b = 35;
    double timeout_sec = 0.0;
};

template <typename UInt>
bool read_integer(const char* arg, UInt low, UInt high, UInt& value) {
    const std::string_view str(arg);
    UInt parsed = 0;
    const auto result = std::from_chars(str.data(), str.data() + str.size(), parsed);
    if (result.ec != std::errc{} || result.ptr != str.data() + str.size() ||
        parsed < low || parsed > high) {
        return false;
    }
    value = parsed;
    return true;
}

bool read_timeout(const char* arg, double& value) {
    if (*arg == '-' || (*arg != '.' && (*arg < '0' || *arg > '9'))) return false;
    char* end = nullptr;
    errno = 0;
    const double parsed = std::strtod(arg, &end);
    if (errno == ERANGE || end == arg || *end != '\0' || !std::isfinite(parsed)) return false;
    value = parsed;
    return true;
}

struct SearchTimer {
    std::atomic<bool> stop_flag{false};
    std::atomic<bool> timed_out{false};
    const std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();

    explicit SearchTimer(double seconds) : limit(seconds) {
        if (limit > 0.0) {
            worker = std::thread([this]() {
                while (!stop_flag.load(std::memory_order_relaxed)) {
                    if (expired()) {
                        timed_out.store(true);
                        stop_flag.store(true);
                        break;
                    }
                    std::this_thread::sleep_for(std::chrono::milliseconds(50));
                }
            });
        }
    }

    ~SearchTimer() { finish(); }

    bool finish() {
        if (worker.joinable()) {
            if (expired()) timed_out.store(true);
            stop_flag.store(true);
            worker.join();
        }
        return timed_out.load();
    }

private:
    const double limit;
    std::thread worker;

    bool expired() const {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() >= limit;
    }
};

int run(const Options& options, bool& certified) {
    std::cout << "=== [n = 15] Verification of a(15) = 14 ===\n";
    certified = false;
    const bool all_cases = !options.run_t6 && !options.run_t5 && !options.run_t4 && !options.run_t3;
    const bool run_t6 = all_cases || options.run_t6;
    const bool run_t5 = all_cases || options.run_t5;
    const bool run_t4 = all_cases || options.run_t4;
    const bool run_t3 = all_cases || options.run_t3;
    const bool run_upper = all_cases && !options.count_only && !options.verify_counts;

    SearchTimer timer(options.timeout_sec);
    const auto t_start = timer.start;
    auto& stop_flag = timer.stop_flag;
    auto& timed_out = timer.timed_out;
    const auto timeout_exit = []() {
        std::cerr << "TIMEOUT: search stopped before verification completed.\n";
        return 3;
    };
    bool upper_proved = false;
    if (run_upper || options.upper_only) {
        upper_proved = prove_upper_bound_k14(stop_flag);
        if (options.upper_only || !upper_proved) {
            if (timer.finish()) return timeout_exit();
            return upper_proved ? 0 : 1;
        }
    }

    G_TAB5.init();

    std::array<PClass, 2> base_p0{}, base_p1{};
    VidTable vid_of{};
    build_canonical_pairs(base_p0, base_p1, vid_of);

    // Stage 1: Classify all 251 non-isomorphic triples of 5K_3 parallel classes
    std::set<CanonKeyT> seen3;
    std::vector<std::vector<PClass>> reps3;
    for (size_t pt = 0; pt < 2; ++pt) {
        auto used_adj = build_used_adj({base_p0[pt], base_p1[pt]});
        auto p2s = find_edge_disjoint_pclasses(used_adj);
        for (const auto& p2 : p2s) {
            if (stop_flag.load(std::memory_order_relaxed)) return timeout_exit();
            std::vector<PClass> v = {base_p0[pt], base_p1[pt], p2};
            if (seen3.insert(canonicalize_t(v, vid_of)).second) {
                reps3.push_back(std::move(v));
            }
        }
    }
    auto t_s1 = std::chrono::steady_clock::now();
    std::cout << "[Stage 1] Classified " << reps3.size()
              << " non-isomorphic triples of 5K_3 (expected " << EXPECTED_REPS[3] << ") in "
              << std::chrono::duration<double>(t_s1 - t_start).count() << "s\n" << std::flush;
    if (reps3.size() != EXPECTED_REPS[3]) {
        std::cerr << "ERROR: unexpected number of base triples.\n";
        return 1;
    }

    // Build deduplicated extensions for t=4, t=5, t=6, t=7
    std::vector<std::vector<PClass>> reps4, reps5, reps6, reps7;
    if (run_t4 || run_t5 || run_t6) {
        auto t_e0 = std::chrono::steady_clock::now();
        std::set<CanonKeyT> seen4, seen5, seen6, seen7;
        std::mutex mtx4, mtx5, mtx6;
        std::atomic<size_t> next_b{0};

        auto ext_worker = [&]() {
            while (!stop_flag.load(std::memory_order_relaxed)) {
                size_t bi = next_b.fetch_add(1);
                if (bi >= reps3.size()) break;
                const auto& base3 = reps3[bi];
                auto adj3 = build_used_adj(base3);
                auto pcs = find_edge_disjoint_pclasses(adj3);
                std::vector<__uint128_t> pm(pcs.size(), 0);
                for (size_t i = 0; i < pcs.size(); ++i)
                    for (const auto& tr : pcs[i]) pm[i] |= tri_emask(tr);

                for (size_t i = 0; i < pcs.size(); ++i) {
                    if (stop_flag.load(std::memory_order_relaxed)) return;
                    if (run_t4) {
                        std::vector<PClass> v4 = base3;
                        v4.push_back(pcs[i]);
                        auto key = canonicalize_t(v4, vid_of);
                        std::lock_guard<std::mutex> lk(mtx4);
                        if (seen4.insert(std::move(key)).second) reps4.push_back(std::move(v4));
                    }
                    if (run_t5 || run_t6) {
                        for (size_t j = i + 1; j < pcs.size(); ++j) {
                            if (pm[i] & pm[j]) continue;
                            if (run_t5) {
                                std::vector<PClass> v5 = base3;
                                v5.push_back(pcs[i]);
                                v5.push_back(pcs[j]);
                                auto key = canonicalize_t(v5, vid_of);
                                std::lock_guard<std::mutex> lk(mtx5);
                                if (seen5.insert(std::move(key)).second) reps5.push_back(std::move(v5));
                            }
                            if (run_t6) {
                                __uint128_t mij = pm[i] | pm[j];
                                for (size_t k = j + 1; k < pcs.size(); ++k) {
                                    if (mij & pm[k]) continue;
                                    std::vector<PClass> v6 = base3;
                                    v6.push_back(pcs[i]);
                                    v6.push_back(pcs[j]);
                                    v6.push_back(pcs[k]);
                                    auto key = canonicalize_t(v6, vid_of);
                                    std::lock_guard<std::mutex> lk(mtx6);
                                    if (seen6.insert(std::move(key)).second) reps6.push_back(std::move(v6));
                                }
                            }
                        }
                    }
                }
            }
        };
        std::vector<std::thread> eths;
        for (unsigned th = 0; th < options.num_threads; ++th) eths.emplace_back(ext_worker);
        for (auto& th : eths) th.join();
        if (stop_flag.load(std::memory_order_relaxed)) return timeout_exit();

        if (run_t6) {
            for (const auto& v6 : reps6) {
                auto adj6 = build_used_adj(v6);
                auto rtris = get_residual_triangles(adj6);
                if (rtris.size() == 5) {
                    PClass p7{};
                    for (size_t i = 0; i < 5; ++i) p7[i] = rtris[i];
                    std::vector<PClass> v7 = v6;
                    v7.push_back(p7);
                    if (seen7.insert(canonicalize_t(v7, vid_of)).second) reps7.push_back(std::move(v7));
                }
            }
        }
        if (stop_flag.load(std::memory_order_relaxed)) return timeout_exit();
        auto t_e1 = std::chrono::steady_clock::now();
        std::cout << "[Extensions] Deduplicated classes: t=4:" << reps4.size()
                  << ", t=5:" << reps5.size()
                  << ", t=6:" << reps6.size()
                  << ", t=7(KTS15):" << reps7.size()
                  << " in " << std::chrono::duration<double>(t_e1 - t_e0).count() << "s\n" << std::flush;
        if ((run_t4 && reps4.size() != EXPECTED_REPS[4]) ||
            (run_t5 && reps5.size() != EXPECTED_REPS[5]) ||
            (run_t6 && (reps6.size() != EXPECTED_REPS[6] || reps7.size() != EXPECTED_REPS[7]))) {
            std::cerr << "ERROR: unexpected number of extension representatives.\n";
            return 1;
        }
    }

    const auto case_limit = [max_reps = options.max_reps](size_t size) {
        return max_reps == 0 ? size : std::min(size, max_reps);
    };
    if (options.verify_counts) {
        std::atomic<uint64_t> total_mismatches{0};
        auto verify_case = [&](const std::string& label,
                               const std::vector<std::vector<PClass>>& reps,
                               size_t min_extra, size_t max_extra) {
            if (stop_flag.load(std::memory_order_relaxed)) return false;
            const size_t target_reps = case_limit(reps.size());
            auto tc0 = std::chrono::steady_clock::now();
            std::atomic<size_t> next_idx{0};
            std::atomic<size_t> checked_reps{0};
            std::atomic<uint64_t> total_pack{0};
            std::atomic<uint64_t> case_mismatches{0};
            std::array<std::atomic<uint64_t>, 6> by_b{};
            std::mutex err_mtx;

            auto worker = [&]() {
                while (!stop_flag.load(std::memory_order_relaxed)) {
                    size_t idx = next_idx.fetch_add(1);
                    if (idx >= target_reps) break;
                    const auto& pcs = reps[idx];
                    const size_t T = pcs.size();
                    auto adj = build_used_adj(pcs);
                    auto rtris = get_residual_triangles(adj);

                    std::array<uint64_t, 6> tomita_b{};
                    enumerate_packings_tomita(rtris, min_extra, max_extra, stop_flag,
                        [&](const std::vector<Tri>& extra) {
                            size_t B = 5 * T + extra.size();
                            if (B >= options.min_b && B <= options.max_b) tomita_b[B - 30]++;
                        });
                    if (stop_flag.load(std::memory_order_relaxed)) break;

                    auto poly = count_packings_indep_poly(rtris, max_extra, stop_flag);
                    if (poly.empty() || stop_flag.load(std::memory_order_relaxed)) break;
                    for (size_t B = options.min_b; B <= options.max_b; ++B) {
                        if (B < 5 * T) continue;
                        size_t s = B - 5 * T;
                        __uint128_t expected = (s < poly.size()) ? poly[s] : 0;
                        if (static_cast<__uint128_t>(tomita_b[B - 30]) != expected) {
                            case_mismatches.fetch_add(1);
                            total_mismatches.fetch_add(1);
                            std::lock_guard<std::mutex> lk(err_mtx);
                            std::cerr << "MISMATCH [" << label << " rep=" << idx << " B=" << B
                                      << "]: tomita=" << tomita_b[B - 30]
                                      << " indep_poly=" << static_cast<uint64_t>(expected) << "\n";
                        }
                        by_b[B - 30].fetch_add(tomita_b[B - 30]);
                        total_pack.fetch_add(tomita_b[B - 30]);
                    }
                    checked_reps.fetch_add(1);
                }
            };

            std::vector<std::thread> ths;
            for (unsigned th = 0; th < options.num_threads; ++th) ths.emplace_back(worker);
            for (auto& th : ths) th.join();

            auto tc1 = std::chrono::steady_clock::now();
            std::cout << "[" << label << " count-verify] checked_reps=" << checked_reps.load()
                      << "/" << target_reps
                      << " (total reps=" << reps.size() << ")"
                      << ", packings=" << total_pack.load() << " (B30..35:";
            for (size_t k = 0; k < 6; ++k) std::cout << " " << by_b[k].load();
            std::cout << "), mismatches=" << case_mismatches.load()
                      << (timed_out.load() ? " [TIMEOUT]" : "")
                      << " in " << std::chrono::duration<double>(tc1 - tc0).count() << "s\n"
                      << std::flush;
            return checked_reps.load() == target_reps;
        };

        bool complete = true;
        if (run_t6) complete &= verify_case("t=6", reps6, 0, 5);
        if (run_t5) complete &= verify_case("t=5", reps5, 5, 10);
        if (run_t4) complete &= verify_case("t=4", reps4, 10, 15);
        if (run_t3) complete &= verify_case("t=3", reps3, 15, 20);

        if (timer.finish()) return timeout_exit();
        auto t_end = std::chrono::steady_clock::now();
        std::cout << "Total count-verify elapsed: "
                  << std::chrono::duration<double>(t_end - t_start).count()
                  << "s, total_mismatches=" << total_mismatches.load() << "\n";
        if (!complete) {
            std::cerr << "ERROR: count verification did not finish all requested representatives.\n";
            return 1;
        }
        return total_mismatches.load() == 0 ? 0 : 1;
    }

    std::atomic<bool> found_any{false};

    auto run_case = [&](const std::string& label,
                        const std::vector<std::vector<PClass>>& reps,
                        size_t min_extra, size_t max_extra, bool is_kts15) {
        if (stop_flag.load(std::memory_order_relaxed)) return false;
        const size_t target_reps = case_limit(reps.size());
        auto tc0 = std::chrono::steady_clock::now();
        std::atomic<size_t> next_idx{0};
        std::atomic<size_t> done_reps{0};
        std::mutex log_mtx;
        std::atomic<uint64_t> total_packings{0};
        std::atomic<uint64_t> total_ec{0};
        std::atomic<uint64_t> total_prefilt{0};
        std::array<std::atomic<uint64_t>, 6> by_b{};

        auto worker = [&]() {
            auto ws_ptr = std::make_unique<SolverWorkspace>();
            auto b30_ptr = std::make_unique<Batch30Solver>();
            auto b31_ptr = std::make_unique<Batch31Solver>();
            auto& ws = *ws_ptr;
            auto& b30 = *b30_ptr;
            auto& b31 = *b31_ptr;
            while (!found_any.load(std::memory_order_relaxed) &&
                   !stop_flag.load(std::memory_order_relaxed)) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= target_reps) break;
                const auto& pcs = reps[idx];
                uint64_t loc_pack = 0, loc_ec = 0, loc_pf = 0;
                std::array<uint64_t, 6> loc_b{};
                if (is_kts15) {
                    if (35 >= options.min_b && 35 <= options.max_b) {
                        ++loc_pack;
                        loc_b[5]++;
                        std::vector<Tri> empty_extra;
                        if (!options.count_only && solve_packing(pcs, empty_extra, ws, loc_ec, loc_pf, stop_flag)) {
                            found_any.store(true);
                            stop_flag.store(true);
                        }
                    }
                } else {
                    const bool use_b30 = (!options.count_only && pcs.size() == 3 && options.min_b <= 30 && options.max_b >= 30);
                    const bool use_b31 = (!options.count_only && pcs.size() == 3 && options.min_b <= 31 && options.max_b >= 31);
                    if (use_b30) b30.reset_system(pcs);
                    if (use_b31) b31.reset_system(pcs);
                    auto adj = build_used_adj(pcs);
                    auto rtris = get_residual_triangles(adj);
                    enumerate_packings_tomita(rtris, min_extra, max_extra, stop_flag,
                        [&](const std::vector<Tri>& extra) {
                            if (found_any.load(std::memory_order_relaxed) ||
                                stop_flag.load(std::memory_order_relaxed)) return;
                            size_t B = 5 * pcs.size() + extra.size();
                            if (B < options.min_b || B > options.max_b) return;
                            ++loc_pack;
                            loc_b[B - 30]++;
                            if (options.count_only) return;
                            if (use_b30 && B == 30) {
                                b30.add_packing(extra);
                                if (b30.count == Batch30Solver::BATCH_MAX) {
                                    if (b30.flush(ws, loc_ec, loc_pf, stop_flag)) {
                                        found_any.store(true);
                                        stop_flag.store(true);
                                    }
                                }
                            } else if (use_b31 && B == 31) {
                                b31.add_packing(extra);
                                if (b31.count == Batch31Solver::BATCH_MAX) {
                                    if (b31.flush(ws, loc_ec, loc_pf, stop_flag)) {
                                        found_any.store(true);
                                        stop_flag.store(true);
                                    }
                                }
                            } else if (solve_packing(pcs, extra, ws, loc_ec, loc_pf, stop_flag)) {
                                found_any.store(true);
                                stop_flag.store(true);
                            }
                        });
                    if (use_b30 && !found_any.load(std::memory_order_relaxed) &&
                        !stop_flag.load(std::memory_order_relaxed)) {
                        if (b30.flush(ws, loc_ec, loc_pf, stop_flag)) {
                            found_any.store(true);
                            stop_flag.store(true);
                        }
                    }
                    if (use_b31 && !found_any.load(std::memory_order_relaxed) &&
                        !stop_flag.load(std::memory_order_relaxed)) {
                        if (b31.flush(ws, loc_ec, loc_pf, stop_flag)) {
                            found_any.store(true);
                            stop_flag.store(true);
                        }
                    }
                }
                total_packings.fetch_add(loc_pack);
                total_ec.fetch_add(loc_ec);
                total_prefilt.fetch_add(loc_pf);
                for (size_t k = 0; k < 6; ++k) by_b[k].fetch_add(loc_b[k]);
                if (stop_flag.load(std::memory_order_relaxed)) break;
                size_t dn = done_reps.fetch_add(1) + 1;
                if (!options.count_only && pcs.size() == 3 && (dn % 25 == 0 || dn == target_reps)) {
                    std::lock_guard<std::mutex> lk(log_mtx);
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - tc0).count();
                    std::cout << "  [" << label << " progress] " << dn << "/" << target_reps
                              << " reps, packings="
                              << total_packings.load() << ", ec=" << total_ec.load()
                              << " (" << el << "s)\n" << std::flush;
                }
            }
        };

        std::vector<std::thread> ths;
        for (unsigned th = 0; th < options.num_threads; ++th) ths.emplace_back(worker);
        for (auto& th : ths) th.join();

        auto tc1 = std::chrono::steady_clock::now();
        std::cout << "[" << label << "] completed_reps=" << done_reps.load() << "/" << target_reps
                  << " (total reps=" << reps.size() << ")"
                  << ", packings=" << total_packings.load()
                  << " (B30..35:";
        for (size_t k = 0; k < 6; ++k) std::cout << " " << by_b[k].load();
        std::cout << "), prefiltered=" << total_prefilt.load()
                  << ", exact_covers=" << total_ec.load()
                  << ", valid_colorings=" << (found_any.load() ? 1 : 0)
                  << (timed_out.load() ? " [TIMEOUT]" : "")
                  << " in " << std::chrono::duration<double>(tc1 - tc0).count() << "s\n" << std::flush;
        return done_reps.load() == target_reps;
    };

    bool complete = true;
    if (run_t6) {
        complete &= run_case("t=7", reps7, 0, 0, true);
        if (!found_any.load()) complete &= run_case("t=6", reps6, 0, 5, false);
    }
    if (run_t5 && !found_any.load()) complete &= run_case("t=5", reps5, 5, 10, false);
    if (run_t4 && !found_any.load()) complete &= run_case("t=4", reps4, 10, 15, false);
    if (run_t3 && !found_any.load()) complete &= run_case("t=3", reps3, 15, 20, false);

    const bool expired = timer.finish();
    auto t_end = std::chrono::steady_clock::now();
    std::cout << "Total elapsed: " << std::chrono::duration<double>(t_end - t_start).count() << "s\n";
    if (found_any.load()) return 2;
    if (expired) return timeout_exit();
    if (!complete) {
        std::cerr << "ERROR: search did not finish all requested representatives.\n";
        return 1;
    }
    if (!options.count_only && options.max_reps == 0 && options.min_b == 30 && options.max_b == 35 &&
        run_t6 && run_t5 && run_t4 && run_t3) {
        if (upper_proved) {
            certified = true;
            std::cout << "PROVED: a(15) = f(15, 4, 5) = 14 (explicit 14-coloring verified; no 13-coloring exists).\n";
        } else {
            std::cout << "PROVED: K_15 has NO 13-coloring with >= 5 colors per K_4 (a(15) >= 14).\n";
        }
        return 0;
    }
    return 0;
}

} // namespace n15

namespace {

void print_usage(std::ostream& out, const char* program) {
    out << "Usage: " << program << " [--n4-13] [--n14] [--n15] [--threads N]\n"
        << "       " << program << " [--n4-13] [--n14] --n15-upper [--timeout SEC]\n"
        << "       " << program << " [--n4-13] [--n14] [--n15] [--threads N]\n"
        << "       [--t6] [--t5] [--t4] [--t3] [--min-b B] [--max-b B]\n"
        << "       [--max-reps N] [--timeout SEC] [--count-only | --verify-counts]\n"
        << "By default verify all 12 terms. Case, filter and timeout options select n=15.\n"
        << "--upper-only is an alias for --n15-upper. --t6 includes t=7.\n"
        << "--verify-counts compares packing counts only (t=3..6).\n"
        << "Threads: 1..256. B: 30..35. --max-reps 0 and --timeout 0 mean unlimited.\n";
}

} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--help") {
        print_usage(std::cout, argv[0]);
        return 0;
    }

    n15::Options options;
    bool run_n4_13 = false, run_n14 = false, run_n15 = false;
    bool explicit_n15 = false;
    bool threads_given = false;
    std::string_view lower_option;
    const auto invalid_argument = [&](std::string_view arg) {
        std::cerr << "ERROR: invalid argument " << arg << "\n";
        print_usage(std::cerr, argv[0]);
        return 1;
    };

    for (int i = 1; i < argc; ++i) {
        const std::string_view arg = argv[i];
        if (arg == "--n4-13") {
            run_n4_13 = true;
        } else if (arg == "--n14") {
            run_n14 = true;
        } else if (arg == "--n15") {
            explicit_n15 = run_n15 = true;
        } else if (arg == "--n15-upper" || arg == "--upper-only") {
            options.upper_only = run_n15 = true;
        } else if (arg == "--timeout") {
            if (i + 1 == argc || !n15::read_timeout(argv[++i], options.timeout_sec))
                return invalid_argument(arg);
            run_n15 = true;
        } else if (arg == "--threads") {
            if (i + 1 == argc || !n15::read_integer(argv[++i], 1u, n15::MAX_THREADS, options.num_threads))
                return invalid_argument(arg);
            threads_given = true;
        } else {
            run_n15 = true;
            lower_option = arg;
            if (arg == "--t6") options.run_t6 = true;
            else if (arg == "--t5") options.run_t5 = true;
            else if (arg == "--t4") options.run_t4 = true;
            else if (arg == "--t3") options.run_t3 = true;
            else if (arg == "--count-only") options.count_only = true;
            else if (arg == "--verify-counts") options.verify_counts = true;
            else if (arg == "--max-reps") {
                if (i + 1 == argc || !n15::read_integer(argv[++i], size_t{0}, SIZE_MAX, options.max_reps))
                    return invalid_argument(arg);
            } else if (arg == "--min-b") {
                if (i + 1 == argc || !n15::read_integer(argv[++i], size_t{30}, size_t{35}, options.min_b))
                    return invalid_argument(arg);
            } else if (arg == "--max-b") {
                if (i + 1 == argc || !n15::read_integer(argv[++i], size_t{30}, size_t{35}, options.max_b))
                    return invalid_argument(arg);
            } else {
                return invalid_argument(arg);
            }
        }
    }

    if (options.upper_only && (explicit_n15 || threads_given || !lower_option.empty()))
        return invalid_argument("--n15-upper with n=15 search options");
    if (options.min_b > options.max_b) return invalid_argument("--min-b exceeds --max-b");
    if (options.count_only && options.verify_counts)
        return invalid_argument("--count-only with --verify-counts");
    if (!run_n4_13 && !run_n14 && !run_n15) run_n4_13 = run_n14 = run_n15 = true;
    if (threads_given && !run_n15) return invalid_argument("--threads requires n=15 search");

    const auto start = std::chrono::steady_clock::now();
    if (run_n4_13 && !n4_to_13::prove_all()) return 1;
    if (run_n14) {
        const int status = n14::run();
        if (status != 0) return status;
        std::cout << "\n";
    }
    bool certified_n15 = false;
    if (run_n15) {
        const int status = n15::run(options, certified_n15);
        if (status != 0) return status;
    }

    if (run_n4_13 && run_n14 && certified_n15) {
        const auto elapsed = std::chrono::steady_clock::now() - start;
        std::cout << "\nAll-in-one elapsed: " << std::chrono::duration<double>(elapsed).count() << "s\n"
                  << "PROVED: OEIS A403799 a(4..15) = "
                  << "5, 5, 5, 7, 7, 8, 9, 10, 11, 12, 13, 14\n";
    }
    return 0;
}
