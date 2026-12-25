#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using u64 = uint64_t;

constexpr uint8_t EMPTY = 0;
constexpr uint8_t NEW_COMP = 13;
constexpr uint8_t S_LABEL = 14;
constexpr uint8_t DONE = 15;

struct HalfState {
    int8_t s_pos;
    int8_t mate[16];
    u64 ways;
};

// 奇数 n (1, 3) 向け: 全体フロンティア DP
u64 count_full_dp(int n) {
    if (n == 1) return 1;

    const int N = n * n * n;
    const int s = 0;
    const int t = N - 1;

    auto vid = [n](int x, int y, int z) {
        return (z * n + y) * n + x;
    };

    std::vector<std::pair<int, int>> edges;
    std::vector<int> rem_deg(N, 0);
    auto add_edge = [&](int u, int v) {
        edges.emplace_back(u, v);
        rem_deg[u]++;
        rem_deg[v]++;
    };

    for (int z = 0; z < n; ++z) {
        for (int y = 0; y < n; ++y) {
            for (int x = 0; x < n; ++x) {
                int u = vid(x, y, z);
                if (x + 1 < n) add_edge(u, vid(x + 1, y, z));
                if (y + 1 < n) add_edge(u, vid(x, y + 1, z));
                if (z + 1 < n) add_edge(u, vid(x, y, z + 1));
            }
        }
    }

    auto target_deg = [t](int w) { return (w == s || w == t) ? 1 : 2; };
    auto state_deg = [](uint8_t lv) {
        return (lv == EMPTY) ? 0 : (lv == DONE ? 2 : 1);
    };

    std::vector<int> frontier;
    std::vector<std::pair<u64, u64>> dp = {{0ULL, 1ULL}};
    std::vector<std::pair<u64, u64>> next_dp;
    size_t max_states = 1;

    for (size_t idx = 0; idx < edges.size(); ++idx) {
        const int u = edges[idx].first;
        const int v = edges[idx].second;
        rem_deg[u]--;
        rem_deg[v]--;

        auto find_pos = [&](int w) -> int {
            for (int i = 0; i < static_cast<int>(frontier.size()); ++i) {
                if (frontier[i] == w) return i;
            }
            return -1;
        };

        int ui = find_pos(u);
        if (ui == -1) {
            ui = static_cast<int>(frontier.size());
            frontier.push_back(u);
        }
        int vi = find_pos(v);
        if (vi == -1) {
            vi = static_cast<int>(frontier.size());
            frontier.push_back(v);
        }

        const int cur_len = static_cast<int>(frontier.size());
        const bool rem_u = (rem_deg[u] == 0);
        const bool rem_v = (rem_deg[v] == 0);

        std::vector<int> keep_idx;
        keep_idx.reserve(cur_len);
        for (int i = 0; i < cur_len; ++i) {
            if ((rem_u && i == ui) || (rem_v && i == vi)) continue;
            keep_idx.push_back(i);
        }

        next_dp.clear();

        auto finalize_and_push = [&](uint8_t st[17], u64 ways) {
            if (state_deg(st[ui]) + rem_deg[u] < target_deg(u)) return;
            if (state_deg(st[vi]) + rem_deg[v] < target_deg(v)) return;

            auto check_remove = [&](int w, int wi) -> bool {
                uint8_t lw = st[wi];
                if (w == s) {
                    if (lw == EMPTY || lw == DONE || lw == S_LABEL) return false;
                    for (int i = 0; i < cur_len; ++i) {
                        if (i != wi && st[i] == lw) {
                            st[i] = S_LABEL;
                            break;
                        }
                    }
                    return true;
                }
                if (w == t) {
                    return lw == S_LABEL;
                }
                return lw == DONE;
            };

            if (rem_u && !check_remove(u, ui)) return;
            if (rem_v && !check_remove(v, vi)) return;

            uint8_t remap[16] = {};
            uint8_t next_id = 1;
            u64 key = 0;
            for (int pos = 0; pos < static_cast<int>(keep_idx.size()); ++pos) {
                uint8_t val = st[keep_idx[pos]];
                if (val != EMPTY && val != S_LABEL && val != DONE) {
                    if (remap[val] == 0) remap[val] = next_id++;
                    val = remap[val];
                }
                key |= (static_cast<u64>(val) << (4 * pos));
            }
            next_dp.emplace_back(key, ways);
        };

        for (const auto& [code, ways] : dp) {
            uint8_t base[17] = {};
            for (int i = 0; i < cur_len; ++i) {
                base[i] = (i < 16) ? static_cast<uint8_t>((code >> (4 * i)) & 0xF) : EMPTY;
            }

            // 1. 辺 (u, v) を使わない遷移
            {
                uint8_t st[17];
                std::copy(base, base + cur_len, st);
                finalize_and_push(st, ways);
            }

            // 2. 辺 (u, v) を使う遷移
            uint8_t lu = base[ui];
            uint8_t lv = base[vi];

            bool ok = true;
            if (lu == DONE || lv == DONE) ok = false;
            if ((u == s || u == t) && lu != EMPTY) ok = false;
            if ((v == s || v == t) && lv != EMPTY) ok = false;
            if (lu != EMPTY && lu == lv) ok = false;

            if (ok) {
                uint8_t st[17];
                std::copy(base, base + cur_len, st);

                if (lu == EMPTY && lv == EMPTY) {
                    st[ui] = NEW_COMP;
                    st[vi] = NEW_COMP;
                } else if (lu == EMPTY) {
                    st[ui] = lv;
                    st[vi] = DONE;
                } else if (lv == EMPTY) {
                    st[vi] = lu;
                    st[ui] = DONE;
                } else {
                    st[ui] = DONE;
                    st[vi] = DONE;
                    if (lu == S_LABEL) {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lv) { st[i] = S_LABEL; break; }
                    } else if (lv == S_LABEL) {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lu) { st[i] = S_LABEL; break; }
                    } else {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lv) { st[i] = lu; break; }
                    }
                }
                finalize_and_push(st, ways);
            }
        }

        std::sort(next_dp.begin(), next_dp.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        dp.clear();
        for (const auto& [k, w] : next_dp) {
            if (!dp.empty() && dp.back().first == k) {
                dp.back().second += w;
            } else {
                dp.emplace_back(k, w);
            }
        }
        max_states = std::max(max_states, dp.size());

        std::vector<int> next_frontier;
        next_frontier.reserve(keep_idx.size());
        for (int i : keep_idx) next_frontier.push_back(frontier[i]);
        frontier.swap(next_frontier);
    }

    std::cerr << "  [n=" << n << " full DP max states: " << max_states << "]\n";
    return dp.empty() ? 0 : dp[0].second;
}

// 偶数 n (2, 4) 向け: 中央断面 Meet-in-the-Middle
u64 count_even_mitm(int n) {
    const int h = n / 2;
    const int n2 = n * n;
    const int lower_N = h * n2;
    const int total_N = (h + 1) * n2;  // 下半分 + 中央断面(z=h)
    const int s = 0;

    auto vid = [n](int x, int y, int z) {
        return (z * n + y) * n + x;
    };

    std::vector<std::pair<int, int>> edges;
    std::vector<int> rem_deg(total_N, 0);
    auto add_edge = [&](int u, int v) {
        edges.emplace_back(u, v);
        rem_deg[u]++;
        rem_deg[v]++;
    };

    // 下半分 (z < h) の辺と、中央断面 (z=h-1 -> z=h) の垂直辺のみ追加
    for (int z = 0; z < h; ++z) {
        for (int y = 0; y < n; ++y) {
            for (int x = 0; x < n; ++x) {
                int u = vid(x, y, z);
                if (x + 1 < n) add_edge(u, vid(x + 1, y, z));
                if (y + 1 < n) add_edge(u, vid(x, y + 1, z));
                add_edge(u, vid(x, y, z + 1));
            }
        }
    }

    auto target_deg = [](int w) { return (w == s) ? 1 : 2; };
    auto state_deg = [](uint8_t lv) {
        return (lv == EMPTY) ? 0 : (lv == DONE ? 2 : 1);
    };

    std::vector<int> frontier;
    std::vector<std::pair<u64, u64>> dp = {{0ULL, 1ULL}};
    std::vector<std::pair<u64, u64>> next_dp;
    size_t max_states = 1;

    for (size_t idx = 0; idx < edges.size(); ++idx) {
        const int u = edges[idx].first;
        const int v = edges[idx].second;
        rem_deg[u]--;
        rem_deg[v]--;

        auto find_pos = [&](int w) -> int {
            for (int i = 0; i < static_cast<int>(frontier.size()); ++i) {
                if (frontier[i] == w) return i;
            }
            return -1;
        };

        int ui = find_pos(u);
        if (ui == -1) {
            ui = static_cast<int>(frontier.size());
            frontier.push_back(u);
        }
        int vi = find_pos(v);
        if (vi == -1) {
            vi = static_cast<int>(frontier.size());
            frontier.push_back(v);
        }

        const int cur_len = static_cast<int>(frontier.size());
        // 中央断面 (w >= lower_N) は最後までフロンティアに残す
        const bool rem_u = (u < lower_N && rem_deg[u] == 0);
        const bool rem_v = (v < lower_N && rem_deg[v] == 0);

        std::vector<int> keep_idx;
        keep_idx.reserve(cur_len);
        for (int i = 0; i < cur_len; ++i) {
            if ((rem_u && i == ui) || (rem_v && i == vi)) continue;
            keep_idx.push_back(i);
        }

        next_dp.clear();

        auto finalize_and_push = [&](uint8_t st[17], u64 ways) {
            if (u < lower_N && state_deg(st[ui]) + rem_deg[u] < target_deg(u)) return;
            if (v < lower_N && state_deg(st[vi]) + rem_deg[v] < target_deg(v)) return;

            auto check_remove = [&](int w, int wi) -> bool {
                uint8_t lw = st[wi];
                if (w == s) {
                    if (lw == EMPTY || lw == DONE || lw == S_LABEL) return false;
                    for (int i = 0; i < cur_len; ++i) {
                        if (i != wi && st[i] == lw) {
                            st[i] = S_LABEL;
                            break;
                        }
                    }
                    return true;
                }
                return lw == DONE;
            };

            if (rem_u && !check_remove(u, ui)) return;
            if (rem_v && !check_remove(v, vi)) return;

            uint8_t remap[16] = {};
            uint8_t next_id = 1;
            u64 key = 0;
            for (int pos = 0; pos < static_cast<int>(keep_idx.size()); ++pos) {
                uint8_t val = st[keep_idx[pos]];
                if (val != EMPTY && val != S_LABEL && val != DONE) {
                    if (remap[val] == 0) remap[val] = next_id++;
                    val = remap[val];
                }
                key |= (static_cast<u64>(val) << (4 * pos));
            }
            next_dp.emplace_back(key, ways);
        };

        for (const auto& [code, ways] : dp) {
            uint8_t base[17] = {};
            for (int i = 0; i < cur_len; ++i) {
                base[i] = (i < 16) ? static_cast<uint8_t>((code >> (4 * i)) & 0xF) : EMPTY;
            }

            // 1. 辺 (u, v) を使わない遷移
            {
                uint8_t st[17];
                std::copy(base, base + cur_len, st);
                finalize_and_push(st, ways);
            }

            // 2. 辺 (u, v) を使う遷移
            uint8_t lu = base[ui];
            uint8_t lv = base[vi];

            bool ok = true;
            if (lu == DONE || lv == DONE) ok = false;
            if (u == s && lu != EMPTY) ok = false;
            if (v == s && lv != EMPTY) ok = false;
            if (lu != EMPTY && lu == lv) ok = false;

            if (ok) {
                uint8_t st[17];
                std::copy(base, base + cur_len, st);

                if (lu == EMPTY && lv == EMPTY) {
                    st[ui] = NEW_COMP;
                    st[vi] = NEW_COMP;
                } else if (lu == EMPTY) {
                    st[ui] = lv;
                    st[vi] = DONE;
                } else if (lv == EMPTY) {
                    st[vi] = lu;
                    st[ui] = DONE;
                } else {
                    st[ui] = DONE;
                    st[vi] = DONE;
                    if (lu == S_LABEL) {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lv) { st[i] = S_LABEL; break; }
                    } else if (lv == S_LABEL) {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lu) { st[i] = S_LABEL; break; }
                    } else {
                        for (int i = 0; i < cur_len; ++i)
                            if (st[i] == lv) { st[i] = lu; break; }
                    }
                }
                finalize_and_push(st, ways);
            }
        }

        std::sort(next_dp.begin(), next_dp.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        dp.clear();
        for (const auto& [k, w] : next_dp) {
            if (!dp.empty() && dp.back().first == k) {
                dp.back().second += w;
            } else {
                dp.emplace_back(k, w);
            }
        }
        max_states = std::max(max_states, dp.size());

        std::vector<int> next_frontier;
        next_frontier.reserve(keep_idx.size());
        for (int i : keep_idx) next_frontier.push_back(frontier[i]);
        frontier.swap(next_frontier);
    }

    // 中央断面の使用辺マスクごとに状態を分類
    std::vector<std::vector<HalfState>> groups(1U << n2);
    for (const auto& [code, ways] : dp) {
        uint32_t mask = 0;
        HalfState hs;
        hs.s_pos = -1;
        hs.ways = ways;
        std::fill(hs.mate, hs.mate + 16, -1);
        int8_t first_seen[16];
        std::fill(first_seen, first_seen + 16, -1);

        for (int i = 0; i < n2; ++i) {
            uint8_t val = static_cast<uint8_t>((code >> (4 * i)) & 0xF);
            int p = frontier[i] - lower_N;
            if (val == EMPTY) continue;
            mask |= (1U << p);
            if (val == S_LABEL) {
                hs.s_pos = static_cast<int8_t>(p);
            } else {
                if (first_seen[val] == -1) {
                    first_seen[val] = static_cast<int8_t>(p);
                } else {
                    int8_t q = first_seen[val];
                    hs.mate[p] = q;
                    hs.mate[q] = static_cast<int8_t>(p);
                }
            }
        }
        if (hs.s_pos != -1) {
            groups[mask].push_back(hs);
        }
    }

    // 点対称 (p <-> n^2 - 1 - p) で上下を突き合わせ
    u64 ans = 0;
    for (uint32_t mask = 0; mask < (1U << n2); ++mask) {
        if (groups[mask].empty()) continue;

        uint32_t rev_mask = 0;
        for (int p = 0; p < n2; ++p) {
            if (mask & (1U << p)) rev_mask |= (1U << (n2 - 1 - p));
        }
        if (mask > rev_mask || groups[rev_mask].empty()) continue;

        int k = __builtin_popcount(mask);
        u64 sum = 0;
        for (const auto& A : groups[mask]) {
            for (const auto& B : groups[rev_mask]) {
                int cur = A.s_pos;
                int t_pos = (n2 - 1) - B.s_pos;
                int visited = 1;
                while (cur != t_pos) {
                    int b_next = (n2 - 1) - B.mate[(n2 - 1) - cur];
                    visited++;
                    cur = A.mate[b_next];
                    visited++;
                }
                if (visited == k) sum += A.ways * B.ways;
            }
        }
        ans += (mask == rev_mask) ? sum : sum * 2;
    }

    std::cerr << "  [n=" << n << " MITM max states: " << max_states
              << ", cut states: " << dp.size() << "]\n";
    return ans;
}

u64 count_hamiltonian_paths(int n) {
    return (n % 2 == 0) ? count_even_mitm(n) : count_full_dp(n);
}

int main() {
    for (int n = 1; n <= 4; ++n) {
        u64 ans = count_hamiltonian_paths(n);
        std::cout << "n=" << n << ": " << ans << "\n" << std::flush;
    }
    return 0;
}
