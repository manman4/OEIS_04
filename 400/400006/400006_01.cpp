// A400006: Number of Hamiltonian paths between two fixed opposite corners
// of the n x n x n grid graph. For n = 1 the path has length zero.
// Build: c++ -O3 -std=c++17 400006_01.cpp -o 400006_01
// Run: ./400006_01  (prints n = 1, 2, 3, 4 in order)

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using u64 = uint64_t;

// 各頂点の状態を 4 ビットで表す。次数 0 は EMPTY、次数 2 は DONE。
// 次数 1 の頂点は同じ道の両端に同じ番号 (1..8) を付ける。
// 始点 s が消えた後は、その道のもう一端を S_LABEL で表す。
// NEW_COMP は辺を追加してから番号を振り直すまでの一時ラベル。
constexpr int PACKED = 16;
constexpr int WORK = PACKED + 1;
constexpr uint8_t EMPTY = 0;
constexpr uint8_t NEW_COMP = 13;
constexpr uint8_t S_LABEL = 14;
constexpr uint8_t DONE = 15;

struct HalfState {
    int8_t s_pos;
    int8_t mate[PACKED];
    u64 ways;
};

// 各 DP 状態は処理済みの辺集合の各頂点での次数を定める。
// 小さい格子も未使用の頂点の次数を 0 として 4^3 格子に埋め込める。
// (z,y) 順に x 方向の 4 頂点の列を処理し、既知の入辺を引いた残りの
// 次数を r_i、利用可能な正の y,z 方向の数を k とする。列内の辺の
// 有無を b_1,b_2,b_3、b_0=b_4=0 とすると、この列の選択肢は
//   sum_b prod_{i=0..3} C(k, r_i - b_i - b_{i+1})  (範囲外の C は 0)。
// r in {0,1,2}^4 の 81 通りでの最大値は k=0,1,2 の順に 1,5,41。
// 各々 1,6,9 列なので各状態の重みは最大 5^6 * 41^9 (< 2^64)。
// 接続に成功した組は異なる完成した道に対応し、積と部分和にも同じ
// 上界が使える。条件を満たした組についてだけ積を計算する。
u64 checked_add(u64 a, u64 b) {
    u64 result;
    if (__builtin_add_overflow(a, b, &result))
        throw std::overflow_error("path count addition overflow");
    return result;
}

u64 checked_mul(u64 a, u64 b) {
    u64 result;
    if (__builtin_mul_overflow(a, b, &result))
        throw std::overflow_error("path count multiplication overflow");
    return result;
}

struct FrontierResult {
    std::vector<int> frontier;
    std::vector<std::pair<u64, u64>> dp;
    size_t max_states;
};

// 全体 DP と下半分の DP で同じ辺の選択・併合規則を使う。
// 下半分では z = n/2 に断面を横切る各辺の仮の端点を置き、
// その端点だけは次数 0 または 1 のまま最後まで残す。
template<bool Half>
FrontierResult run_frontier(int n) {
    if (Half ? (n != 2 && n != 4) : (n != 2 && n != 3))
        throw std::invalid_argument("unsupported grid size for frontier DP");

    const int layers = Half ? n / 2 : n;
    const int interior = layers * n * n;
    const int N = (layers + (Half ? 1 : 0)) * n * n;
    const int s = 0;
    const int t = Half ? -1 : N - 1;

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

    // 正の 3 方向の辺を各 1 回だけ処理する。
    for (int z = 0; z < layers; ++z) {
        for (int y = 0; y < n; ++y) {
            for (int x = 0; x < n; ++x) {
                int u = vid(x, y, z);
                if (x + 1 < n) add_edge(u, vid(x + 1, y, z));
                if (y + 1 < n) add_edge(u, vid(x, y + 1, z));
                if (Half || z + 1 < n) add_edge(u, vid(x, y, z + 1));
            }
        }
    }

    auto target_deg = [=](int w) { return (w == s || w == t) ? 1 : 2; };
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
        // 保存時は最大 16 頂点。一時的な 17 番目は新しい頂点で次数 0。
        if (cur_len > WORK) throw std::logic_error("working frontier too wide");
        const bool rem_u = (u < interior && rem_deg[u] == 0);
        const bool rem_v = (v < interior && rem_deg[v] == 0);

        std::vector<int> keep_idx;
        keep_idx.reserve(cur_len);
        for (int i = 0; i < cur_len; ++i) {
            if ((rem_u && i == ui) || (rem_v && i == vi)) continue;
            keep_idx.push_back(i);
        }

        if (keep_idx.size() > PACKED) throw std::logic_error("packed frontier too wide");
        next_dp.clear();

        auto relabel_mate = [cur_len](uint8_t* st, uint8_t from, uint8_t to) {
            for (int i = 0; i < cur_len; ++i) {
                if (st[i] == from) {
                    st[i] = to;
                    return;
                }
            }
            throw std::logic_error("missing path endpoint");
        };

        auto finalize_and_push = [&](uint8_t st[WORK], u64 ways) {
            if (u < interior && state_deg(st[ui]) + rem_deg[u] < target_deg(u)) return;
            if (v < interior && state_deg(st[vi]) + rem_deg[v] < target_deg(v)) return;

            auto check_remove = [&](int w, int wi) -> bool {
                uint8_t lw = st[wi];
                if (w == s) {
                    if (lw == EMPTY || lw == DONE || lw == S_LABEL) return false;
                    st[wi] = EMPTY;
                    relabel_mate(st, lw, S_LABEL);
                    return true;
                }
                if (w == t) {
                    // 全体 DP の最後の辺で終点 t を確定する。
                    return lw == S_LABEL;
                }
                return lw == DONE;
            };

            if (rem_u && !check_remove(u, ui)) return;
            if (rem_v && !check_remove(v, vi)) return;

            // 初出順に番号を振り、同じ接続関係を同じキーにまとめる。
            uint8_t remap[16] = {};
            uint8_t next_id = 1;
            u64 key = 0;
            for (int pos = 0; pos < static_cast<int>(keep_idx.size()); ++pos) {
                uint8_t val = st[keep_idx[pos]];
                if (val != EMPTY && val != S_LABEL && val != DONE) {
                    if (remap[val] == 0) {
                        if (next_id > PACKED / 2) throw std::logic_error("too many path labels");
                        remap[val] = next_id++;
                    }
                    val = remap[val];
                }
                key |= (static_cast<u64>(val) << (4 * pos));
            }
            next_dp.emplace_back(key, ways);
        };

        for (const auto& [code, ways] : dp) {
            uint8_t base[WORK] = {};
            for (int i = 0; i < cur_len; ++i) {
                base[i] = (i < PACKED) ? static_cast<uint8_t>((code >> (4 * i)) & 0xF) : EMPTY;
            }

            // 1. 辺 (u, v) を使わない遷移
            {
                uint8_t st[WORK];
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
            // 同じ道の両端をつなぐと閉路ができる。
            if (lu != EMPTY && lu == lv) ok = false;

            if (ok) {
                uint8_t st[WORK];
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
                    if (lv == S_LABEL) relabel_mate(st, lu, S_LABEL);
                    else relabel_mate(st, lv, lu);
                }
                finalize_and_push(st, ways);
            }
        }

        std::sort(next_dp.begin(), next_dp.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        dp.clear();
        for (const auto& [k, w] : next_dp) {
            if (!dp.empty() && dp.back().first == k) {
                dp.back().second = checked_add(dp.back().second, w);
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

    return {std::move(frontier), std::move(dp), max_states};
}

// n = 2 では全体 DP と中央断面法を相互に検算できる。
u64 count_full_dp(int n) {
    if (n == 1) return 1;
    auto [frontier, dp, max_states] = run_frontier<false>(n);
    if (!frontier.empty() || dp.size() > 1 || (!dp.empty() && dp.front().first != 0))
        throw std::logic_error("invalid final frontier");
    std::cerr << "  [n=" << n << " full DP max states: " << max_states << "]\n";
    return dp.empty() ? 0 : dp.front().second;
}

u64 count_even_mitm(int n) {
    auto [frontier, dp, max_states] = run_frontier<true>(n);
    const int n2 = n * n;
    const int lower_N = (n / 2) * n2;
    if (static_cast<int>(frontier.size()) != n2)
        throw std::logic_error("incomplete cut");
    uint32_t seen = 0;
    for (int w : frontier) {
        const int p = w - lower_N;
        if (p < 0 || p >= n2 || (seen & (1U << p)))
            throw std::logic_error("invalid cut position");
        seen |= 1U << p;
    }

    // 中央断面の使用辺マスクごとに状態を分類
    std::vector<std::vector<HalfState>> groups(1U << n2);
    for (const auto& [code, ways] : dp) {
        uint32_t mask = 0;
        HalfState hs;
        hs.s_pos = -1;
        hs.ways = ways;
        std::fill(hs.mate, hs.mate + PACKED, -1);
        int8_t first_seen[PACKED];
        std::fill(first_seen, first_seen + PACKED, -1);

        int unpaired = 0;
        for (int i = 0; i < n2; ++i) {
            uint8_t val = static_cast<uint8_t>((code >> (4 * i)) & 0xF);
            int p = frontier[i] - lower_N;
            if (val == EMPTY) continue;
            mask |= (1U << p);
            if (val == S_LABEL) {
                if (hs.s_pos != -1) throw std::logic_error("multiple start endpoints");
                hs.s_pos = static_cast<int8_t>(p);
            } else {
                if (val > PACKED / 2) throw std::logic_error("invalid cut label");
                const int8_t q = first_seen[val];
                if (q == -1) {
                    first_seen[val] = static_cast<int8_t>(p);
                    ++unpaired;
                } else {
                    if (hs.mate[q] != -1) throw std::logic_error("repeated cut pair");
                    hs.mate[p] = q;
                    hs.mate[q] = static_cast<int8_t>(p);
                    --unpaired;
                }
            }
        }
        if (hs.s_pos == -1 || unpaired != 0)
            throw std::logic_error("incomplete cut pairing");
        groups[mask].push_back(hs);
    }

    // 点対称で下半分を上半分に写すと s は t に、断面の位置 p は
    // n^2-1-p に移る。使用辺は始点側の 1 本と残りの対からなり奇数本。
    // n が偶数なので反転に固定点はなく、奇数本のマスクは必ず変わる。
    // 点対称で対応する二つのマスクの片方だけを数え、最後に 2 倍する。
    u64 ans = 0;
    for (uint32_t mask = 0; mask < (1U << n2); ++mask) {
        if (groups[mask].empty()) continue;

        uint32_t rev_mask = 0;
        for (int p = 0; p < n2; ++p) {
            if (mask & (1U << p)) rev_mask |= (1U << (n2 - 1 - p));
        }
        if (mask > rev_mask || groups[rev_mask].empty()) continue;

        // 対応するマスクを重ねると s-t 道が 1 本と、閉路が 0 本以上。
        // 上下の対を交互にたどって全 k 本を通る場合だけが連結。
        // 両側の対は検査済みで、終点に達するまで各ステップで対応する端点が存在する。
        const int k = __builtin_popcount(mask);
        u64 sum = 0;
        for (const auto& A : groups[mask]) {
            for (const auto& B : groups[rev_mask]) {
                int cur = A.s_pos;
                int t_pos = (n2 - 1) - B.s_pos;
                int visited = 1;
                while (cur != t_pos && visited < k) {
                    int b_next = (n2 - 1) - B.mate[(n2 - 1) - cur];
                    visited++;
                    cur = A.mate[b_next];
                    visited++;
                }
                if (cur != t_pos) throw std::logic_error("invalid cut traversal");
                if (visited == k) sum = checked_add(sum, checked_mul(A.ways, B.ways));
            }
        }
        ans = checked_add(ans, checked_mul(sum, 2));
    }

    std::cerr << "  [n=" << n << " MITM max states: " << max_states
              << ", cut states: " << dp.size() << "]\n";
    return ans;
}

u64 count_hamiltonian_paths(int n) {
    if (n < 1 || n > 4) throw std::invalid_argument("n must be in 1..4");
    return (n % 2 == 0) ? count_even_mitm(n) : count_full_dp(n);
}

int main(int argc, char**) try {
    if (argc != 1) throw std::invalid_argument("usage: ./400006_01");
    for (int n = 1; n <= 4; ++n) {
        u64 ans = count_hamiltonian_paths(n);
        std::cout << "n=" << n << ": " << ans << "\n" << std::flush;
        if (!std::cout) throw std::runtime_error("output failed");
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
