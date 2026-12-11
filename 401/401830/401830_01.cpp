/*
 * A401830 (Erdős Problem #788)
 * a(n) = f(n) = min_B ( |B| + max{ |C| : C ⊆ (n,2n), c1 + c2 ∉ B (c1 ≠ c2 ∈ C) } ),  B ⊆ (2n,4n)
 *   （f(n) は「どんな B ⊆ (2n,4n) に対しても、|C| + |B| >= f(n) となる C ⊆ (n,2n) がある」最大の値）。
 * n = 1, 2, ... を "0, 1, 2, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * -v のときは各項の根拠（最適な B と独立数、または「f(n-1)+1」を示した判定の数）を標準エラーに書き、
 * 標準出力は 1 行 1 項の "n a(n)" にする。
 *
 * 使う事実（証明つき）:
 *  (1) G_B: 頂点 (n,2n) ∩ N = {n+1..2n-1}、x ≠ y を x + y ∈ B のとき結ぶ。条件を満たす C は G_B の独立集合なので
 *      f(n) = min_B ( |B| + α(G_B) )。和 x + y は [2n+3, 4n-3] ⊆ (2n,4n) に入るので B はその範囲の和だけ考えればよい。
 *      頂点を n だけずらすと、L = n-1 として頂点 1..L、和 3..2L-1 の問題と同じ（平行移動で和は 2n ずれる）。
 *  (2) f(n-1) <= f(n) <= f(n-1) + 1。
 *        左: n の B に対し B' = B - 2 とすると、x ↦ x+1 で n-1 の頂点が n の頂点の一部に移り、独立集合は保たれるので
 *            α(G'_{B'}) <= α(G_B)。
 *        右: n-1 の B' に対し B = B' + 2 とすると、n の頂点は x ↦ x-1 で n-1 の頂点と 1 点に移るので α <= α' + 1。
 *      よって各 n で「|B| + α(G_B) <= f(n-1) となる B があるか」だけを判定すればよい。
 *  (3) |B| = K なら G_B の最大次数は K 以下なので α >= L/(K+1)。v = f(n-1) として、K + α <= v となりうる K だけ調べる。
 *  (4) 判定「|B| <= K かつ α(G_B) <= a」（a = v - K）を反例誘導で解く: B は「大きさ a+1 のどの集合 C についても、
 *      C の 2 点の和のどれかが B に入る」を満たす必要がある（そうでなければ C が独立集合）。
 *      見つけた C ごとに節「B は C の和のどれかを含む」を加え、自前の CDCL SAT ソルバーで |B| <= K の B を探す。
 *      B が見つかれば G_B に大きさ a+1 の独立集合があるかを厳密に調べ、あればそれを新しい C にし、なければ判定は「ある」。
 *      SAT が充足不能になれば判定は「ない」。どの (a+1) 点集合の節も正しい制約なので、次も同時に加える:
 *        C の平行移動（範囲内のもの全部）、反転 x ↦ L+1-x、等差数列（長さ a+1、全公差・全位置）。
 *      さらに反転対称性から「B の和のうち L+1 未満の個数 >= L+1 より大きい個数」を課す（B と反転の一方は必ず満たす）。
 *  (5) 安全性: f(n) = f(n-1) のときは見つけた B の α を厳密に計算し直して |B| + α <= f(n-1) を確かめる。
 *      f(n) = f(n-1) + 1 のときは、上界の B（前の n の B。元の座標では +2）の α も確かめ、下界は全部の K の判定が
 *      「ない」ことによる（SAT の充足不能の判定と、独立集合の厳密な探索に依存する）。
 *      節番号・変数番号・再始動の整数演算・統計カウンタの上限、またはメモリ確保失敗は例外として扱い、
 *      終了コード 2 で停止する。これを充足不能とは扱わず、未確定の現在項も出力しない。
 *      Luby 列は符号なし 64 ビットで計算し、全正整数入力（UINT64_MAX 以下）でシフトと減算が範囲内となる。
 *      節数 <= INT_MAX、変数数 <= INT_MAX/2 を保つので、節 ID・リテラル・ヒープ・trail の int 変換も範囲内。
 *  別に確かめたこと: n <= 14 は B の全部の部分集合の総当たり、n <= 28 は別の分枝限定、n <= 37 は Python + CaDiCaL 版と一致。
 *
 * 結果: n = 1..40: 0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14,
 *       15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18
 *       時間の目安（1 コア）: n = 34 まで約 15 秒、37 まで約 50 秒、40 まで約 4 分。重いのは f(n) = f(n-1) + 1 を示す回で、
 *       n が 3 増えるごとに約 4〜5 倍。
 *
 * コンパイル: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 401830_01.cpp -o 401830_01
 * 実行:       ./401830_01 [-v] [M]   （M: 最後の n、既定値 40、1 <= M <= 250）
 */
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cinttypes>
#include <limits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

bool verbose = false;

// Limits abort the current computation; they never mean UNSAT or optimality.
uint64_t checked_add(uint64_t a, uint64_t b, const char *what) {
    if (a > std::numeric_limits<uint64_t>::max() - b) throw std::overflow_error(what);
    return a + b;
}
uint64_t checked_multiply(uint64_t a, uint64_t b, const char *what) {
    if (b != 0 && a > std::numeric_limits<uint64_t>::max() / b) throw std::overflow_error(what);
    return a * b;
}
int checked_clause_id(size_t count) {
    // Keep both the clause count and every stored nonnegative ID within int.
    if (count >= static_cast<size_t>(std::numeric_limits<int>::max()))
        throw std::length_error("SAT clause ID limit reached; current term unfinished");
    return static_cast<int>(count);
}

// =============================== 小さな CDCL SAT ソルバー ===============================
class Sat {
  public:
    int new_var() {
        if (nvars >= variable_limit) throw std::length_error("SAT variable ID limit reached; current term unfinished");
        const int v = nvars++;
        assigns.push_back(0); level.push_back(0); reason.push_back(-1); activity.push_back(0.0);
        phase.push_back(0); seen.push_back(0); watches.emplace_back(); watches.emplace_back(); heap_insert(v); return v;
    }
    static int lit(int v, bool neg) {
        if (v < 0 || v >= variable_limit) throw std::out_of_range("SAT literal ID limit reached; current term unfinished");
        return 2 * v + (neg ? 1 : 0);
    }
    bool add_clause(std::vector<int> c) {           // 0 段階で節を加える。矛盾したら false
        if (!ok) return false;
        cancel_until(0);
        std::sort(c.begin(), c.end());
        c.erase(std::unique(c.begin(), c.end()), c.end());
        std::vector<int> d;
        for (size_t i = 0; i < c.size(); i++) {
            if (i + 1 < c.size() && c[i + 1] == (c[i] ^ 1)) return true;   // x ∨ ¬x
            const int val = value(c[i]);
            if (val == 1) return true;
            if (val == 0) d.push_back(c[i]);
        }
        if (d.empty()) { ok = false; return false; }
        if (d.size() == 1) { enqueue(d[0], -1); if (propagate() >= 0) ok = false; return ok; }
        attach(d, false);
        return true;
    }
    // 1: 充足（model に値）、0: 充足不能
    int solve() {
        if (!ok) return 0;
        cancel_until(0);
        if (propagate() >= 0) { ok = false; return 0; }
        uint64_t conflicts = 0, restart_limit = 100, luby_i = 1;
        size_t max_learnts = clauses.size() / 3 + 1000;
        while (true) {
            const int confl = propagate();
            if (confl >= 0) {
                conflicts = checked_add(conflicts, 1, "SAT conflict counter limit reached; current term unfinished");
                if (decision_level() == 0) { ok = false; return 0; }
                std::vector<int> learnt; int bt;
                analyze(confl, learnt, bt);
                cancel_until(bt);
                if (learnt.size() == 1) enqueue(learnt[0], -1);
                else { const int ci = attach(learnt, true); enqueue(learnt[0], ci); }
                var_inc *= 1.0 / 0.95;
                if (conflicts >= restart_limit) {
                    cancel_until(0);
                    const uint64_t interval = checked_multiply(100, luby(luby_i), "SAT restart interval limit reached; current term unfinished");
                    restart_limit = checked_add(conflicts, interval, "SAT restart counter limit reached; current term unfinished");
                    luby_i = checked_add(luby_i, 1, "SAT Luby index limit reached; current term unfinished");
                    if (num_learnts > max_learnts) {
                        reduce();
                        const size_t increment = max_learnts / 10;
                        if (max_learnts > std::numeric_limits<size_t>::max() - increment)
                            throw std::overflow_error("SAT learned-clause threshold limit reached; current term unfinished");
                        max_learnts += increment;
                    }
                }
            } else {
                int next = -1;
                while (!heap.empty()) { const int v = heap_pop(); if (assigns[static_cast<size_t>(v)] == 0) { next = v; break; } }
                if (next < 0) {
                    model.assign(static_cast<size_t>(nvars), false);
                    for (int v = 0; v < nvars; v++) model[static_cast<size_t>(v)] = assigns[static_cast<size_t>(v)] == 1;
                    cancel_until(0);
                    return 1;
                }
                trail_lim.push_back(static_cast<int>(trail.size()));
                enqueue(lit(next, phase[static_cast<size_t>(next)] == 0), -1);
            }
        }
    }
    std::vector<bool> model;

  private:
    struct Clause { std::vector<int> lits; bool learnt; bool deleted; double act; };
    // This also bounds literal 2*v+1, heap child 2*i+1, and trail indices.
    static constexpr int variable_limit = std::numeric_limits<int>::max() / 2;
    int nvars = 0;
    bool ok = true;
    std::vector<signed char> assigns;               // 1 真, -1 偽, 0 未定（変数ごと）
    std::vector<int> level, reason, trail, trail_lim;
    std::vector<double> activity;
    std::vector<signed char> phase, seen;
    std::vector<std::vector<int>> watches;          // リテラル -> 節番号（そのリテラルが偽になったら見る）
    std::vector<Clause> clauses;
    size_t qhead = 0, num_learnts = 0;
    double var_inc = 1.0, cla_inc = 1.0;
    std::vector<int> heap, heap_pos;

    int value(int l) const { const int a = assigns[static_cast<size_t>(l >> 1)]; return (l & 1) ? -a : a; }
    int decision_level() const { return static_cast<int>(trail_lim.size()); }
    void enqueue(int l, int from) {
        const size_t v = static_cast<size_t>(l >> 1);
        assigns[v] = (l & 1) ? -1 : 1; level[v] = decision_level(); reason[v] = from; trail.push_back(l);
    }
    int attach(const std::vector<int> &c, bool learnt) {
        const int ci = checked_clause_id(clauses.size());
        clauses.push_back({c, learnt, false, 0.0});
        if (learnt) num_learnts++;
        watches[static_cast<size_t>(c[0] ^ 1)].push_back(ci);
        watches[static_cast<size_t>(c[1] ^ 1)].push_back(ci);
        return ci;
    }
    int propagate() {
        while (qhead < trail.size()) {
            const int p = trail[qhead++];             // p が真になった: ¬p を見張る節を見る
            std::vector<int> &ws = watches[static_cast<size_t>(p)];
            size_t i = 0, j = 0;
            while (i < ws.size()) {
                const int ci = ws[i++];
                Clause &c = clauses[static_cast<size_t>(ci)];
                if (c.deleted) continue;
                std::vector<int> &L = c.lits;
                const int fl = p ^ 1;
                if (L[0] == fl) std::swap(L[0], L[1]);
                if (value(L[0]) == 1) { ws[j++] = ci; continue; }
                bool found = false;
                for (size_t k = 2; k < L.size(); k++)
                    if (value(L[k]) != -1) { std::swap(L[1], L[k]); watches[static_cast<size_t>(L[1] ^ 1)].push_back(ci); found = true; break; }
                if (found) continue;
                ws[j++] = ci;
                if (value(L[0]) == -1) { while (i < ws.size()) ws[j++] = ws[i++]; ws.resize(j); qhead = trail.size(); return ci; }
                enqueue(L[0], ci);
            }
            ws.resize(j);
        }
        return -1;
    }
    void bump(int v) {
        double &a = activity[static_cast<size_t>(v)];
        a += var_inc;
        if (a > 1e100) { for (double &x : activity) x *= 1e-100; var_inc *= 1e-100; }
        if (heap_pos[static_cast<size_t>(v)] >= 0) heap_up(heap_pos[static_cast<size_t>(v)]);
    }
    void analyze(int confl, std::vector<int> &out, int &bt) {
        out.assign(1, 0);
        int pathC = 0, p = -1;
        size_t idx = trail.size();
        do {
            Clause &c = clauses[static_cast<size_t>(confl)];
            if (c.learnt) { c.act += cla_inc; if (c.act > 1e20) { for (Clause &d : clauses) d.act *= 1e-20; cla_inc *= 1e-20; } }
            for (size_t k = (p < 0) ? 0 : 1; k < c.lits.size(); k++) {
                const int q = c.lits[k];
                const size_t v = static_cast<size_t>(q >> 1);
                if (!seen[v] && level[v] > 0) {
                    seen[v] = 1; bump(static_cast<int>(v));
                    if (level[v] >= decision_level()) pathC++; else out.push_back(q);
                }
            }
            while (!seen[static_cast<size_t>(trail[--idx] >> 1)]) {}
            p = trail[idx];
            confl = reason[static_cast<size_t>(p >> 1)];
            seen[static_cast<size_t>(p >> 1)] = 0;
            pathC--;
            if (confl >= 0) {                          // 理由節の先頭を p にそろえる
                std::vector<int> &L = clauses[static_cast<size_t>(confl)].lits;
                for (size_t k = 0; k < L.size(); k++) if (L[k] == p) { std::swap(L[0], L[k]); break; }
            }
        } while (pathC > 0);
        out[0] = p ^ 1;
        for (size_t k = 1; k < out.size(); k++) seen[static_cast<size_t>(out[k] >> 1)] = 0;
        bt = 0;
        if (out.size() > 1) {
            size_t mi = 1;
            for (size_t k = 2; k < out.size(); k++) if (level[static_cast<size_t>(out[k] >> 1)] > level[static_cast<size_t>(out[mi] >> 1)]) mi = k;
            std::swap(out[1], out[mi]);
            bt = level[static_cast<size_t>(out[1] >> 1)];
        }
        cla_inc *= 1.0 / 0.999;
    }
    void cancel_until(int lv) {
        if (decision_level() <= lv) return;
        for (size_t c = trail.size(); c > static_cast<size_t>(trail_lim[static_cast<size_t>(lv)]); c--) {
            const size_t v = static_cast<size_t>(trail[c - 1] >> 1);
            phase[v] = static_cast<signed char>(trail[c - 1] & 1);
            assigns[v] = 0; reason[v] = -1;
            if (heap_pos[v] < 0) heap_insert(static_cast<int>(v));
        }
        trail.resize(static_cast<size_t>(trail_lim[static_cast<size_t>(lv)]));
        trail_lim.resize(static_cast<size_t>(lv));
        qhead = trail.size();
    }
    void reduce() {                                     // 0 段階で、学習節の半分（活動の低いもの）を捨てる
        std::vector<int> idx;
        for (size_t i = 0; i < clauses.size(); i++) if (clauses[i].learnt && !clauses[i].deleted && clauses[i].lits.size() > 2) idx.push_back(static_cast<int>(i));
        std::sort(idx.begin(), idx.end(), [&](int x, int y) { return clauses[static_cast<size_t>(x)].act < clauses[static_cast<size_t>(y)].act; });
        for (size_t k = 0; k < idx.size() / 2; k++) {
            Clause &c = clauses[static_cast<size_t>(idx[k])];
            bool locked = false;                        // 0 段階なので理由節は 0 段階の割り当てのものだけ
            for (int l : c.lits) if (reason[static_cast<size_t>(l >> 1)] == idx[k]) locked = true;
            if (!locked) { c.deleted = true; c.lits.clear(); c.lits.shrink_to_fit(); num_learnts--; }
        }
    }
    static uint64_t luby(uint64_t i) {
        if (i == 0) throw std::invalid_argument("Luby index must be positive");
        // last is 2^k-1. A loop iteration can only shift last<=2^63-1:
        // UINT64_MAX is already >= every possible i. Hence no bit is lost.
        uint64_t last = 1;
        while (last < i) last = (last << 1) | 1;
        while (i != last) {
            // last is the smallest such boundary >=i, so i>last/2.
            i -= last >> 1;
            last = 1;
            while (last < i) last = (last << 1) | 1;
        }
        return (last >> 1) + 1; // At most 2^63, including i=UINT64_MAX.
    }
    // 活動の大きい変数を取り出すヒープ
    void heap_insert(int v) {
        if (static_cast<size_t>(v) >= heap_pos.size()) heap_pos.resize(static_cast<size_t>(v) + 1, -1);
        heap_pos[static_cast<size_t>(v)] = static_cast<int>(heap.size()); heap.push_back(v); heap_up(static_cast<int>(heap.size()) - 1);
    }
    void heap_up(int i) {
        const int v = heap[static_cast<size_t>(i)];
        while (i > 0) {
            const int pr = (i - 1) / 2;
            if (activity[static_cast<size_t>(heap[static_cast<size_t>(pr)])] >= activity[static_cast<size_t>(v)]) break;
            heap[static_cast<size_t>(i)] = heap[static_cast<size_t>(pr)]; heap_pos[static_cast<size_t>(heap[static_cast<size_t>(i)])] = i; i = pr;
        }
        heap[static_cast<size_t>(i)] = v; heap_pos[static_cast<size_t>(v)] = i;
    }
    int heap_pop() {
        const int top = heap[0];
        heap_pos[static_cast<size_t>(top)] = -1;
        const int last = heap.back(); heap.pop_back();
        if (!heap.empty()) {
            int i = 0; const int n = static_cast<int>(heap.size());
            while (true) {
                int c = 2 * i + 1;
                if (c >= n) break;
                if (c + 1 < n && activity[static_cast<size_t>(heap[static_cast<size_t>(c + 1)])] > activity[static_cast<size_t>(heap[static_cast<size_t>(c)])]) c++;
                if (activity[static_cast<size_t>(heap[static_cast<size_t>(c)])] <= activity[static_cast<size_t>(last)]) break;
                heap[static_cast<size_t>(i)] = heap[static_cast<size_t>(c)]; heap_pos[static_cast<size_t>(heap[static_cast<size_t>(i)])] = i; i = c;
            }
            heap[static_cast<size_t>(i)] = last; heap_pos[static_cast<size_t>(last)] = i;
        }
        return top;
    }
};

// 「lits のうち真は k 個以下」（逐次カウンタ）
void at_most(Sat &S, const std::vector<int> &lits, int k) {
    const int m = static_cast<int>(lits.size());
    if (k >= m) return;
    if (k <= 0) { for (int l : lits) S.add_clause({l ^ 1}); return; }
    std::vector<std::vector<int>> s(static_cast<size_t>(m), std::vector<int>(static_cast<size_t>(k)));
    for (int i = 0; i < m; i++) for (int j = 0; j < k; j++) s[static_cast<size_t>(i)][static_cast<size_t>(j)] = S.new_var();
    auto P = [](int v) { return Sat::lit(v, false); };
    auto N = [](int v) { return Sat::lit(v, true); };
    for (int i = 0; i < m; i++) {
        const int x = lits[static_cast<size_t>(i)];
        S.add_clause({x ^ 1, P(s[static_cast<size_t>(i)][0])});
        if (i > 0) {
            for (int j = 0; j < k; j++) S.add_clause({N(s[static_cast<size_t>(i - 1)][static_cast<size_t>(j)]), P(s[static_cast<size_t>(i)][static_cast<size_t>(j)])});
            for (int j = 1; j < k; j++) S.add_clause({x ^ 1, N(s[static_cast<size_t>(i - 1)][static_cast<size_t>(j - 1)]), P(s[static_cast<size_t>(i)][static_cast<size_t>(j)])});
            S.add_clause({x ^ 1, N(s[static_cast<size_t>(i - 1)][static_cast<size_t>(k - 1)])});
        }
    }
}

// =============================== グラフ G_B と独立集合 ===============================
constexpr int W = 4;                                    // 頂点 256 個まで
struct BS {
    std::array<uint64_t, W> w{};
    void set(int i) { w[static_cast<size_t>(i >> 6)] |= 1ULL << (i & 63); }
    void reset(int i) { w[static_cast<size_t>(i >> 6)] &= ~(1ULL << (i & 63)); }
    int count() const { int c = 0; for (uint64_t x : w) c += __builtin_popcountll(x); return c; }
    bool any() const { for (uint64_t x : w) if (x) return true; return false; }
    int first() const { for (int k = 0; k < W; k++) if (w[static_cast<size_t>(k)]) return k * 64 + __builtin_ctzll(w[static_cast<size_t>(k)]); return -1; }
    BS operator&(const BS &o) const { BS r; for (size_t k = 0; k < W; k++) r.w[k] = w[k] & o.w[k]; return r; }
    BS andnot(const BS &o) const { BS r; for (size_t k = 0; k < W; k++) r.w[k] = w[k] & ~o.w[k]; return r; }
};

struct Graph {
    int L = 0;                                          // 頂点 1..L（添字 0..L-1）
    std::vector<BS> adj;
    Graph(int L_, const std::vector<int> &B) : L(L_), adj(static_cast<size_t>(L_)) {
        for (int s : B)
            for (int x = 1; x <= L; x++) {
                const int y = s - x;
                if (y > x && y <= L) { adj[static_cast<size_t>(x - 1)].set(y - 1); adj[static_cast<size_t>(y - 1)].set(x - 1); }
            }
    }
    BS all() const { BS P; for (int i = 0; i < L; i++) P.set(i); return P; }
    std::vector<int> greedy() const {                   // 最小次数を順に取る独立集合（値は 1..L）
        BS P = all();
        std::vector<int> I;
        while (P.any()) {
            int bv = -1, bd = 1 << 30;
            for (int i = 0; i < L; i++)
                if ((P.w[static_cast<size_t>(i >> 6)] >> (i & 63)) & 1ULL) {
                    const int d = (adj[static_cast<size_t>(i)] & P).count();
                    if (d < bd) { bd = d; bv = i; }
                }
            I.push_back(bv + 1); P.reset(bv); P = P.andnot(adj[static_cast<size_t>(bv)]);
        }
        std::sort(I.begin(), I.end());
        return I;
    }
    // 大きさ r の独立集合を厳密に探す（見つかれば out に入れて true）
    bool find(BS P, int r, std::vector<int> &cur, std::vector<int> &out) const {
        if (r == 0) { out = cur; return true; }
        if (P.count() < r) return false;
        {                                               // 貪欲なクリーク被覆による上界
            BS Q = P; int cl = 0;
            while (Q.any() && cl < r) {
                const int v = Q.first(); Q.reset(v);
                BS K = adj[static_cast<size_t>(v)] & Q;
                while (K.any()) { const int u = K.first(); Q.reset(u); K = K & adj[static_cast<size_t>(u)]; K.reset(u); }
                cl++;
            }
            if (!Q.any() && cl < r) return false;
        }
        int v = -1, bd = 1 << 30;
        for (int i = 0; i < L; i++)
            if ((P.w[static_cast<size_t>(i >> 6)] >> (i & 63)) & 1ULL) {
                const int d = (adj[static_cast<size_t>(i)] & P).count();
                if (d < bd) { bd = d; v = i; }
            }
        cur.push_back(v + 1);
        BS P2 = P.andnot(adj[static_cast<size_t>(v)]); P2.reset(v);
        if (find(P2, r - 1, cur, out)) return true;
        cur.pop_back();
        if (bd == 0) return false;                      // 孤立点は取ってよい
        BS P3 = P; P3.reset(v);
        return find(P3, r, cur, out);
    }
    bool has_indep(int r, std::vector<int> &out) const { std::vector<int> cur; return find(all(), r, cur, out); }
    int alpha() const {                                 // 厳密な独立数
        std::vector<int> g = greedy(), tmp;
        int a = static_cast<int>(g.size());
        while (has_indep(a + 1, tmp)) a++;
        return a;
    }
};

// =============================== 判定（事実 (4)） ===============================
uint64_t total_iterations = 0;

bool decide(int L, int K, int a, std::vector<int> &witness) {
    Sat S;
    const int lo = 3, hi = 2 * L - 1;
    std::vector<int> var(static_cast<size_t>(hi + 1), -1);
    std::vector<int> all_lits, low, high_neg;
    for (int s = lo; s <= hi; s++) {
        var[static_cast<size_t>(s)] = S.new_var();
        const int l = Sat::lit(var[static_cast<size_t>(s)], false);
        all_lits.push_back(l);
        if (s < L + 1) low.push_back(l);
        else if (s > L + 1) high_neg.push_back(l ^ 1);
    }
    at_most(S, all_lits, K);                            // |B| <= K
    {                                                   // #low >= #high  ⇔  #(¬low) + #high <= #low の個数
        std::vector<int> neg;                           // ¬low と high の真の数 <= |low|
        for (int l : low) neg.push_back(l ^ 1);
        for (int l : high_neg) neg.push_back(l ^ 1);
        at_most(S, neg, static_cast<int>(low.size()));
    }
    std::set<std::vector<int>> seen;
    auto add_C = [&](const std::vector<int> &C0) {
        for (int refl = 0; refl < 2; refl++) {
            std::vector<int> D = C0;
            if (refl) for (int &x : D) x = L + 1 - x;
            std::sort(D.begin(), D.end());
            for (int t = 1 - D.front(); t <= L - D.back(); t++) {
                std::vector<int> cl;
                for (size_t i = 0; i < D.size(); i++)
                    for (size_t j = i + 1; j < D.size(); j++) cl.push_back(Sat::lit(var[static_cast<size_t>(D[i] + D[j] + 2 * t)], false));
                std::sort(cl.begin(), cl.end());
                cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
                if (seen.insert(cl).second) S.add_clause(cl);
            }
        }
    };
    for (int d = 1; d * a + 1 <= L; d++) {              // 等差数列
        std::vector<int> C;
        for (int i = 0; i <= a; i++) C.push_back(1 + d * i);
        add_C(C);
    }
    while (true) {
        if (!S.solve()) return false;
        total_iterations = checked_add(total_iterations, 1, "SAT iteration counter limit reached; current term unfinished");
        std::vector<int> B;
        for (int s = lo; s <= hi; s++) if (S.model[static_cast<size_t>(var[static_cast<size_t>(s)])]) B.push_back(s);
        const Graph G(L, B);
        std::vector<int> I = G.greedy(), C;
        if (static_cast<int>(I.size()) > a) {           // 和の種類が少ない連続 a+1 個を選ぶ
            size_t best = static_cast<size_t>(-1);
            for (size_t st = 0; st + static_cast<size_t>(a) + 1 <= I.size(); st++) {
                std::vector<int> sums;
                for (size_t i = st; i <= st + static_cast<size_t>(a); i++)
                    for (size_t j = i + 1; j <= st + static_cast<size_t>(a); j++) sums.push_back(I[i] + I[j]);
                std::sort(sums.begin(), sums.end());
                sums.erase(std::unique(sums.begin(), sums.end()), sums.end());
                if (sums.size() < best) { best = sums.size(); C.assign(I.begin() + static_cast<long>(st), I.begin() + static_cast<long>(st) + a + 1); }
            }
        } else if (!G.has_indep(a + 1, C)) {
            witness = B;
            return true;
        }
        add_C(C);
    }
}

bool parse_int(const char *text, int lo, int hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end;
    const long v = std::strtol(text, &end, 10);
    if (errno == ERANGE || *end || v < lo || v > hi) return false;
    *value = static_cast<int>(v);
    return true;
}

std::string show(const std::vector<int> &B, int n) {    // 和を 3n からの差で表示
    std::string s;
    for (int x : B) s += (s.empty() ? "" : " ") + std::to_string(x + 2 * n - 3 * n);
    return "{" + s + "}";
}

int run(int M) {
    int f = 0;
    std::vector<int> Bbest;                              // 現在の f を与える B（頂点 1..L の座標）
    const std::time_t t0 = std::time(nullptr);
    for (int n = 1; n <= M; n++) {
        const int L = n - 1;
        if (n >= 2) {
            const int v = f;                             // f(n) <= v か（事実 (2)）
            std::vector<int> wit;
            bool found = false;
            const uint64_t before = total_iterations;
            for (int K = 0; K <= v && !found; K++) {
                const int a = v - K;
                if (a < 1) break;
                if (static_cast<long long>(a) * (K + 1) < L) continue;   // 事実 (3)
                if (L >= 2) found = decide(L, K, a, wit);
            }
            if (found) {
                const int al = Graph(L, wit).alpha();
                if (static_cast<int>(wit.size()) + al > v) throw std::runtime_error("internal error: witness check failed");
                Bbest = wit;
            } else {
                // 事実 (2) 右: 正規化した座標（頂点 1..L）では同じ B のまま。G_B は頂点 L が 1 個増えるだけ
                const int al = Graph(L, Bbest).alpha();
                if (static_cast<int>(Bbest.size()) + al > v + 1) throw std::runtime_error("internal error: upper bound check failed");
                f = v + 1;
            }
            if (verbose)
                std::fprintf(stderr, "[n=%d: f=%d; %s B = 3n + %s (|B|=%zu, alpha=%d); SAT iterations %" PRIu64 "; %lds]\n", n, f,
                             found ? "f(n)=f(n-1), witness" : "f(n)=f(n-1)+1 (no B reaches f(n-1)); upper bound",
                             show(Bbest, n).c_str(), Bbest.size(), Graph(L, Bbest).alpha(), total_iterations - before,
                             static_cast<long>(std::time(nullptr) - t0));
        }
        const int rc = verbose ? std::printf("%d %d\n", n, f) : std::printf(n == 1 ? "%d" : ", %d", f);
        if (rc < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    }
    if (!verbose && (std::printf("\n") < 0 || std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int M = 40, i = 1;
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 1, 250, &M))) {
        std::fprintf(stderr, "Usage: %s [-v] [M]  (1 <= M <= 250; default 40)\n", argv[0]);
        return 1;
    }
    try {
        return run(M);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
