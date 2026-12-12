/*
 * A401005 (Erdős Problem #963)
 * a(n) = f(n) = 実数の n 元集合 A がいつも大きさ k 以上の dissociated な部分集合 B（すべての部分 S ⊆ B の和 Σ_{b∈S} b が
 *        互いに異なる）を含むような最大の k。
 * n = 1, 2, ... を "0, 1, 1, 2, ..." の形で 1 項ずつ標準出力に書き出す（ファイルは作らない）。
 * -v のときは経過と根拠を標準エラーに書き、標準出力は 1 行 1 項の "n a(n)" にする。
 *
 * 使う事実（証明つき）:
 *  (1) 単調性: A' ⊆ A なら A' の dissociated な部分集合は A のものでもある。極大な dissociated 部分集合 B に
 *      入らない要素はすべて B の符号付き和で表せる。dissociated な k 元部分集合がなければ |B| <= k-1 なので、
 *      集合の大きさは 3^(k-1) 以下。そこで g(k) をそのような実数集合の最大要素数とすると、
 *      f(n) >= k ⇔ n > g(k)、つまり f(n) = #{k >= 1 : g(k) < n}。
 *  (2) 0 と符号: 0 はどの dissociated な集合にも入らない（空集合の和と同じ 0）。x と -x は同時に入らない（和が 0）。
 *      B が dissociated かどうかは、各要素の符号を変えても変わらない（関係 Σ δ_b b = 0, δ ∈ {-1,0,1} の δ_b を
 *      -δ_b にすればよい）。よって A の dissociated な部分集合の最大の大きさは U = {|a| : a ∈ A, a ≠ 0} のものと同じで、
 *      |A| <= 2|U| + 1（等号は A = {0} ∪ U ∪ (-U)）。したがって g(k) = 2·g₊(k) + 1。ここで g₊(k) は
 *      「dissociated な k 元部分集合を持たない正の実数の集合の最大の大きさ」。
 *  (3) dissociated でない ⇔ 関係 Σ δ_i x_i = 0（δ ∈ {-1,0,1}、すべて 0 ではない）がある ⇔ 部分和に重なりがある。
 *  (4) g₊(k) の厳密な探索（下の extend / cover）。正の数 y_1 > y_2 > … を大きい順に決める。B を「上から貪欲に選んだ
 *      dissociated な集合」とする（y_i は B ∪ {y_i} が dissociated のときだけ B に入れる）。dissociated な k 元部分集合が
 *      ないので |B| <= k-1。B に入らない y は、そのとき B ∪ {y} が dissociated でなく B は dissociated なので、関係は y を
 *      係数 ±1 で含み、y = Σ_{b∈B} ε_b b（ε ∈ {-1,0,1}）。B の要素だけをパラメータ p とし、他の要素をその線形式で表して、
 *        (a) y = ε·B（全部の ε を試す）、(b) y が B に入る（新しいパラメータ、|B| < k-1 のとき）
 *      と枝分かれする（実際の配置はどちらかに当てはまる）。要素を加えるたびに、それを含む k 元部分集合がすべて関係を
 *      持つか調べ、一般の点で持たないものには、その関係のどれかの一次式 = 0 を課す分岐をする（課すと成り立つ関係は
 *      増えるだけで、値全体の正の数倍は配置を変えない）。B が一般の点で dissociated でなくなった枝は (b) の仮定に反するので捨てる。
 *      順序 y_1 > … > y_m > 0 が実現できるかは、差の線形式 a_i について「a_i·p > 0 がすべて成り立つ p があるか」で、
 *      Gordan の定理により、非零の非負係数による従属がないことと同値。そのような従属があるなら、
 *      台が極小なものでは台の上の従属空間は 1 次元で、台は r+1 要素以下。これを整数消去で調べる。
 *      見つかった配置は有理数の単体法による解を正の整数倍して整数化し、すべての k 元部分集合を調べ直す。
 *  (5) 下界の例: {1}, {1,2,3}, {1,…,6}, {1,…,10,12,13,15} により、g₊(2..5) >= 1,3,6,13。
 *      k >= 6 では必要な範囲で区間 {1,…,m} を検査する。各例は部分和を直接比較して確かめる。
 *
 * 確定値: g₊(1..5) = 0,1,3,6,13。{1,…,23} から g₊(6) >= 23 なので、f(28..47) = 5。
 * 第48項を決めるには、dissociated な6元部分集合を持たない24元の正の実数集合があるかを判定すればよい。
 * C版 401005_01.c は g₊(5) <= 13 を、最大値300以下の整数集合への帰着と有限探索で独立に検証する。
 *
 * 実行範囲と整数演算:
 *   M <= 1000 なので、M までの項を判定するには高々500個の正の数の配置で足りる。{1,…,500} の任意の13元部分集合の
 *   部分和は 0..6500 にあり、2^13 個すべてが異なることはない。このため試す k は13以下で、パラメータ数は12以下。
 *   係数の絶対値は 2^40 以下に制限する。差の係数は高々 2^41、符号付き和と部分和の係数は高々 13*2^40。
 *   整数化した実例は long long の範囲を確認し、その部分和は __int128 で求める。
 *   大きな中間値には検査付き __int128 演算を使う。表現できない計算は終了コード2で停止する。
 *   探索時間は入力で大きく異なる。途中で止まっても、それまでに出力した項は確定値。
 * ビルドには __int128 とオーバーフロー検査組み込み関数を備えた GCC または Clang が必要。
 *   g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror 401005_01.cpp -o 401005_01
 *   macOS では g++ の代わりに /usr/bin/xcrun --sdk macosx clang++ を使用できる。
 * 実行: ./401005_01 [-v] [M]  （M: 最後の n、既定値 47、1 <= M <= 1000）
 */
#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

__extension__ typedef __int128 i128;
typedef long long i64;
constexpr int MAX_N = 1000;
constexpr int MAX_K = 13;
constexpr int MAX_R = MAX_K - 1;
constexpr int MAX_SUMS = 1 << MAX_K;
static_assert((MAX_N / 2) * MAX_K + 1 < MAX_SUMS);
static_assert(std::numeric_limits<int>::digits >= 31);
static_assert(std::numeric_limits<i64>::digits == 63);
bool verbose = false;

// GCC/Clang の組み込み関数は、符号付き演算の結果が型に収まるかを調べる。
i128 checked_add(i128 a, i128 b) {
    i128 out;
    if (__builtin_add_overflow(a, b, &out)) throw std::overflow_error("integer addition overflow");
    return out;
}
i128 checked_sub(i128 a, i128 b) {
    i128 out;
    if (__builtin_sub_overflow(a, b, &out)) throw std::overflow_error("integer subtraction overflow");
    return out;
}
i128 checked_mul(i128 a, i128 b) {
    i128 out;
    if (__builtin_mul_overflow(a, b, &out)) throw std::overflow_error("integer multiplication overflow");
    return out;
}
i128 iabs(i128 x) { return x < 0 ? checked_sub(0, x) : x; }

i128 gcd128(i128 a, i128 b) { a = iabs(a); b = iabs(b); while (b) { const i128 t = a % b; a = b; b = t; } return a; }
const i128 QLIM = static_cast<i128>(1) << 100;
struct Q {
    i128 n = 0, d = 1;
    Q() {}
    explicit Q(i128 a, i128 b = 1) : n(a), d(b) { norm(); }
    void norm() {
        if (d == 0) throw std::runtime_error("internal error: division by zero");
        if (d < 0) { n = checked_sub(0, n); d = checked_sub(0, d); }
        const i128 g = gcd128(n, d);
        if (g > 1) { n /= g; d /= g; }
        if (iabs(n) > QLIM || d > QLIM) throw std::runtime_error("rational number too large (stopped for safety)");
    }
};
Q add(const Q &a, const Q &b) {
    const i128 g = gcd128(a.d, b.d);
    return Q(checked_add(checked_mul(a.n, b.d / g), checked_mul(b.n, a.d / g)),
             checked_mul(a.d, b.d / g));
}
Q sub(const Q &a, const Q &b) {
    return add(a, Q(checked_sub(0, b.n), b.d));
}
Q mul(const Q &a, const Q &b) {
    i128 g1 = gcd128(a.n, b.d), g2 = gcd128(b.n, a.d);
    if (g1 == 0) g1 = 1;
    if (g2 == 0) g2 = 1;
    return Q(checked_mul(a.n / g1, b.n / g2), checked_mul(a.d / g2, b.d / g1));
}
Q divq(const Q &a, const Q &b) { return mul(a, Q(b.d, b.n)); }
int sgn(const Q &a) { return a.n > 0 ? 1 : (a.n < 0 ? -1 : 0); }

// rows·p >= 1 となる p ∈ R^r があるか（第 1 段の単体法、Bland の規則）。sol があれば解を返す
bool lp_feasible(const std::vector<std::vector<i64>> &rows, int r, std::vector<Q> *sol) {
    const int m = static_cast<int>(rows.size());
    if (m == 0) { if (sol) sol->assign(static_cast<size_t>(r), Q(0)); return true; }
    if (r == 0) return false;
    const int nc = 2 * r + 2 * m;                 // u, w (p = u - w), 余裕変数, 人工変数, 右辺
    std::vector<std::vector<Q>> T(static_cast<size_t>(m + 1), std::vector<Q>(static_cast<size_t>(nc + 1)));
    std::vector<int> basis(static_cast<size_t>(m));
    auto at = [&T](int i, int j) -> Q & { return T[static_cast<size_t>(i)][static_cast<size_t>(j)]; };
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < r; j++) {
            at(i, j) = Q(rows[static_cast<size_t>(i)][static_cast<size_t>(j)]);
            at(i, r + j) = Q(-static_cast<i128>(rows[static_cast<size_t>(i)][static_cast<size_t>(j)]));
        }
        at(i, 2 * r + i) = Q(-1);
        at(i, 2 * r + m + i) = Q(1);
        at(i, nc) = Q(1);
        basis[static_cast<size_t>(i)] = 2 * r + m + i;
    }
    for (int j = 0; j <= nc; j++) {
        Q s(0);
        for (int i = 0; i < m; i++) s = add(s, at(i, j));
        at(m, j) = sub(Q(0), s);
    }
    for (int i = 0; i < m; i++) at(m, 2 * r + m + i) = Q(0);
    while (true) {
        int pc = -1;
        for (int j = 0; j < nc; j++) if (sgn(at(m, j)) < 0) { pc = j; break; }
        if (pc < 0) break;
        int pr = -1;
        Q best;
        for (int i = 0; i < m; i++)
            if (sgn(at(i, pc)) > 0) {
                const Q ratio = divq(at(i, nc), at(i, pc));
                const int c = pr < 0 ? -1 : sgn(sub(ratio, best));
                if (pr < 0 || c < 0 || (c == 0 && basis[static_cast<size_t>(i)] < basis[static_cast<size_t>(pr)])) { pr = i; best = ratio; }
            }
        if (pr < 0) throw std::runtime_error("internal error: unbounded phase-1 LP");
        const Q pv = at(pr, pc);
        for (int j = 0; j <= nc; j++) at(pr, j) = divq(at(pr, j), pv);
        for (int i = 0; i <= m; i++)
            if (i != pr && sgn(at(i, pc)) != 0) {
                const Q f = at(i, pc);
                for (int j = 0; j <= nc; j++) if (sgn(at(pr, j)) != 0) at(i, j) = sub(at(i, j), mul(f, at(pr, j)));
            }
        basis[static_cast<size_t>(pr)] = pc;
    }
    const bool feas = sgn(at(m, nc)) == 0;
    if (feas && sol) {
        sol->assign(static_cast<size_t>(r), Q(0));
        for (int i = 0; i < m; i++) {
            const int b = basis[static_cast<size_t>(i)];
            if (b < r) (*sol)[static_cast<size_t>(b)] = add((*sol)[static_cast<size_t>(b)], at(i, nc));
            else if (b < 2 * r) (*sol)[static_cast<size_t>(b - r)] = sub((*sol)[static_cast<size_t>(b - r)], at(i, nc));
        }
    }
    return feas;
}

// ======================= 配置（パラメータの線形式） =======================
struct Cfg { int r = 0; std::vector<std::vector<i64>> f; };
const i64 CLIM = static_cast<i64>(1) << 40;
int K = 0, NT = 0;                                   // dissociated な K 元部分集合を持たない NT 元の配置を探す
uint64_t nodes = 0;
std::chrono::steady_clock::time_point t_start;
Cfg witness;

std::vector<std::vector<i64>> order_rows(const Cfg &c) {   // y_i - y_{i+1} >= 1（大きい順）, y_last >= 1
    std::vector<std::vector<i64>> rows;
    for (size_t i = 0; i < c.f.size(); i++) {
        std::vector<i64> row(static_cast<size_t>(c.r));
        for (size_t j = 0; j < static_cast<size_t>(c.r); j++) row[j] = c.f[i][j] - (i + 1 < c.f.size() ? c.f[i + 1][j] : 0);
        rows.push_back(row);
    }
    return rows;
}
bool has_relation(const Cfg &c, const int *T, int t) {     // 事実 (3)（一般の点で）
    if (t < 0 || t > MAX_K || c.r < 0 || c.r > MAX_R)
        throw std::logic_error("subset-sum workspace bounds");
    static i64 buf[MAX_SUMS][MAX_R];
    static int ord[MAX_SUMS];
    const int R = c.r, n = 1 << t;
    for (int j = 0; j < R; j++) buf[0][j] = 0;
    for (int m = 1; m < n; m++) {
        const int b = __builtin_ctz(static_cast<unsigned>(m));
        const i64 *src = buf[m & (m - 1)];
        const std::vector<i64> &add_ = c.f[static_cast<size_t>(T[b])];
        for (int j = 0; j < R; j++) buf[m][j] = src[j] + add_[static_cast<size_t>(j)];
    }
    for (int m = 0; m < n; m++) ord[m] = m;
    std::sort(ord, ord + n, [R](int x, int y) { for (int j = 0; j < R; j++) if (buf[x][j] != buf[y][j]) return buf[x][j] < buf[y][j]; return false; });
    for (int i = 1; i < n; i++) { bool eq = true; for (int j = 0; j < R; j++) if (buf[ord[i]][j] != buf[ord[i - 1]][j]) { eq = false; break; } if (eq) return true; }
    return false;
}
Cfg impose(const Cfg &c, const std::vector<i64> &v) {      // v·p = 0 を課す（値全体を正の数倍しても配置は同じ）
    int j = -1;
    for (int i = 0; i < c.r; i++)
        if (v[static_cast<size_t>(i)] != 0 && (j < 0 || std::llabs(v[static_cast<size_t>(i)]) < std::llabs(v[static_cast<size_t>(j)]))) j = i;
    Cfg d;
    d.r = c.r - 1;
    const i64 a = std::llabs(v[static_cast<size_t>(j)]), s = v[static_cast<size_t>(j)] > 0 ? 1 : -1;
    i64 g = 0;
    for (const auto &x : c.f) {
        std::vector<i64> y;
        for (int i = 0; i < c.r; i++)
            if (i != j) {
                // Both products use at most 40+44 bits before subtraction.
                const i128 val = static_cast<i128>(a) * x[static_cast<size_t>(i)]
                               - static_cast<i128>(s) * x[static_cast<size_t>(j)] * v[static_cast<size_t>(i)];
                if (val < -CLIM || val > CLIM)
                    throw std::overflow_error("coefficient too large");
                const i64 value = static_cast<i64>(val);
                y.push_back(value);
                g = std::gcd(g, value);
            }
        d.f.push_back(y);
    }
    if (g > 1) for (auto &y : d.f) for (auto &z : y) z /= g;
    return d;
}
std::vector<i64> combination(const Cfg &c, const int *T, const std::vector<int> &e) {
    std::vector<i64> v(static_cast<size_t>(c.r), 0);
    for (size_t i = 0; i < e.size(); i++)
        if (e[i]) for (size_t j = 0; j < static_cast<size_t>(c.r); j++) v[j] += e[i] * c.f[static_cast<size_t>(T[i])][j];
    return v;
}
bool is_zero(const std::vector<i64> &v) { for (i64 x : v) if (x) return false; return true; }
std::vector<std::vector<int>> sign_vectors(int t, bool half) {   // {-1,0,1}^t \ 0（half: 最初の非 0 が +1）
    std::vector<std::vector<int>> out;
    int tot = 1;
    for (int i = 0; i < t; i++) tot *= 3;
    for (int code = 0; code < tot; code++) {
        std::vector<int> e(static_cast<size_t>(t));
        int x = code, first = 0;
        for (int i = 0; i < t; i++) { e[static_cast<size_t>(i)] = x % 3 - 1; x /= 3; if (e[static_cast<size_t>(i)] && !first) first = e[static_cast<size_t>(i)]; }
        if (!first || (half && first < 0)) continue;
        out.push_back(e);
    }
    return out;
}
bool next_combination(std::vector<int> &idx, int n) {
    const int t = static_cast<int>(idx.size());
    int i = t - 1;
    while (i >= 0 && idx[static_cast<size_t>(i)] == n - t + i) i--;
    if (i < 0) return false;
    idx[static_cast<size_t>(i)]++;
    for (int j = i + 1; j < t; j++) idx[static_cast<size_t>(j)] = idx[static_cast<size_t>(j - 1)] + 1;
    return true;
}
void progress() {
    if (!verbose || nodes == std::numeric_limits<uint64_t>::max()) return;
    if ((++nodes % 1000000) == 0) {
        const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - t_start;
        std::fprintf(stderr, "  [search k=%d size=%d: %" PRIu64 " nodes, %.0fs]\n", K, NT, nodes, elapsed.count());
    }
}
// Gordan: {a_i . p > 0} feasible  <=>  no circuit S (|S| <= r+1) whose dependency coefficients all have one sign.
bool nullvec(const std::vector<const std::vector<i64>*> &S, int r, std::vector<i128> &y) {
    // nullspace of r x s matrix (columns = vectors); return true and y if it is 1-dimensional
    const int s = static_cast<int>(S.size());
    std::vector<std::vector<i128>> M(static_cast<size_t>(r), std::vector<i128>(static_cast<size_t>(s)));
    for (int i = 0; i < r; i++) for (int j = 0; j < s; j++) M[static_cast<size_t>(i)][static_cast<size_t>(j)] = (*S[static_cast<size_t>(j)])[static_cast<size_t>(i)];
    // fraction-free Gaussian elimination to row echelon form
    std::vector<int> pivcol; int row = 0;
    for (int col = 0; col < s && row < r; col++) {
        int p = -1; for (int i = row; i < r; i++) if (M[static_cast<size_t>(i)][static_cast<size_t>(col)] != 0) { p = i; break; }
        if (p < 0) continue;
        std::swap(M[static_cast<size_t>(p)], M[static_cast<size_t>(row)]);
        for (int i = 0; i < r; i++) if (i != row && M[static_cast<size_t>(i)][static_cast<size_t>(col)] != 0) {
            const i128 a = M[static_cast<size_t>(row)][static_cast<size_t>(col)], b = M[static_cast<size_t>(i)][static_cast<size_t>(col)];
            i128 g = 0;
            for (int j = 0; j < s; j++) {
                const size_t column = static_cast<size_t>(j);
                i128 &entry = M[static_cast<size_t>(i)][column];
                const i128 pivot_entry = M[static_cast<size_t>(row)][column];
                entry = checked_sub(checked_mul(a, entry), checked_mul(b, pivot_entry));
                g = gcd128(g, entry);
            }
            if (g > 1) for (int j = 0; j < s; j++) M[static_cast<size_t>(i)][static_cast<size_t>(j)] /= g;
            for (int j = 0; j < s; j++) if (iabs(M[static_cast<size_t>(i)][static_cast<size_t>(j)]) > QLIM) throw std::runtime_error("overflow in circuit test");
        }
        pivcol.push_back(col); row++;
    }
    if (static_cast<int>(pivcol.size()) != s - 1) return false;
    int fc = -1; { std::vector<char> isp(static_cast<size_t>(s), 0); for (int c : pivcol) isp[static_cast<size_t>(c)] = 1; for (int j = 0; j < s; j++) if (!isp[static_cast<size_t>(j)]) fc = j; }
    // y_fc = L (lcm of pivots), y_pivcol[k] = -M[k][fc] * L / M[k][pivcol[k]]
    i128 L = 1;
    for (size_t k = 0; k < pivcol.size(); k++) { const i128 d = iabs(M[k][static_cast<size_t>(pivcol[k])]); L = checked_mul(L / gcd128(L, d), d); if (L > QLIM) throw std::runtime_error("overflow in circuit test"); }
    y.assign(static_cast<size_t>(s), 0);
    y[static_cast<size_t>(fc)] = L;
    for (size_t k = 0; k < pivcol.size(); k++) y[static_cast<size_t>(pivcol[k])] = checked_mul(checked_sub(0, M[k][static_cast<size_t>(fc)]),
                       L / M[k][static_cast<size_t>(pivcol[k])]);
    return true;
}
bool cone_feasible(const std::vector<std::vector<i64>> &rows, int r) {
    const int m = static_cast<int>(rows.size());
    for (const auto &a : rows) if (is_zero(a)) return false;
    if (r == 0) return m == 0;
    std::vector<const std::vector<i64>*> S; std::vector<i128> y;
    for (int s = 2; s <= std::min(m, r + 1); s++) {
        std::vector<int> idx(static_cast<size_t>(s)); for (int i = 0; i < s; i++) idx[static_cast<size_t>(i)] = i;
        do {
            S.clear(); for (int i : idx) S.push_back(&rows[static_cast<size_t>(i)]);
            if (nullvec(S, r, y)) {
                bool pos = true, neg = true;
                for (i128 v : y) { if (v <= 0) pos = false; if (v >= 0) neg = false; }
                if (pos || neg) return false;
            }
        } while (next_combination(idx, m));
    }
    return true;
}
bool order_ok(const Cfg &c) { return cone_feasible(order_rows(c), c.r); }
std::vector<int> Bidx;                           // 事実 (4) の B（貪欲に選んだ dissociated な集合）の要素番号
bool B_dissociated(const Cfg &c) { return Bidx.empty() || !has_relation(c, Bidx.data(), static_cast<int>(Bidx.size())); }
bool extend(const Cfg &c);
bool cover(const Cfg &c) {                       // 最後の要素を含む K 元部分集合すべてに関係を持たせる
    if (!B_dissociated(c)) return false;         // 枝の仮定（B は dissociated）に反する
    const int m = static_cast<int>(c.f.size());
    if (m >= K) {
        std::vector<int> idx(static_cast<size_t>(K - 1));
        for (int i = 0; i < K - 1; i++) idx[static_cast<size_t>(i)] = i;
        do {
            std::vector<int> T(idx);
            T.push_back(m - 1);
            if (!has_relation(c, T.data(), K)) {
                for (const auto &e : sign_vectors(K, true)) {
                    const std::vector<i64> v = combination(c, T.data(), e);
                    if (is_zero(v)) continue;
                    const Cfg d = impose(c, v);
                    if (d.r >= 1 && order_ok(d) && cover(d)) return true;
                }
                return false;
            }
        } while (next_combination(idx, m - 1));
    }
    return extend(c);
}
bool extend(const Cfg &c) {                      // 次に大きい要素を決める
    progress();
    const int m = static_cast<int>(c.f.size());
    if (m == NT) { witness = c; return true; }
    for (const auto &e : sign_vectors(static_cast<int>(Bidx.size()), false)) {   // 事実 (4)(a)
        Cfg d = c;
        d.f.push_back(combination(c, Bidx.data(), e));
        if (order_ok(d) && cover(d)) return true;
    }
    if (static_cast<int>(Bidx.size()) < K - 1) {                                  // 事実 (4)(b)
        Cfg d = c;
        d.r++;
        for (auto &x : d.f) x.push_back(0);
        std::vector<i64> v(static_cast<size_t>(d.r), 0);
        v[static_cast<size_t>(d.r - 1)] = 1;
        d.f.push_back(v);
        Bidx.push_back(m);
        const bool ok = order_ok(d) && cover(d);
        Bidx.pop_back();
        if (ok) return true;
    }
    return false;
}

// ======================= 素朴な確認 =======================
bool dissociated(const std::vector<i64> &T) {
    std::vector<i128> s(static_cast<size_t>(1) << T.size(), 0);
    for (size_t m = 1; m < s.size(); m++) s[m] = s[m & (m - 1)] + T[static_cast<size_t>(__builtin_ctzll(static_cast<unsigned long long>(m)))];
    std::sort(s.begin(), s.end());
    for (size_t i = 1; i < s.size(); i++) if (s[i] == s[i - 1]) return false;
    return true;
}
bool no_dissociated_k_subset(const std::vector<i64> &U, int k) {   // U は正の整数で相異なる
    for (size_t i = 0; i < U.size(); i++) if (U[i] <= 0 || (i && U[i] <= U[i - 1])) return false;
    if (static_cast<int>(U.size()) < k) return true;
    if (k == 0) return false;                                        // 空集合は dissociated
    std::vector<int> idx(static_cast<size_t>(k));
    for (int i = 0; i < k; i++) idx[static_cast<size_t>(i)] = i;
    do {
        std::vector<i64> T;
        for (int i : idx) T.push_back(U[static_cast<size_t>(i)]);
        if (dissociated(T)) return false;
    } while (next_combination(idx, static_cast<int>(U.size())));
    return true;
}
std::vector<i64> realize(const Cfg &c) {          // 配置を整数で実現する
    std::vector<Q> p;
    if (!lp_feasible(order_rows(c), c.r, &p)) throw std::runtime_error("internal error: witness not realizable");
    i128 L = 1;
    for (const Q &q : p) L = checked_mul(L / gcd128(L, q.d), q.d);
    std::vector<i64> U;
    for (const auto &x : c.f) {
        i128 v = 0;
        for (size_t j = 0; j < static_cast<size_t>(c.r); j++) {
            const i128 parameter = checked_mul(p[j].n, L / p[j].d);
            v = checked_add(v, checked_mul(x[j], parameter));
        }
        if (v < 1 || v > std::numeric_limits<i64>::max())
            throw std::overflow_error("integer witness out of range");
        U.push_back(static_cast<i64>(v));
    }
    return U;
}
// 正の数の集合で dissociated な k 元部分集合を持たない、大きさ size のものがあるか（事実 (4)）
bool exists_config(int k, int size, std::vector<i64> &U) {
    K = k; NT = size; nodes = 0; t_start = std::chrono::steady_clock::now(); Bidx.clear();
    if (!extend(Cfg())) return false;
    U = realize(witness);
    std::sort(U.begin(), U.end());
    if (!no_dissociated_k_subset(U, k)) throw std::runtime_error("internal error: witness check failed");
    return true;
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
std::string show(const std::vector<i64> &U) {
    std::string s;
    for (i64 x : U) s += (s.empty() ? "" : ",") + std::to_string(x);
    return "{" + s + "}";
}

int printed = 0;
void emit_until(int upto, const std::vector<int> &gp, int M) {   // gp[k] = g₊(k)（k = 1..確定済み）
    while (printed < upto && printed < M) {
        const int n = ++printed;
        int f = 0;
        for (size_t k = 1; k < gp.size(); k++) if (2 * gp[k] + 1 < n) f = static_cast<int>(k);   // 事実 (1)(2)
        const int rc = verbose ? std::printf("%d %d\n", n, f) : std::printf(n == 1 ? "%d" : ", %d", f);
        if (rc < 0 || std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    }
}

int run(int M) {
    // 事実 (5) の下界の例
    const std::vector<std::vector<i64>> examples = {
        {}, {}, {1}, {1, 2, 3}, {1, 2, 3, 4, 5, 6}, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15}};
    std::vector<int> gp(1, 0);                   // gp[k] = g₊(k)
    for (int k = 1; printed < M; k++) {
        if (k > MAX_K) throw std::logic_error("unexpected dissociation threshold");
        // 下界: 例（または区間）を素朴に確かめる
        std::vector<i64> U;
        if (k < static_cast<int>(examples.size())) U = examples[static_cast<size_t>(k)];
        else {
            for (int m = 1; m <= M / 2; m++) {
                U.push_back(m);
                if (!no_dissociated_k_subset(U, k)) { U.pop_back(); break; }
            }
        }
        if (!no_dissociated_k_subset(U, k)) throw std::runtime_error("internal error: example check failed");
        int lb = static_cast<int>(U.size());
        if (k >= 2) lb = std::max(lb, gp[static_cast<size_t>(k - 1)]);
        // この時点で n <= 2·lb + 1 の項は確定（g₊(k) >= lb）
        if (verbose) {
            if (lb == static_cast<int>(U.size()))
                std::fprintf(stderr, "[g+(%d) >= %d by %s]\n", k, lb, show(U).c_str());
            else
                std::fprintf(stderr, "[g+(%d) >= %d by monotonicity]\n", k, lb);
        }
        emit_until(2 * lb + 1, gp, M);
        if (printed >= M) break;
        // 上界: 大きさ lb+1 の配置がないことを探索で示す（あれば下界を上げる）
        while (printed < M) {
            std::vector<i64> W;
            if (verbose) std::fprintf(stderr, "[searching for a set of %d positive reals without a dissociated %d-subset]\n", lb + 1, k);
            if (k == 1) { if (verbose) std::fprintf(stderr, "[k=1: every positive number is dissociated]\n"); break; }
            if (!exists_config(k, lb + 1, W)) {
                if (verbose) std::fprintf(stderr, "[g+(%d) = %d (exhaustive search, %" PRIu64 " nodes)]\n", k, lb, nodes);
                break;
            }
            lb++;
            if (verbose) std::fprintf(stderr, "[g+(%d) >= %d by %s]\n", k, lb, show(W).c_str());
            emit_until(2 * lb + 1, gp, M);
        }
        if (printed < M) gp.push_back(lb);
    }
    if (!verbose && (std::printf("\n") < 0 || std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int M = 47, i = 1;
    if (i < argc && !std::strcmp(argv[i], "-v")) { verbose = true; i++; }
    if (argc - i > 1 || (argc - i == 1 && !parse_int(argv[i], 1, MAX_N, &M))) {
        std::fprintf(stderr, "Usage: %s [-v] [M]  (1 <= M <= %d; default 47)\n", argv[0], MAX_N);
        return 1;
    }
    try {
        return run(M);
    } catch (const std::exception &e) {
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
