/*
 * A403678（Erdős Problem #787）
 * g(n) = 最大の m で、「どんな n 元集合 A ⊂ ℝ にも |B| >= m の B ⊆ A があり、B の相異なる 2 元の和は A に入らない」もの。
 * n = 1, 2, ... の g(n) を "1, 1, 1, 2, ..." の形で標準出力に書く（ファイルは作らない）。確定した値しか出さない。
 * -v のときは根拠（探索の結果、上界の集合）を標準エラーに書き、標準出力は 1 行 1 項の "n g(n)" にする。
 *
 * 使う事実（証明つき）:
 *  (1) φ(A) := (B の相異なる 2 元の和が A に入らない B ⊆ A の最大の大きさ)。グラフ G_A を「x ≠ y, x + y ∈ A のとき x, y を結ぶ」
 *      とすると、φ(A) = α(G_A)（最大独立集合の大きさ）。g(n) = min{φ(A) : |A| = n}。
 *  (2) 正の数の集合 P では、2 元の和は正なので、B ⊆ P について「b + b' ∈ A」⇔「b + b' ∈ P」。
 *      n⁺(k) := α(G_P) <= k となる正の実数の集合 P の大きさの最大値 とおく。
 *      |A| >= 2n⁺(k) + 2 なら、A の正の部分か負の部分（符号を変えて正にする）のどちらかが n⁺(k) + 1 個以上あるので
 *      φ(A) >= k + 1。よって g(n) >= k + 1（n >= 2n⁺(k) + 2）。
 *  (3) 上界: 具体的な集合 W を与え、φ(W) を厳密に計算する（最大独立集合の分枝限定）。
 *        W_k = (-P_k) ∪ {0} ∪ P_k（P_k は α(G_{P_k}) = k の正の集合の例、大きさ 2|P_k| + 1）。
 *        W_7 = 2·W_6 ∪ {±1, ±3, …, ±15}（59 元。W_6 ⊇ [-14, 14] なので相異なる 2 つの奇数の和は 2·W_6 に入り、
 *        奇数は 1 個しか選べない。偶数どうしは W_6 の構造と同じ。よって φ <= 7。計算でも確かめる）。
 *      その間の n は、W から元を 1 個ずつ除き、各段階で φ <= k のままであることを計算で確かめた集合を使う。
 *      g(n) <= φ(その集合)。
 *  (4) n⁺(k) <= N - 1 の証明（大きさ N の例がないこと）は、次の厳密な探索で行う。
 *      正の数を大きい順に y_1 > y_2 > … と決める。y の上側の部分 T = {y_1, …, y_m} について、T の 2 元の和は両方より大きいので
 *      T に入るかどうかは T だけで決まり、G_P の T 上の部分は G_T そのもの。よって途中でも α(G_T) <= k が必要。
 *      J を「上から貪欲に選んだ独立集合」とする（x は、J の元（x より大きい）のどれとも結ばれないときだけ J に入れる）。
 *      J は独立なので |J| <= k。新しい元 x（いちばん小さい）は次のどれか:
 *        (a) x ∉ J: ある j ∈ J と上側の元 w で x + j = w。そのような (w, j) のうち辞書式で最初のものを選ぶ分岐、
 *        (b) x ∈ J で、x = w - y（値として w > y、y ∉ J）となる上側の組がある: そのような組のうち最初のものを選ぶ分岐
 *            （y ∈ J の組はありえない。あれば x は J の元と結ばれる）、
 *        (c) x ∈ J で、そのような組がない（x の辺は上側に 1 本もない）: x を新しいパラメータとする分岐。
 *      (b), (c) は |J| < k のときだけ。値はすべてパラメータ（(c) の元、高々 k 個）の整数係数の線形式で持つ。
 *      線形式が恒等的に等しい和だけを辺とみなし（実際の辺はこれ以上ある）、x を含む独立な (k+1) 元集合 S ∪ {x} が残れば、
 *      実際にはその中のどれかの組 u, v について u + v = w（w は上側の元）が成り立つはずなので、その一次式 = 0 を課す分岐をする
 *      （x が (c) なら x を含む組は除く）。課し方は「前の兄弟の関係は成り立たない」とし、後でそれが恒等式になった枝は捨てる。
 *      (a), (b) の「最初の組」、(c) の「組がない」、「J は独立」も、後で恒等式として破れた枝は捨てる。
 *      順序 y_1 > … > y_m > 0 が実数で実現できるかを厳密に調べる（実現できない枝は捨てる）。パラメータ p_j を作った (c) の元の
 *      形は c_j·p_j（c_j > 0、変数を消すたびに全体を正の数倍するので 1 とは限らない）で、u_j = c_j·p_j は u_1 > … > u_r > 0。
 *      u の差の基底で係数の部分和が全部 <= 0 の差 y_i - y_l があれば即座に不可能（パラメータ p_j 自身の大小は使わない）。それ以外は
 *      倍精度の単体法で候補（整数の点、または一次従属の係数）を作り、整数で厳密に確かめる。確かめられなければ有理数の
 *      単体法（__int128、桁あふれは検出して停止）で決める。全部の枝が失敗すれば大きさ N の例はない。
 *      大きさ N の例が見つかったら整数で実現して α を確かめる。大きさ N - 1 の例は組み込みの P_k を直接検算する。
 *
 * 既定（-k 5）は n⁺(1..5) = 1, 3, 6, 10, 15 を検証して g(1..43) を出す。
 * -k 6 は n⁺(6) = 21 の検証も行う。探索が完了し、上界も検算できれば g(44..59) = 7 まで出す。
 *   -k 6 の所要時間の参考値は過去の版で 2 スレッド約 44 分。
 * 別に確かめたこと: k <= 4 は正の整数の総当たり（最大値 30 まで）と一致。J を使わない版の探索（k <= 5）とも一致。
 *
 * コンパイル: g++ -O2 -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror -pthread 403678_01.cpp -o 403678_01
 *            （mac は clang++ でも同じ）
 * 実行:       ./403678_01 [-v] [-k K] [-t T]   （K: 探索する最大の k、1..6、既定値 5。T: スレッド数、既定値 1）
 */
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <exception>
#include <functional>
#include <mutex>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {

__extension__ typedef __int128 i128;
typedef long long i64;
typedef unsigned long long u64;
bool verbose = false;

// ======================= 有理数（__int128、桁あふれ検出） =======================
i128 checked_add(i128 a, i128 b) {
    i128 result;
    if (__builtin_add_overflow(a, b, &result)) throw std::runtime_error("integer overflow in addition");
    return result;
}
i128 checked_sub(i128 a, i128 b) {
    i128 result;
    if (__builtin_sub_overflow(a, b, &result)) throw std::runtime_error("integer overflow in subtraction");
    return result;
}
i128 checked_mul(i128 a, i128 b) {
    i128 result;
    if (__builtin_mul_overflow(a, b, &result)) throw std::runtime_error("integer overflow in multiplication");
    return result;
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
    if (g <= 0) throw std::runtime_error("internal error: invalid denominator");
    const i128 l = a.d / g, r = b.d / g;
    return Q(checked_add(checked_mul(a.n, r), checked_mul(b.n, l)), checked_mul(l, b.d));
}
Q sub(const Q &a, const Q &b) {
    const i128 g = gcd128(a.d, b.d);
    if (g <= 0) throw std::runtime_error("internal error: invalid denominator");
    const i128 l = a.d / g, r = b.d / g;
    return Q(checked_sub(checked_mul(a.n, r), checked_mul(b.n, l)), checked_mul(l, b.d));
}
Q mul(const Q &a, const Q &b) {
    i128 g1 = gcd128(a.n, b.d), g2 = gcd128(b.n, a.d);
    if (g1 == 0) g1 = 1;
    if (g2 == 0) g2 = 1;
    return Q(checked_mul(a.n / g1, b.n / g2), checked_mul(a.d / g2, b.d / g1));
}
Q divq(const Q &a, const Q &b) { return mul(a, Q(b.d, b.n)); }
int sgn(const Q &a) { return a.n > 0 ? 1 : (a.n < 0 ? -1 : 0); }
typedef std::vector<std::vector<i64>> Rows;
inline size_t z(int i) { return static_cast<size_t>(i); }

// rows·p >= 1 となる p があるか（第 1 段の単体法、Bland の規則）。あれば解を返す
bool lp_point(const Rows &rows, int r, std::vector<Q> &sol) {
    const int m = static_cast<int>(rows.size());
    if (r == 0) return false;
    const int nc = 2 * r + 2 * m;
    std::vector<std::vector<Q>> T(z(m + 1), std::vector<Q>(z(nc + 1)));
    std::vector<int> basis(z(m));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < r; j++) { T[z(i)][z(j)] = Q(rows[z(i)][z(j)]); T[z(i)][z(r + j)] = Q(-static_cast<i128>(rows[z(i)][z(j)])); }
        T[z(i)][z(2 * r + i)] = Q(-1); T[z(i)][z(2 * r + m + i)] = Q(1); T[z(i)][z(nc)] = Q(1);
        basis[z(i)] = 2 * r + m + i;
    }
    for (int j = 0; j <= nc; j++) { Q s(0); for (int i = 0; i < m; i++) s = add(s, T[z(i)][z(j)]); T[z(m)][z(j)] = sub(Q(0), s); }
    for (int i = 0; i < m; i++) T[z(m)][z(2 * r + m + i)] = Q(0);
    for (;;) {
        int pc = -1;
        for (int j = 0; j < nc; j++) if (sgn(T[z(m)][z(j)]) < 0) { pc = j; break; }
        if (pc < 0) break;
        int pr = -1; Q best;
        for (int i = 0; i < m; i++) if (sgn(T[z(i)][z(pc)]) > 0) {
            const Q ratio = divq(T[z(i)][z(nc)], T[z(i)][z(pc)]);
            const int c = pr < 0 ? -1 : sgn(sub(ratio, best));
            if (pr < 0 || c < 0 || (c == 0 && basis[z(i)] < basis[z(pr)])) { pr = i; best = ratio; }
        }
        if (pr < 0) throw std::runtime_error("internal error: unbounded phase-1 LP");
        const Q pv = T[z(pr)][z(pc)];
        for (int j = 0; j <= nc; j++) T[z(pr)][z(j)] = divq(T[z(pr)][z(j)], pv);
        for (int i = 0; i <= m; i++) if (i != pr && sgn(T[z(i)][z(pc)]) != 0) {
            const Q f = T[z(i)][z(pc)];
            for (int j = 0; j <= nc; j++) if (sgn(T[z(pr)][z(j)]) != 0) T[z(i)][z(j)] = sub(T[z(i)][z(j)], mul(f, T[z(pr)][z(j)]));
        }
        basis[z(pr)] = pc;
    }
    if (sgn(T[z(m)][z(nc)]) != 0) return false;
    sol.assign(z(r), Q(0));
    for (int i = 0; i < m; i++) {
        const int b = basis[z(i)];
        if (b < r) sol[z(b)] = add(sol[z(b)], T[z(i)][z(nc)]);
        else if (b < 2 * r) sol[z(b - r)] = sub(sol[z(b - r)], T[z(i)][z(nc)]);
    }
    return true;
}
// Gordan: rows·p > 0（全部）が不可能 ⇔ y >= 0, Σy = 1, Σ y_i rows_i = 0 がある。第 1 段の単体法で厳密に調べる
bool gordan_infeasible(const Rows &rows, int r) {
    const int m = static_cast<int>(rows.size()), R = r + 1, nc = m + R;
    std::vector<std::vector<Q>> T(z(R + 1), std::vector<Q>(z(nc + 1)));
    std::vector<int> basis(z(R));
    for (int j = 0; j < r; j++) for (int i = 0; i < m; i++) T[z(j)][z(i)] = Q(rows[z(i)][z(j)]);
    for (int i = 0; i < m; i++) T[z(r)][z(i)] = Q(1);
    T[z(r)][z(nc)] = Q(1);
    for (int j = 0; j < R; j++) { T[z(j)][z(m + j)] = Q(1); basis[z(j)] = m + j; }
    for (int c = 0; c <= nc; c++) { Q s(0); for (int j = 0; j < R; j++) s = add(s, T[z(j)][z(c)]); T[z(R)][z(c)] = sub(Q(0), s); }
    for (int j = 0; j < R; j++) T[z(R)][z(m + j)] = Q(0);
    for (;;) {
        int pc = -1;
        for (int c = 0; c < nc; c++) if (sgn(T[z(R)][z(c)]) < 0) { pc = c; break; }
        if (pc < 0) break;
        int pr = -1; Q best;
        for (int j = 0; j < R; j++) if (sgn(T[z(j)][z(pc)]) > 0) {
            const Q ratio = divq(T[z(j)][z(nc)], T[z(j)][z(pc)]);
            const int cmp = pr < 0 ? -1 : sgn(sub(ratio, best));
            if (pr < 0 || cmp < 0 || (cmp == 0 && basis[z(j)] < basis[z(pr)])) { pr = j; best = ratio; }
        }
        if (pr < 0) throw std::runtime_error("internal error: unbounded phase-1 LP (Gordan)");
        const Q pv = T[z(pr)][z(pc)];
        for (int c = 0; c <= nc; c++) if (sgn(T[z(pr)][z(c)])) T[z(pr)][z(c)] = divq(T[z(pr)][z(c)], pv);
        for (int j = 0; j <= R; j++) if (j != pr && sgn(T[z(j)][z(pc)]) != 0) {
            const Q f = T[z(j)][z(pc)];
            for (int c = 0; c <= nc; c++) if (sgn(T[z(pr)][z(c)]) != 0) T[z(j)][z(c)] = sub(T[z(j)][z(c)], mul(f, T[z(pr)][z(c)]));
        }
        basis[z(pr)] = pc;
    }
    return sgn(T[z(R)][z(nc)]) == 0;
}
// 列ベクトル S の零空間が 1 次元ならその整数ベクトルを返す（分数なしの消去法）
bool nullvec(const std::vector<const std::vector<i64> *> &S, int r, std::vector<i128> &y) {
    const int s = static_cast<int>(S.size());
    std::vector<std::vector<i128>> M(z(r), std::vector<i128>(z(s)));
    for (int i = 0; i < r; i++) for (int j = 0; j < s; j++) M[z(i)][z(j)] = (*S[z(j)])[z(i)];
    std::vector<int> pivcol;
    int row = 0;
    for (int col = 0; col < s && row < r; col++) {
        int p = -1;
        for (int i = row; i < r; i++) if (M[z(i)][z(col)] != 0) { p = i; break; }
        if (p < 0) continue;
        std::swap(M[z(p)], M[z(row)]);
        for (int i = 0; i < r; i++) if (i != row && M[z(i)][z(col)] != 0) {
            const i128 a = M[z(row)][z(col)], b = M[z(i)][z(col)];
            i128 g = 0;
            for (int j = 0; j < s; j++) { M[z(i)][z(j)] = checked_sub(checked_mul(a, M[z(i)][z(j)]), checked_mul(b, M[z(row)][z(j)])); g = gcd128(g, M[z(i)][z(j)]); }
            if (g > 1) for (int j = 0; j < s; j++) M[z(i)][z(j)] /= g;
            for (int j = 0; j < s; j++) if (iabs(M[z(i)][z(j)]) > QLIM) throw std::runtime_error("overflow in circuit test");
        }
        pivcol.push_back(col);
        row++;
    }
    if (static_cast<int>(pivcol.size()) != s - 1) return false;
    int fc = -1;
    { std::vector<char> isp(z(s), 0); for (int c : pivcol) isp[z(c)] = 1; for (int j = 0; j < s; j++) if (!isp[z(j)]) fc = j; }
    i128 L = 1;
    for (size_t k = 0; k < pivcol.size(); k++) { const i128 d = iabs(M[k][z(pivcol[k])]); const i128 g = gcd128(L, d); if (g <= 0) throw std::runtime_error("invalid pivot in circuit test"); L = checked_mul(L / g, d); if (L > QLIM) throw std::runtime_error("overflow in circuit test"); }
    y.assign(z(s), 0);
    y[z(fc)] = L;
    for (size_t k = 0; k < pivcol.size(); k++) y[z(pivcol[k])] = checked_mul(checked_sub(0, M[k][z(fc)]), L / M[k][z(pivcol[k])]);
    return true;
}
// 速い判定: 倍精度の単体法で候補を作り、厳密に確かめる。1: 可能（点を返す）、0: 不可能（確認済み）、-1: 決まらない
int fast_order(const Rows &rows, int r, std::vector<i64> &pout) {
    const int m = static_cast<int>(rows.size()), R = r + 1, nc = m + R;
    std::vector<std::vector<double>> T(z(R + 1), std::vector<double>(z(nc + 1), 0.0));
    std::vector<int> basis(z(R));
    for (int i = 0; i < m; i++) {
        double mx = 0;
        for (int j = 0; j < r; j++) mx = std::max(mx, std::fabs(static_cast<double>(rows[z(i)][z(j)])));
        if (mx == 0) return 0;                                   // 0 の行: 不可能
        for (int j = 0; j < r; j++) T[z(j)][z(i)] = static_cast<double>(rows[z(i)][z(j)]) / mx;
        T[z(r)][z(i)] = 1;
    }
    T[z(r)][z(nc)] = 1;
    for (int j = 0; j < R; j++) { T[z(j)][z(m + j)] = 1; basis[z(j)] = m + j; }
    for (int c = 0; c <= nc; c++) { double s = 0; for (int j = 0; j < R; j++) s += T[z(j)][z(c)]; T[z(R)][z(c)] = -s; }
    for (int j = 0; j < R; j++) T[z(R)][z(m + j)] = 0;
    const double eps = 1e-11;
    for (int it = 0; it < 1000; it++) {
        int pc = -1;
        for (int c = 0; c < nc; c++) if (T[z(R)][z(c)] < -eps) { pc = c; break; }
        if (pc < 0) break;
        int pr = -1; double best = 0;
        for (int j = 0; j < R; j++) if (T[z(j)][z(pc)] > eps) {
            const double ratio = T[z(j)][z(nc)] / T[z(j)][z(pc)];
            if (pr < 0 || ratio < best - 1e-14 || (ratio <= best + 1e-14 && basis[z(j)] < basis[z(pr)])) { pr = j; best = ratio; }
        }
        if (pr < 0) return -1;
        const double pv = T[z(pr)][z(pc)];
        for (int c = 0; c <= nc; c++) T[z(pr)][z(c)] /= pv;
        for (int j = 0; j <= R; j++) if (j != pr && T[z(j)][z(pc)] != 0) {
            const double f = T[z(j)][z(pc)];
            for (int c = 0; c <= nc; c++) T[z(j)][z(c)] -= f * T[z(pr)][z(c)];
        }
        basis[z(pr)] = pc;
    }
    if (-T[z(R)][z(nc)] < 1e-7) {                               // 一次従属の候補: 基底の y の台
        std::vector<const std::vector<i64> *> S;
        for (int j = 0; j < R; j++) if (basis[z(j)] < m && T[z(j)][z(nc)] > 1e-12) S.push_back(&rows[z(basis[z(j)])]);
        std::vector<i128> y;
        if (!S.empty() && nullvec(S, r, y)) {
            bool pos = true, neg = true;
            for (i128 v : y) { if (v <= 0) pos = false; if (v >= 0) neg = false; }
            if (pos || neg) return 0;                            // 係数が同符号の一次従属 = 不可能の証明
        }
        return -1;
    }
    std::vector<double> p(z(r));                                 // 双対から点の候補: p = -π
    double mx = 0;
    for (int j = 0; j < r; j++) { p[z(j)] = -(1 - T[z(R)][z(m + j)]); mx = std::max(mx, std::fabs(p[z(j)])); }
    if (mx == 0 || !std::isfinite(mx)) return -1;
    for (double v : p) if (!std::isfinite(v)) return -1;
    for (double scale : {1e6, 1e9, 1e12}) {
        pout.assign(z(r), 0);
        for (int j = 0; j < r; j++) pout[z(j)] = static_cast<i64>(std::llround(p[z(j)] / mx * scale));
        bool ok = true;
        for (int i = 0; i < m && ok; i++) { i128 s = 0; for (int j = 0; j < r; j++) s += static_cast<i128>(rows[z(i)][z(j)]) * pout[z(j)]; if (s <= 0) ok = false; }
        if (ok) return 1;
    }
    return -1;
}

// ======================= 事実 (4) の探索 =======================
const int ME = 32, MR = 8, MNG = 256;
struct Cfg {
    int r = 0, m = 0;                 // パラメータ数、元の数
    i64 f[ME][MR]{};                    // 元（大きい順）の線形式
    signed char tz[ME]{}, ty[ME]{};       // f[i] = f[tz] - f[ty]（(c) の元は tz = -1）
    u64 J = 0;                        // 上から貪欲に選んだ独立集合 J（事実 (4)）
    signed char own[MR]{};             // パラメータ j を作った (c) の元の番号
    i64 p[MR]{};                        // 順序を満たす整数の点（候補。使う前に確かめる）
    int ngn = 0;
    unsigned char ng[MNG][3]{};         // 兄弟の分岐で否定した関係 f[u] + f[v] != f[w]
};
const i64 CLIM = static_cast<i64>(1) << 40;

// 係数の絶対値を 2^40 以下に保つ。和や差は高々 3·2^40、消去時の
// 積の差は高々 6·2^80、i64 座標との内積は MR <= 8 より高々 2^106。
i64 checked_coefficient(i128 x) {
    if (x < -CLIM || x > CLIM) throw std::runtime_error("coefficient too large (stopped for safety)");
    return static_cast<i64>(x);
}
inline bool feq(const i64 *a, const i64 *b, int r) { for (int j = 0; j < r; j++) if (a[j] != b[j]) return false; return true; }
inline u64 fh(const i64 *a, int r) { u64 h = 1469598103934665603ULL; for (int j = 0; j < r; j++) { h ^= static_cast<u64>(a[j]); h *= 1099511628211ULL; } return h; }
inline i128 valp(const i64 *a, const i64 *p, int r) { i128 s = 0; for (int j = 0; j < r; j++) s += static_cast<i128>(a[j]) * p[j]; return s; }

struct Searcher {
    int K = 0, NT = 0;                // α <= K の NT 元の正の集合を探す
    int part = 0, nparts = 1, DSPLIT = 0;
    bool count_only = false;          // DSPLIT の深さの節を数えるだけ
    long long nodes = 0, splitcount = 0;
    std::atomic<long long> *done = nullptr;
    bool found = false;
    Cfg witness;
    std::atomic<bool> *stop = nullptr;

    static bool point_ok(const Cfg &c) {
        i128 prev = 0;
        for (int i = 0; i < c.m; i++) {
            const i128 v = valp(c.f[i], c.p, c.r);
            if (v <= 0 || (i && prev <= v)) return false;
            prev = v;
        }
        return true;
    }
    // 速い十分条件。パラメータ p_j を作った (c) の元 own[j] の形は c_j·p_j（c_j > 0。変数を消すたびに全体を正の数倍するので
    // c_j は 1 とは限らない。パラメータ自身の大小は保証されない）。own[j] は入れた順に大きいので u_j := c_j·p_j は
    // u_1 > … > u_r > 0。
    // 式 Σ a_j p_j = Σ (a_j / c_j) u_j を L = lcm(c_j) 倍した整数係数 b_j = a_j·(L/c_j) で、差の基底 u_j - u_{j+1}, u_r の
    // 係数（b の部分和）が全部 <= 0 なら、その式は > 0 になりえない。y_i - y_l（y_m := 0）にこの判定を使う。
    // （L が大きすぎるときは判定しない。）
    static bool quick_infeasible(const Cfg &c) {
        i64 cj[MR], mult[MR];
        for (int j = 0; j < c.r; j++) {                         // パラメータ j を作った元の形は c_j·p_j
            const int i = c.own[j];
            if (i < 0 || i >= c.m || (j > 0 && i <= c.own[j - 1]))
                throw std::runtime_error("internal error: parameter owner");
            for (int t = 0; t < c.r; t++) if (t != j && c.f[i][t] != 0) throw std::runtime_error("internal error: parameter owner");
            cj[j] = c.f[i][j];
            if (cj[j] <= 0) throw std::runtime_error("internal error: parameter owner");
        }
        i64 L = 1;
        for (int j = 0; j < c.r; j++) {
            // 更新前の L <= 2^20、cj[j] <= 2^40 なので積は i64 に収まる。
            L = (L / std::gcd(L, cj[j])) * cj[j];
            if (L > (1LL << 20)) return false;
        }
        for (int j = 0; j < c.r; j++) mult[j] = L / cj[j];
        for (int i = 0; i < c.m; i++) for (int l = i + 1; l <= c.m; l++) {
            i128 s = 0; bool pos = false;
            for (int j = 0; j < c.r; j++) {
                s += static_cast<i128>(c.f[i][j] - (l < c.m ? c.f[l][j] : 0)) * mult[j];
                if (s > 0) { pos = true; break; }
            }
            if (!pos) return true;
        }
        return false;
    }
    static bool order_fix(Cfg &c) {
        if (point_ok(c)) return true;
        if (quick_infeasible(c)) return false;
        Rows rows(z(c.m), std::vector<i64>(z(c.r)));
        for (int i = 0; i < c.m; i++) for (int j = 0; j < c.r; j++) rows[z(i)][z(j)] = c.f[i][j] - (i + 1 < c.m ? c.f[i + 1][j] : 0);
        std::vector<i64> pp;
        const int fr = fast_order(rows, c.r, pp);
        if (fr == 0) return false;
        if (fr == 1) {
            for (int j = 0; j < c.r; j++) c.p[j] = pp[z(j)];
            if (!point_ok(c)) throw std::runtime_error("internal error: point check");
            return true;
        }
        if (gordan_infeasible(rows, c.r)) return false;
        std::vector<Q> sol;
        if (!lp_point(rows, c.r, sol)) throw std::runtime_error("internal error: Gordan and LP disagree");
        i128 L = 1;
        for (const Q &q : sol) {
            const i128 g = gcd128(L, q.d);
            if (g <= 0 || q.d <= 0) throw std::runtime_error("internal error: invalid denominator");
            L = checked_mul(L / g, q.d);
            if (L > CLIM) throw std::runtime_error("point too large (stopped for safety)");
        }
        for (int j = 0; j < c.r; j++) {
            const i128 v = checked_mul(sol[z(j)].n, L / sol[z(j)].d);
            if (iabs(v) > (static_cast<i128>(1) << 40)) throw std::runtime_error("point too large (stopped for safety)");
            c.p[j] = static_cast<i64>(v);
        }
        if (!point_ok(c)) throw std::runtime_error("internal error: LP point check");
        return true;
    }
    // v·p = 0 を課す（パラメータ j を消す。全体を正の数倍するだけなので順序は変わらない）
    static void impose(const Cfg &c, const i64 *v, Cfg &d) {
        int j = -1;
        for (int i = 0; i < c.r; i++) if (v[i] && (j < 0 || iabs(v[i]) < iabs(v[j]))) j = i;
        if (j < 0) throw std::runtime_error("internal error: zero relation");
        d.r = c.r - 1; d.m = c.m;
        std::memcpy(d.tz, c.tz, sizeof c.tz); std::memcpy(d.ty, c.ty, sizeof c.ty); d.J = c.J;
        d.ngn = c.ngn; std::memcpy(d.ng, c.ng, z(c.ngn) * 3);
        const i128 a = iabs(v[j]), s = v[j] > 0 ? 1 : -1;
        i64 g = 0;
        for (int e = 0; e < c.m; e++) {
            int k = 0;
            for (int i = 0; i < c.r; i++) if (i != j) {
                const i64 t = checked_coefficient(a * c.f[e][i] - s * c.f[e][j] * v[i]);
                d.f[e][k++] = t;
                g = std::gcd(g, std::llabs(t));
            }
        }
        if (g > 1) for (int e = 0; e < c.m; e++) for (int i = 0; i < d.r; i++) d.f[e][i] /= g;
        int k = 0;
        for (int i = 0; i < c.r; i++) if (i != j) {
            d.own[k] = c.own[i];
            d.p[k++] = c.p[i];
        }
    }
    // 恒等的な辺を求め、(a), (b) の「最初の組」、(c) の「辺なし」、J の独立、兄弟の否定が破れていないか調べる
    static bool adjacency(const Cfg &c, u64 *adj) {
        u64 key[128]; int idx[128];
        for (int i = 0; i < 128; i++) idx[i] = -1;
        for (int i = 0; i < c.m; i++) {
            const u64 k = fh(c.f[i], c.r);
            int s = static_cast<int>(k & 127);
            while (idx[s] >= 0) s = (s + 1) & 127;
            key[s] = k; idx[s] = i; adj[i] = 0;
        }
        i64 sum[MR];
        for (int y = 0; y < c.m; y++) for (int i = y + 1; i < c.m; i++) {
            for (int j = 0; j < c.r; j++) sum[j] = c.f[y][j] + c.f[i][j];
            const u64 k = fh(sum, c.r);
            int s = static_cast<int>(k & 127), w = -1;
            while (idx[s] >= 0) { if (key[s] == k && feq(c.f[idx[s]], sum, c.r)) { w = idx[s]; break; } s = (s + 1) & 127; }
            if (w < 0) continue;
            adj[y] |= 1ULL << i; adj[i] |= 1ULL << y;
            // 元 i は y と結ばれ、f[i] = f[w] - f[y]（w < y < i）
            const bool yJ = (c.J >> y) & 1;
            if ((c.J >> i) & 1) {                                                // i ∈ J
                if (yJ) return false;                                            // J は独立
                if (c.tz[i] < 0) return false;                                   // (c) の元に上向きの辺
                if (w < c.tz[i] || (w == c.tz[i] && y < c.ty[i])) return false; // 選んだ組より前の組がある
            } else if (yJ && (w < c.tz[i] || (w == c.tz[i] && y < c.ty[i]))) {
                return false;                                                    // J の元との組で、選んだ組より前のもの
            }
        }
        for (int t = 0; t < c.ngn; t++) {
            const int u = c.ng[t][0], v = c.ng[t][1], w = c.ng[t][2];
            bool eq = true;
            for (int j = 0; j < c.r; j++) if (c.f[u][j] + c.f[v][j] != c.f[w][j]) { eq = false; break; }
            if (eq) return false;                                                // 否定した関係が成り立った
        }
        return true;
    }
    static bool indep(const u64 *adj, u64 cand, int t, int *S, int &n) {
        if (t == 0) return true;
        while (cand) {
            if (__builtin_popcountll(cand) < t) return false;
            const int v = __builtin_ctzll(cand);
            cand &= cand - 1;
            S[n++] = v;
            if (indep(adj, cand & ~adj[v], t - 1, S, n)) return true;
            n--;
        }
        return false;
    }
    bool cover(Cfg &c) {
        u64 adj[ME];
        if (!adjacency(c, adj)) return false;
        if (!order_fix(c)) return false;
        const int x = c.m - 1;
        int S[16], n = 0;
        const u64 non = ((1ULL << x) - 1) & ~adj[x];
        if (!indep(adj, non, K, S, n)) return extend(c);
        S[n++] = x;
        const bool fr = c.tz[x] < 0;
        Cfg d; i64 e[MR];
        for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) {
            const int u = std::min(S[a], S[b]), v = std::max(S[a], S[b]);
            if (fr && v == x) continue;
            for (int w = 0; w < u; w++) {
                for (int j = 0; j < c.r; j++) e[j] = c.f[u][j] + c.f[v][j] - c.f[w][j];
                impose(c, e, d);
                if (cover(d)) return true;
                if (stop && stop->load(std::memory_order_relaxed)) return false;
                if (c.ngn < MNG) { c.ng[c.ngn][0] = static_cast<unsigned char>(u); c.ng[c.ngn][1] = static_cast<unsigned char>(v); c.ng[c.ngn][2] = static_cast<unsigned char>(w); c.ngn++; }
            }
        }
        return false;
    }
    bool extend(const Cfg &c) {
        if (c.m != DSPLIT) return extend_body(c);
        // 並列: この深さの部分木を番号で分担し、探索完了後に数える。
        const long long id = splitcount;
        if (__builtin_add_overflow(splitcount, 1LL, &splitcount))
            throw std::runtime_error("subtree count overflow");
        if (count_only || id % nparts != part) return false;
        const bool result = extend_body(c);
        if (done && (result || !stop || !stop->load(std::memory_order_relaxed)))
            done->fetch_add(1);
        return result;
    }
    bool extend_body(const Cfg &c) {
        if (__builtin_add_overflow(nodes, 1LL, &nodes))
            throw std::runtime_error("node count overflow");
        if (c.m == NT) { found = true; witness = c; return true; }
        if (c.m + 1 > ME) throw std::runtime_error("too many elements");
        Cfg d = c;
        d.m = c.m + 1;
        const int x = c.m;
        for (int pass = 0; pass < 2; pass++) {                  // pass 0: x ∉ J（y ∈ J）、pass 1: x ∈ J（y ∉ J）
            if (pass == 1 && __builtin_popcountll(c.J) >= K) return false;
            for (int w = 0; w < c.m; w++) for (int y = w + 1; y < c.m; y++) {
                if (((c.J >> y) & 1) != static_cast<u64>(pass == 0 ? 1 : 0)) continue;
                for (int j = 0; j < c.r; j++) d.f[x][j] = checked_coefficient(c.f[w][j] - c.f[y][j]);
                d.tz[x] = static_cast<signed char>(w); d.ty[x] = static_cast<signed char>(y);
                d.J = pass == 0 ? c.J : (c.J | (1ULL << x));
                std::memcpy(d.p, c.p, sizeof c.p);
                d.ngn = c.ngn;
                if (cover(d)) return true;
                if (stop && stop->load(std::memory_order_relaxed)) return false;
            }
        }
        d = c;
        d.m = c.m + 1; d.r = c.r + 1;
        if (d.r > MR) throw std::runtime_error("too many parameters");
        for (int i = 0; i < c.m; i++) d.f[i][c.r] = 0;
        for (int j = 0; j < c.r; j++) d.f[x][j] = 0;
        d.f[x][c.r] = 1; d.tz[x] = d.ty[x] = -1; d.J = c.J | (1ULL << x);
        d.own[c.r] = static_cast<signed char>(x);
        // 整数点では差が 1 以上なので、新しい元 = 1 で順序が保たれる。
        for (int j = 0; j < c.r; j++)
            if (__builtin_mul_overflow(c.p[j], 2LL, &d.p[j]))
                throw std::runtime_error("point too large (stopped for safety)");
        d.p[c.r] = 1;
        return cover(d);
    }
};

// ======================= 素朴な確認 =======================
// 最大独立集合（G_A: x != y, x + y ∈ A）。|A| <= 64
int phi(const std::vector<i64> &A) {
    const int n = static_cast<int>(A.size());
    if (n > 64) throw std::runtime_error("set too large");
    std::set<i64> S(A.begin(), A.end());
    if (static_cast<int>(S.size()) != n) throw std::runtime_error("internal error: repeated element");
    std::vector<u64> adj(z(n), 0);
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
        if (S.count(A[z(i)] + A[z(j)])) { adj[z(i)] |= 1ULL << j; adj[z(j)] |= 1ULL << i; }
    int best = 0;
    std::function<void(u64, int)> rec = [&](u64 cand, int size) {
        if (size + __builtin_popcountll(cand) <= best) return;
        if (!cand) { best = size; return; }
        int v = -1, bd = -1;
        for (u64 q = cand; q; q &= q - 1) { const int u = __builtin_ctzll(q); const int d = __builtin_popcountll(adj[z(u)] & cand); if (d > bd) { bd = d; v = u; } }
        if (bd == 0) { best = std::max(best, size + __builtin_popcountll(cand)); return; }
        rec(cand & ~adj[z(v)] & ~(1ULL << v), size + 1);   // v を入れる
        rec(cand & ~(1ULL << v), size);                     // v を入れない
    };
    rec(n == 64 ? ~0ULL : ((1ULL << n) - 1), 0);
    return best;
}
std::vector<i64> realize(const Cfg &c) {             // 探索の例を整数で実現（点は順序を満たす）
    std::vector<i64> U;
    for (int i = 0; i < c.m; i++) {
        const i128 v = valp(c.f[i], c.p, c.r);
        if (v <= 0 || v > (static_cast<i128>(1) << 62)) throw std::runtime_error("internal error: realization");
        U.push_back(static_cast<i64>(v));
    }
    i64 g = 0;
    for (i64 v : U) g = std::gcd(g, v);
    for (i64 &v : U) v /= g;
    std::sort(U.begin(), U.end());
    return U;
}
std::string show(const std::vector<i64> &U) {
    std::string s = "{";
    for (size_t i = 0; i < U.size(); i++) s += (i ? "," : "") + std::to_string(U[i]);
    return s + "}";
}

// 大きさ N の例があるか（あれば U に整数の例）
bool exists_positive(int k, int N, int threads, std::vector<i64> &U) {
    std::atomic<bool> stop(false);
    std::atomic<long long> done(0);
    std::mutex mu;
    bool any = false;
    Cfg wit;
    long long total_nodes = 0;
    const std::time_t t0 = std::time(nullptr);
    const int dsplit = std::min(N - 1, 8);
    long long total_split = 0;
    {                                                     // 分担する深さの節の数（進み具合の表示用）
        Searcher s;
        s.K = k; s.NT = N; s.DSPLIT = dsplit; s.count_only = true;
        Cfg c;
        if (s.extend(c)) { any = true; wit = s.witness; }  // N <= dsplit の小さい場合
        total_split = s.splitcount;
    }
    std::exception_ptr worker_error;
    auto record_failure = [&]() {
        stop.store(true, std::memory_order_relaxed);
        std::lock_guard<std::mutex> lk(mu);
        if (!worker_error) worker_error = std::current_exception();
    };
    auto work = [&](int part, int nparts) {
        try {
            Searcher s;
            s.K = k; s.NT = N; s.part = part; s.nparts = nparts; s.DSPLIT = dsplit; s.stop = &stop; s.done = &done;
            Cfg c;
            const bool r = s.extend(c);
            std::lock_guard<std::mutex> lk(mu);
            if (__builtin_add_overflow(total_nodes, s.nodes, &total_nodes))
                throw std::runtime_error("total node count overflow");
            if (r && !any) { any = true; wit = s.witness; stop = true; }
        } catch (...) {
            record_failure();
        }
    };
    std::atomic<bool> finished(false);
    std::thread reporter([&]() {                          // 進み具合（-v のとき約 60 秒ごと）
        std::time_t last = std::time(nullptr);
        while (!finished.load()) {
            std::this_thread::sleep_for(std::chrono::milliseconds(200));
            const std::time_t now = std::time(nullptr);
            if (verbose && now - last >= 60) {
                last = now;
                std::fprintf(stderr, "  [search k=%d N=%d: %lld / %lld subtrees done, %lds]\n", k, N, done.load(), total_split, static_cast<long>(now - t0));
            }
        }
    });
    if (!any) {
        std::vector<std::thread> th;
        try {
            th.reserve(z(threads));
            for (int t = 0; t < threads; t++) th.emplace_back(work, t, threads);
        } catch (...) {
            record_failure();
        }
        for (auto &t : th) t.join();
    }
    finished = true;
    reporter.join();
    if (worker_error) std::rethrow_exception(worker_error);
    if (verbose) std::fprintf(stderr, "  [search k=%d N=%d: %s, %lld nodes, %lds]\n", k, N, any ? "found" : "none", total_nodes, static_cast<long>(std::time(nullptr) - t0));
    if (any) U = realize(wit);
    return any;
}

bool parse_int(const char *text, int lo, int hi, int *value) {
    if (!*text) return false;
    for (const char *p = text; *p; p++) if (*p < '0' || *p > '9') return false;
    char *end;
    const long v = std::strtol(text, &end, 10);
    if (*end || v < lo || v > hi) return false;
    *value = static_cast<int>(v);
    return true;
}

// W から元を除いて大きさ n、φ <= k の集合を作る（各段階で φ を計算して確かめる）
std::vector<i64> shrink(std::vector<i64> W, size_t n, int k) {
    while (W.size() > n) {
        std::vector<i64> order(W);
        std::sort(order.begin(), order.end(), [](i64 a, i64 b) { return std::llabs(a) != std::llabs(b) ? std::llabs(a) > std::llabs(b) : a > b; });
        bool done = false;
        for (i64 x : order) {
            std::vector<i64> V;
            for (i64 y : W) if (y != x) V.push_back(y);
            if (phi(V) <= k) { W = V; done = true; break; }
        }
        if (!done) throw std::runtime_error("internal error: could not shrink an upper-bound set");
    }
    return W;
}

int run(int KMAX, int threads) {
    // 正の集合の例 P_k（α = k）
    const std::vector<std::vector<i64>> P = {
        {},
        {1},
        {1, 2, 3},
        {1, 2, 3, 4, 5, 9},
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 15},
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 30},
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42},
    };
    std::vector<int> np(z(KMAX + 1), 0);                  // n⁺(k)
    for (int k = 1; k <= KMAX; k++) {
        if (phi(P[z(k)]) != k) throw std::runtime_error("internal error: example P_k");
        std::vector<i64> U;
        const int N = static_cast<int>(P[z(k)].size()) + 1;
        if (exists_positive(k, N, threads, U)) {
            if (static_cast<int>(U.size()) != N || phi(U) > k) throw std::runtime_error("internal error: search example");
            throw std::runtime_error("unexpected: a larger example exists for k = " + std::to_string(k) + ": " + show(U));
        }
        np[z(k)] = N - 1;
        if (verbose) std::fprintf(stderr, "[n+(%d) = %d: example %s has alpha = %d; no %d-element set (exhaustive search)]\n", k, N - 1, show(P[z(k)]).c_str(), k, N);
    }
    // 上界の集合 W_j（j = 1..KMAX+1）
    std::vector<std::vector<i64>> W(z(KMAX + 2));
    for (int j = 1; j <= std::min(KMAX + 1, 6); j++) {
        for (i64 x : P[z(j)]) { W[z(j)].push_back(x); W[z(j)].push_back(-x); }
        W[z(j)].push_back(0);
    }
    if (KMAX + 1 == 7) {
        for (i64 x : W[6]) W[7].push_back(2 * x);
        for (i64 o = 1; o <= 15; o += 2) { W[7].push_back(o); W[7].push_back(-o); }
    }
    for (int j = 1; j <= KMAX + 1; j++) {
        std::sort(W[z(j)].begin(), W[z(j)].end());
        const int f = phi(W[z(j)]);
        if (f > j) throw std::runtime_error("internal error: upper-bound set");
        if (verbose) std::fprintf(stderr, "[phi = %d for the %zu-element set %s]\n", f, W[z(j)].size(), show(W[z(j)]).c_str());
    }
    // g(n): n <= |W_{KMAX+1}|
    const int M = static_cast<int>(W[z(KMAX + 1)].size());
    for (int n = 1; n <= M; n++) {
        int g = KMAX + 1;
        for (int k = 1; k <= KMAX; k++) if (n <= 2 * np[z(k)] + 1) { g = k; break; }
        // 下界: n >= 2n⁺(g-1) + 2（g = 1 は自明）
        if (g > 1 && n < 2 * np[z(g - 1)] + 2) throw std::runtime_error("internal error: lower bound");
        // 上界: W_g から作った n 元集合
        const std::vector<i64> A = shrink(W[z(g)], z(n), g);
        const int f = phi(A);
        if (f > g) throw std::runtime_error("internal error: upper bound");
        if (verbose) {
            std::fprintf(stderr, "[n=%d: g >= %d (%s), g <= phi(%s) = %d]\n", n, g,
                         g == 1 ? "trivial" : ("n >= 2*n+(" + std::to_string(g - 1) + ")+2 = " + std::to_string(2 * np[z(g - 1)] + 2)).c_str(),
                         show(A).c_str(), f);
            if (std::printf("%d %d\n", n, g) < 0) throw std::runtime_error("write standard output failed");
        } else if (std::printf(n == 1 ? "%d" : ", %d", g) < 0) throw std::runtime_error("write standard output failed");
        if (std::fflush(stdout) != 0) throw std::runtime_error("write standard output failed");
    }
    if (!verbose && (std::printf("\n") < 0 || std::fflush(stdout) != 0)) throw std::runtime_error("write standard output failed");
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int K = 5, T = 1;
    for (int i = 1; i < argc; i++) {
        if (!std::strcmp(argv[i], "-v")) verbose = true;
        else if (!std::strcmp(argv[i], "-k") && i + 1 < argc && parse_int(argv[i + 1], 1, 6, &K)) i++;
        else if (!std::strcmp(argv[i], "-t") && i + 1 < argc && parse_int(argv[i + 1], 1, 256, &T)) i++;
        else {
            std::fprintf(stderr, "Usage: %s [-v] [-k K] [-t T]  (1 <= K <= 6, default 5; T threads, default 1)\n", argv[0]);
            return 1;
        }
    }
    try {
        return run(K, T);
    } catch (const std::exception &e) {
        std::fflush(stdout);
        std::fprintf(stderr, "\nError: %s\n", e.what());
        return 2;
    }
}
