#!/usr/bin/env python3
"""
Erdős Problem #867
a(N) = {1..N} の部分集合 A = {a_1 < ... < a_t} で、2 項以上の連続した和 a_i + a_{i+1} + ... + a_j（i < j）が
       どれも A に入らないものの最大の大きさ。
N = 1, 2, ... を "1, 2, 2, ..." の形で 1 項ずつ標準出力に書き出す。
-v のときは各項の根拠（最大集合の例、増えたかどうか、時間）を標準エラーに書き、標準出力は 1 行 1 項の "N a(N)" にする。

使う事実（証明つき）:
 (1) a(N-1) <= a(N) <= a(N-1) + 1。A が {1..N} で条件を満たせば A - {N} も満たす（連続した和は減るだけ）。
     a(N) = a(N-1) + 1 なら、大きさ a(N-1) + 1 の集合は必ず N を含む（含まなければ {1..N-1} の集合になる）。
     よって各 N で「N を含み大きさ a(N-1) + 1 の集合があるか」だけを調べればよい。
 (2) A が条件を満たせば、A ∩ {1..m} も満たす（A の先頭部分の連続した和は A の連続した和）。
     よって |A ∩ {1..m}| <= a(m)（m < N、すでに求めた値）。
 (3) a <= b とし、A ∩ [a,b] = {b_1 < ... < b_k} とする。これらは A の中で連続しているので、和 b_i + b_{i+1}
     （i = 1..k-1）は A に入らない。これらは [2a+1, 2b-1] の互いに異なる k-1 個の値なので、
     |A ∩ [a,b]| + |A ∩ [2a+1, min(2b-1, N)]| <= 2(b-a)。
 (4) 連続した和の条件は次の論理式で表せる（e(p,q,v) は「p ∈ A で A ∩ [p,q] の和が v」を表す補助変数）:
       x_p → e(p,p,p)、 e(p,q,v) ∧ ¬x_{q+1} → e(p,q+1,v)、 e(p,q,v) ∧ x_{q+1} → e(p,q+1,v+q+1)、
       e(p,q,v) ∧ x_{q+1} → ¬x_{v+q+1}（v+q+1 <= N のとき。q+1 > p なのでこれは 2 項以上の和）。
     条件を満たす A には e を真の値に決めれば全部の式が成り立ち、逆に式が成り立てば実際の部分和の e はすべて真になるので、
     2 項以上の連続した和は A に入らない。
 (1) で問う集合の有無を、(2)(3)(4) の制約で OR-tools CP-SAT（1 スレッド、決定的）に解かせる。
 (2)(3) は (4) から従う冗長な制約で、探索を速くするためだけに入れる（N = 73 で 300 秒以上が 15 秒になった）。
 見つかった集合は、CP-SAT とは別の素朴なコードで条件を直接確かめる（下界）。
 「ない」の答え（上界）は CP-SAT の判定による。-c K を付けると N <= K を素朴な全探索でも求めて照合する。

結果: N = 1..90: 1, 2, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 12, 12, 12, 13, 14, 14, 15, 15, 16, 17, 17, 17,
      18, 19, 20, 20, 21, 22, 22, 23, 24, 25, 25, 25, 26, 27, 27, 28, 28, 29, 30, 30, 31, 32, 32, 33, 34, 34, 35,
      36, 36, 36, 37, 38, 38, 38, 39, 40, 40, 41, 42, 42, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 48, 48, 49, 49,
      50, 50, 51, 51, 52
      時間の目安（1 コア）: N = 90 まで約 11 分。1 項あたり N = 70 で約 10 秒、N = 90 で約 80 秒。

準備: pip3 install ortools
実行: python3 erdos867_01.py [-v] [-c K] [-b FILE] [M]
      M: 最後の N（既定値 100）。-c K: N <= K を素朴な全探索でも照合。
      -b FILE: 求めた項を "N a(N)" の行で FILE に追記し、次回はその続きから計算する（途中で止めても再開できる）。
"""
import os
import sys
import time

try:
    from ortools.sat.python import cp_model
except ImportError:
    sys.exit("Error: OR-tools is not installed. Run: pip3 install ortools")


def is_valid(A):
    """A（昇順）の 2 項以上の連続した和が A に入らないかを直接確かめる。"""
    S = set(A)
    for i in range(len(A)):
        s = A[i]
        for j in range(i + 1, len(A)):
            s += A[j]
            if s > A[-1]:
                break
            if s in S:
                return False
    return True


def brute_force(N, target):
    """N を含む大きさ target の条件を満たす集合があるか（素朴な全探索、照合用）。"""
    best = None

    def rec(A, forb, suf, x):
        nonlocal best
        if best is not None:
            return
        if len(A) + (N - x + 1) < target:
            return
        if len(A) == target - 1:
            if N not in forb:                       # N で終わる和は N より大きいので調べなくてよい
                best = A + [N]
            return
        for y in range(x, N):
            if len(A) + 1 + (N - y) < target:
                break
            if y in forb:
                continue
            nsuf = [s + y for s in suf]
            rec(A + [y], forb | {s for s in nsuf if s <= N}, [s for s in nsuf if s <= N] + [y], y + 1)
            if best is not None:
                return
    rec([], set(), [], 1)
    return best


def search(N, target, f, hint):
    """N を含む大きさ target の集合を CP-SAT で探す。見つかれば昇順のリスト、なければ None。"""
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar("x%d" % v) for v in range(1, N + 1)]
    e = {}
    for p in range(1, N + 1):                      # 事実 (4)
        e[(p, p, p)] = m.NewBoolVar("")
        m.AddBoolOr([x[p].Not(), e[(p, p, p)]])
        frontier = [p]
        for q in range(p, N):
            nxt = set()
            for v in frontier:
                ev = e[(p, q, v)]
                for w in (v, v + q + 1):
                    if w <= N and (p, q + 1, w) not in e:
                        e[(p, q + 1, w)] = m.NewBoolVar("")
                m.AddBoolOr([ev.Not(), x[q + 1], e[(p, q + 1, v)]])
                nxt.add(v)
                if v + q + 1 <= N:
                    m.AddBoolOr([ev.Not(), x[q + 1].Not(), e[(p, q + 1, v + q + 1)]])
                    m.AddBoolOr([ev.Not(), x[q + 1].Not(), x[v + q + 1].Not()])
                    nxt.add(v + q + 1)
            frontier = sorted(nxt)
    m.Add(sum(x[1:]) >= target)                    # 事実 (1)
    m.Add(x[N] == 1)
    for k in range(1, N):                          # 事実 (2)
        if f[k] < k:
            m.Add(sum(x[1:k + 1]) <= f[k])
    for a in range(1, N + 1):                      # 事実 (3)
        for b in range(a + 1, N + 1):
            hi = min(2 * b - 1, N)
            if 2 * a + 1 > hi:
                break
            m.Add(sum(x[a:b + 1]) + sum(x[2 * a + 1:hi + 1]) <= 2 * (b - a))
    for v in range(1, N):                          # 前の N の最大集合を出発点の候補に（結果には影響しない）
        m.AddHint(x[v], 1 if v in hint else 0)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    status = solver.Solve(m)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [v for v in range(1, N + 1) if solver.Value(x[v])]
    if status == cp_model.INFEASIBLE:
        return None
    raise RuntimeError("CP-SAT returned status %s for N = %d" % (solver.StatusName(status), N))


def read_bfile(path):
    f = [0]
    if not os.path.exists(path):
        return f
    with open(path) as fp:
        for line in fp:
            t = line.split()
            if not t or t[0].startswith("#"):
                continue
            n, v = int(t[0]), int(t[1])
            if n != len(f) or v - f[-1] not in (0, 1):
                raise ValueError("bad line in %s: %s" % (path, line.strip()))
            f.append(v)
    return f


def main():
    args = sys.argv[1:]
    verbose, check, bfile, M = False, 0, None, 100
    try:
        while args:
            a = args.pop(0)
            if a == "-v":
                verbose = True
            elif a == "-c":
                check = int(args.pop(0))
            elif a == "-b":
                bfile = args.pop(0)
            elif a in ("-h", "--help"):
                print(__doc__)
                return 0
            else:
                M = int(a)
        if M < 1 or check < 0:
            raise ValueError
    except (ValueError, IndexError):
        sys.exit("Usage: python3 erdos867_01.py [-v] [-c K] [-b FILE] [M]  (M >= 1)")

    f = read_bfile(bfile) if bfile else [0]
    out = open(bfile, "a") if bfile else None
    witness = []
    first = True
    for N in range(1, len(f)):                     # 再開: 読んだ値をそのまま出力
        if N > M:
            break
        print(("%d %d" % (N, f[N])) if verbose else ("%s%d" % ("" if first else ", ", f[N])), end="\n" if verbose else "", flush=True)
        first = False
    t0 = time.time()
    for N in range(len(f), M + 1):
        t1 = time.time()
        target = f[N - 1] + 1
        A = search(N, target, f, set(witness))
        if A is not None:
            if len(A) < target or N not in A or not is_valid(A) or max(A) > N:
                raise RuntimeError("internal error: the set found for N = %d failed the check" % N)
            f.append(target)
            witness = A
        else:
            f.append(f[N - 1])
        if N <= check:
            B = brute_force(N, target)
            if (B is None) != (A is None):
                raise RuntimeError("internal error: brute force disagrees at N = %d" % N)
        if out:
            out.write("%d %d\n" % (N, f[N]))
            out.flush()
            os.fsync(out.fileno())
        if verbose:
            sys.stderr.write("[N=%d: a(N)=%d (%s); %.1fs, total %.1fs%s]\n" % (
                N, f[N], "increased; set " + " ".join(map(str, A)) if A else "same as a(N-1); no set of size %d" % target,
                time.time() - t1, time.time() - t0, "; brute force agrees" if N <= check else ""))
            print("%d %d" % (N, f[N]), flush=True)
        else:
            print("%s%d" % ("" if first else ", ", f[N]), end="", flush=True)
        first = False
    if not verbose:
        print()
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
