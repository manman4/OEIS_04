#!/usr/bin/env python3
"""
Verification and SAT-based optimality proof script for OEIS A400028 / Erdos Problem #600 (r = 2).

Definition:
    a(n) = maximum number of triangles in a simple graph on n vertices
           in which every edge lies in EXACTLY ONE triangle.

This script verifies witnesses for n = 15..25, checks the known terms for
n = 3..14, and tests the D=4 branching with positive controls. It checks
optimality using degree bounds and SAT subcases. SAT models are checked
against the CNF and graph definition. For each solver-reported UNSAT case,
CaDiCaL produces a textual LRAT proof and cake_lpr checks it.

Run with Python 3.9 or later. The KISSAT, CADICAL, and CAKE_LPR environment
variables can point to the respective executables. A time limit or failed
verification prevents the affected result from being reported as exact.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from itertools import combinations
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

KISSAT = os.environ.get("KISSAT") or shutil.which("kissat") or "/opt/homebrew/bin/kissat"
CADICAL = os.environ.get("CADICAL") or shutil.which("cadical") or "/opt/homebrew/bin/cadical"
CAKE_LPR = os.environ.get("CAKE_LPR") or shutil.which("cake_lpr") or str(
    Path.home() / ".local" / "bin" / "cake_lpr"
)
STATUSES = ("SAT", "UNSAT", "UNKNOWN")


class VerificationError(Exception):
    """A check failed and the result cannot be certified."""

KNOWN_A400028 = {
    3: 1, 4: 1, 5: 2, 6: 2, 7: 3, 8: 4,
    9: 6, 10: 6, 11: 7, 12: 9, 13: 10, 14: 12,
}

WITNESSES = {
    15: [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 7, 8), (1, 9, 10),
        (2, 11, 12), (2, 13, 14), (3, 7, 11), (3, 9, 13), (4, 8, 12),
        (4, 10, 14), (5, 7, 14), (5, 9, 12), (6, 8, 13), (6, 10, 11),
    ],
    16: [
        # Same 15 triangles as n = 15 (KG(6, 2) = GQ(2, 2)) plus 1 isolated vertex (15).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 7, 8), (1, 9, 10),
        (2, 11, 12), (2, 13, 14), (3, 7, 11), (3, 9, 13), (4, 8, 12),
        (4, 10, 14), (5, 7, 14), (5, 9, 12), (6, 8, 13), (6, 10, 11),
    ],
    17: [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 9, 12), (1, 10, 13),
        (2, 8, 14), (2, 11, 16), (3, 7, 11), (3, 10, 15), (4, 9, 16),
        (4, 13, 14), (5, 7, 13), (5, 15, 16), (6, 11, 12), (6, 8, 10),
        (7, 8, 9), (12, 14, 15),
    ],
    18: [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 14, 16), (1, 10, 15),
        (2, 9, 13), (2, 12, 17), (3, 8, 14), (3, 11, 13), (4, 12, 16),
        (4, 7, 15), (5, 9, 16), (5, 10, 11), (6, 13, 15), (6, 14, 17),
        (7, 8, 9), (7, 11, 17), (8, 10, 12),
    ],
    19: [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 11, 14),
        (1, 12, 13), (2, 9, 15), (2, 10, 16), (2, 17, 18), (3, 10, 13),
        (3, 11, 18), (4, 12, 16), (4, 14, 15), (5, 10, 14), (5, 12, 18),
        (6, 9, 11), (6, 13, 17), (7, 9, 12), (7, 14, 17), (8, 11, 16),
        (8, 13, 15),
    ],
    20: [
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 14, 18),
        (1, 16, 19), (2, 11, 17), (2, 12, 13), (3, 9, 13), (3, 14, 17),
        (4, 10, 19), (4, 15, 18), (5, 9, 16), (5, 10, 12), (5, 11, 18),
        (6, 13, 19), (6, 15, 17), (7, 9, 15), (7, 11, 19), (7, 12, 14),
        (8, 13, 18), (8, 16, 17),
    ],
    21: [
        # 25 triangles (triangle degrees {5: 1, 4: 10, 3: 10}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10),
        (1, 11, 13), (1, 12, 14), (2, 15, 19), (2, 17, 20), (3, 11, 19),
        (3, 12, 17), (4, 15, 16), (4, 18, 20), (5, 13, 15), (5, 14, 20),
        (6, 16, 17), (6, 18, 19), (7, 11, 16), (7, 12, 18), (8, 13, 17),
        (8, 14, 19), (9, 13, 18), (9, 14, 16), (10, 11, 20), (10, 12, 15),
    ],
    22: [
        # 27 triangles (tri_degs = {4: 15, 3: 7}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 11),
        (1, 10, 17), (1, 12, 18), (2, 13, 15), (2, 14, 19), (2, 16, 21),
        (3, 11, 13), (3, 14, 17), (3, 16, 18), (4, 9, 15), (4, 10, 19),
        (4, 12, 21), (5, 10, 20), (5, 11, 21), (5, 15, 18), (6, 9, 16),
        (6, 12, 13), (7, 11, 19), (7, 15, 17), (7, 16, 20), (8, 9, 14),
        (8, 10, 13), (12, 14, 20),
    ],
    23: [
        # 30 triangles (tri_degs = {4: 21, 3: 2}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 12),
        (1, 10, 14), (1, 11, 13), (2, 15, 19), (2, 16, 18), (2, 17, 20),
        (3, 9, 17), (3, 10, 16), (3, 15, 21), (4, 12, 20), (4, 13, 22),
        (4, 14, 18), (5, 11, 19), (5, 12, 16), (5, 14, 17), (6, 9, 18),
        (6, 10, 20), (6, 13, 15), (7, 9, 19), (7, 13, 16), (7, 14, 21),
        (8, 11, 18), (8, 12, 15), (8, 17, 22), (10, 19, 22), (11, 20, 21),
    ],
    24: [
        # 32 triangles (tri_degs = {4: 24}, 4-regular in triangles).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10),
        (1, 11, 12), (1, 13, 14), (2, 15, 19), (2, 16, 20), (2, 17, 18),
        (3, 10, 16), (3, 11, 21), (3, 14, 15), (4, 9, 20), (4, 13, 19),
        (4, 17, 22), (5, 9, 18), (5, 11, 19), (5, 16, 22), (6, 10, 17),
        (6, 12, 15), (6, 13, 21), (7, 11, 20), (7, 13, 18), (7, 15, 22),
        (8, 9, 21), (8, 12, 16), (8, 14, 17), (10, 19, 23), (12, 18, 23),
        (14, 20, 23), (21, 22, 23),
    ],
    25: [
        # 36 triangles (tri_degs = {5: 8, 4: 17}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10),
        (1, 17, 23), (1, 18, 22), (1, 19, 20), (1, 21, 24), (2, 11, 15),
        (2, 12, 16), (2, 13, 14), (3, 11, 18), (3, 12, 19), (3, 13, 17),
        (4, 14, 23), (4, 15, 22), (4, 16, 20), (5, 12, 23), (5, 13, 20),
        (5, 15, 21), (6, 11, 24), (6, 14, 19), (6, 16, 17), (7, 12, 24),
        (7, 14, 18), (7, 15, 17), (8, 11, 23), (8, 13, 22), (8, 16, 21),
        (9, 11, 20), (9, 12, 22), (9, 14, 21), (10, 13, 24), (10, 15, 19),
        (10, 16, 18),
    ],
}


def verify_witness(n: int, triples: list[tuple[int, int, int]]) -> dict:
    """Check that the listed triples are exactly the triangles of their union graph."""
    edge_set = set()
    adj = [set() for _ in range(n)]
    for a, b, c in triples:
        if not 0 <= a < b < c < n:
            raise VerificationError(f"Invalid triple {(a, b, c)} for n={n}")
        for u, v in ((a, b), (a, c), (b, c)):
            if (u, v) in edge_set:
                raise VerificationError(f"Duplicate edge {(u, v)} in witness")
            edge_set.add((u, v))
            adj[u].add(v)
            adj[v].add(u)

    for u, v in edge_set:
        common = adj[u] & adj[v]
        if len(common) != 1:
            raise VerificationError(f"Edge {(u, v)} lies in {len(common)} triangles")

    tri_degs = (len(neighbors) // 2 for neighbors in adj)
    return {
        "n": n,
        "t": len(triples),
        "edges": len(edge_set),
        "tri_deg_counts": dict(sorted(Counter(tri_degs).items(), reverse=True)),
    }


def verify_model(stdout, nv, clauses, edges, n, t):
    """Check a DIMACS model and verify the graph encoded by its edge variables."""
    model = set()
    terminated = False
    for line in stdout.splitlines():
        fields = line.split()
        if not fields or fields[0] != "v":
            continue
        for token in fields[1:]:
            lit = int(token)
            if terminated or abs(lit) > nv or -lit in model:
                raise VerificationError(f"Invalid model literal {lit}")
            if lit == 0:
                terminated = True
            else:
                model.add(lit)

    if not terminated or any(i not in model and -i not in model for i in range(1, len(edges) + 1)):
        raise VerificationError("SAT output is missing a complete edge assignment")
    if any(not any(lit in model for lit in clause) for clause in clauses):
        raise VerificationError("SAT output does not satisfy the generated CNF")

    present = {edge for i, edge in enumerate(edges, 1) if i in model}
    triples = [
        (a, b, c)
        for a, b, c in combinations(range(n), 3)
        if (a, b) in present and (a, c) in present and (b, c) in present
    ]
    info = verify_witness(n, triples)
    if info["t"] != t or info["edges"] != len(present):
        raise VerificationError(f"SAT graph does not have exactly {t} triangles covering all its edges")


def enum_deg_seqs(n: int, t: int) -> list[tuple[int, ...]]:
    """Enumerate all feasible triangle-degree sequences for (n, t)."""
    M = (n + 3) // 2
    max_d_bound = min((n - 1) // 2, M - 2)
    target_sum = 3 * t
    max_sq = M * t
    res = []

    def dfs(idx: int, max_val: int, rem_sum: int, rem_sq: int, cur: list[int]) -> None:
        rem_cnt = n - idx
        if rem_cnt == 0:
            if rem_sum == 0:
                res.append(tuple(cur))
            return
        if rem_sum < 0 or rem_sum > rem_cnt * max_val:
            return
        q, r = divmod(rem_sum, rem_cnt)
        min_sq = r * (q + 1) * (q + 1) + (rem_cnt - r) * q * q
        if min_sq > rem_sq:
            return
        lo = (rem_sum + rem_cnt - 1) // rem_cnt
        hi = min(max_val, rem_sum)
        for v in range(hi, lo - 1, -1):
            if v * v > rem_sq:
                continue
            cur.append(v)
            dfs(idx + 1, v, rem_sum - v, rem_sq - v * v, cur)
            cur.pop()

    dfs(0, max_d_bound, target_sum, max_sq, [])
    filtered = []
    for ds in res:
        D = ds[0]
        if D == 0 or 1 + 2 * D > n:
            continue
        if 3 * t > D + D * (M - D) + (n - 1 - 2 * D) * D:
            continue
        if sum(1 for x in ds[1:] if x >= 1) < 2 * D:
            continue
        filtered.append(ds)
    return filtered


def enum_subcases(n: int, t: int):
    """
    Split feasible degree sequences by the D neighbor-pair degrees around a
    maximum-degree vertex v_0 chosen to have at least ceil((4*D*n_D - 6*t)/n_D)
    neighbors of degree D (valid by the pigeonhole principle on S_D).
    """
    M = (n + 3) // 2
    dss = enum_deg_seqs(n, t)
    subcases = []
    for ds in dss:
        D = ds[0]
        cnt = Counter(ds)
        nD = cnt[D]
        min_D_nbrs = max(0, (4 * D * nD - 6 * t + nD - 1) // nD)
        rem = cnt.copy()
        rem[D] -= 1
        max_pair_sum = M - D
        vals = sorted([k for k in rem if k >= 1], reverse=True)
        valid_pairs = [
            (a, b) for a in vals for b in vals if a >= b and a + b <= max_pair_sum
        ]

        def gen_pairs(idx: int, left: int, chosen: tuple, cur_rem: Counter) -> None:
            if left == 0:
                d_nbrs = sum(
                    (1 if a == D else 0) + (1 if b == D else 0) for a, b in chosen
                )
                if d_nbrs < min_D_nbrs:
                    return
                rest = []
                for k in sorted(cur_rem.keys(), reverse=True):
                    rest.extend([k] * cur_rem[k])
                if len(rest) != n - 1 - 2 * D:
                    raise VerificationError("Incorrect number of vertices outside the first star")
                subcases.append((len(subcases), n, t, D, chosen, tuple(rest), None))
                return
            for i in range(idx, len(valid_pairs)):
                a, b = valid_pairs[i]
                if a == b:
                    if cur_rem[a] >= 2:
                        cur_rem[a] -= 2
                        gen_pairs(i, left - 1, chosen + ((a, b),), cur_rem)
                        cur_rem[a] += 2
                else:
                    if cur_rem[a] >= 1 and cur_rem[b] >= 1:
                        cur_rem[a] -= 1
                        cur_rem[b] -= 1
                        gen_pairs(i, left - 1, chosen + ((a, b),), cur_rem)
                        cur_rem[a] += 1
                        cur_rem[b] += 1

        gen_pairs(0, D, (), rem)
    return dss, subcases


def expand_v1_branches(sc):
    """
    Exact WLOG branching on vertex 1's remaining (d(1) - 1) triangles.
    Because N(0) = {1, ..., 2D} has no edges outside the D fixed matching edges
    (any extra edge (u, v) in N(0) would put (0, u) in two triangles), all
    remaining triangles of vertex 1 MUST lie strictly inside rest = {2D+1..n-1}.
    Partitioning by the unordered multiset of degree-pairs in rest is exact and WLOG.
    """
    idx, n, t, D, pairs, rest, _ = sc
    M = (n + 3) // 2
    d1 = pairs[0][0]
    k1 = d1 - 1
    max_pair_sum = M - d1
    cnt = Counter(rest)
    vals = sorted([k for k in cnt if k >= 1], reverse=True)
    valid_pairs = [
        (a, b) for a in vals for b in vals if a >= b and a + b <= max_pair_sum
    ]
    branches = []

    def gen(i0: int, left: int, chosen: tuple, cur_rem: Counter) -> None:
        if left == 0:
            rem_rest = []
            for k in sorted(cur_rem.keys(), reverse=True):
                rem_rest.extend([k] * cur_rem[k])
            if len(rem_rest) != len(rest) - 2 * k1:
                raise VerificationError("Incorrect number of vertices outside the second star")
            branches.append((idx, n, t, D, pairs, tuple(rem_rest), chosen))
            return
        for i in range(i0, len(valid_pairs)):
            a, b = valid_pairs[i]
            if a == b:
                if cur_rem[a] >= 2:
                    cur_rem[a] -= 2
                    gen(i, left - 1, chosen + ((a, b),), cur_rem)
                    cur_rem[a] += 2
            else:
                if cur_rem[a] >= 1 and cur_rem[b] >= 1:
                    cur_rem[a] -= 1
                    cur_rem[b] -= 1
                    gen(i, left - 1, chosen + ((a, b),), cur_rem)
                    cur_rem[a] += 1
                    cur_rem[b] += 1

    gen(0, k1, (), cnt)
    return branches


def solve_subcase(args, tmpdir: str, timeout: int = 120, solver: str = "kissat"):
    sc_id, n, t, D, pairs, rest, v1_pairs = args
    M = (n + 3) // 2
    degs = [D]
    for a, b in pairs:
        degs.extend([a, b])
    if v1_pairs is not None:
        for a, b in v1_pairs:
            degs.extend([a, b])
    degs.extend(rest)
    if len(degs) != n or sum(degs) != 3 * t:
        raise VerificationError(f"Invalid degree sequence for (n={n}, t={t}), job {sc_id}")

    edges = list(combinations(range(n), 2))
    eid = {uv: i + 1 for i, uv in enumerate(edges)}
    for (u, v), i in list(eid.items()):
        eid[(v, u)] = i
    nv = len(edges)
    cls = []

    def add_amo(lits):
        nonlocal nv
        m = len(lits)
        if m <= 1:
            return
        r = [nv + i + 1 for i in range(m - 1)]
        nv += m - 1
        cls.append([-lits[0], r[0]])
        for i in range(1, m - 1):
            cls.append([-lits[i], r[i]])
            cls.append([-r[i - 1], r[i]])
            cls.append([-lits[i], -r[i - 1]])
        cls.append([-lits[m - 1], -r[m - 2]])

    def add_at_most_k(lits, k_max):
        nonlocal nv
        m = len(lits)
        if k_max >= m:
            return
        if k_max == 0:
            for x in lits:
                cls.append([-x])
            return
        if k_max == 1:
            add_amo(lits)
            return
        s = [[0] * k_max for _ in range(m)]
        for i in range(m):
            for j in range(k_max):
                nv += 1
                s[i][j] = nv
        cls.append([-lits[0], s[0][0]])
        for j in range(1, k_max):
            cls.append([-s[0][j]])
        for i in range(1, m):
            cls.append([-lits[i], s[i][0]])
            cls.append([-s[i - 1][0], s[i][0]])
            for j in range(1, k_max):
                cls.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
                cls.append([-s[i - 1][j], s[i][j]])
            cls.append([-lits[i], -s[i - 1][k_max - 1]])

    def add_lex_ge(a_lits, b_lits):
        """Enforce a_lits >=_lex b_lits using auxiliary prefix-equality variables."""
        nonlocal nv
        if len(a_lits) != len(b_lits):
            raise VerificationError("Unequal lexicographic comparison lengths")
        prev_eq = None
        for idx_k, (a, b) in enumerate(zip(a_lits, b_lits)):
            if prev_eq is None:
                cls.append([-b, a])
            else:
                cls.append([-prev_eq, -b, a])
            if idx_k + 1 < len(a_lits):
                nv += 1
                eq_cur = nv
                if prev_eq is None:
                    cls.append([-a, -b, eq_cur])
                    cls.append([a, b, eq_cur])
                else:
                    cls.append([-prev_eq, -a, -b, eq_cur])
                    cls.append([-prev_eq, a, b, eq_cur])
                prev_eq = eq_cur

    # Fix vertex 0's D triangles and non-edges
    for i in range(D):
        u, v = 2 * i + 1, 2 * i + 2
        cls.append([eid[(0, u)]])
        cls.append([eid[(0, v)]])
        cls.append([eid[(u, v)]])
    for v in range(2 * D + 1, n):
        cls.append([-eid[(0, v)]])

    if v1_pairs is not None:
        base = 2 * D + 1
        k1 = len(v1_pairs)
        for i in range(k1):
            u, v = base + 2 * i, base + 2 * i + 1
            cls.append([eid[(1, u)]])
            cls.append([eid[(1, v)]])
            cls.append([eid[(u, v)]])
        rem_start = base + 2 * k1
        for v in range(rem_start, n):
            cls.append([-eid[(1, v)]])
        ref_verts = [2, 3] if D >= 2 else [2]
        for v in range(rem_start, n - 1):
            if degs[v] == degs[v + 1]:
                add_lex_ge(
                    [eid[(r, v)] for r in ref_verts],
                    [eid[(r, v + 1)] for r in ref_verts],
                )
    else:
        ref_verts = [1, 2, 3] if D >= 2 else [1, 2]
        for v in range(2 * D + 1, n - 1):
            if degs[v] == degs[v + 1]:
                add_lex_ge(
                    [eid[(r, v)] for r in ref_verts],
                    [eid[(r, v + 1)] for r in ref_verts],
                )

    tid = {}
    for a, b, c in combinations(range(n), 3):
        eab, eac, ebc = eid[(a, b)], eid[(a, c)], eid[(b, c)]
        if degs[a] + degs[b] + degs[c] > M:
            cls.append([-eab, -eac, -ebc])
        else:
            nv += 1
            tid[(a, b, c)] = nv
            cls.append([-nv, eab])
            cls.append([-nv, eac])
            cls.append([-nv, ebc])
            cls.append([-eab, -eac, -ebc, nv])

    for u, v in edges:
        euv = eid[(u, v)]
        ts = []
        for w in range(n):
            if w != u and w != v:
                key = tuple(sorted((u, v, w)))
                if key in tid:
                    ts.append(tid[key])
        if not ts:
            cls.append([-euv])
        else:
            cls.append([-euv] + ts)
            add_amo(ts)

    for v in range(1, n):
        inc = [eid[(v, u)] for u in range(n) if u != v]
        k = 2 * degs[v]
        add_at_most_k(inc, k)
        add_at_most_k([-x for x in inc], (n - 1) - k)

    t0 = time.monotonic()
    context = f"(n={n}, t={t}), job {sc_id}"
    if solver not in ("kissat", "cadical"):
        raise VerificationError(f"Unknown solver: {solver}")

    def run(cmd):
        return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)

    def check_solver_exit(result, name):
        if result.returncode not in (0, 10, 20):
            raise VerificationError(
                f"{name} exited with status {result.returncode}: {result.stderr.strip()}"
            )

    try:
        with tempfile.TemporaryDirectory(prefix=f"job{sc_id}_", dir=tmpdir) as jobdir:
            cnf = Path(jobdir) / "case.cnf"
            proof = Path(jobdir) / "case.lrat"
            with cnf.open("w") as f:
                f.write(f"p cnf {nv} {len(cls)}\n")
                for clause in cls:
                    f.write(" ".join(map(str, clause)) + " 0\n")

            cadical_cmd = [CADICAL, "-t", str(timeout), "--lrat", "--binary=false",
                           str(cnf), str(proof)]
            cmd = [KISSAT, f"--time={timeout}", str(cnf)] if solver == "kissat" else cadical_cmd
            result = run(cmd)
            check_solver_exit(result, solver)
            if result.returncode == 10:
                verify_model(result.stdout, nv, cls, edges, n, t)
                status = "SAT"
            elif result.returncode == 0:
                status = "UNKNOWN"
            else:
                if solver == "kissat":
                    result = run(cadical_cmd)
                    check_solver_exit(result, "cadical")
                if result.returncode == 0:
                    status = "UNKNOWN"
                else:
                    if result.returncode != 20:
                        raise VerificationError("CaDiCaL disagrees with Kissat's UNSAT result")
                    if not proof.is_file():
                        raise VerificationError("CaDiCaL did not produce an LRAT proof")
                    checked = run([CAKE_LPR, str(cnf), str(proof)])
                    if checked.returncode != 0 or "s VERIFIED UNSAT" not in checked.stdout.splitlines():
                        raise VerificationError(f"cake_lpr rejected the LRAT proof: {checked.stderr.strip()}")
                    status = "UNSAT"
    except subprocess.TimeoutExpired:
        status = "UNKNOWN"
    except (OSError, ValueError, VerificationError) as exc:
        raise VerificationError(f"{context}: {exc}") from exc
    return sc_id, status, time.monotonic() - t0


def build_jobs(subcases, branch_d4):
    jobs = []
    for sc in subcases:
        branches = expand_v1_branches(sc) if branch_d4 and sc[3] == 4 else [sc]
        for branch in branches:
            jobs.append((len(jobs),) + branch[1:])
    return jobs


def read_shard(outpath, expected_count):
    with outpath.open() as f:
        counts = json.load(f)
    if (
        not isinstance(counts, dict)
        or counts.keys() != set(STATUSES)
        or any(type(value) is not int or value < 0 for value in counts.values())
        or sum(counts.values()) != expected_count
    ):
        raise VerificationError(f"Incomplete or invalid worker results in {outpath.name}")
    return counts


def prove_instance(n, t, expected, tmpdir, branch_d4=False, solver="kissat"):
    dss, subcases = enum_subcases(n, t)
    jobs = build_jobs(subcases, branch_d4)
    t0 = time.monotonic()
    counts = Counter()
    if len(jobs) >= 150:
        # Process-level sharding avoids the GIL during CNF generation.
        nworkers = 8
        with tempfile.TemporaryDirectory(prefix="shards_", dir=tmpdir) as sharddir:
            outs = [Path(sharddir) / f"rank{rank}.json" for rank in range(nworkers)]
            with ExitStack() as workers:
                procs = [
                    workers.enter_context(subprocess.Popen([
                        sys.executable, __file__, "--worker",
                        str(n), str(t), solver, "1" if branch_d4 else "0",
                        str(rank), str(nworkers), str(outpath),
                    ]))
                    for rank, outpath in enumerate(outs)
                ]
                returncodes = [p.wait() for p in procs]
            if any(returncodes):
                raise VerificationError(f"Worker failed for (n={n}, t={t}): {returncodes}")
            for rank, outpath in enumerate(outs):
                counts.update(read_shard(outpath, len(range(rank, len(jobs), nworkers))))
    elif jobs:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for _, status, _ in ex.map(lambda job: solve_subcase(job, tmpdir, solver=solver), jobs):
                counts[status] += 1

    if counts.keys() - set(STATUSES) or sum(counts.values()) != len(jobs):
        raise VerificationError(f"Incomplete or invalid results for (n={n}, t={t})")
    if counts["SAT"]:
        status = "SAT"
    elif counts["UNSAT"] == len(jobs):
        # If there were no jobs, the degree bounds alone excluded all graphs.
        status = "UNSAT"
    else:
        status = "UNKNOWN"
    if status != expected:
        raise VerificationError(
            f"Mismatch for (n={n}, t={t}): got {status}, expected {expected}; {dict(counts)}"
        )
    print(
        f"  (n={n:2d}, t={t:2d}): {status:5s} | deg_seqs={len(dss):3d}, "
        f"subcases={len(subcases):4d}, jobs={len(jobs):4d} "
        f"(SAT={counts['SAT']}, UNSAT={counts['UNSAT']}, UNKNOWN={counts['UNKNOWN']}) "
        f"| {time.monotonic() - t0:.2f}s",
        flush=True,
    )


def _run_worker(n, t, solver, branch_d4, rank, nworkers, outpath):
    if not (3 <= n <= 25 and 1 <= t <= n * (n - 1) // 6 and 0 <= rank < nworkers):
        raise VerificationError("Invalid worker arguments")
    _, subcases = enum_subcases(n, t)
    jobs = build_jobs(subcases, branch_d4)
    counts = dict.fromkeys(STATUSES, 0)
    with tempfile.TemporaryDirectory(prefix=f"a400028_w{rank}_") as tmpdir:
        for job in jobs[rank::nworkers]:
            _, status, _ = solve_subcase(job, tmpdir, solver=solver)
            counts[status] += 1
    with open(outpath, "x") as f:
        json.dump(counts, f)


def verify_positive_control_witness(n: int, tmpdir: str) -> None:
    """Check that the D=4 branching and lex constraints retain a known feasible case."""
    tris = WITNESSES[n]
    t = len(tris)
    d = [sum(1 for tri in tris if v in tri) for v in range(n)]
    D = d[0]
    pairs = tuple(sorted(
        ((max(d[u], d[v]), min(d[u], d[v])) for a, u, v in tris if a == 0),
        reverse=True,
    ))
    rest = tuple(sorted(d[2 * D + 1:], reverse=True))
    jobs = build_jobs([(0, n, t, D, pairs, rest, None)], branch_d4=True)
    t0 = time.monotonic()
    counts = Counter()
    with ThreadPoolExecutor(max_workers=8) as ex:
        for _, status, _ in ex.map(lambda job: solve_subcase(job, tmpdir, timeout=60), jobs):
            counts[status] += 1
    if not counts["SAT"]:
        raise VerificationError(f"No verified SAT model for positive control ({n}, {t}): {dict(counts)}")
    print(
        f"  (n={n:2d}, t={t:2d}): verified SAT positive control | v1-branches={len(jobs):3d} "
        f"(SAT={counts['SAT']}, UNSAT={counts['UNSAT']}, UNKNOWN={counts['UNKNOWN']}) "
        f"| {time.monotonic() - t0:.2f}s",
        flush=True,
    )


def main() -> None:
    print("=== 1. Witness graph verification (n = 15..25) ===", flush=True)
    witnesses = {n: verify_witness(n, triples) for n, triples in WITNESSES.items()}
    for n, info in sorted(witnesses.items()):
        print(
            f"  n={n:2d}: |T|={info['t']:2d}, |E|={info['edges']:2d}, "
            f"tri_degs={info['tri_deg_counts']} [LOWER BOUND VERIFIED]",
            flush=True,
        )

    # Graphs on fewer than three vertices have no triangles.
    all_terms = [0, 0, 0]
    t_total = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="a400028_") as tmpdir:
        print("\n=== 2. Regression check (n = 3..14) ===", flush=True)
        for n, t in sorted(KNOWN_A400028.items()):
            prove_instance(n, t, "SAT", tmpdir)
            prove_instance(n, t + 1, "UNSAT", tmpdir)
            all_terms.append(t)

        print("\n=== 3. Positive controls for D=4 branching and lex constraints ===", flush=True)
        for n in (19, 20, 22, 24):
            verify_positive_control_witness(n, tmpdir)

        print("\n=== 4. Upper-bound verification (n = 15..25) ===", flush=True)
        for n, info in sorted(witnesses.items()):
            t = info["t"]
            # Deleting a vertex and the opposite edge of each of its triangles
            # leaves exactly the triangles not using that vertex. Averaging over
            # the deleted vertex gives (n-3)*a(n) <= n*a(n-1).
            upper = n * all_terms[-1] // (n - 3)
            if t > upper:
                raise VerificationError(f"Verified witness at n={n} exceeds the deletion bound {upper}")
            if t < upper:
                # Deleting all three edges of one triangle preserves every
                # other triangle, so excluding t+1 excludes all larger counts.
                prove_instance(n, t + 1, "UNSAT", tmpdir, branch_d4=(n == 22))
            print(f"  a({n}) = {t} [EXACT VERIFIED]", flush=True)
            all_terms.append(t)

    print(f"\nALL CHECKS PASSED in {time.monotonic() - t_total:.2f}s!", flush=True)
    print("A400028 (n = 0..25):", flush=True)
    print(", ".join(map(str, all_terms)), flush=True)


if __name__ == "__main__":
    try:
        if len(sys.argv) == 1:
            main()
        elif (
            len(sys.argv) == 9
            and sys.argv[1] == "--worker"
            and sys.argv[4] in ("kissat", "cadical")
            and sys.argv[5] in ("0", "1")
        ):
            _run_worker(
                int(sys.argv[2]), int(sys.argv[3]), sys.argv[4],
                sys.argv[5] == "1", int(sys.argv[6]), int(sys.argv[7]), sys.argv[8],
            )
        else:
            raise VerificationError(f"Usage: {sys.argv[0]}")
    except (OSError, ValueError, VerificationError) as exc:
        sys.exit(f"Verification failed: {exc}")
