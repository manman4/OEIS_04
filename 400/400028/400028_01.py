#!/usr/bin/env python3
"""
Verification and SAT-based optimality proof script for OEIS A400028 / Erdos Problem #600 (r = 2).

Definition:
    a(n) = maximum number of triangles in a simple graph on n vertices
           in which every edge lies in EXACTLY ONE triangle.

This script:
  1. Directly verifies explicit witness graphs for n = 15..25 (exact maxima).
  2. Runs a full regression check on known terms n = 3..14 (a(n) SAT, a(n)+1 UNSAT).
  3. Runs positive-control (false-UNSAT) checks with branch_d4=True + 3-vertex lex
     symmetry breaking on the exact D=4 witness subcases of (19, 21), (20, 22), (22, 27), and (24, 32).
  4. Proves the exact upper bounds a(n) <= t_opt for n = 15..25 via Kissat, and
     cross-checks the frontier n = 22..25 upper bounds with an independent second
     SAT solver (CaDiCaL).
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import json
import os
import subprocess
import sys
import tempfile
import time

KISSAT = "/opt/homebrew/bin/kissat"
CADICAL = "/opt/homebrew/bin/cadical"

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
        # Exact maximum a(21) = 25 (tri_degs = {5: 1, 4: 10, 3: 10}; no D <= 4 witness exists).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10),
        (1, 11, 13), (1, 12, 14), (2, 15, 19), (2, 17, 20), (3, 11, 19),
        (3, 12, 17), (4, 15, 16), (4, 18, 20), (5, 13, 15), (5, 14, 20),
        (6, 16, 17), (6, 18, 19), (7, 11, 16), (7, 12, 18), (8, 13, 17),
        (8, 14, 19), (9, 13, 18), (9, 14, 16), (10, 11, 20), (10, 12, 15),
    ],
    22: [
        # Exact maximum a(22) = 27 (tri_degs = {4: 15, 3: 7}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 11),
        (1, 10, 17), (1, 12, 18), (2, 13, 15), (2, 14, 19), (2, 16, 21),
        (3, 11, 13), (3, 14, 17), (3, 16, 18), (4, 9, 15), (4, 10, 19),
        (4, 12, 21), (5, 10, 20), (5, 11, 21), (5, 15, 18), (6, 9, 16),
        (6, 12, 13), (7, 11, 19), (7, 15, 17), (7, 16, 20), (8, 9, 14),
        (8, 10, 13), (12, 14, 20),
    ],
    23: [
        # Exact maximum a(23) = 30 (tri_degs = {4: 21, 3: 2}).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 12),
        (1, 10, 14), (1, 11, 13), (2, 15, 19), (2, 16, 18), (2, 17, 20),
        (3, 9, 17), (3, 10, 16), (3, 15, 21), (4, 12, 20), (4, 13, 22),
        (4, 14, 18), (5, 11, 19), (5, 12, 16), (5, 14, 17), (6, 9, 18),
        (6, 10, 20), (6, 13, 15), (7, 9, 19), (7, 13, 16), (7, 14, 21),
        (8, 11, 18), (8, 12, 15), (8, 17, 22), (10, 19, 22), (11, 20, 21),
    ],
    24: [
        # Exact maximum a(24) = 32 (tri_degs = {4: 24}, 4-regular in triangles).
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10),
        (1, 11, 12), (1, 13, 14), (2, 15, 19), (2, 16, 20), (2, 17, 18),
        (3, 10, 16), (3, 11, 21), (3, 14, 15), (4, 9, 20), (4, 13, 19),
        (4, 17, 22), (5, 9, 18), (5, 11, 19), (5, 16, 22), (6, 10, 17),
        (6, 12, 15), (6, 13, 21), (7, 11, 20), (7, 13, 18), (7, 15, 22),
        (8, 9, 21), (8, 12, 16), (8, 14, 17), (10, 19, 23), (12, 18, 23),
        (14, 20, 23), (21, 22, 23),
    ],
    25: [
        # Exact maximum a(25) = 36 (tri_degs = {5: 8, 4: 17}).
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
    """Directly verify that the union graph of triples has every edge in exactly 1 triangle."""
    edge_set = set()
    for a, b, c in triples:
        assert 0 <= a < b < c < n, f"Invalid triple {(a, b, c)} for n={n}"
        for e in ((a, b), (a, c), (b, c)):
            assert e not in edge_set, f"Duplicate edge {e} in linear hypergraph"
            edge_set.add(e)

    adj = [[0] * n for _ in range(n)]
    for u, v in edge_set:
        adj[u][v] = adj[v][u] = 1

    for u, v in edge_set:
        common = [w for w in range(n) if w != u and w != v and adj[u][w] and adj[v][w]]
        assert len(common) == 1, f"Edge {(u, v)} lies in {len(common)} triangles: {common}"

    all_tris = [
        (a, b, c)
        for a, b, c in combinations(range(n), 3)
        if adj[a][b] and adj[a][c] and adj[b][c]
    ]
    assert len(all_tris) == len(triples), f"Extra triangles found: {len(all_tris)} != {len(triples)}"
    assert set(all_tris) == set(triples)
    assert len(edge_set) == 3 * len(triples)

    tri_degs = sorted([sum(1 for tri in triples if v in tri) for v in range(n)], reverse=True)
    return {
        "n": n,
        "t": len(triples),
        "edges": len(edge_set),
        "tri_deg_counts": dict(sorted(Counter(tri_degs).items(), reverse=True)),
    }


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
                assert len(rest) == n - 1 - 2 * D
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
            assert len(rem_rest) == len(rest) - 2 * k1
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
    assert len(degs) == n and sum(degs) == 3 * t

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
        assert len(a_lits) == len(b_lits)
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

    pfile = os.path.join(tmpdir, f"rs_{solver}_{n}_{t}_job{sc_id}.cnf")
    with open(pfile, "w") as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for cl in cls:
            f.write(" ".join(map(str, cl)) + " 0\n")

    t0 = time.time()
    if solver == "kissat":
        cmd = [KISSAT, f"--time={timeout}", pfile]
    elif solver == "cadical":
        cmd = [CADICAL, "-t", str(timeout), pfile]
    else:
        raise ValueError(f"Unknown solver: {solver}")
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    if p.returncode == 10:
        return (sc_id, "SAT", dt)
    elif p.returncode == 20:
        return (sc_id, "UNSAT", dt)
    else:
        return (sc_id, "TIMEOUT", dt)


def prove_instance(
    n: int,
    t: int,
    expected: str,
    tmpdir: str,
    branch_d4: bool = False,
    solver: str = "kissat",
    label: str = "",
) -> None:
    dss, subcases = enum_subcases(n, t)
    jobs = []
    for sc in subcases:
        if branch_d4 and sc[3] == 4:
            for br in expand_v1_branches(sc):
                jobs.append((len(jobs),) + br[1:])
        else:
            jobs.append((len(jobs),) + sc[1:])

    t0 = time.time()
    if not jobs:
        status = "UNSAT"
        sat_cnt = unsat_cnt = to_cnt = 0
    elif len(jobs) >= 150:
        # Process-level sharding avoids Python GIL during CNF generation.
        nworkers = 8
        sat_cnt = unsat_cnt = to_cnt = 0
        procs = []
        outs = []
        for r in range(nworkers):
            outp = os.path.join(tmpdir, f"shard_{solver}_{n}_{t}_r{r}.json")
            outs.append(outp)
            p = subprocess.Popen([
                sys.executable, __file__, "--worker",
                str(n), str(t), solver, "1" if branch_d4 else "0",
                str(r), str(nworkers), outp,
            ])
            procs.append(p)
        for p in procs:
            assert p.wait() == 0, f"Worker failed for ({n}, {t})"
        for outp in outs:
            with open(outp) as f:
                d = json.load(f)
            sat_cnt += d["sat"]
            unsat_cnt += d["unsat"]
            to_cnt += d["to"]
            try:
                os.remove(outp)
            except OSError:
                pass
        if sat_cnt > 0:
            status = "SAT"
        elif to_cnt == 0:
            status = "UNSAT"
        else:
            status = "TIMEOUT"
    else:
        sat_cnt = unsat_cnt = to_cnt = 0
        with ThreadPoolExecutor(max_workers=8) as ex:
            for idx, st, dt in ex.map(
                lambda job: solve_subcase(job, tmpdir, solver=solver), jobs
            ):
                if st == "SAT":
                    sat_cnt += 1
                elif st == "UNSAT":
                    unsat_cnt += 1
                else:
                    to_cnt += 1
        if sat_cnt > 0:
            status = "SAT"
        elif to_cnt == 0:
            status = "UNSAT"
        else:
            status = "TIMEOUT"
    dt_all = time.time() - t0
    assert status == expected, f"Mismatch for (n={n}, t={t}): got {status}, expected {expected}"
    tag = f" [{label}]" if label else ""
    print(
        f"  (n={n:2d}, t={t:2d}) [{solver:7s}]: {status:5s} | deg_seqs={len(dss):3d}, "
        f"subcases={len(subcases):4d}, jobs={len(jobs):4d} "
        f"(SAT={sat_cnt}, UNSAT={unsat_cnt}, TO={to_cnt}) | {dt_all:.2f}s{tag}",
        flush=True,
    )


def _run_worker(n: int, t: int, solver: str, branch_d4: bool, rank: int, nworkers: int, outpath: str) -> None:
    _, subcases = enum_subcases(n, t)
    jobs = []
    for sc in subcases:
        if branch_d4 and sc[3] == 4:
            for br in expand_v1_branches(sc):
                jobs.append((len(jobs),) + br[1:])
        else:
            jobs.append((len(jobs),) + sc[1:])
    sat_cnt = unsat_cnt = to_cnt = 0
    with tempfile.TemporaryDirectory(prefix=f"a400028_w{rank}_") as tmpdir:
        for job in jobs[rank::nworkers]:
            _, st, _ = solve_subcase(job, tmpdir, solver=solver)
            if st == "SAT":
                sat_cnt += 1
            elif st == "UNSAT":
                unsat_cnt += 1
            else:
                to_cnt += 1
    with open(outpath, "w") as f:
        json.dump({"sat": sat_cnt, "unsat": unsat_cnt, "to": to_cnt}, f)


def verify_positive_control_witness(n: int, tmpdir: str) -> None:
    """
    Positive-control (false-UNSAT) check for branch_d4=True + lex symmetry breaking
    on the exact subcase realized by WITNESSES[n] (D = 4).
    """
    tris = WITNESSES[n]
    t = len(tris)
    d = [sum(1 for tri in tris if v in tri) for v in range(n)]
    D = d[0]
    pairs = tuple(sorted(
        ((max(d[u], d[v]), min(d[u], d[v])) for a, u, v in tris if a == 0),
        reverse=True,
    ))
    rest = tuple(sorted([d[v] for v in range(2 * D + 1, n)], reverse=True))
    sc = (0, n, t, D, pairs, rest, None)
    branches = expand_v1_branches(sc)
    jobs = [(i,) + br[1:] for i, br in enumerate(branches)]
    t0 = time.time()
    sat_cnt = unsat_cnt = to_cnt = 0
    with ThreadPoolExecutor(max_workers=8) as ex:
        for _, st, _ in ex.map(lambda job: solve_subcase(job, tmpdir, timeout=60), jobs):
            if st == "SAT":
                sat_cnt += 1
            elif st == "UNSAT":
                unsat_cnt += 1
            else:
                to_cnt += 1
    dt = time.time() - t0
    assert sat_cnt >= 1, (
        f"Positive control FAILED for ({n}, {t}) witness subcase! "
        f"UNSAT={unsat_cnt}, TO={to_cnt}"
    )
    print(
        f"  (n={n:2d}, t={t:2d}) [kissat ]: SAT   | witness-subcase v1-branches={len(jobs):3d} "
        f"(SAT={sat_cnt}, UNSAT={unsat_cnt}, TO={to_cnt}) | {dt:.2f}s [branch_d4 positive control]",
        flush=True,
    )


def main() -> None:
    kv = subprocess.run([KISSAT, "--version"], capture_output=True, text=True).stdout.strip()
    cv = subprocess.run([CADICAL, "--version"], capture_output=True, text=True).stdout.strip()
    print(f"Solvers: Kissat {kv}, CaDiCaL {cv}\n", flush=True)

    print("=== 1. Witness Graph Verification (n = 15..25) ===", flush=True)
    for n in sorted(WITNESSES):
        info = verify_witness(n, WITNESSES[n])
        print(
            f"  n={info['n']:2d}: |T|={info['t']:2d}, |E|={info['edges']:2d}, "
            f"tri_degs={info['tri_deg_counts']} [EXACT VERIFIED]",
            flush=True,
        )

    t_total = time.time()
    with tempfile.TemporaryDirectory(prefix="a400028_") as tmpdir:
        print("\n=== 2. Regression Check on Known A400028 Terms (n = 3..14) ===", flush=True)
        for n, t_opt in sorted(KNOWN_A400028.items()):
            prove_instance(n, t_opt, "SAT", tmpdir)
            prove_instance(n, t_opt + 1, "UNSAT", tmpdir)

        print("\n=== 3. Positive-Control (False-UNSAT) Checks for branch_d4 + lex3 ===", flush=True)
        for n_pc in (19, 20, 22, 24):
            verify_positive_control_witness(n_pc, tmpdir)

        print("\n=== 4. Exact-Degree SAT Upper-Bound Certification (Kissat, 8 workers) ===", flush=True)
        prove_instance(15, 16, "UNSAT", tmpdir)
        prove_instance(16, 16, "UNSAT", tmpdir)
        prove_instance(17, 18, "UNSAT", tmpdir)
        prove_instance(18, 19, "UNSAT", tmpdir)
        prove_instance(18, 20, "UNSAT", tmpdir)
        prove_instance(19, 22, "UNSAT", tmpdir)
        prove_instance(19, 23, "UNSAT", tmpdir)
        prove_instance(20, 23, "UNSAT", tmpdir)
        prove_instance(20, 24, "UNSAT", tmpdir)
        prove_instance(21, 26, "UNSAT", tmpdir)
        prove_instance(21, 27, "UNSAT", tmpdir)
        prove_instance(21, 28, "UNSAT", tmpdir)
        prove_instance(22, 28, "UNSAT", tmpdir, branch_d4=True)
        prove_instance(22, 29, "UNSAT", tmpdir, branch_d4=True)
        prove_instance(23, 31, "UNSAT", tmpdir)
        prove_instance(23, 32, "UNSAT", tmpdir)
        prove_instance(24, 33, "UNSAT", tmpdir)
        prove_instance(24, 34, "UNSAT", tmpdir)
        prove_instance(25, 37, "UNSAT", tmpdir)
        prove_instance(25, 38, "UNSAT", tmpdir)

        print("\n=== 5. Independent Second-Solver Cross-Check (CaDiCaL, 8 workers) ===", flush=True)
        prove_instance(22, 28, "UNSAT", tmpdir, branch_d4=True, solver="cadical", label="cross-check")
        prove_instance(22, 29, "UNSAT", tmpdir, branch_d4=True, solver="cadical", label="cross-check")
        prove_instance(23, 31, "UNSAT", tmpdir, solver="cadical", label="cross-check")
        prove_instance(23, 32, "UNSAT", tmpdir, solver="cadical", label="cross-check")
        prove_instance(24, 33, "UNSAT", tmpdir, solver="cadical", label="cross-check")
        prove_instance(24, 34, "UNSAT", tmpdir, solver="cadical", label="cross-check")
        prove_instance(25, 37, "UNSAT", tmpdir, solver="cadical", label="cross-check")
        prove_instance(25, 38, "UNSAT", tmpdir, solver="cadical", label="cross-check")

    all_terms = [0, 0, 0] + [KNOWN_A400028[n] for n in range(3, 15)] + [len(WITNESSES[n]) for n in range(15, 26)]
    print(f"\nALL CHECKS PASSED in {time.time() - t_total:.2f}s!", flush=True)
    print("A400028 (n = 0..25):", flush=True)
    print(", ".join(map(str, all_terms)), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 9 and sys.argv[1] == "--worker":
        _run_worker(
            int(sys.argv[2]), int(sys.argv[3]), sys.argv[4],
            sys.argv[5] == "1", int(sys.argv[6]), int(sys.argv[7]), sys.argv[8],
        )
    else:
        main()
