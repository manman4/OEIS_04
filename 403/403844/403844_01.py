#!/usr/bin/env python3
"""
Unified pure-Python verifier for OEIS A403844 (Erdős Problem #712, r = 3, k = 5):

    a(n) = ex(n, K_5^(3)) = C(n, 3) - T(n, 5, 3),

where ex(n, K_5^(3)) is the maximum number of edges in a 3-uniform hypergraph on
n vertices with no K_5^(3), and T(n, 5, 3) is the complementary Turán number
(minimum number of 3-subsets of an n-set hitting every 5-subset).

What this standalone script proves and verifies (zero external dependencies):
  1. Explicit K_5^(3)-free constructions for ALL n = 1..17, directly checking
     all C(n, 5) 5-subsets:
       T(n, 5, 3) <= 0, 0, 0, 0, 1, 2, 5, 8, 12, 20, 29, 40, 52, 70, 89, 112, 136
       a(n)       >= 0, 0, 1, 4, 9, 18, 30, 48, 72, 100, 136, 180, 234, 294, 366, 448, 544
  2. Complete self-contained lower-bound proofs for ALL n = 1..13:
       - n = 1..5: trivial
       - n = 6: Katona-Nemetz-Simonovits (KNS) averaging from T(5) = 1
       - n = 7: exhaustive bitmask proof over all C(34, 3) = 5,984 completions
       - n = 8, 9: KNS averaging from T(7) = 5 -> T(8) = 8 -> T(9) = 12
       - n = 10, 11, 12: lossless exhaustive classification & link-cover extension
         proving T(10) = 20, T(11) = 29, T(12) = 40
       - n = 13: KNS averaging from T(12) = 40 -> T(13) = 52
  3. Provenance & KNS verification for n = 14..17:
       - Upper bounds T(n, 5, 3) <= 70, 89, 112, 136 (a(n) >= 294, 366, 448, 544)
         are directly verified in Step 1.
       - Lower bounds T(14) >= 70, T(15) >= 89, T(16) >= 112 are taken from
         Klas Markström's exhaustive covering-design archive (cited in
         Bluskov, de Heer, and Sidorenko, J. Graph Theory 104(3), 2023, 451-460).
       - T(17) >= 136 follows directly by KNS averaging from T(16) = 112:
         ceil(17 / 14 * 112) = 136, matching the verified construction.
"""

from itertools import combinations
import math
import time


# ---------------------------------------------------------------------------
# Part 1: Explicit K_5^(3)-free constructions (via complementary Turán systems)
# ---------------------------------------------------------------------------

def rook_adj_9():
    adj = [[0] * 9 for _ in range(9)]
    for i in range(9):
        for j in range(9):
            if i != j and (i // 3 == j // 3 or i % 3 == j % 3):
                adj[i][j] = 1
    return adj


def build_two_part_turan(n):
    """Split n into floor(n/2) and ceil(n/2); take all triples inside each part."""
    a = n // 2
    return list(combinations(range(a), 3)) + list(combinations(range(a, n), 3))


def build_rook_blowup(weights, internal_color):
    """Blowup of the 3x3 rook's graph K_3 □ K_3 (which is induced-C_5-free, so its
    monochromatic triangles hit every 5-subset)."""
    adj9 = rook_adj_9()
    n = sum(weights)
    part = [idx for idx, w in enumerate(weights) for _ in range(w)]
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            c = internal_color[part[i]] if part[i] == part[j] else adj9[part[i]][part[j]]
            adj[i][j] = adj[j][i] = c
    return [
        (a, b, c)
        for a, b, c in combinations(range(n), 3)
        if adj[a][b] == adj[a][c] == adj[b][c]
    ]


def build_pg23():
    """The 52 collinear triples of the projective plane PG(2, 3) on 13 points."""
    pts = []
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                v = (x, y, z)
                for c in v:
                    if c != 0:
                        inv = 1 if c == 1 else 2
                        v = tuple((a * inv) % 3 for a in v)
                        break
                if v not in pts:
                    pts.append(v)
    if len(pts) != 13:
        raise AssertionError(f"Expected 13 points in PG(2, 3), got {len(pts)}")
    tris = []
    for i, j, k in combinations(range(13), 3):
        a, b, c = pts[i], pts[j], pts[k]
        det = (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        ) % 3
        if det == 0:
            tris.append((i, j, k))
    return tris


def verify_turan_system(n, tris):
    """Directly verify that every 5-subset of range(n) contains at least one triple in tris."""
    tset = set(tris)
    if len(tset) != len(tris):
        raise AssertionError("Duplicate triples")
    for t in tris:
        if not (len(t) == 3 and 0 <= t[0] < t[1] < t[2] < n):
            raise AssertionError(f"Invalid triple {t} for n={n}")
    checked = 0
    for S in combinations(range(n), 5):
        a, b, c, d, e = S
        if not (
            (a, b, c) in tset
            or (a, b, d) in tset
            or (a, b, e) in tset
            or (a, c, d) in tset
            or (a, c, e) in tset
            or (a, d, e) in tset
            or (b, c, d) in tset
            or (b, c, e) in tset
            or (b, d, e) in tset
            or (c, d, e) in tset
        ):
            raise AssertionError(f"Uncovered 5-subset {S} for n={n}")
        checked += 1
    if checked != math.comb(n, 5):
        raise AssertionError(f"Checked {checked} 5-subsets, expected {math.comb(n, 5)}")
    return len(tris), math.comb(n, 3) - len(tris), checked


def kns_lower_bound(n, prev_T):
    """Katona-Nemetz-Simonovits averaging bound: T(n, 5, 3) >= ceil(n / (n - 3) * T(n - 1, 5, 3))."""
    num = n * prev_T
    den = n - 3
    return (num + den - 1) // den


# ---------------------------------------------------------------------------
# Part 2: Exact canonical labeling & bitmask link-cover solver (n = 7..12)
# ---------------------------------------------------------------------------

def popcount(x):
    return x.bit_count()


def prove_T7_ge_5():
    """Exhaustive bitmask proof that no 4 triples on 7 vertices hit all 21 5-subsets."""
    triples7 = list(combinations(range(7), 3))
    pairs7 = list(combinations(range(7), 2))
    pair_idx = {p: i for i, p in enumerate(pairs7)}
    ALL21 = (1 << 21) - 1
    masks = []
    for t in triples7:
        comp = [v for v in range(7) if v not in t]
        m = 0
        for p in combinations(comp, 2):
            m |= 1 << pair_idx[p]
        masks.append(m)
    # By vertex symmetry, fix the first triple to (0, 1, 2) = triples7[0].
    m0 = masks[0]
    checked = 0
    for i in range(1, len(triples7)):
        m1 = m0 | masks[i]
        for j in range(i + 1, len(triples7)):
            m2 = m1 | masks[j]
            for k in range(j + 1, len(triples7)):
                checked += 1
                if (m2 | masks[k]) == ALL21:
                    raise AssertionError("Found a 4-triple Turan system for n=7!")
    if checked != math.comb(34, 3):
        raise AssertionError(f"Checked {checked} cases for n=7, expected {math.comb(34, 3)}")
    return checked


def refine_partition(n, adj_triples, colors):
    """Exact Weisfeiler-Lehman-style refinement on a 3-uniform hypergraph."""
    while True:
        new_sigs = []
        for v in range(n):
            pairs = []
            for u, w in adj_triples[v]:
                cu, cw = colors[u], colors[w]
                if cu <= cw:
                    pairs.append((cu, cw))
                else:
                    pairs.append((cw, cu))
            pairs.sort()
            new_sigs.append((colors[v], tuple(pairs)))
        uniq = sorted(set(new_sigs))
        if len(uniq) == max(colors) + 1:
            return colors, uniq
        cmap = {s: i for i, s in enumerate(uniq)}
        colors = [cmap[s] for s in new_sigs]


def canonical(n, triples):
    """Exact canonical form of a 3-uniform hypergraph via individualization-refinement."""
    adj_triples = [[] for _ in range(n)]
    for a, b, c in triples:
        adj_triples[a].append((b, c))
        adj_triples[b].append((a, c))
        adj_triples[c].append((a, b))

    init_colors = [0] * n
    best = None

    def search(colors):
        nonlocal best
        colors, uniq = refine_partition(n, adj_triples, colors)
        num_classes = len(uniq)
        if num_classes == n:
            mapped = tuple(
                sorted(
                    tuple(sorted((colors[a], colors[b], colors[c])))
                    for a, b, c in triples
                )
            )
            if best is None or mapped < best:
                best = mapped
            return
        buckets = [[] for _ in range(num_classes)]
        for v, c in enumerate(colors):
            buckets[c].append(v)
        target_c = -1
        for c in range(num_classes):
            if len(buckets[c]) > 1:
                target_c = c
                break
        for v in buckets[target_c]:
            nc = [
                (col + 1 if col > target_c else (target_c if u == v else (target_c + 1 if col == target_c else col)))
                for u, col in enumerate(colors)
            ]
            search(nc)

    search(init_colors)
    return best


def find_link_covers(n, uncov4, k_edges, max_deg, find_all=True):
    """Exact bitmask branch-and-bound to find all (or any) sets of k_edges edges on range(n)
    that cover every 4-subset in uncov4 while respecting deg_L(v) <= max_deg[v]."""
    m = len(uncov4)
    if sum(max_deg) < 2 * k_edges:
        return []
    all_edges = [
        (u, v) for u, v in combinations(range(n), 2) if max_deg[u] > 0 and max_deg[v] > 0
    ]
    edge_masks = []
    for u, v in all_edges:
        mask = 0
        for idx, S in enumerate(uncov4):
            if u in S and v in S:
                mask |= 1 << idx
        edge_masks.append(mask)

    cover_edges = [[] for _ in range(m)]
    for ei, mask in enumerate(edge_masks):
        mm = mask
        while mm:
            lsb = mm & -mm
            idx = lsb.bit_length() - 1
            cover_edges[idx].append(ei)
            mm ^= lsb

    full_mask = (1 << m) - 1
    deg = [0] * n
    chosen = []
    results = []
    num_edges = len(all_edges)
    max_per_edge = (n - 2) * (n - 3) // 2

    def dfs(covered, rem_k, forbidden, free_start):
        if covered == full_mask:
            if rem_k == 0:
                results.append(tuple(sorted(all_edges[ei] for ei in chosen)))
                return True
            for ei in range(free_start, num_edges):
                if (forbidden >> ei) & 1:
                    continue
                u, v = all_edges[ei]
                if deg[u] < max_deg[u] and deg[v] < max_deg[v]:
                    deg[u] += 1
                    deg[v] += 1
                    chosen.append(ei)
                    found = dfs(covered, rem_k - 1, forbidden | (1 << ei), ei + 1)
                    chosen.pop()
                    deg[u] -= 1
                    deg[v] -= 1
                    if found and not find_all:
                        return True
            return False

        if rem_k == 0:
            return False

        uncov = full_mask ^ covered
        if popcount(uncov) > rem_k * max_per_edge:
            return False

        best_cands = None
        best_len = 10**9
        mm = uncov
        while mm:
            lsb = mm & -mm
            idx = lsb.bit_length() - 1
            mm ^= lsb
            cands = []
            for ei in cover_edges[idx]:
                if (forbidden >> ei) & 1:
                    continue
                u, v = all_edges[ei]
                if deg[u] < max_deg[u] and deg[v] < max_deg[v]:
                    cands.append(ei)
            clen = len(cands)
            if clen == 0:
                return False
            if clen < best_len:
                best_len = clen
                best_cands = cands
                if clen == 1:
                    break

        any_found = False
        cur_forb = forbidden
        for ei in best_cands:
            u, v = all_edges[ei]
            deg[u] += 1
            deg[v] += 1
            chosen.append(ei)
            cur_forb |= 1 << ei
            if dfs(covered | edge_masks[ei], rem_k - 1, cur_forb, 0):
                any_found = True
                if not find_all:
                    chosen.pop()
                    deg[u] -= 1
                    deg[v] -= 1
                    return True
            chosen.pop()
            deg[u] -= 1
            deg[v] -= 1
        return any_found

    dfs(0, k_edges, 0, 0)
    return results


def get_uncov4_and_deg(n, triples):
    tset = set(triples)
    uncov4 = [S for S in combinations(range(n), 4) if not any(t in tset for t in combinations(S, 3))]
    d = [0] * n
    for a, b, c in triples:
        d[a] += 1
        d[b] += 1
        d[c] += 1
    return uncov4, d


def prove_T10_T11_T12_T13(t0):
    """Unified lossless classification & extension proof of:
      T(10, 5, 3) = 20, T(11, 5, 3) = 29, T(12, 5, 3) = 40, and T(13, 5, 3) = 52.
    """
    # Classify all non-iso (7,5,3)-systems of size 5 with max deg <= 4
    triples7 = list(combinations(range(7), 3))
    pairs7 = list(combinations(range(7), 2))
    pair_idx = {pr: i for i, pr in enumerate(pairs7)}
    ALL21 = (1 << 21) - 1
    masks7 = []
    for t in triples7:
        comp = [v for v in range(7) if v not in t]
        m = 0
        for pr in combinations(comp, 2):
            m |= 1 << pair_idx[pr]
        masks7.append(m)

    h7_deg4 = set()
    deg = [1, 1, 1, 0, 0, 0, 0]

    def dfs7(start, count, covered, chosen):
        if count == 5:
            if covered == ALL21:
                h7_deg4.add(canonical(7, chosen))
            return
        rem = 5 - count
        if popcount(ALL21 ^ covered) > 6 * rem:
            return
        for i in range(start, len(triples7) - rem + 1):
            a, b, c = triples7[i]
            if deg[a] == 4 or deg[b] == 4 or deg[c] == 4:
                continue
            deg[a] += 1
            deg[b] += 1
            deg[c] += 1
            chosen.append(triples7[i])
            dfs7(i + 1, count + 1, covered | masks7[i], chosen)
            chosen.pop()
            deg[a] -= 1
            deg[b] -= 1
            deg[c] -= 1

    dfs7(1, 1, masks7[0], [triples7[0]])
    print(f"  [class] (7,5,3) size 5 (max deg <= 4): {len(h7_deg4)} non-iso [{time.time()-t0:.2f}s]", flush=True)

    # Classify (8,5,3) size 8 (3-regular) and size 9 (Delta = 4)
    h8_8, h8_9 = set(), set()
    for h7 in h7_deg4:
        uncov4, d7 = get_uncov4_and_deg(7, h7)
        if max(d7) <= 3:
            for L in find_link_covers(7, uncov4, 3, [3 - d7[u] for u in range(7)], find_all=True):
                h8_8.add(canonical(8, list(h7) + [(u, v, 7) for u, v in L]))
        for L in find_link_covers(7, uncov4, 4, [4 - d7[u] for u in range(7)], find_all=True):
            h8_9.add(canonical(8, list(h7) + [(u, v, 7) for u, v in L]))
    print(
        f"  [class] (8,5,3) size 8: {len(h8_8)}, size 9: {len(h8_9)} [{time.time()-t0:.2f}s]",
        flush=True,
    )

    # Classify (9,5,3) size 12 (4-regular), size 13 (Delta = 5), size 14 (Delta in {5, 6})
    h9_12, h9_13, h9_14 = set(), set(), set()
    for h8 in h8_8:
        uncov4, _ = get_uncov4_and_deg(8, h8)
        for L in find_link_covers(8, uncov4, 4, [1] * 8, find_all=True):
            h9_12.add(canonical(9, list(h8) + [(u, v, 8) for u, v in L]))
        for L in find_link_covers(8, uncov4, 5, [2] * 8, find_all=True):
            h9_13.add(canonical(9, list(h8) + [(u, v, 8) for u, v in L]))
        for L in find_link_covers(8, uncov4, 6, [3] * 8, find_all=True):
            h9_14.add(canonical(9, list(h8) + [(u, v, 8) for u, v in L]))
    for h8 in h8_9:
        uncov4, d8 = get_uncov4_and_deg(8, h8)
        for L in find_link_covers(8, uncov4, 5, [5 - d8[u] for u in range(8)], find_all=True):
            h9_14.add(canonical(9, list(h8) + [(u, v, 8) for u, v in L]))
    print(
        f"  [class] (9,5,3) size 12: {len(h9_12)}, size 13: {len(h9_13)}, size 14: {len(h9_14)} [{time.time()-t0:.2f}s]",
        flush=True,
    )

    # --- Prove T(10, 5, 3) = 20 ---
    # Any (10,5,3)-system of size 19 has d(v) <= 19 - T(9) = 7 and sum d = 57 > 50,
    # so Delta in {7, 6}:
    #   Delta = 7 -> delete deg-7 vertex -> size-12 H_9 + 7-edge link (max deg <= 3)
    #   Delta = 6 -> delete deg-6 vertex -> size-13 H_9 + 6-edge link (d_L(u) <= 6 - d_{H_9}(u))
    found_10 = 0
    for h9 in h9_12:
        uncov4, _ = get_uncov4_and_deg(9, h9)
        if find_link_covers(9, uncov4, 7, [3] * 9, find_all=False):
            found_10 += 1
    for h9 in h9_13:
        uncov4, d9 = get_uncov4_and_deg(9, h9)
        if find_link_covers(9, uncov4, 6, [6 - d9[u] for u in range(9)], find_all=False):
            found_10 += 1
    if found_10 != 0:
        raise AssertionError("Found a (10,5,3)-system of size 19!")
    print(f"  n=10: 0 extensions to size 19 => PROVED T(10,5,3) = 20, ex = 100 [{time.time()-t0:.2f}s]", flush=True)

    # Classify ALL non-iso (10,5,3) size 20 (Delta in {8, 7, 6})
    h10_20 = set()
    for h9 in h9_12:
        uncov4, _ = get_uncov4_and_deg(9, h9)
        for L in find_link_covers(9, uncov4, 8, [4] * 9, find_all=True):
            h10_20.add(canonical(10, list(h9) + [(u, v, 9) for u, v in L]))
    for h9 in h9_13:
        uncov4, d9 = get_uncov4_and_deg(9, h9)
        for L in find_link_covers(9, uncov4, 7, [7 - d9[u] for u in range(9)], find_all=True):
            h10_20.add(canonical(10, list(h9) + [(u, v, 9) for u, v in L]))
    for h9 in h9_14:
        uncov4, d9 = get_uncov4_and_deg(9, h9)
        for L in find_link_covers(9, uncov4, 6, [6 - d9[u] for u in range(9)], find_all=True):
            h10_20.add(canonical(10, list(h9) + [(u, v, 9) for u, v in L]))
    print(f"  [class] (10,5,3) size 20: {len(h10_20)} non-iso [{time.time()-t0:.2f}s]", flush=True)

    # --- Prove T(11, 5, 3) = 29 ---
    # Any (11,5,3)-system of size 28 has d(v) <= 28 - T(10) = 8 and sum d = 84 > 77,
    # so Delta = 8 -> delete deg-8 vertex -> size-20 H_10 + 8-edge link (d_L(u) <= 8 - d_{H_10}(u)).
    found_11 = 0
    for h10 in h10_20:
        uncov4, d10 = get_uncov4_and_deg(10, h10)
        if find_link_covers(10, uncov4, 8, [8 - d10[u] for u in range(10)], find_all=False):
            found_11 += 1
    if found_11 != 0:
        raise AssertionError("Found an (11,5,3)-system of size 28!")
    print(f"  n=11: 0 extensions to size 28 => PROVED T(11,5,3) = 29, ex = 136 [{time.time()-t0:.2f}s]", flush=True)

    # Classify ALL non-iso (10,5,3) size 21 with max deg <= 8 (Delta in {8, 7})
    h10_21 = set()
    for h9 in h9_13:
        uncov4, d9 = get_uncov4_and_deg(9, h9)
        for L in find_link_covers(9, uncov4, 8, [8 - d9[u] for u in range(9)], find_all=True):
            h10_21.add(canonical(10, list(h9) + [(u, v, 9) for u, v in L]))
    for h9 in h9_14:
        uncov4, d9 = get_uncov4_and_deg(9, h9)
        for L in find_link_covers(9, uncov4, 7, [7 - d9[u] for u in range(9)], find_all=True):
            h10_21.add(canonical(10, list(h9) + [(u, v, 9) for u, v in L]))
    print(f"  [class] (10,5,3) size 21 (max deg <= 8): {len(h10_21)} non-iso [{time.time()-t0:.2f}s]", flush=True)

    # Classify ALL non-iso (11,5,3) size 29 (Delta in {9, 8})
    h11_29 = set()
    for h10 in h10_20:
        uncov4, d10 = get_uncov4_and_deg(10, h10)
        for L in find_link_covers(10, uncov4, 9, [9 - d10[u] for u in range(10)], find_all=True):
            h11_29.add(canonical(11, list(h10) + [(u, v, 10) for u, v in L]))
    for h10 in h10_21:
        uncov4, d10 = get_uncov4_and_deg(10, h10)
        for L in find_link_covers(10, uncov4, 8, [8 - d10[u] for u in range(10)], find_all=True):
            h11_29.add(canonical(11, list(h10) + [(u, v, 10) for u, v in L]))
    print(f"  [class] (11,5,3) size 29: {len(h11_29)} non-iso [{time.time()-t0:.2f}s]", flush=True)

    # --- Prove T(12, 5, 3) = 40 ---
    # Any (12,5,3)-system of size 39 has d(v) <= 39 - T(11) = 10 and sum d = 117 > 108,
    # so Delta = 10 -> delete deg-10 vertex -> size-29 H_11 + 10-edge link (d_L(u) <= 10 - d_{H_11}(u)).
    found_12 = 0
    for h11 in h11_29:
        uncov4, d11 = get_uncov4_and_deg(11, h11)
        if find_link_covers(11, uncov4, 10, [10 - d11[u] for u in range(11)], find_all=False):
            found_12 += 1
    if found_12 != 0:
        raise AssertionError("Found a (12,5,3)-system of size 39!")
    print(f"  n=12: 0 extensions to size 39 => PROVED T(12,5,3) = 40, ex = 180 [{time.time()-t0:.2f}s]", flush=True)

    # --- Prove T(13, 5, 3) = 52 by KNS ---
    lb13 = kns_lower_bound(13, 40)
    if lb13 != 52:
        raise AssertionError(f"Expected KNS lower bound 52 for n=13, got {lb13}")
    print(f"  n=13: KNS ceil(13/10 * 40) = {lb13} == PG(2,3) => PROVED T(13,5,3) = 52, ex = 234 [{time.time()-t0:.2f}s]", flush=True)

    return {10: 20, 11: 29, 12: 40, 13: 52}


def main():
    t0 = time.time()

    constructions = [
        (1, "empty", []),
        (2, "empty", []),
        (3, "empty", []),
        (4, "empty", []),
        (5, "single triple", [(0, 1, 2)]),
        (6, "Turán 2-part (3+3)", build_two_part_turan(6)),
        (7, "Turán 2-part (3+4)", build_two_part_turan(7)),
        (8, "Turán 2-part (4+4)", build_two_part_turan(8)),
        (9, "K_3 □ K_3 (rook)", build_rook_blowup([1] * 9, [0] * 9)),
        (10, "Turán 2-part (5+5)", build_two_part_turan(10)),
        (11, "rook blowup (2,2,1^7)", build_rook_blowup([2, 2, 1, 1, 1, 1, 1, 1, 1], [0] * 9)),
        (12, "Turán 2-part (6+6)", build_two_part_turan(12)),
        (13, "PG(2,3) collinear", build_pg23()),
        (14, "Turán 2-part (7+7)", build_two_part_turan(14)),
        (15, "rook blowup (2^6,1^3)", build_rook_blowup([2, 2, 2, 2, 2, 2, 1, 1, 1], [0] * 9)),
        (16, "Turán 2-part (8+8)", build_two_part_turan(16)),
        (17, "rook blowup (2^8,1)", build_rook_blowup([2, 2, 2, 2, 2, 2, 2, 2, 1], [0, 0, 1, 0, 0, 1, 1, 1, 0])),
    ]

    print("=== 1. Explicit Constructions Verified (All C(n,5) 5-subsets checked, n = 1..17) ===")
    T_upper = {}
    ex_lower = {}
    for n, label, tris in constructions:
        t_sz, ex_val, k5s = verify_turan_system(n, tris)
        T_upper[n] = t_sz
        ex_lower[n] = ex_val
        print(
            f"  n={n:2d}: T(n,5,3) <= {t_sz:3d}, ex(n,K_5^(3)) >= {ex_val:3d} "
            f"(checked all {k5s:4d} 5-sets) [{label}]"
        )

    print("\n=== 2. Self-Contained Exact Lower-Bound Proofs (n = 1..13) ===")
    T_exact = {1: 0, 2: 0, 3: 0, 4: 0, 5: 1}
    print("  n= 1..5: trivial => T = 0, 0, 0, 0, 1; ex = 0, 0, 1, 4, 9")

    lb6 = kns_lower_bound(6, T_exact[5])
    if lb6 != T_upper[6]:
        raise AssertionError(f"Mismatch for n=6: lb={lb6}, ub={T_upper[6]}")
    T_exact[6] = lb6
    print(f"  n= 6: KNS ceil(6/3 * 1) = {lb6} == upper bound => PROVED T(6,5,3) = {lb6}, ex = {ex_lower[6]}")

    checked7 = prove_T7_ge_5()
    if T_upper[7] != 5:
        raise AssertionError(f"Mismatch for n=7: ub={T_upper[7]}")
    T_exact[7] = 5
    print(f"  n= 7: exhaustive bitmask ({checked7} cases) => PROVED T(7,5,3) = 5, ex = {ex_lower[7]}")

    for n in (8, 9):
        lb = kns_lower_bound(n, T_exact[n - 1])
        if lb != T_upper[n]:
            raise AssertionError(f"Mismatch for n={n}: lb={lb}, ub={T_upper[n]}")
        T_exact[n] = lb
        print(
            f"  n={n:2d}: KNS ceil({n}/{n-3} * {T_exact[n-1]}) = {lb} == upper bound "
            f"=> PROVED T({n},5,3) = {lb}, ex = {ex_lower[n]}"
        )

    proved_10_13 = prove_T10_T11_T12_T13(t0)
    for n, val in proved_10_13.items():
        if val != T_upper[n]:
            raise AssertionError(f"Mismatch for n={n}: proved={val}, ub={T_upper[n]}")
        T_exact[n] = val

    print("\n=== 3. Literature Lower Bounds & KNS Deduction (n = 14..17) ===")
    # Lower bounds for n=14..16 are from Klas Markström's exhaustive covering-design
    # archive (cited in Bluskov, de Heer, and Sidorenko, J. Graph Theory 104(3), 2023).
    # Upper bounds for n=14..17 are verified directly in Section 1 above.
    lit_T = {14: 70, 15: 89, 16: 112}
    for n in (14, 15, 16):
        prev = T_exact[n - 1] if n == 14 else lit_T[n - 1]
        kns = kns_lower_bound(n, prev)
        if lit_T[n] != T_upper[n]:
            raise AssertionError(f"Mismatch for n={n}: lit={lit_T[n]}, ub={T_upper[n]}")
        T_exact[n] = lit_T[n]
        print(
            f"  n={n:2d}: KNS >= {kns:3d}; Markström archive T = {lit_T[n]:3d} == verified construction "
            f"=> ex = {ex_lower[n]:3d}"
        )

    lb17 = kns_lower_bound(17, T_exact[16])
    if not (lb17 == T_upper[17] == 136):
        raise AssertionError(f"Mismatch for n=17: lb={lb17}, ub={T_upper[17]}")
    T_exact[17] = lb17
    print(
        f"  n=17: KNS ceil(17/14 * 112) = {lb17} == verified construction "
        f"=> PROVED from T(16)=112: T(17,5,3) = 136, ex = {ex_lower[17]}"
    )

    ex_seq = [math.comb(n, 3) - T_exact[n] for n in range(1, 18)]
    T_seq = [T_exact[n] for n in range(5, 18)]

    print(f"\n=== Summary (elapsed: {time.time() - t0:.2f}s) ===")
    print("A403844 / ex(n, K_5^(3)) for n = 1..17:")
    print("  " + ", ".join(str(x) for x in ex_seq))
    print("T(n, 5, 3) for n = 5..17:")
    print("  " + ", ".join(str(x) for x in T_seq))


if __name__ == "__main__":
    main()
