"""A401266. Minimum independence number of a partial Steiner triple system.

Run python3 -B 401266_01.py [--cross-check] with Python 3.10+, Clang and
64-bit nauty. Keep 401266_01.cpp next to this file. Set NAUTY_PREFIX to the
installation prefix if needed. CHECK_CXX selects the C++17 compiler.

The lower bounds at 1, 2, 3, 5, 11, 16, 20 and 26 are mathematical inputs.
For 23, the proof reduces a hypothetical system of independence number <= 8
to eight finite checks. Only after all pass is the lower bound 9 used.
Counts check the enumeration. They do not replace any search.
The final line on stdout gives f(1)..f(27). Progress goes to stderr.
"""
import argparse
import itertools as it
import os
import subprocess
import sys
import tempfile
from collections import Counter
from contextlib import ExitStack, redirect_stdout
from functools import cache, lru_cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent


def log(*args):
    print(*args, file=sys.stderr, flush=True)


def require(condition, message="invalid restriction or independent set"):
    if not condition:
        raise ValueError(message)


# Check 2. Independently pair the least available point in each survivor.
def matchings(n, size, blocks):
    # Enumerate the independent sets directly, using subsets of vertex labels.
    vertices = range(n)
    sets = [set(s) for s in combinations(vertices, size)
            if not any(t.issubset(s) for t in blocks)]
    pairs = [(x, y) for x, y in combinations(vertices, 2)
             if not any(x in t and y in t for t in blocks)]
    hit = {(x, y): sum(1 << i for i, s in enumerate(sets) if x in s and y in s)
           for x, y in pairs}
    target = (1 << len(sets)) - 1

    @lru_cache(None)
    def possible(free):
        mask = 0
        for e in combinations(free, 2):
            mask |= hit.get(e, 0)
        return mask

    def visit(free, covered, row):
        if not free:
            if covered == target:
                yield row
            return
        if (covered | possible(free)) != target:
            return
        x, *tail = free
        yield from visit(tuple(tail), covered, row)
        for y in tail:
            if (x, y) in hit:
                yield from visit(tuple(z for z in tail if z != y),
                                 covered | hit[x, y], row | {(x, y)})

    result = list(visit(tuple(vertices), 0, frozenset()))
    possible.cache_clear()
    return result


def clique_size(rows):
    # Compatibility means disjoint as sets of pairs. Endpoints may coincide.
    neighbors = [sum(1 << j for j, r in enumerate(rows[:i]) if s.isdisjoint(r))
                 for i, s in enumerate(rows)]

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        return max(best(mask ^ (1 << i)), 1 + best(mask & neighbors[i]))

    return best((1 << len(rows)) - 1)


def small_check():
    triples = list(combinations(range(5), 3))
    pairs = list(combinations(range(5), 2))
    total = 0
    for mask in range(1 << len(triples)):
        h = [set(t) for i, t in enumerate(triples) if (mask >> i) & 1]
        if any(len(t & u) > 1 for t, u in combinations(h, 2)):
            continue
        total += 1
        expect = set()
        for k in range(3):
            for row in combinations(pairs, k):
                if len({v for e in row for v in e}) != 2*k:
                    continue
                if any(set(e) <= t for t in h for e in row):
                    continue
                if all(any(t.issubset(s) for t in h) or any(set(e).issubset(s) for e in row)
                       for s in combinations(range(5), 4)):
                    expect.add(frozenset(row))
        actual = matchings(5, 4, h)
        require(len(actual) == len(expect) and set(actual) == expect, "small mismatch")
    require(total == 26, "wrong number of small systems")
    require(clique_size([frozenset({(0, i)}) for i in range(1, 7)]) == 6, "shared endpoint")
    require(clique_size([frozenset({(0, 1), (2, i)}) for i in range(3, 9)]) == 1, "shared edge")
    print(f"small: {total} labeled systems")


def verify_tails(path):
    lines = path.read_text().splitlines()
    require(len(lines) == 2, "expected two records")
    records = set()
    for i, line in enumerate(lines, 1):
        codes = [int(x) for x in line.split()]
        require(len(codes) == 28 and all(0 < t < 2**17 and t.bit_count() == 3
                                       for t in codes), "bad triples")
        records.add(tuple(sorted(codes)))
        h = [{v for v in range(17) if (t >> v) & 1} for t in codes]
        require(all(len(t & u) <= 1 for t, u in combinations(h, 2)), "repeated pair")
        require(max(sum(x in t for t in h) for x in range(17)) == 8, "degree")
        require(all(any(t.issubset(s) for t in h) for s in combinations(range(17), 9)),
              "independent nine-set")
        rows = matchings(17, 8, h)
        size = clique_size(rows)
        print(f"28: case={i} all_matchings={len(rows)} maximum={size}")
        require(len(rows) == len(set(rows)) == 31 and size == 5, "tail mismatch")
    require(len(records) == 2, "duplicate records")


# Check 5. Independently reconstruct the complete list of 16-point cores.
def subsets(n, k):
    return [sum(1 << i for i in part) for part in combinations(range(n), k)]


def read(path):
    with Path(path).open() as handle:
        for line in handle:
            n, *h = map(int, line.split())
            require(n in (10, 11, 16), "order")
            require(all(0 < t < 1 << n and t.bit_count() == 3 for t in h), "triple")
            require(all((u & v).bit_count() <= 1 for u, v in combinations(h, 2)), "pair")
            yield n, tuple(h)


def cores(h):
    # On X + {a,b}, a new point forbids three pairs. Compute the sets
    # missed by these pairs as bit vectors over all independent 7- and 8-sets.
    a, b = 1 << 14, 1 << 15
    points = [1 << i for i in range(11)]
    pairs = [u | v for u, v in combinations(points, 2)
             if all((u | v) & t != (u | v) for t in h)]
    avoid = {p: 0 for p in pairs + [z | u for z in (a, b) for u in points]}
    eights = 0
    bit = 1
    for k in (5, 6):
        for x in subsets(11, k):
            if any(t & x == t for t in h):
                continue
            for extra in ((a | b,) if k == 5 else (a, b, a | b)):
                s = x | extra
                if s.bit_count() == 8:
                    eights |= bit
                for p in avoid:
                    if p & s != p:
                        avoid[p] |= bit
                bit <<= 1

    rows = []
    for p in pairs:
        for u in points:
            if p & u:
                continue
            for v in points:
                if v & (p | u):
                    continue
                missed = avoid[p] & avoid[a | u] & avoid[b | v]
                if not missed & eights:
                    rows.append((p, a | u, b | v, missed))
    # Form triangles in the compatibility graph, fixing the relabeling only
    # at output. Each two-row test checks all independent seven-sets.
    rows.sort()
    adj = [set() for _ in rows]
    for j, y in enumerate(rows):
        for i, x in enumerate(rows[:j]):
            if x[3] & y[3] or any(x[r] == y[r] for r in range(3)):
                continue
            adj[i].add(j)
    for i, x in enumerate(rows):
        if (x[1] ^ a) > (x[2] ^ b):
            continue
        for j in adj[i]:
            for k in adj[i] & adj[j]:
                f = list(h) + [7 << 11]
                for d, row in enumerate((x, rows[j], rows[k]), 11):
                    f.extend((1 << d) | p for p in row[:3])
                yield tuple(f)


def verify_split(sides_path, cores_path):
    counts = Counter()
    expected = set()
    seen = set()
    for n, h in read(sides_path):
        require((n, h) not in seen, "duplicate side")
        seen.add((n, h))
        counts[n, len(h)] += 1
        for k, bound in ([(6, 3), (7, 5), (8, 6)] if n == 10 else [(7, 6), (8, 7)]):
            for s in subsets(n, k):
                size = sum(t & s == t for t in h)
                require(size <= bound and (k != 7 or size), "subset bound")
        if n == 11 and len(h) == 12:
            expected.update(cores(h))
    require(counts == {(10, 6): 1, (10, 7): 6, (10, 8): 72,
                       (11, 10): 1, (11, 11): 113, (11, 12): 1558}, "side counts")
    actual = []
    for n, h in read(cores_path):
        require(n == 16 and len(h) == 22, "core size")
        actual.append(h)
    require(len(actual) == len(expected) == 11693 and set(actual) == expected, "core list")
    print("Python: all 11693 cores agree")


def generate_ten(sides_path):
    """Check 6. Split (10,8). Points 0..9 are Y, 10..12 are D, and 13,14 are a,b."""
    Y = tuple(1 << i for i in range(10))
    D = (1024, 2048, 4096)
    A, B = 8192, 16384
    X_TRIPLES = (7, 56, 328, 400, 608, 648, 1104, 1184, 1282, 1540)
    F = ((3, 10), (4, 9), (5, 8), (6, 7), (8, 9))

    def generate(t):
        # Bits of 'miss' index independent 7- and 8-sets in Y + {a,b}.
        pairs_y = [p for p in map(sum, it.combinations(Y, 2)) if all(h & p != p for h in t)]
        miss = {p: 0 for p in pairs_y + [z | j for z in (A, B) for j in Y]}
        bit = 1
        eights = 0
        for n in (7, 8):
            for v in it.combinations(Y + (A, B), n):
                s = sum(v)
                if any(s & h == h for h in t):
                    continue
                if n == 8:
                    eights |= bit
                for p in miss:
                    if s & p != p:
                        miss[p] |= bit
                bit *= 2

        def rows(extra, special):
            # extra = d_X(x)-1. A special vertex in D misses b.
            for pairs in it.combinations(pairs_y, extra + special):
                if len(pairs) == 2 and pairs[0] & pairs[1]:
                    continue
                avail = [j for j in Y if not j & sum(pairs)]
                for nbr in it.permutations(avail, 2 - special):
                    edges = tuple(i | j for i, j in zip(nbr, (A, B))) + pairs
                    uncovered = bit - 1
                    for e in edges:
                        uncovered &= miss[e]
                    if not uncovered & eights:
                        yield uncovered, edges

        opts = {(i, s): list(rows(i, s)) for i in range(2) for s in range(2)}
        for mode in range(3):
            for u, p in opts[0, mode == 1]:
                for v, q in opts[1, mode == 2]:
                    if u & v or set(p) & set(q):
                        continue
                    for w, r in opts[1, 0]:
                        # Swap D[1], D[2] by an automorphism of X when neither is special.
                        if mode != 2 and q[0] >= r[0]:
                            continue
                        if w & (u | v) or set(r) & (set(p) | set(q)):
                            continue
                        links = [d | e for d, part in zip(D, (p, q, r)) for e in part]
                        yield mode, tuple(sorted((*t, sum(D), *links)))

    @lru_cache(None)
    def assignments(mode, profile):
        # Independent count by permutations, including the possible positions of c,d.
        labels = tuple(y for y, k in enumerate(profile) for _ in range(k))

        def count(edges):
            if len(edges) != len(labels):
                raise ValueError("wrong number of labels")
            return sum(
                all(u != v or not set(e) & set(f)
                    for i, (u, e) in enumerate(zip(p, edges))
                    for v, f in zip(p[:i], edges[:i]))
                for p in set(it.permutations(labels))
            )

        if mode:
            return (8 if mode == 1 else 6) * count(F)
        return 2 * sum(count(F[:j] + F[j + 1:]) for j in range(5))

    xs, ys = [], []
    with open(sides_path, encoding="ascii") as sides:
        for line in sides:
            n, *h = map(int, line.split())
            if n == 11 and len(h) == 10:
                xs.append(tuple(sorted(h)))
            if n == 10 and len(h) == 8:
                ys.append(tuple(sorted(h)))
    if xs != [X_TRIPLES] or len(ys) != 72 or len(set(ys)) != 72:
        raise ValueError("unexpected representatives from split")
    seen = set()
    for t in ys:
        if any(x <= 0 or x >= 1024 or x.bit_count() != 3 for x in t):
            raise ValueError("bad Y triple")
        if any((i & j).bit_count() >= 2 for i, j in it.combinations(t, 2)):
            raise ValueError("repeated Y pair")
        if any(all(s & x != x for x in t) for s in map(sum, it.combinations(Y, 7))):
            raise ValueError("independent seven in Y")
        for mode, h in generate(t):
            if (mode, h) in seen:
                raise ValueError("duplicate restriction")
            seen.add((mode, h))
            p = sorted(sum(bool(y & e) for e in h) - 3 for y in Y)
            if sum(p) != 4 + (mode != 0):
                raise ValueError("wrong degree sum")
            valid = p[0] >= 0 and p[-1] <= 3
            expected = assignments(mode, tuple(k for k in p if k)) if valid else -1
            print(mode, expected, *h)


def generate_seven(sides_path):
    """Check 7. Split (11,7). Points 0..10 are X, 11,12 are a,b, and 13..15 are D."""
    X = tuple(1 << i for i in range(11))
    A, B = 2048, 4096
    D = (8192, 16384, 32768)
    # Y triples, followed by a path or cycle of points in W = Y minus {0,1,2}.
    PATTERNS = [
        ("012 357 468 278 349 679 589", "435"),
        ("012 345 568 478 269 179 389", "3453"),
        ("012 457 368 359 469 179 289", "35463"),
        ("012 567 358 468 349 279 189", "35643"),
    ]

    def check_shapes(ys):
        low = set()
        regular = 0
        for h in ys:
            degrees = sorted(sum(bool(e & (1 << j)) for e in h) for j in range(10))
            if degrees == [2] * 9 + [3]:
                regular += 1
            else:
                low.add(h)
        if len(low) != 4 or regular != 2:
            raise ValueError("unexpected Y classes")
        for i, (text, walk) in enumerate(PATTERNS):
            h = tuple(sorted(sum(1 << int(j) for j in t) for t in text.split()))
            low.remove(h)
            if [sum(e >> j & 1 for e in h) for j in range(3)] != [1, 1 + (i > 0), 2]:
                raise ValueError("D degrees")
            path = list(map(int, walk))
            if len(set(path)) != len(path) - (i > 0) or (i > 0) != (path[0] == path[-1]):
                raise ValueError("bad walk")
            internal = [t for t in h if not t & 7]
            for w in set(path):
                if w < 3 or [sum(t >> w & 1 for t in g) for g in (h, internal)] != [2, 2]:
                    raise ValueError("bad W point")
            for v, w in it.pairwise(path):
                if not any(t >> v & 1 and t >> w & 1 for t in internal):
                    raise ValueError("bad W pair")

    def candidates(h):
        # A bit in miss[e] represents an independent base set not containing edge e.
        free = [p for p in map(sum, it.combinations(X, 2)) if all(p & t != p for t in h)]
        miss = {e: 0 for e in free + [x | z for x in X for z in (A, B)]}
        bit = 1
        eights = 0
        for k in (7, 8):
            for s in map(sum, it.combinations(X + (A, B), k)):
                if any(s & t == t for t in h):
                    continue
                if k == 8:
                    eights |= bit
                for e in miss:
                    if s & e != e:
                        miss[e] |= bit
                bit <<= 1

        def rows(degree):
            for pairs in it.combinations(free, degree):
                if sum(pairs).bit_count() != 2 * degree:
                    continue
                available = [x for x in X if not x & sum(pairs)]
                for x, y in it.permutations(available, 2):
                    edges = (A | x, B | y, *pairs)
                    uncovered = bit - 1
                    for e in edges:
                        uncovered &= miss[e]
                    if not uncovered & eights:
                        yield edges, uncovered

        def flip(row):
            return (A | (row[1] ^ B), B | (row[0] ^ A), *row[2:])

        one = list(rows(1))
        if not one:
            return
        two = list(rows(2))
        for e, u in one:
            # The smallest anchor neighbor of a degree-one point is in row 0, column a.
            first = e[0] ^ A
            if first > (e[1] ^ B):
                continue
            compatible = [(p, w) for p, w in two if not u & w and set(e).isdisjoint(p)]
            for r in (4, 5):
                for f, v in (one if r == 4 else compatible):
                    if r == 4 and (first >= (f[0] ^ A) or first > (f[1] ^ B)):
                        continue
                    if u & v or not set(e).isdisjoint(f):
                        continue
                    for p, w in compatible:
                        if r == 5 and f[0] >= p[0]:
                            continue
                        if v & w or not set(f).isdisjoint(p):
                            continue
                        # A tie at the opposite corner may still reverse the order.
                        if r == 4 and (e, f, p) > (flip(f), flip(e), flip(p)):
                            continue
                        extra = [z | t for z, row in zip(D, (e, f, p)) for t in row]
                        ts = tuple(sorted((*h, sum(D), *extra)))
                        degrees = [sum(bool(t & x) for t in ts) for x in X]
                        if min(degrees) >= 3 and degrees.count(3) <= 2 and max(degrees) <= r + 1:
                            yield r, ts

    xs, ys = [], []
    with open(sides_path, encoding="ascii") as sides:
        for line in sides:
            n, *h = map(int, line.split())
            if (n, len(h)) in ((11, 11), (10, 7)):
                if any(t <= 0 or t >= 1 << n or t.bit_count() != 3 for t in h):
                    raise ValueError("invalid triple")
                if any((t & s).bit_count() >= 2 for t, s in it.combinations(h, 2)):
                    raise ValueError("repeated pair")
                if any(all(s & t != t for t in h) for s in range(1 << n) if s.bit_count() == 7):
                    raise ValueError("independent seven")
                (xs if n == 11 else ys).append(tuple(sorted(h)))
    if len(xs) != 113 or len(set(xs)) != 113 or len(ys) != 6 or len(set(ys)) != 6:
        raise ValueError("wrong side counts")
    check_shapes(ys)
    for h in xs:
        seen = set()
        for r, ts in candidates(h):
            if ts in seen:
                raise ValueError("duplicate restriction")
            seen.add(ts)
            print(r, *ts)


# Check 7. Separate generation via X and direct tests of the last cycles.
def restrictions(h):
    pairs = [p for p in range(2048) if p.bit_count() == 2 and all(p & t != p for t in h)]
    five, six = ([s for s in range(2048) if s.bit_count() == k and all(t & s != t for t in h)]
                 for k in (5, 6))

    def rows(d):
        for q in combinations(pairs, d):
            if sum(q).bit_count() != 2 * d:
                continue
            e = [s for s in six if all(t & s != t for t in q)]
            f = [s for s in five if all(t & s != t for t in q)]
            for x, y in permutations([1 << i for i in range(11) if not sum(q) >> i & 1], 2):
                if any(not (x | y) & s for s in e):
                    continue
                # Independent sevens avoiding this row, according to anchors present.
                yield (2048+x, 4096+y, *q), (
                    {s for s in e if not s & x}, {s for s in e if not s & y},
                    {s for s in f if not s & (x | y)})

    def ok(s, t):
        return (set(s[0]).isdisjoint(t[0]) and
                all(x.isdisjoint(y) for x, y in zip(s[1], t[1])))

    one = list(rows(1))
    if not one:
        return
    two = list(rows(2))
    for u in one:
        compatible = [w for w in two if ok(u, w)]
        for r in (4, 5):
            for v in (one if r == 4 else compatible):
                if r == 4 and not ok(u, v):
                    continue
                for w in compatible:
                    if not ok(v, w):
                        continue
                    rows3 = (u[0], v[0], w[0])
                    images = []
                    for rev in (False, True):
                        a, b, c = [(s[1]-2048, s[0]+2048, *s[2:]) if rev else s for s in rows3]
                        images.append((*sorted([a, b]), c) if r == 4 else (a, *sorted([b, c])))
                    if rows3 != min(images):
                        continue
                    ts = h + [57344] + [t | z for z, row in zip([8192, 16384, 32768], rows3)
                                        for t in row]
                    d = [sum(t >> i & 1 for t in ts) for i in range(11)]
                    if min(d) >= 3 and d.count(3) <= 2 and max(d) <= r+1:
                        yield r, *sorted(ts)


def direct(h):
    # First choose the two omitted points, then pair off all remaining points.
    points = [1 << j for j in range(16)]
    free = {x | y for x, y in combinations(points, 2)
            if x < 2048 and all(t & (x | y) != x | y for t in h)}
    seven, eight = ([s for s in map(sum, combinations(points, k))
                     if all(s & t != t for t in h)] for k in (7, 8))

    def match(left, chosen):
        if not left:
            if all(any(e & s == e for e in chosen) for s in eight):
                yield frozenset(chosen)
            return
        x = max(left)
        for y in left - {x}:
            if x | y in free:
                yield from match(left - {x, y}, chosen + [x | y])

    vertices = [m for x, y in combinations(points[:11], 2)
                for m in match(set(points) - {x, y}, [])]
    adj = [set() for _ in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        u, v = vertices[i], vertices[j]
        if u.isdisjoint(v) and all(any(e & s == e for e in u | v) for s in seven):
            adj[i].add(j)
            adj[j].add(i)
    # Start with the smallest index and visit the cycle in one orientation.
    def walk(path):
        for j in adj[path[-1]]:
            if j == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield path
            if len(path) < 4 and j > path[0] and j not in path:
                yield from walk(path + [j])

    stats = Counter()
    for start in range(len(vertices)):
        for cycle in walk([start]):
            stats[len(cycle)] += 1
            used = set().union(*(vertices[j] for j in cycle))
            if len(used) == 7 * len(cycle):
                raise ValueError("surviving cycle")
    if not stats:
        raise ValueError("cycle not reproduced")
    print("vertices, triangles, squares, disjoint cycles:",
          len(vertices), stats[3], stats[4], 0)


def verify_seven(sides_path, inputs, results):
    with open(sides_path, encoding="ascii") as source:
        rows = [list(map(int, line.split())) for line in source]
    expected = Counter(row for h in rows if h[0] == 11 and len(h) == 12
                       for row in restrictions(h[1:]))
    with open(inputs, encoding="ascii") as data:
        actual = Counter(tuple(map(int, line.split())) for line in data)
    if expected != actual or len(expected) != 84956:
        raise ValueError("16-point lists disagree")
    print("Python: all", len(expected), "restrictions agree")
    with open(results, encoding="ascii") as result:
        last = [tuple(map(int, line.split()[3:])) for line in result
                if line.startswith("stage 3 triples ")]
    if len(set(last)) != 4 or len(last) != 4:
        raise ValueError("unexpected final list")
    for h in last:
        if (5, *h) not in expected:
            raise ValueError("unknown final restriction")
        direct(h)


# Check 8. Find an independent nine-set and count all such sets separately.
@cache
def columns(n):
    # One bit per nine-subset, in itertools order. No link or row pruning.
    data = [bytearray((comb(n, 9) + 7) // 8) for _ in range(n)]
    for index, subset in enumerate(combinations(range(n), 9)):
        byte, bit = divmod(index, 8)
        for v in subset:
            data[v][byte] |= 1 << bit
    return [int.from_bytes(col, "little") for col in data]


def count_independent(n, edges):
    col = columns(n)
    covered = 0
    for i, j, k in edges:
        covered |= col[i] & col[j] & col[k]
    return comb(n, 9) - covered.bit_count()


def verify_witness(n, edges, witness):
    require(0 < witness < 1 << n)
    chosen = {i for i in range(n) if witness >> i & 1}
    require(len(chosen) == 9 and not any(chosen.issuperset(e) for e in edges))


def check_restriction(n, triples):
    require(n in (19, 20) and len(triples) == {19: 45, 20: 53}[n])
    used = {}
    edges = []
    links = [[] for _ in range(n)]
    for t in triples:
        require(0 < t < 1 << n and t.bit_count() == 3)
        e = tuple(i for i in range(n) if t >> i & 1)
        edges.append(e)
        for i, j in combinations(e, 2):
            require((i, j) not in used)
            used[i, j] = t
            links[j].append((i, t ^ (1 << i) ^ (1 << j)))
    require(sum(t < 2048 for t in triples) == 11)
    require(sum(t < 65536 for t in triples) == 24 and 57344 in triples)
    require((11, 12) not in used)
    for j in range(13, n):
        require(all(used[a, j] & 2047 for a in (11, 12)))
        require(sum(j in e and e[1] < 11 for e in edges) == (3 if j == n - 1 else 2))
    inside = {e for e in edges if e[0] >= 13}
    require(inside == ({(13, 14, 15), (16, 17, 18)} if n == 19 else {(13, 14, 15)}))
    for i in range(13, 16):
        for j in range(16, n - 1):
            require(used[i, j] & 2047)
    if n == 19:
        require(sum(bool(used.get((i, 18), 0) & 2047) for i in range(13, 16)) == 1)
    else:
        require(all((i, 19) not in used for i in range(13, 16)))
        require(all((i, j) not in used for i, j in combinations(range(16, 19), 2)))
        require(all(used[i, 19] & 2047 for i in range(16, 19)))

    # Add points in increasing order, excluding every third point forced out
    # by a pair already chosen. No information from the C++ row tests is used.
    def find(chosen, available, need):
        if not need:
            return chosen
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            rest = available
            for i, other in links[bit.bit_length() - 1]:
                if chosen >> i & 1:
                    rest &= ~other
            result = find(chosen | bit, rest, need - 1)
            if result:
                return result
        return 0

    witness = find(0, (1 << n) - 1, 9)
    count = count_independent(n, edges)
    require(bool(witness) == (count > 0))
    if witness:
        verify_witness(n, edges, witness)
    return witness, count


def verify_final(records):
    checked, excluded = Counter(), Counter()
    counts = {19: [], 20: []}
    for line in records:
        n, *triples = map(int, line.split())
        checked[n] += 1
        w, count = check_restriction(n, triples)
        counts[n].append(count)
        if w:
            excluded[n] += 1
    for n, expected in ((19, 0), (20, 132)):
        require(checked[n] == expected)
        print(f"{n}: checked={checked[n]}, independent9={excluded[n]}, remaining={checked[n]-excluded[n]}", file=sys.stderr)
        if counts[n]:
            print(f"{n}: independent 9-sets per restriction = "
                  f"{min(counts[n])}..{max(counts[n])}", file=sys.stderr)
    if checked != excluded:
        raise SystemExit(2)


def build(work, cross_check):
    prefix = Path(os.environ.get("NAUTY_PREFIX", "/opt/homebrew")).resolve()
    compiler = os.environ.get("CHECK_CXX", "clang++")
    flags = ["-O3", "-std=c++17", "-pthread", "-Wall", "-Wextra", "-Wconversion",
             "-Wshadow", "-pedantic", "-Werror", "-fsanitize=undefined",
             "-fno-sanitize-recover=undefined"]
    if cross_check:
        flags.append("-DCROSS_CHECK")
    helper = work / "401266_01"
    subprocess.run([compiler, "--version"], stdout=sys.stderr, check=True)
    subprocess.run([compiler, *flags, str(ROOT / "401266_01.cpp"),
                    "-I" + str(prefix / "include"), "-L" + str(prefix / "lib"),
                    "-lnauty", "-o", helper], stdout=sys.stderr, check=True)
    return helper


def run(helper, stage, source=None, dest=None):
    start = monotonic()
    with ExitStack() as stack:
        inp = stack.enter_context(source.open("rb")) if source else subprocess.DEVNULL
        out = stack.enter_context(dest.open("xb")) if dest else sys.stderr
        subprocess.run([helper, stage], stdin=inp, stdout=out, check=True)
    log(stage, f"{monotonic()-start:.1f}s")


def finite(work, cross_check) -> int:
    """Return the lower bound for f(23) only after checks 1-8 succeed."""
    log("Python", sys.version.split()[0])
    helper = build(work, cross_check)
    log("[1-4] shared generation, cross-check =", cross_check)
    tail = work / "tail"
    run(helper, "layers", dest=tail)
    with redirect_stdout(sys.stderr):
        small_check()
        verify_tails(tail)

    log("[5] split (12,6) and common representatives")
    combined, sides, cores_path = work / "combined", work / "sides", work / "cores"
    run(helper, "split", dest=combined)
    with combined.open("rb") as records, sides.open("xb") as left, cores_path.open("xb") as right:
        for line in records:
            order = int(line.split(maxsplit=1)[0])
            require(order in (10, 11, 16), "unexpected split record")
            (right if order == 16 else left).write(line)
    with redirect_stdout(sys.stderr):
        verify_split(sides, cores_path)

    log("[6] split (10,8)")
    in6 = work / "in6"
    with in6.open("x", encoding="ascii") as out, redirect_stdout(out):
        generate_ten(sides)
    run(helper, "ten", source=in6)

    log("[7] split (11,7), four types")
    in7, result = work / "in7", work / "result7"
    with in7.open("x", encoding="ascii") as out, redirect_stdout(out):
        generate_seven(sides)
    run(helper, "seven", source=in7, dest=result)
    with redirect_stdout(sys.stderr):
        verify_seven(sides, in7, result)

    log("[8] split (11,7), final two types")
    in8 = work / "in8"
    run(helper, "final", source=sides, dest=in8)
    with in8.open(encoding="ascii") as records:
        verify_final(records)
    # All three possible splits have now been excluded.
    return 9


def independence(vertices, triples):
    """Check linearity and maximize by trying points in increasing order."""
    n = len(vertices)
    rank = {x: i for i, x in enumerate(vertices)}
    require(len(rank) == n, "duplicate point")
    third = [[0]*n for _ in range(n)]
    for t in triples:
        if len(t) != 3:
            raise ValueError("degenerate triple")
        for i, j, k in permutations(rank[x] for x in t):
            if third[i][j]:
                raise ValueError("repeated pair")
            third[i][j] = 1 << k
    best = 0

    def visit(chosen, available):
        nonlocal best
        best = max(best, len(chosen))
        while len(chosen) + available.bit_count() > best:
            bit = available & -available
            available ^= bit
            i = bit.bit_length()-1
            rest = available
            for j in chosen:
                rest &= ~third[i][j]
            visit(chosen + (i,), rest)

    visit((), (1 << n)-1)
    log(f"upper witness n={n} triples={len(triples)} alpha={best}")
    return best


def upper_bounds():
    # Distinct collinear points over F_3 sum to zero.
    upper = {1: 1, 2: 2, 3: independence(range(3), [(0, 1, 2)])}
    for dim in (2, 3):
        v = list(product(range(3), repeat=dim))
        h = [t for t in combinations(v, 3) if all(sum(c)%3 == 0 for c in zip(*t))]
        upper[len(v)] = independence(v, h)
    v = list(product(range(5), range(3)))
    h = [[(x, i) for i in range(3)] for x in range(5)]
    h += [[(x, i), (y, i), (3*(x+y)%5, (i+1)%3)]
          for x, y in combinations(range(5), 2) for i in range(3)]
    upper[15] = independence(v, h)
    h = [[(x+i)%19 for x in t] for t in [(0,1,4), (0,2,12), (0,5,13)] for i in range(19)]
    upper[19] = independence(range(19), h)

    # A digit, a directed pair, and an undirected pair are distinct.
    def edge(i, j):
        return "".join(sorted((i, j))) + "e"

    letters = "0123"
    v = list(letters) + [i+j for i,j in permutations(letters,2)]
    v += [edge(i,j) for i,j in combinations(letters,2)]
    blocks = set()
    for i,j,k,l in permutations(letters):
        for t in [(i,j,edge(i,j)), (i,j+k,j+l), (j,i+j,edge(k,l)),
                  (i+j,edge(j,k),edge(j,l)), (edge(i,j),i+j,j+i),
                  (edge(i,j),i+k,j+l), (i+j,k+j,l+j), (i+j,j+k,k+i)]:
            blocks.add(frozenset(t))
    upper[22] = independence(v, blocks)
    return upper


def combine(upper, *, lower_23: int):
    # Restriction and adding an isolated point give f(n) <= f(n+1) <= f(n)+1.
    # The caller supplies the bound at 23. The others use direct proofs.
    lower = {1: 1, 2: 2, 3: 2, 5: 4, 11: 6, 16: 7, 20: 8, 23: lower_23, 26: 9}
    terms = []
    for n in range(1, 28):
        lo = max(b - max(0, m-n) for m,b in lower.items())
        hi = min(b + max(0, n-m) for m,b in upper.items())
        if lo != hi:
            raise ValueError(f"bounds disagree at {n}: {lo}, {hi}")
        terms.append(lo)
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-check", action="store_true",
                        help="also compare alternative matchings for checks 1, 3 and 4")
    args = parser.parse_args()
    start = monotonic()
    upper = upper_bounds()
    with tempfile.TemporaryDirectory(prefix="a401266-") as tmp:
        lower_23 = finite(Path(tmp).resolve(), args.cross_check)
    terms = combine(upper, lower_23=lower_23)
    log(f"checks 1-8 passed; mathematical bounds + finite checks, {monotonic()-start:.1f}s")
    print(*terms, sep=", ")


if __name__ == "__main__":
    main()
