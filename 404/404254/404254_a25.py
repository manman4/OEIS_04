"""Check both bounds for f_{3,5}(25). See 404254_a25_proof.md."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import combinations
from pathlib import Path
import os
from subprocess import run, PIPE
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
START = monotonic()
# Upper-bound witness from the proof. Bit j of ADJ[i] denotes the edge ij.
ADJ = (
    19078892, 9276380, 15961683, 11073747, 12892078,
    982865, 28747823, 17915675, 31398066, 6106295,
    29016757, 1852399, 21225913, 31150712, 4045992,
    23352446, 15102855, 26031461, 7588722, 26373930,
    32272324, 22398029, 28685076, 5973342, 8041921,
)

# Expected counts are regression tests only, never stopping rules.
ORDERS = (
    0,
    1,
    2,
    4,
    9,
    21,
    63,
    210,
    897,
    4462,
    23577,
    97796,
    180813,
    46510,
    856,
    13,
    0,
)
# input, has J and no TF7, single, pair, triple, maximal triples,
# classes with actual triples tested, actual triples, fourth choices, survivors.
TOTALS = {
    15: (13, 13, 0, 0, 0, 0, 0, 0, 0, 0),
    14: (856, 856, 825, 264, 0, 0, 0, 0, 0, 0),
    13: (46510, 46509, 46490, 44221, 2514, 5021, 2514, 19256, 510129, 0),
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check_upper_bound(adj):
    """Count edges, 5-cliques and triangle-free subsets of sizes 8 and 9."""
    n = len(adj)
    if n != 25:
        raise ValueError("wrong order")
    for i, row in enumerate(adj):
        if row < 0 or row >> n or (row >> i) & 1:
            raise ValueError("invalid adjacency row")
        for j in range(i):
            if (row >> j) & 1 != (adj[j] >> i) & 1:
                raise ValueError("asymmetric adjacency")

    def count_subsets(size, cliques, chosen=(), pool=(1 << n) - 1):
        if size == 0:
            return 1
        count = 0
        while pool.bit_count() >= size:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            if cliques:
                rest = pool & adj[i]
            else:
                rest = pool
                for j in chosen:
                    if adj[i] & (1 << j):
                        rest &= ~(adj[i] & adj[j])
            count += count_subsets(size - 1, cliques, chosen + (i,), rest)
        return count

    counts = (
        sum(row.bit_count() for row in adj) // 2,
        count_subsets(5, True),
        count_subsets(8, False),
        count_subsets(9, False),
    )
    if counts != (168, 0, 841, 0):
        raise ValueError(counts)
    return counts


def call(cmd, data):
    return run(cmd, input=data, stdout=PIPE, check=True).stdout


def canonical(data):
    if not data:
        return []
    result = call(["labelg", "-qg"], data)
    require(
        result.count(b"\n") == data.count(b"\n") and result.endswith(b"\n"),
        "labelg changed the number of graphs",
    )
    return sorted(set(result.splitlines()))


def direct(n):
    # No vertex extension rules. Inspect every graph on n vertices up to isomorphism.
    graphs = call(["geng", "-q", str(n)], b"").splitlines()
    require(len(graphs) == (0, 1, 2, 4, 11, 34, 156, 1044, 12346)[n], "geng count")
    out = bytearray()
    for line in graphs:
        bits = "".join(f"{x-63:06b}" for x in line[1:])
        edges = {p for p, b in zip(combinations_by_column(n), bits) if b == "1"}
        if any(
            sum(
                tuple(sorted((i, w))) in edges and tuple(sorted((j, w))) in edges
                for w in range(n)
            )
            > 1
            for i, j in edges
        ):
            continue
        if any(edges.isdisjoint(combinations(a, 2)) for a in combinations(range(n), 5)):
            continue
        out.extend(line + b"\n")
    return canonical(bytes(out))


def combinations_by_column(n):
    return ((i, j) for j in range(n) for i in range(j))


def lines(rows):
    return b"\n".join(rows) + b"\n"


def decode(line):
    n = line[0] - 63
    bits = "".join(format(c - 63, "06b") for c in line[1:])
    g = [0] * n
    for (j, i), b in zip(((j, i) for j in range(n) for i in range(j)), bits):
        if b == "1":
            g[i] |= 1 << j
            g[j] |= 1 << i
    return g


def encode(g):
    bits = "".join(str(row >> i & 1) for j, row in enumerate(g) for i in range(j))
    bits += "0" * (-len(bits) % 6)
    return (
        bytes(
            [63 + len(g)]
            + [63 + int(bits[i : i + 6], 2) for i in range(0, len(bits), 6)]
        )
        + b"\n"
    )


def log(*args):
    print(f"{monotonic()-START:.1f}s", *args, file=sys.stderr, flush=True)


def build(name, tmp):
    exe = Path(tmp) / name
    run(
        [
            os.environ.get("CHECK_CXX", "clang++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Wconversion",
            "-Wshadow",
            "-pedantic",
            "-Werror",
            HERE / (name + ".cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


def direct_r(n):
    rows = call(["geng", "-q", str(n)], b"").splitlines()
    require(len(rows) == (0, 1, 2, 4, 11, 34, 156, 1044, 12346)[n], "geng order")
    out = []
    for line in rows:
        g = decode(line)
        if all(
            0 < sum(g[i] >> j & 1 for i, j in combinations(S, 2)) < 6
            for S in combinations(range(n), 4)
        ):
            out.append(line)
    return canonical(lines(out))


def grow(exe, sizes, direct):
    rows = [b"@"]
    for n, expected in enumerate(sizes[1:], 1):
        if n > 1:
            rows = canonical(call([exe, "grow"], lines(rows)))
        require(
            len(rows) == expected and all(r[0] == 63 + n for r in rows), ("classes", n)
        )
        if n <= 8:
            require(rows == direct(n), ("direct check", n))
        if n >= 10:
            log(exe.name, n, len(rows))
        yield rows


def batches(exe, mode, rows, step):
    chunks = [rows[i : i + step] for i in range(0, len(rows), step)]

    def job(chunk):
        data = call([exe, mode], lines(chunk))
        return data

    with ThreadPoolExecutor(max_workers=8) as pool:
        jobs = {pool.submit(job, chunk): chunk for chunk in chunks}
        for i, f in enumerate(as_completed(jobs), 1):
            data = f.result()
            require(not data or data.endswith(b"\n"), "truncated output")
            if i % 8 == 0 or i == len(jobs):
                log(mode, f"{i}/{len(jobs)}")
            yield jobs[f], data


def filter_m(rows, n):
    # Edges and triangles of the complement T.
    empty = []
    hit = []
    for line in rows:
        g = decode(line)
        edges = [(i, j) for i in range(n) for j in range(i) if g[i] >> j & 1]
        triangles = set()
        for i, j in edges:
            b = g[i] & g[j]
            if b:
                require(b.bit_count() == 1, "diamond")
                triangles.add(b | (1 << i) | (1 << j))
        if not triangles:
            empty.append(line)
        elif n == 12 and max(map(int.bit_count, g)) <= 6:
            choices = [1 << i for i in range(n)] + [
                (1 << i) | (1 << j) for i, j in edges
            ]
            if any(all(x & t for t in triangles) for x in choices):
                hit.append(line)
    return empty, hit


def cycle_type(rows):
    # First classify M independently of all the masks in H.
    kinds = Counter()
    for line in rows:
        g = decode(line)
        parts = []
        for q in combinations(range(10), 4):
            if any(g[i] >> j & 1 for i, j in combinations(q, 2)):
                continue
            parts.append(
                {
                    frozenset(y for y in q if not (g[x] >> y & 1))
                    for x in range(10)
                    if x not in q
                }
            )
        if any(sum(len(t) == 3 for t in p) >= 2 for p in parts):
            kinds["three"] += 1
        elif any(sum(len(t) == 2 for t in p) == 6 for p in parts):
            kinds["six"] += 1
        else:
            require(
                len(parts) == 5
                and all(sorted(map(len, p)) == [0, 2, 2] for p in parts),
                "unexpected M",
            )
            edges = {frozenset(p - {frozenset()}) for p in parts}
            # A 2-regular simple graph with five vertices must be a 5-cycle.
            require(
                len(edges) == 5
                and sorted(Counter(u for e in edges for u in e).values()) == [2] * 5,
                "not C5",
            )
            kinds["cycle"] += 1
    require(kinds == dict(three=311, six=1, cycle=1), "M classification")
    log("degree 14: M", kinds)


def is_valid(line):
    g = decode(line)
    for q in combinations(range(14), 4):
        if any(g[i] >> j & 1 for i, j in combinations(q, 2)):
            continue
        if any(sum(g[x] >> j & 1 for j in q) < 2 for x in range(14) if x not in q):
            return False
    return True


def bipartite(edges):
    colors = {}
    for start in edges:
        if start in colors:
            continue
        stack = [start]
        colors[start] = 0
        while stack:
            u = stack.pop()
            for v in edges[u]:
                if v not in colors:
                    stack.append(v)
                    colors[v] = 1 - colors[u]
                if colors[v] == colors[u]:
                    return False
    return True


def project(exe, rows):
    totals = Counter()
    for chunk, data in batches(exe, "project", rows, 1):
        records = data.splitlines()
        require(
            len(chunk) == 1
            and records
            and records[-1].split() == [b"end", str(len(records) - 1).encode()],
            "projection length",
        )
        edges = defaultdict(set)
        for line in records[:-1]:
            x, y, z, w, b = map(int, line.split())
            require(
                0 <= x <= y <= z <= w < 16384 and 0 <= b < 32768, "projection format"
            )
            require(sum(b >> i & 1 for i in (7, 11, 13, 14)) < 2, "distinct triples")
            require(not all(b >> i & 1 for i in (3, 5, 6, 9, 10, 12)), "six pairs")
            if b & 1:
                for i, u, v in (
                    (3, (x, y), (z, w)),
                    (5, (x, z), (y, w)),
                    (9, (x, w), (y, z)),
                ):
                    if (b >> i & 1) and (b >> (15 - i) & 1):
                        edges[u].add(v)
                        edges[v].add(u)
        require(bipartite(edges), "odd walk survives")
        totals.update(
            tuples=len(records) - 1,
            graphs=bool(edges),
            edges=sum(map(len, edges.values())) // 2,
        )
    log("projection", totals)
    require(
        totals["tuples"] == 229961 and totals["graphs"] == 7 and totals["edges"] == 18,
        "projection totals",
    )


def templates(aux):
    # A and the complement on B are both triangle-free with no independent four.
    inputs = []
    for n, expected in zip(range(5, 9), (9, 15, 9, 3)):
        graphs = [
            decode(line) for line in call(["geng", "-qt", str(n)], b"").splitlines()
        ]
        good = [g for g in graphs if all(not independent(g, q) for q in masks(n, 4))]
        require(len(good) == expected, "template seeds")
        inputs.extend(good)
    seed_rows = [str(len(inputs))] + [" ".join(map(str, (len(g), *g))) for g in inputs]
    data = ("\n".join(seed_rows) + "\n").encode()
    reps = []
    for mode, count in [("max", 820), ("min", 414)]:
        graphs = [
            tuple(map(int, r.split())) for r in call([aux, mode], data).splitlines()
        ]
        require(len(graphs) == count, mode)
        for g in graphs:
            require(
                len(g) == 14
                and all(0 <= x < 16384 and not x >> i & 1 for i, x in enumerate(g)),
                "template masks",
            )
            require(
                all(
                    g[i] >> j & 1 == g[j] >> i & 1
                    for i, j in combinations(range(14), 2)
                ),
                "template symmetry",
            )
        reps.append(canonical(b"".join(map(encode, graphs))))
    require(reps[0] == reps[1] and len(reps[0]) == 10, "template classes")
    result = [decode(line) for line in reps[0]]
    for g in result:
        comp = [16383 ^ x ^ (1 << i) for i, x in enumerate(g)]
        require(
            all(
                not independent(g, q) and not independent(comp, q) for q in masks(14, 4)
            ),
            "bad four",
        )
        triangles = [q for q in masks(14, 3) if independent(comp, q)]
        require(
            all(any(q & t == t for t in triangles) for q in masks(14, 8)), "bad eight"
        )
    log("templates", len(result))
    return result


def high(aux, small):
    rows = [" ".join(map(str, g)).encode() for g in small]
    total = [0] * 8
    for _, data in batches(aux, "high", rows, 1):
        counts = list(map(int, data.split()))
        require(len(counts) == len(total) and min(counts) >= 0, "high format")
        total = [x + y for x, y in zip(counts, total)]
    log(
        "degree 14 in independent four: clique",
        total[:5],
        "triangle",
        total[5:],
        "completed 0",
    )
    # The number of partial placements of two of three vertices depends on
    # the labeling of H, which changes the order of the three extensions.
    require(total[:7] == [104635, 13078, 43492, 15, 0, 2951230, 114185], "high")


def check14(aux, exe):
    small = templates(aux)
    sizes = (0, 1, 2, 4, 9, 24, 84, 362, 2079, 14698, 103624)
    r = list(grow(exe, sizes, direct_r))[-1]
    raw = b"".join(data for _, data in batches(exe, "restore", r, 1200))
    reps = canonical(raw)
    kept = [x for x in reps if is_valid(x)]
    log("H with independent four", len(raw.splitlines()), len(reps), len(kept))
    require(
        (len(raw.splitlines()), len(reps), len(kept)) == (265, 149, 137), "H counts"
    )
    rows = canonical(lines(kept) + b"".join(map(encode, small)))
    require(len(rows) == 147, "H union")
    require(
        call([exe, "extend"], lines(rows)).splitlines() == [b"ok"] * 147, "degree 15"
    )
    log("no extension to 15")
    high(aux, small)
    project(exe, rows)


def check12(exe, rows, has_triples):
    counts = []
    for chunk, data in batches(exe, "twelve", rows, 150):
        output = data.splitlines()
        require(len(chunk) == len(output), "incomplete degree 12 batch")
        for line in output:
            a, b = map(int, line.split())
            require(0 <= b <= a, "count range")
            counts.append((a, b))
    total = (
        len(counts),
        sum(a for a, b in counts),
        sum(b > 0 for a, b in counts),
        sum(b for a, b in counts),
    )
    log("degree 12: independent triple in M", has_triples, total, "survivors 0")
    require(
        total == ((12199, 64875, 270, 1128) if has_triples else (12, 40929, 0, 0)),
        "degree 12 totals",
    )


def masks(n, k):
    return [sum(1 << i for i in c) for c in combinations(range(n), k)]


def independent(g, s):
    return not any(x & s for i, x in enumerate(g) if s >> i & 1)


def free_sets(t, k):
    triangles = [q for q in masks(13, 3) if independent(t, q)]
    return [s for s in masks(13, k) if not any(q & s == q for q in triangles)]


def five(t):
    F = 8191
    h = [F ^ v ^ (1 << i) for i, v in enumerate(t)]
    fours = [s for s in masks(13, 4) if independent(t, s)]
    opts = {m for m in range(F + 1) if not any(m & q == q for q in fours)}

    def fits(m, extra):
        return any((m | 1 << i) in opts for i in range(13) if extra >> i & 1)

    maximal = [m for m in opts if not fits(m, F ^ m)]
    free = {k: free_sets(t, k) for k in range(2, 6)}
    miss = {}
    for k in (3, 4, 5):
        hit = {
            e: sum(1 << j for j, s in enumerate(free[k]) if s & e == e)
            for e in free[2]
            if not independent(h, e)
        }
        mm = {0: (1 << len(free[k])) - 1}
        for m in sorted(opts - {0}):
            b = m & -m
            v = mm[m ^ b]
            p = m & h[b.bit_length() - 1]
            while p:
                v &= ~hit[b | (p & -p)]
                p &= p - 1
            mm[m] = v
        miss[k] = mm

    def allowed(r):
        for n in (3, 4, 5):
            mm = miss[8 - n]
            for group in combinations(r, n):
                v = -1
                for m in group:
                    v &= mm[m]
                if v:
                    return False
        return True

    def extend(r, pool):
        if len(r) == 5:
            raise ValueError("surviving five masks")
        p = [m for m in pool if allowed(r + (m,))]
        for i, m in enumerate(p):
            extend(r + (m,), p[i:])

    for a in opts:
        b = F ^ a
        while True:
            u = F ^ (a | b)
            if b <= a and b in opts and not fits(a, u) and not fits(b, u):
                extend((a, b), maximal)
            if not b:
                break
            b = (b - 1) & (F ^ a)

    # No maximal five-tuple passed all the hitting tests.
    log("one edge on five vertices excluded")
    # For a center in no independent four with 13 nonneighbors, a
    # nonadjacent pair in H cannot both miss the same vertex of M.
    opts_list = sorted(opts)
    for i, a in enumerate(opts_list):
        for b in opts_list[: i + 1]:
            if a | b != F:
                require(miss[5][a] & miss[5][b], "uncovered pair")
    log("13 nonneighbors, no independent triple: all pairs cover")


def low(aux, graphs):
    for n in (13, 14, 15):
        counts = [0] * 10
        for chunk, data in batches(aux, "check", graphs[n - 1], 500):
            out = data.splitlines()
            require(len(out) == len(chunk), "incomplete degree check")
            for line, key in zip(out, chunk):
                tag, *values = line.split()
                require(tag == key and len(values) == 10, "wrong degree record")
                counts = [x + int(y) for x, y in zip(counts, values)]
        log("nonneighbors", n, counts)
        require(tuple(counts) == TOTALS[n], "small degree")


def check_unavoidable(exe, rows):
    """All independent fours contain the center. Test the entire level."""
    totals = [0] * 6
    for chunk, data in batches(exe, "unavoidable", rows, 450):
        output = data.splitlines()
        require(len(output) == len(chunk), "incomplete unavoidable batch")
        for line in output:
            live, triples, pairs, nodes = map(int, line.split())
            require(min(live, triples, pairs, nodes) >= 0, "negative count")
            for i, value in enumerate((1, live > 0, triples, pairs > 0, pairs, nodes)):
                totals[i] += value
    log("unavoidable: classes, with triples, triples, with pairs, pairs, nodes", totals)
    # The node count depends on the order of equal-weight rows.
    require(
        totals[:-1] == [180813, 143508, 57464296, 672, 308372],
        "unavoidable totals",
    )


def check_lower_bound():
    require(
        not bipartite({0: {1, 2}, 1: {0, 2}, 2: {0, 1}}) and not bipartite({0: {0}}),
        "negative tests",
    )
    with TemporaryDirectory() as tmp:
        exe = build(Path(__file__).stem, tmp)
        for mode, data in [
            ("project", b""),
            ("grow", b"B@\n"),
            ("twelve", b"@\n"),
            ("unavoidable", b"J??????????\n"),
            ("unavoidable", b"L?????????????\n"),
            ("unavoidable", b"K??????????\n"),
            ("restore", b"I?\n"),
            ("invalid", b"@\n"),
        ]:
            res = run([exe, mode], input=data, stdout=PIPE, stderr=PIPE)
            require(
                res.returncode == 1 and res.stderr.startswith(b"FAIL:"),
                "invalid input accepted",
            )
        # An intermediate R can be triangle-free on eight vertices.
        # C4 + C4 would have an independent four. Use the 8-cycle with
        # opposite chords instead, and check that growth finishes normally.
        r8 = [sum(1 << ((i + j) % 8) for j in (1, 4, 7)) for i in range(8)]
        call([exe, "grow"], encode(r8))
        base = build(Path(__file__).stem + "_aux", tmp)
        levels = list(grow(base, ORDERS, direct))
        thirteen, _ = filter_m(levels[12], 13)
        require(len(thirteen) == 1, "Ramsey(3,5,13)")
        five(decode(thirteen[0]))
        low(base, levels)
        ten, _ = filter_m(levels[9], 10)
        cycle_type(ten)
        empty, hit = filter_m(levels[11], 12)
        log("degree 12: M", len(empty), len(hit))
        require((len(empty), len(hit)) == (12, 12199), "M classes")
        check14(base, exe)
        check12(exe, empty, False)
        check12(exe, hit, True)
        check_unavoidable(exe, levels[11])


def main():
    require(len(sys.argv) == 1, "usage: python3 -B 404254_a25.py")
    edges, cliques, tf8, tf9 = check_upper_bound(ADJ)
    log(
        "Upper bound f_{3,5}(25) <= 8 verified",
        f"(edges={edges}, K5={cliques}, triangle-free 8-sets={tf8}, 9-sets={tf9})",
    )
    check_lower_bound()
    log("Lower bound f_{3,5}(25) >= 8 verified without external graph data.")
    log("all finite checks passed")
    print("a(25) = f_{3,5}(25) = 8")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print("FAIL:", exc, file=sys.stderr)
        sys.exit(1)
