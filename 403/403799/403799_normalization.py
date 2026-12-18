"""Independent finite checks of the two normalizations used by 403799_01.cpp.

Run with Python 3 in this directory. These checks concern the mathematical
templates only. They do not read the C++ source or run the colouring search.
"""
from itertools import combinations, permutations, product


def matchings(vertices, avoid_fixed=True):
    """All perfect matchings, optionally avoiding the fixed pairs (2i, 2i+1)."""
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j, b in enumerate(vertices[1:], 1):
        if not avoid_fixed or a // 2 != b // 2:
            for tail in matchings(vertices[1:j] + vertices[j+1:], avoid_fixed):
                yield ((a, b),) + tail


def check_first_link():
    # Map the endpoints of the i-th edge to 2i, 2i+1. Old labels are 0..13.
    fixed = tuple((2*i, 2*i+1) for i in range(7))
    vertices = tuple(range(14))
    count = 0
    for pairs in matchings(vertices, avoid_fixed=False):
        perm = {v: 2*i+j for i, e in enumerate(pairs) for j, v in enumerate(e)}
        if set(perm) != set(vertices) or tuple((perm[x], perm[y]) for x, y in pairs) != fixed:
            raise ValueError(f"invalid first link {pairs}")
        count += 1
    if count != 135135:  # 13 * 11 * 9 * 7 * 5 * 3
        raise ValueError(f"unexpected first link count {count}")
    print("First links checked:", count)


def check_links():
    # Subtract 3 from the remaining vertex labels after fixing {0,1,2}.
    # Permute and flip the six fixed pairs. This preserves the first link.
    templates = []
    for lengths in ((12,), (8, 4), (6, 6), (4, 4, 4)):
        start = 0
        edges = []
        for length in lengths:
            k = length // 2
            edges.extend((start + i, start + (i + 1) % k) for i in range(k))
            start += k
        templates.append(edges)
    covered = set()
    for order in permutations(range(6)):
        for flips in product(range(2), repeat=6):
            left = [2*i + b for i, b in zip(order, flips)]
            for edges in templates:
                pairs = ((left[i], left[j] ^ 1) for i, j in edges)
                covered.add(tuple(sorted((min(a, b), max(a, b)) for a, b in pairs)))
    expected = set(matchings(tuple(range(12))))
    if covered != expected:
        raise ValueError("the four link templates do not cover exactly the allowed matchings")
    print("Second links checked:", len(expected))


def check_pairs():
    # Sorting the rows quotients out all row permutations. Each occupied
    # cell identifies a unique vertex, so a matrix match gives a relabelling.
    models = (((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)),
              ((0, 1), (0, 1), (2, 3), (3, 4), (2, 4)))
    orbits = [{tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in model))
               for p in permutations(range(5))} for model in models]
    counts = [0, 0]
    for rows in product(combinations(range(5), 2), repeat=5):
        if any(sum(c in row for row in rows) != 2 for c in range(5)):
            continue
        kind = int(len(set(rows)) < 5)
        key = tuple(sorted(rows))
        if key not in orbits[kind] or key in orbits[1-kind]:
            raise ValueError(f"invalid classification of {rows}")
        counts[kind] += 1
    print("Empty-cell matrices checked:", sum(counts), "by type:", counts)


if __name__ == "__main__":
    check_first_link()
    check_links()
    check_pairs()
