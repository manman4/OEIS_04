"""Verify the reduced generating function for A404266 with Python 3.9+.

Run python3 404266_verify.py. Only the standard library and the adjacent
coefficient table are needed. All path and vector arithmetic is exact.
"""

from collections import defaultdict
from itertools import product
from pathlib import Path

SOURCE = 9
START = ((0, SOURCE),)
GOAL = ((8, SOURCE),)
TABLE = Path(__file__).with_name("404266_coefficients.tsv")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def layer_choices():
    """Group local configurations by the incoming subset of the 9 cells."""
    edges = [(i, j) for i in range(9) for j in range(i)
             if abs(i // 3 - j // 3) + abs(i % 3 - j % 3) == 1]
    check(len(edges) == 12, "wrong layer graph")
    choices = defaultdict(list)
    # If the internal degree is d, the two boundary bits sum to 2 - d.
    bits = [[(1, 1)], [(1, 0), (0, 1)], [(0, 0)]]
    for mask in range(1 << len(edges)):
        selected = [e for i, e in enumerate(edges) if (mask >> i) & 1]
        degree = [0] * 9
        for i, j in selected:
            degree[i] += 1
            degree[j] += 1
        if max(degree) > 2:
            continue
        for ports in product(*(bits[d] for d in degree)):
            incoming = tuple(i for i in range(9) if ports[i][0])
            if len(incoming) % 2 == 0:
                continue
            outgoing = tuple(i for i in range(9) if ports[i][1])
            choices[incoming].append((selected, outgoing))
    return choices


def successors(state, choices):
    """Yield one pairing per valid choice, retaining multiplicities."""
    incoming = tuple(sorted(i for pair in state for i in pair if i != SOURCE))
    for edges, outgoing in choices[incoming]:
        # Contract the old paths to edges, then add the internal edges.
        # This also detects a cycle formed by two parallel edges.
        component = list(range(10))
        for i, j in (*state, *edges):
            a, b = component[i], component[j]
            if a == b:
                break
            component = [a if v == b else v for v in component]
        else:
            pairs = defaultdict(list)
            for i in (*outgoing, SOURCE):
                pairs[component[i]].append(i)
            check(all(len(pair) == 2 for pair in pairs.values()), "invalid pairing")
            yield tuple(sorted(tuple(pair) for pair in pairs.values()))


def reflect(state):
    """Transpose the 3 by 3 layer, fixing the source."""
    perm = (0, 3, 6, 1, 4, 7, 2, 5, 8, SOURCE)
    return tuple(sorted(tuple(sorted((perm[i], perm[j]))) for i, j in state))


def transfer():
    """Explore the reachable reflection classes. Repeated indices are weights."""
    choices = layer_choices()
    states = [START]
    index = {START: 0}
    columns = [[]]
    i = 0
    while i < len(states):
        for target in successors(states[i], choices):
            rep = min(target, reflect(target))
            if rep not in index:
                index[rep] = len(states)
                states.append(rep)
                columns.append([])
            columns[index[rep]].append(i)
        i += 1
    fixed = sum(s == reflect(s) for s in states)
    nonzero = sum(len(set(col)) for col in columns)
    check((len(states), fixed, nonzero) == (1954, 33, 149614), "transfer counts")
    print(f"Transfer matrix: {len(states)} classes, {fixed} fixed, {nonzero} nonzero entries")
    return columns, index[START], index[GOAL]


def read_polynomials():
    """Read coefficients in ascending order, including the final zero of P."""
    p, q = [], []
    with TABLE.open(encoding="ascii") as f:
        check(next(f).split() == ["k", "P_k", "Q_k"], "bad header")
        for line in f:
            k, a, b = map(int, line.split())
            check(k == len(p), "incorrect coefficient index")
            p.append(a)
            q.append(b)
    check(len(q) == 1882 and p[0] == 0 and q[0] == 1, "size or normalization")
    check(p[-1] == 0 and p[-2] % 101 == 45 and q[-1] % 101 == 89, "degrees")
    return p, q


def coprime(p, q):
    """Euclidean algorithm in F_101[x] with the zero polynomial stored as []."""
    a = [c % 101 for c in q]
    b = [c % 101 for c in p[:-1]]
    while b:
        inverse = pow(b[-1], -1, 101)
        while len(a) >= len(b):
            offset = len(a) - len(b)
            factor = a[-1] * inverse % 101
            for j, coeff in enumerate(b):
                a[offset + j] = (a[offset + j] - factor * coeff) % 101
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    check(len(a) == 1 and a[0] != 0, "nonconstant gcd modulo 101")
    print("Degrees: 1880, 1881. Monic gcd modulo 101: 1")


def verify():
    p, q = read_polynomials()
    coprime(p, q)
    columns, start, goal = transfer()
    # v[k] = v[k-1] T + q[k] e_start, with v[-1] = 0.
    # The goal coordinate must equal p[k]. Check a fixed vector for the tail.
    v = [0] * len(columns)
    for k in range(1884):
        get = v.__getitem__
        w = [sum(map(get, col)) for col in columns]
        if k < len(q):
            w[start] += q[k]
        check(w[goal] == (p[k] if k < len(p) else 0), f"wrong coefficient at {k}")
        if k == 1883:
            check(w == v, "the final vector is not fixed")
        v = w
    print("All coefficients through 1883 agree. v[1883] = v[1882].")
    print("Verified: P/Q is the reduced generating function of A404266.")


if __name__ == "__main__":
    verify()
