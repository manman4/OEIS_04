#!/usr/bin/env python3
"""Independently check active-flag counts for the two explicit rear graphs.

The first count examines all four-subsets of the twenty vertices. The second
count uses the number of front vertices and counts only edges and homogeneous
triples/four-sets in the rear graph. Expected values are used only after counting.
This is a deterministic program check, not a Lean-kernel evaluation.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import re
import time


def read_tables(source):
    text = source.read_text(encoding="utf-8")
    start = text.index("def rearCaseMasks")
    end = text.index("private theorem rearCase_symm", start)
    pattern = (r"def rearCaseMasks \(k : Fin 2\) : Fin 16 → ℕ :=\s*"
               r"if k = 0 then !\[([\d,\s]+)\]\s*"
               r"else !\[([\d,\s]+)\]\s*")
    match = re.fullmatch(pattern, text[start:end])
    if match is None:
        raise ValueError("Unexpected rearCaseMasks definition")
    tables = []
    for group in match.groups():
        fields = group.split(",")
        if len(fields) != 16 or any(not field.strip().isascii()
                                   or not field.strip().isdecimal() for field in fields):
            raise ValueError("Expected sixteen natural-number rows")
        rows = [int(field) for field in fields]
        if any(not 0 <= row < (1 << 16) for row in rows):
            raise ValueError("Adjacency row outside sixteen-bit range")
        if any(row >> vertex & 1 for vertex, row in enumerate(rows)):
            raise ValueError("Loop in adjacency table")
        if any((rows[u] >> v & 1) != (rows[v] >> u & 1)
               for u, v in combinations(range(16), 2)):
            raise ValueError("Asymmetric adjacency table")
        tables.append(rows)
    return tables


def count_direct(rows):
    histogram = [0] * 5
    for subset in combinations(range(20), 4):
        fixed = []
        for u, v in combinations(subset, 2):
            if v < 4:
                fixed.append(1)
            elif u >= 4:
                fixed.append(rows[u - 4] >> (v - 4) & 1)
        if not fixed:
            raise ValueError("Four vertices must include a fixed internal pair")
        if len(set(fixed)) == 1:
            histogram[sum(vertex < 4 for vertex in subset)] += 1
    return histogram


def count_by_parts(rows):
    edges = sum(row.bit_count() for row in rows) // 2
    triples = sum(sum(rows[u] >> v & 1 for u, v in combinations(subset, 2)) in (0, 3)
                  for subset in combinations(range(16), 3))
    fours = sum(sum(rows[u] >> v & 1 for u, v in combinations(subset, 2)) in (0, 6)
                for subset in combinations(range(16), 4))
    histogram = [fours, 4 * triples, comb(4, 2) * edges, comb(4, 3) * 16, 1]
    return histogram, edges, triples, fours


def main():
    start = time.monotonic()
    source = Path(__file__).resolve().parent / "A403114Lean" / "RearCases.lean"
    for case, rows in enumerate(read_tables(source)):
        direct = count_direct(rows)
        split, edges, triples, fours = count_by_parts(rows)
        if direct != split:
            raise ValueError(f"Case {case}: independent counts disagree")
        if fours != 0:
            raise ValueError(f"Case {case}: homogeneous four-set found")
        count = sum(direct)
        if count != 873:
            raise ValueError(f"Case {case}: computed {count}, expected 873")
        print(f"case {case}: direct={count}, decomposition={sum(split)}, "
              f"cross variables=64, total={64 + count}")
        print(f"  edges={edges}, homogeneous triples={triples}, "
              f"homogeneous four-sets={fours}; front-size counts={direct}")
    print(f"Elapsed: {time.monotonic() - start:.3f}s")


if __name__ == "__main__":
    main()
