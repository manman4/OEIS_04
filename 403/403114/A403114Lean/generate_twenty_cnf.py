#!/usr/bin/env python3
"""Reproduce the two recorded A403114 order-twenty DIMACS inputs.

Independently implemented from the mathematical fixed-edge conditions. No solver
source is incorporated. --check is read-only; --output never overwrites files.
"""
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import sys

ROOT = Path(__file__).resolve().parent
CATALOGUE_SHA256 = 'b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927'
EXPECTED_SHA256 = (
    '5b8c5aec81f66a69dfef658de950242d47d7d3a57ec688af6f4cf0fbed1f84f7',
    '7e7b6033807ab0d1535d8cbd50c0fe7c05f25a05cb021238a3660e52622c8e6b',
)


def read_rear_graphs(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != CATALOGUE_SHA256:
        raise ValueError('rear catalogue hash mismatch')
    lines = raw.splitlines()
    if len(lines) != 2:
        raise ValueError('expected two rear graphs')
    graphs = []
    for line in lines:
        if len(line) != 21 or line[0] != 79 or any(not 63 <= x <= 126 for x in line):
            raise ValueError('invalid order-sixteen graph6 line')
        rows = [0] * 16
        for bit, (u, v) in enumerate((u, v) for v in range(1, 16) for u in range(v)):
            if ((line[1 + bit // 6] - 63) >> (5 - bit % 6)) & 1:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        if any(all(bool(rows[u] >> v & 1) == color for u, v in combinations(q, 2))
               for q in combinations(range(16), 4) for color in (False, True)):
            raise ValueError('rear graph has a homogeneous four-set')
        graphs.append(rows)
    return graphs


def encode(rows, front):
    """Conjunction flags, disjoint-four exclusions and homogeneous-five exclusions.

The smaller front=2, rear=4 instance is used only for independent finite tests.
The public command always uses front=4 and the two fixed rear graphs of order 16.
"""
    n = front + len(rows)
    if (front, len(rows)) not in ((4, 16), (2, 4)):
        raise ValueError('unsupported encoding dimensions')
    pairs = list(combinations(range(n), 2))
    fixed = {}
    cross = {}
    for u, v in pairs:
        if v < front:
            fixed[u, v] = True
        elif u >= front:
            fixed[u, v] = bool(rows[u - front] >> (v - front) & 1)
        else:
            cross[u, v] = len(cross) + 1

    def requirements(vertices):
        edges = list(combinations(vertices, 2))
        colors = {fixed[e] for e in edges if e in fixed}
        if len(colors) > 1:
            return None
        if not colors:
            raise ValueError('expected a fixed internal edge')
        sign = 1 if colors.pop() else -1
        return [sign * cross[e] for e in edges if e in cross]

    clauses, flags = [], []
    variables = len(cross)
    for q in combinations(range(n), 4):
        needed = requirements(q)
        if needed is None:
            continue
        variables += 1
        flag = variables
        flags.append((sum(1 << u for u in q), flag, needed))
        clauses.extend([-flag, literal] for literal in needed)
        clauses.append([flag] + [-literal for literal in needed])
    for i, (mask, flag, _) in enumerate(flags):
        for other, previous, _ in flags[:i]:
            if mask & other == 0:
                clauses.append([-flag, -previous])
    for q in combinations(range(n), 5):
        needed = requirements(q)
        if needed is not None:
            clauses.append([-literal for literal in needed])
    return variables, clauses, cross, flags


def canonical_inputs():
    result = []
    for case, rows in enumerate(read_rear_graphs(ROOT / 'data/twenty/r44_16.g6')):
        n, clauses, _, flags = encode(rows, 4)
        if (n, len(clauses), len(flags)) != (937, 108965, 873):
            raise ValueError('unexpected case dimensions')
        content = f'p cnf {n} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, clause)) + ' 0\n' for clause in clauses)
        raw = content.encode('ascii')
        if hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256[case]:
            raise ValueError('generated input differs from recorded bytes')
        result.append(raw)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check', type=Path, metavar='DIRECTORY')
    mode.add_argument('--output', type=Path, metavar='NEW_OR_EMPTY_DIRECTORY')
    args = parser.parse_args()
    try:
        inputs = canonical_inputs()
        if args.check is not None:
            for i, raw in enumerate(inputs):
                if (args.check / f'case{i}.cnf').read_bytes() != raw:
                    raise ValueError(f'case {i}: stored and generated inputs differ')
        else:
            out = args.output
            if out.exists() and (not out.is_dir() or any(out.iterdir())):
                raise ValueError('output must be new or empty; no files were overwritten')
            out.mkdir(parents=True, exist_ok=True)
            for i, raw in enumerate(inputs):
                with (out / f'case{i}.cnf').open('xb') as stream:
                    stream.write(raw)
        for i, raw in enumerate(inputs):
            print(f'case {i}: 937 variables, 108965 clauses; '
                  f'SHA-256 {hashlib.sha256(raw).hexdigest()}')
    except (OSError, ValueError) as error:
        parser.exit(1, f'CNF reproduction failed: {error}\n')


if __name__ == '__main__':
    main()
