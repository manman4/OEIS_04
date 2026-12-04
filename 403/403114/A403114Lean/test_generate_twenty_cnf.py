#!/usr/bin/env python3
"""Independent small-definition checks and non-destructive CLI checks."""
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile

import generate_twenty_cnf as gen


def main():
    checked = 0
    for tail_bits in product((False, True), repeat=6):
        rows = [0] * 4
        for (u, v), edge in zip(combinations(range(4), 2), tail_bits):
            if edge:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        variables, clauses, cross, flags = gen.encode(rows, 2)
        expected_cross = {(u, v): 1 + 4 * u + v - 2 for u in range(2) for v in range(2, 6)}
        if cross != expected_cross:
            raise RuntimeError('Unexpected cross-edge numbering')
        for bits in product((False, True), repeat=8):
            edges = {}
            for u, v in combinations(range(6), 2):
                edges[u, v] = (True if v < 2 else bool(rows[u-2] >> (v-2) & 1)
                                if u >= 2 else bits[4 * u + v - 2])
            groups = {}
            for size in (4, 5):
                groups[size] = [set(q) for q in combinations(range(6), size)
                                if len({edges[u, v] for u, v in combinations(q, 2)}) == 1]
            direct = not groups[5] and all(a & b for a, b in combinations(groups[4], 2))
            assignment = {i + 1: b for i, b in enumerate(bits)}
            for mask, flag, _ in flags:
                q = [i for i in range(6) if mask >> i & 1]
                assignment[flag] = len({edges[u, v] for u, v in combinations(q, 2)}) == 1
            encoded = all(any(assignment[abs(literal)] == (literal > 0) for literal in clause)
                          for clause in clauses)
            if encoded != direct or max(assignment) != variables:
                raise RuntimeError('Encoding disagrees with the direct definition')
            checked += 1
    print(f'Independent definition check: {checked} assignments passed.')

    scratch = Path(tempfile.mkdtemp(prefix='a403114-generator-test-'))
    script = Path(gen.__file__)

    def run(*args, success=True):
        result = subprocess.run([sys.executable, '-B', str(script), *map(str, args)],
                                capture_output=True, text=True)
        if (result.returncode == 0) != success:
            raise RuntimeError(result.stderr)

    generated = scratch / 'new-inputs'
    run('--output', generated)
    run('--check', generated)
    before = [hashlib.sha256((generated/f'case{i}.cnf').read_bytes()).hexdigest() for i in range(2)]
    run('--output', generated, success=False)
    after = [hashlib.sha256((generated/f'case{i}.cnf').read_bytes()).hexdigest() for i in range(2)]
    if before != after or tuple(before) != gen.EXPECTED_SHA256:
        raise RuntimeError('Existing inputs changed or canonical hashes differ')
    missing = scratch / 'missing'
    missing.mkdir()
    run('--check', missing, success=False)
    if list(missing.iterdir()):
        raise RuntimeError('Read-only check created files')
    run(success=False)
    bad = scratch / 'bad.g6'
    bad.write_bytes(b'invalid graph6\n')
    try:
        gen.read_rear_graphs(bad)
    except ValueError:
        pass
    else:
        raise RuntimeError('Invalid catalogue accepted')
    print('Canonical bytes, refusal to overwrite, read-only failure, argument and catalogue checks passed.')
    print('No solver was run; generated test copies were retained.')


if __name__ == '__main__':
    main()
