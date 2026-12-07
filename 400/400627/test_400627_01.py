#!/usr/bin/env python3
"""Finite regression audit for A400627. Uses temporary outputs only.
Run: python3 -B test_400627_01.py ./400627_01 [path/to/geng]
The optional generator is an external executable; no generator source is copied.
"""
from collections import Counter
from itertools import combinations
from math import factorial
from pathlib import Path
import os
import shutil
import signal
import subprocess
import sys
import time

EXE = str(Path(sys.argv[1]).resolve())
GENG = sys.argv[2] if len(sys.argv) > 2 else shutil.which('geng')
if not GENG:
    raise SystemExit('Supply the geng executable as the second argument.')


def run(args, data=None, timeout=40):
    result = subprocess.run([EXE, *map(str, args)], input=data, capture_output=True,
                            text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError('command failed: ' + result.stderr[-1500:])
    return result


def decode(line):
    n = ord(line[0]) - 63
    a = [0] * n
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if (ord(line[1 + pos // 6]) - 63) >> (5 - pos % 6) & 1:
                a[i] |= 1 << j
                a[j] |= 1 << i
            pos += 1
    return a


def bad(a):
    for five in combinations(range(len(a)), 5):
        mask = sum(1 << v for v in five)
        if all((a[v] & mask).bit_count() >= 2 for v in five):
            return True
    return False


def partitions(total, lower=1):
    if not total:
        yield ()
    for first in range(lower, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def burnside(n):
    """Edge-count classes by Burnside over permutation cycle types.

    For a vertex permutation, an invariant edge set is a union of edge
    orbits, giving product(1+x^orbit_length). The cycle type lambda has
    n!/product(length^multiplicity * multiplicity!) permutations. Averaging
    its polynomial over all n! permutations counts unlabelled graphs.
    """
    pairs = list(combinations(range(n), 2))
    where = {p: i for i, p in enumerate(pairs)}
    sums = [0] * (len(pairs) + 1)
    for cycle_type in partitions(n):
        perm = list(range(n))
        start = 0
        for length in cycle_type:
            for i in range(length):
                perm[start + i] = start + (i + 1) % length
            start += length
        seen = set()
        poly = [1]
        for first in range(len(pairs)):
            if first in seen:
                continue
            edge, size = first, 0
            while edge not in seen:
                seen.add(edge)
                size += 1
                u, v = pairs[edge]
                edge = where[tuple(sorted((perm[u], perm[v])))]
            nxt = poly + [0] * size
            for degree, count in enumerate(poly):
                nxt[degree + size] += count
            poly = nxt
        denominator = 1
        for length, count in Counter(cycle_type).items():
            denominator *= length**count * factorial(count)
        weight, remainder = divmod(factorial(n), denominator)
        if remainder:
            raise ValueError('nonintegral permutation weight')
        for degree, count in enumerate(poly):
            sums[degree] += weight * count
    answer = []
    for value in sums:
        count, remainder = divmod(value, factorial(n))
        if remainder:
            raise ValueError('nonintegral Burnside average')
        answer.append(count)
    return answer


start = time.monotonic()
print(run(['--self-test']).stderr.strip(), flush=True)
for n in range(1, 9):
    data = subprocess.run([GENG, '-q', str(n)], capture_output=True, text=True,
                          check=True, timeout=30).stdout
    lines = data.splitlines()
    all_counts = [0] * (n * (n - 1) // 2 + 1)
    free_counts = all_counts.copy()
    decisions = []
    for line in lines:
        a = decode(line)
        edges = sum(row.bit_count() for row in a) // 2
        reject = bad(a)
        all_counts[edges] += 1
        free_counts[edges] += not reject
        decisions.append(int(reject))
    for mode, expected in [('--all-classes', all_counts), ('--classes', free_counts)]:
        actual = [int(s.split()[1]) for s in run([mode, n]).stdout.splitlines()]
        if actual != expected:
            raise ValueError('canonical class count mismatch: n=%d, %s' % (n, mode))
    if all_counts != burnside(n):
        raise ValueError('Burnside/geng count mismatch')
    actual = list(map(int, run(['--filter'], data).stdout.splitlines()))
    if actual != decisions:
        raise ValueError('independent predicate mismatch')
print('Canonical classes by edge count, Burnside, geng, and independent Python five-subset filter agree through n=8.', flush=True)
expected = [0, 0, 0, 0, 3, 7, 11, 15, 22, 29, 37, 45, 54, 63]
for procs in (1, 2, 8):
    values = list(map(int, run([14, procs]).stdout.strip().split(', ')))
    if values != expected:
        raise ValueError('published-prefix/process-count disagreement')
print('Exact first 14 values agree for 1, 2 and 8 processes.', flush=True)
for args in ([0], [-1], [41], [10**100], [1, 0], [1, 65], ['bad'],
             ['--classes', 9], ['--all-classes', 0]):
    r = subprocess.run([EXE, *map(str, args)], capture_output=True, text=True, timeout=10)
    if not r.returncode:
        raise ValueError('invalid input accepted')
for data in ('', '?\n', 'A\n', 'A?\ntruncated', 'A@\n', '~\n'):
    r = subprocess.run([EXE, '--filter'], input=data, capture_output=True, text=True, timeout=10)
    if data and r.returncode == 0:
        raise ValueError('malformed graph6 accepted')
# Representation boundary: graph6 for empty and complete graphs on 40 vertices.
for complete, expected_bad in ((False, 0), (True, 1)):
    bits = 40 * 39 // 2
    payload = ''.join(chr(63 + (sum(1 << (5-j) for j in range(min(6, bits-i))) if complete else 0))
                      for i in range(0, bits, 6))
    if run(['--filter'], chr(63 + 40) + payload + '\n').stdout.strip() != str(expected_bad):
        raise ValueError('40-vertex graph6 boundary failed')
print('Malformed CLI/graph6 and 40-vertex filter boundaries passed.', flush=True)
# Deliberately interrupt an owned long run; only its fully completed prefix
# may be emitted, with a nonzero status. Never signal an unrelated process.
p = subprocess.Popen([EXE, '40', '2'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
time.sleep(0.2)
p.terminate()
out, err = p.communicate(timeout=10)
if p.returncode == 0:
    raise ValueError('interruption returned success')
values = list(map(int, out.strip().split(', '))) if out.strip() else []
if values[:min(14, len(values))] != expected[:min(14, len(values))]:
    raise ValueError('interrupted prefix mismatch')
print('Owned-worker interruption returns nonzero and preserves only completed terms.', flush=True)
print('All checks passed in %.2fs.' % (time.monotonic() - start))
