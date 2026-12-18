#!/usr/bin/env python3
"""Run the fresh packing exclusions used by 403799_01.c.

The research programs are supplied by directory, not installed by this
driver. Input is a catalogue of Steiner triple systems for n=14. For
n=15 the programs generate all systems and packings at run time.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile


PREFIX = "2026-12-18-n15-"
BATCH_LINE = re.compile(
    r"system=(\d+) packings=(\d+) checked=(\d+) nonempty=(\d+) covers=(\d+)"
)
TOTAL_LINE = re.compile(r"packings=(\d+) checked=(\d+) nonempty=(\d+) covers=(\d+)")


def compile_solver(directory, build, name):
    source = directory / f"{PREFIX}{name}.cpp"
    exe = build / name
    # On macOS, pair the compiler and C++ headers from the selected
    # Apple SDK. A clang++ earlier on PATH may belong to Conda.
    compiler = ["clang++"]
    if sys.platform == "darwin":
        compiler = ["/usr/bin/xcrun", "--sdk", "macosx", "clang++"]
    subprocess.run(
        [
            *compiler, "-O3", "-std=c++17", "-Wall", "-Wextra", "-Wpedantic",
            "-Wconversion", "-Wshadow", "-Werror", str(source), "-o", str(exe),
        ],
        check=True,
    )
    return exe


def run_research(directory, name, args):
    subprocess.run(
        [sys.executable, "-B", str(directory / name), *map(str, args)], check=True
    )


def check_batched_system(exe, system_id, triples, expected):
    # The fast solvers take the identity automorphism. They visit every
    # packing, so the direct count must equal the independent polynomial
    # count for this system. Successful exit also certifies that every
    # cover found was reconstructed and failed the four-vertex test.
    data = " ".join(map(str, (system_id, *triples, 1, *range(15)))) + "\n"
    result = subprocess.run(
        [str(exe), "64"], input=data, text=True, stdout=subprocess.PIPE, check=True,
    )
    lines = result.stdout.splitlines()
    if len(lines) != 2:
        raise ValueError(f"unexpected number of output lines for system {system_id}")
    system_row, total_row = BATCH_LINE.fullmatch(lines[0]), TOTAL_LINE.fullmatch(lines[1])
    if system_row is None or total_row is None:
        raise ValueError(f"malformed output for system {system_id}")
    actual_id, packings, checked, nonempty, covers = map(int, system_row.groups())
    if (
        actual_id != system_id
        or packings != expected
        or nonempty != checked
        or not 0 <= checked <= packings
        or covers < nonempty
        or bool(covers) != bool(nonempty)
        or tuple(map(int, total_row.groups())) != (packings, checked, nonempty, covers)
    ):
        raise ValueError(f"inconsistent packing or cover counts for system {system_id}")


def exclude_batched(exe, b, systems, counts, workers):
    print(f"n=15: checking all systems for t=3, B={b}", flush=True)
    order = sorted(counts, key=lambda i: -counts[i][b - 30])
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = [
            pool.submit(check_batched_system, exe, i, systems[i], counts[i][b - 30])
            for i in order
        ]
        for done, job in enumerate(as_completed(jobs), 1):
            job.result()
            if done % 25 == 0 or done == len(jobs):
                print(f"B={b}: {done}/{len(jobs)} systems checked", flush=True)


def exclude_thirteen_colors(directory, workers):
    if shutil.which("labelg") is None:
        raise ValueError("nauty labelg is required on PATH")
    python_names = ("six", "five", "four", "three", "full-colours")
    for name in python_names:
        path = directory / f"{PREFIX}{name}.py"
        if not path.is_file():
            raise ValueError(f"missing research driver: {path.name}")
    with tempfile.TemporaryDirectory(prefix="a403799-proof-") as temporary:
        build = Path(temporary)
        executables = {
            name: compile_solver(directory, build, name)
            for name in ("six", "five", "four", "three", "three-count", "batch31", "partition")
        }
        for name, case in (("six", ">= 6"), ("five", "= 5"), ("four", "= 4")):
            print(f"n=15: checking t {case}", flush=True)
            exe = executables[name]
            if name == "six":
                args = [exe]
            elif name == "five":
                args = [exe, "--workers", workers, "--check"]
            else:
                args = ["--solver", exe, "--workers", workers]
            run_research(directory, f"{PREFIX}{name}.py", args)

        methods = runpy.run_path(str(directory / f"{PREFIX}three.py"))
        systems = methods["systems"]()
        if len(systems) != 251 or len(set(systems)) != len(systems):
            raise ValueError("incomplete or repeated three-class system list")

        order = list(range(len(systems)))
        counter = executables["three-count"]
        counts = methods["run"](systems, [str(counter)], workers, 6, order)
        if set(counts) != set(order):
            raise ValueError("incomplete independent packing counts")

        print("n=15: checking t=3, B=32..35", flush=True)
        exe = executables["three"]
        order.sort(key=lambda i: -sum(counts[i][2:]))
        results = methods["run"](systems, [str(exe), "2", "5"], workers, 18, order)
        methods["check"](counts, results, 32, 35, False)

        for b, name in ((31, "batch31"), (30, "partition")):
            exe = executables[name]
            exclude_batched(exe, b, systems, counts, workers)
    print("n=15: excluded 13 colors across all packing cases", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(14, 15))
    parser.add_argument("erdos_dir", type=Path)
    parser.add_argument("sts15_file", type=Path)
    parser.add_argument("workers", type=int)
    args = parser.parse_args()
    if not 1 <= args.workers <= 256:
        parser.error("workers must be in 1..256")

    directory = args.erdos_dir.resolve()
    catalogue = args.sts15_file.resolve()
    if not directory.is_dir() or not catalogue.is_file():
        parser.error("provide the research directory and the STS(15) catalogue")

    try:
        if args.n == 14:
            run_research(directory, "2026-12-18-n14-packing.py", [catalogue])
        else:
            exclude_thirteen_colors(directory, args.workers)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Packing exclusion failed: {error}\n")


if __name__ == "__main__":
    main()

