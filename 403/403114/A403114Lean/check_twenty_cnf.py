#!/usr/bin/env python3
"""Compare two CNFs with the clause data exported by the proved Lean generator.

This is an ordinary computation check, not a Lean kernel certificate of the
concrete comparison. Inputs are read only. No SAT solver is invoked.
"""
from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile


def read_cnf(path: Path) -> tuple[int, list[list[int]]]:
    header = None
    clauses = []
    pending = []
    for line in path.read_text(encoding="ascii").splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            if header is not None or len(words) != 4 or words[1] != "cnf":
                raise ValueError("invalid or duplicate DIMACS header")
            if not all(re.fullmatch(r"[0-9]+", w) for w in words[2:]):
                raise ValueError("invalid DIMACS counts")
            header = tuple(map(int, words[2:]))
            continue
        if header is None:
            raise ValueError("clause before DIMACS header")
        for word in words:
            if not re.fullmatch(r"[+-]?[0-9]+", word):
                raise ValueError("invalid integer literal")
            k = int(word)
            if k == 0:
                clauses.append(pending)
                pending = []
            else:
                if abs(k) > header[0]:
                    raise ValueError("literal outside declared variable range")
                pending.append(k)
    if pending or header is None or len(clauses) != header[1]:
        raise ValueError("unterminated clause or header/count mismatch")
    return header[0], clauses


def clause_family(clauses: list[list[int]]) -> frozenset[frozenset[int]]:
    # Python sets resolve hash collisions by exact integer/set equality.
    return frozenset(frozenset(cl) for cl in clauses)


def validate_export(obj: object, case: int) -> tuple[int, list[list[int]]]:
    if not isinstance(obj, dict) or set(obj) != {"case", "variables", "clauses"}:
        raise ValueError("invalid exporter record")
    n, cs = obj["variables"], obj["clauses"]
    if type(obj["case"]) is not int or obj["case"] != case or type(n) is not int or n < 0:
        raise ValueError("invalid exporter case or variable count")
    if not isinstance(cs, list):
        raise ValueError("invalid exporter clause list")
    for cl in cs:
        if not isinstance(cl, list) or any(type(k) is not int or k == 0 or abs(k) > n for k in cl):
            raise ValueError("invalid exporter literal")
    return n, cs


def export_cases(output: Path, log: Path, timeout: float) -> None:
    if os.name != "posix":
        raise RuntimeError("this runner requires POSIX process groups")
    with output.open("w", encoding="utf-8") as out, log.open("w", encoding="utf-8") as err:
        proc = subprocess.Popen(
            ["lake", "env", "lean", "--run", "export_twenty_cnf.lean"],
            cwd=Path(__file__).resolve().parent, stdout=out, stderr=err,
            start_new_session=True,
        )
        try:
            code = proc.wait(timeout=timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
            raise RuntimeError("export stopped; comparison is incomplete") from None
    if code:
        raise RuntimeError("Lean exporter failed: " + log.read_text(encoding="utf-8")[-1600:])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case0", type=Path)
    parser.add_argument("case1", type=Path)
    parser.add_argument("--timeout", type=float, default=180.0)
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be finite and positive")
    inputs = [read_cnf(args.case0), read_cnf(args.case1)]
    with tempfile.TemporaryDirectory(prefix="a403114-cnf-check-") as tmp:
        root = Path(tmp)
        export_cases(root / "export.jsonl", root / "export.log", args.timeout)
        lines = (root / "export.jsonl").read_text(encoding="utf-8").splitlines()
        if len(lines) != 2:
            raise ValueError("exporter must produce exactly two records")
        for case, (line, (input_n, actual)) in enumerate(zip(lines, inputs, strict=True)):
            n, generated = validate_export(json.loads(line), case)
            if n != input_n:
                raise ValueError(f"case {case}: variable counts differ")
            expected_family, actual_family = clause_family(generated), clause_family(actual)
            if expected_family != actual_family:
                raise ValueError(f"case {case}: clause families differ: "
                                 f"missing={len(expected_family - actual_family)}, "
                                 f"extra={len(actual_family - expected_family)}")
            print(f"case {case}: MATCH; variables={n}, generated={len(generated)}, "
                  f"input={len(actual)}, distinct={len(actual_family)}")


if __name__ == "__main__":
    main()
