#!/usr/bin/env python3
"""A403276: maximum size of a subset A of {1,...,N} with no sum of two
or more consecutive elements (in increasing order) belonging to A.
This is the extremal quantity in the remarks on Erdős Problem 867.

Usage: python3 403276_01.py [-v] [-c K] [-b FILE] [--verify-existing] [M]
M defaults to 100; supported range: 1..150 (a resource guard, not a
mathematical limit). Install the dependency with: python3 -m pip install ortools
Default output: one comma-separated sequence. -v: stdout is N a(N),
with witnesses and timings on stderr. -c K additionally runs the original
list-based exhaustive search for all requested N <= K, including cached terms.

Mathematical reasons for the search and its bounds:
(1) a(N-1) <= a(N) <= a(N-1)+1, with a(0)=0. A valid set in 1..N-1
remains valid in 1..N. Removing the largest element N leaves an initial
segment, so cannot introduce a new consecutive sum. Any increase therefore
has a witness of size a(N-1)+1 containing N. This does not assert heredity
under deletion of an arbitrary interior element.
(2) A intersected with 1..m is an initial segment of A and is valid;
its size is at most the previously certified a(m).
(3) For integers 1 <= a < b <= N, put A intersect [a,b]={b_1<...<b_k}.
For k>=1 the k-1 adjacent-pair sums are distinct, are absent from A,
and lie in J=[2a+1,2b-1], which has 2(b-a)-1 integers. Hence
k+|A intersect J| <= 2(b-a). For k=0 the inequality follows directly
from |J|=2(b-a)-1. Since A is contained in 1..N, intersecting J with
1..N leaves its intersection with A unchanged. Thus the implemented bound is
|A intersect [a,b]|+|A intersect [2a+1,min(2b-1,N)]| <= 2(b-a).
The restriction a<b is essential.
(4) The CP-SAT auxiliary e(p,q,v) represents a selected p with the sum
of A intersect [p,q] equal to v. The clauses propagate this assertion when
q+1 is skipped or selected, and forbid selecting a resulting sum with at
least two terms. Every actual partial sum <=N is forced true by induction.
Conversely, assigning only the actual partial sums true satisfies the clauses
for every valid A. Sums >N can be discarded because all elements are positive.
Bounds (2) and (3) only strengthen the search for the same sets.

CP-SAT uses one worker and a fixed seed. Its feasible witnesses are checked
by direct integer summation. An INFEASIBLE answer is never used alone:
a separate ascending, integer-bitset exhaustive search must also find no
witness. Its only bounds are (1), the permanently forbidden sums, and the
number of available integers. Thus no probabilistic primality test or
unverified solver upper bound is used for an emitted term. Unknown solver
status or disagreement stops before advancing the saved prefix.

-b FILE uses FILE.checkpoint.json as the authoritative verified state and
FILE as its b-file mirror. Both are atomically replaced; the checkpoint is
saved first, allowing recovery after a failed mirror update. A stable
FILE.lock excludes concurrent runs (POSIX/macOS/Linux; do not delete it).
Symlink aliases of FILE resolve to the same lock; hard-linked outputs and
symlink checkpoint/lock files are rejected. Output names ending in .lock or
.checkpoint.json (case-insensitive, including symlink targets) are reserved,
so one run cannot replace another run's sidecar. Smaller M never shortens saved data.
A nonempty legacy b-file without a checkpoint is refused without modification.
--verify-existing explicitly checks every legacy term by independent exhaustive
search before importing it. It may take a long time. Checkpoints bind their
verification algorithm and data by SHA-256. The algorithm identity is captured
once at module load after comparing the parsed source with the loaded function
code, and does not change if the source file is edited during a run.
This detects accidental changes,
not a hostile party deliberately manufacturing a matching checkpoint.

The previous version reported values through N=90; its timing claims are
not measurements of this version, which includes independent upper checks.
"""
import argparse
import ast
import contextlib
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
import types

MAX_N = 150
MAX_FILE_BYTES = 4 * 1024 * 1024
SCHEMA = "A403276-certified-prefix-v1"

def is_valid(A):
    """A（昇順）の 2 項以上の連続した和が A に入らないかを直接確かめる。"""
    S = set(A)
    for i in range(len(A)):
        s = A[i]
        for j in range(i + 1, len(A)):
            s += A[j]
            if s > A[-1]:
                break
            if s in S:
                return False
    return True


def brute_force(N, target):
    """N を含む大きさ target の条件を満たす集合があるか（素朴な全探索、照合用）。"""
    best = None

    def rec(A, forb, suf, x):
        nonlocal best
        if best is not None:
            return
        if len(A) + (N - x + 1) < target:
            return
        if len(A) == target - 1:
            if N not in forb:                       # N で終わる和は N より大きいので調べなくてよい
                best = A + [N]
            return
        for y in range(x, N):
            if len(A) + 1 + (N - y) < target:
                break
            if y in forb:
                continue
            nsuf = [s + y for s in suf]
            rec(A + [y], forb | {s for s in nsuf if s <= N}, [s for s in nsuf if s <= N] + [y], y + 1)
            if best is not None:
                return
    rec([], set(), [], 1)
    return best


def search(N, target, f, hint):
    """Return a CP-SAT candidate; None alone is not a certified upper bound."""
    if (type(N) is not int or not 1 <= N <= MAX_N
            or type(target) is not int or not 1 <= target <= N
            or type(f) is not list or len(f) != N or type(f[0]) is not int or f[0] != 0):
        raise ValueError("invalid CP-SAT search inputs")
    if any(type(v) is not int or not 1 <= v <= k
           or v - f[k - 1] not in (0, 1) for k, v in enumerate(f[1:], 1)):
        raise ValueError("invalid previously verified values")
    try:
        from ortools.sat.python import cp_model
    except ImportError as exc:
        raise RuntimeError("Install OR-tools with: python3 -m pip install ortools") from exc
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar("x%d" % v) for v in range(1, N + 1)]
    e = {}
    for p in range(1, N + 1):                      # 事実 (4)
        e[(p, p, p)] = m.NewBoolVar("")
        m.AddBoolOr([x[p].Not(), e[(p, p, p)]])
        frontier = [p]
        for q in range(p, N):
            nxt = set()
            for v in frontier:
                ev = e[(p, q, v)]
                for w in (v, v + q + 1):
                    if w <= N and (p, q + 1, w) not in e:
                        e[(p, q + 1, w)] = m.NewBoolVar("")
                m.AddBoolOr([ev.Not(), x[q + 1], e[(p, q + 1, v)]])
                nxt.add(v)
                if v + q + 1 <= N:
                    m.AddBoolOr([ev.Not(), x[q + 1].Not(), e[(p, q + 1, v + q + 1)]])
                    m.AddBoolOr([ev.Not(), x[q + 1].Not(), x[v + q + 1].Not()])
                    nxt.add(v + q + 1)
            frontier = sorted(nxt)
    m.Add(sum(x[1:]) >= target)                    # 事実 (1)
    m.Add(x[N] == 1)
    for k in range(1, N):                          # 事実 (2)
        if f[k] < k:
            m.Add(sum(x[1:k + 1]) <= f[k])
    for a in range(1, N + 1):                      # 事実 (3)
        for b in range(a + 1, N + 1):
            hi = min(2 * b - 1, N)
            if 2 * a + 1 > hi:
                break
            m.Add(sum(x[a:b + 1]) + sum(x[2 * a + 1:hi + 1]) <= 2 * (b - a))
    for v in range(1, N):                          # 前の N の最大集合を出発点の候補に（結果には影響しない）
        m.AddHint(x[v], 1 if v in hint else 0)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 0
    status = solver.Solve(m)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [v for v in range(1, N + 1) if solver.Value(x[v])]
    if status == cp_model.INFEASIBLE:
        return None
    raise RuntimeError("CP-SAT returned status %s for N = %d" % (solver.StatusName(status), N))


def independent_search(N, target):
    """Exact ascending search, independently of CP-SAT and its auxiliary model.

    Chosen elements are increasing. A new sum ending at y is permanently
    forbidden as a future selected element. Future choices cannot remove such
    sums. Available-bit count is therefore an upper bound on further choices.
    N is appended last: sums ending at N exceed N, so only its forbidden bit
    needs checking. All possible smaller choices are exhausted otherwise.
    """
    if type(N) is not int or not 1 <= N <= MAX_N:
        raise ValueError("N outside the supported range")
    if type(target) is not int or target < 1:
        raise ValueError("target must be a positive integer")
    if target > N:
        return None
    limit = (1 << (N + 1)) - 2
    last = 1 << N
    chosen = []

    def visit(start, forbidden):
        available = limit & ~((1 << start) - 1) & ~forbidden
        need = target - len(chosen)
        if not available & last or available.bit_count() < need:
            return None
        if need == 1:
            return chosen + [N]
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            y = bit.bit_length() - 1
            if y == N:
                break
            more_forbidden = forbidden
            total = y
            for earlier in reversed(chosen):
                total += earlier
                if total > N:
                    break
                more_forbidden |= 1 << total
            chosen.append(y)
            result = visit(y + 1, more_forbidden)
            chosen.pop()
            if result is not None:
                return result
        return None

    return visit(1, 0)


def check_witness(N, value, A):
    if (type(A) is not list or any(type(v) is not int for v in A)
            or len(A) != value or A != sorted(set(A))
            or any(not 1 <= v <= N for v in A) or not is_valid(A)):
        raise ValueError("invalid witness for N=%d" % N)


def compute_next(N, rows):
    """Extend a trusted verified prefix; never certify a bare solver result."""
    if type(N) is not int or not 1 <= N <= MAX_N or len(rows) != N - 1:
        raise ValueError("invalid next index")
    _validate_rows(rows)
    previous = rows[-1]["value"] if rows else 0
    target = previous + 1
    f = [0] + [r["value"] for r in rows]
    hint = set(rows[-1]["witness"]) if rows else set()
    A = search(N, target, f, hint)
    if A is not None:
        check_witness(N, target, A)
        if N not in A:
            raise RuntimeError("an increasing witness must contain N")
        return {"n": N, "value": target, "witness": A,
                "proof": "increase-witness"}
    if independent_search(N, target) is not None:
        raise RuntimeError("CP-SAT disagrees with the independent exhaustive search")
    A = list(rows[-1]["witness"]) if rows else []
    check_witness(N, previous, A)
    return {"n": N, "value": previous, "witness": A,
            "proof": "independent-no-increase"}


def check_exhaustive(row, previous):
    B = brute_force(row["n"], previous + 1)
    if (B is not None) != (row["value"] == previous + 1):
        raise RuntimeError("list-based exhaustive search disagrees at N=%d" % row["n"])
    if B is not None:
        check_witness(row["n"], previous + 1, B)


def _canonical(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def _normalised_code(code):
    """Compare compiled functions without file paths or line-number metadata."""
    constants = tuple(_normalised_code(value) if isinstance(value, types.CodeType)
                      else value for value in code.co_consts)
    return code.replace(co_consts=constants, co_filename="<verification>",
                        co_firstlineno=1, co_linetable=b"")


def _capture_algorithm_digest():
    # Capture once, before computation or state-file access. Verify that the
    # parsed source describes the functions actually loaded by this process;
    # abort if an edit raced with module loading. Keep the existing AST digest
    # format so unchanged mathematical code retains its checkpoint identity.
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    names = {"is_valid", "independent_search", "check_witness", "compute_next"}
    body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in names]
    if len(body) != len(names):
        raise RuntimeError("verification functions are missing")
    module = ast.Module(body=body, type_ignores=[])
    compiled = compile(module, "<verification>", "exec", dont_inherit=True,
                       optimize=sys.flags.optimize)
    functions = {value.co_name: value for value in compiled.co_consts
                 if isinstance(value, types.CodeType)}
    for name in names:
        loaded = globals().get(name)
        if (not isinstance(loaded, types.FunctionType) or name not in functions
                or _normalised_code(loaded.__code__) != _normalised_code(functions[name])):
            raise RuntimeError("source changed while loading verification functions; restart")
    text = ast.dump(module, include_attributes=False)
    return hashlib.sha256(text.encode()).hexdigest()


_LOADED_ALGORITHM_DIGEST = _capture_algorithm_digest()


def _algorithm_digest():
    # Later edits to the source file cannot relabel an already running verifier.
    return _LOADED_ALGORITHM_DIGEST


def _read_bytes(path):
    if path.is_symlink():
        raise ValueError("symlink state files are not supported")
    info = path.stat()
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise ValueError("state files must be regular files without hard links")
    with path.open("rb") as fp:
        data = fp.read(MAX_FILE_BYTES + 1)
    if len(data) > MAX_FILE_BYTES:
        raise ValueError("state file exceeds the size limit")
    return data


def _parse_bfile(text):
    values = [0]
    for line_number, line in enumerate(text.splitlines(), 1):
        fields = line.split()
        if not fields or fields[0].startswith("#"):
            continue
        if (len(fields) != 2 or any(not s.isascii() or not s.isdecimal() for s in fields)
                or any(len(s) > 4 for s in fields)):
            raise ValueError("invalid b-file line %d" % line_number)
        n, value = map(int, fields)
        if (n != len(values) or not 1 <= n <= MAX_N or not 1 <= value <= n
                or value - values[-1] not in (0, 1)):
            raise ValueError("invalid b-file value at line %d" % line_number)
        values.append(value)
    return values


def read_bfile(path):
    """Parse structure only; never establish maximality from a bare b-file."""
    path = Path(path)
    return _parse_bfile(_read_bytes(path).decode("utf-8")) if path.exists() else [0]


def _validate_rows(rows):
    if type(rows) is not list or len(rows) > MAX_N:
        raise ValueError("invalid saved prefix")
    previous = 0
    for n, row in enumerate(rows, 1):
        if type(row) is not dict or set(row) != {"n", "value", "witness", "proof"}:
            raise ValueError("invalid saved row")
        v = row["value"]
        if (type(row["n"]) is not int or row["n"] != n or type(v) is not int
                or not 1 <= v <= n or v - previous not in (0, 1)):
            raise ValueError("invalid saved index or value")
        proof = "increase-witness" if v == previous + 1 else "independent-no-increase"
        if row["proof"] != proof:
            raise ValueError("invalid saved verification kind")
        check_witness(n, v, row["witness"])
        if v == previous + 1 and n not in row["witness"]:
            raise ValueError("increasing witness does not contain N")
        previous = v


def _payload(rows, text):
    _validate_rows(rows)
    if _parse_bfile(text) != [0] + [r["value"] for r in rows]:
        raise ValueError("checkpoint and b-file contents disagree")
    if not rows and text.strip():
        raise ValueError("nonempty b-file with no verified terms")
    return {"schema": SCHEMA, "algorithm": _algorithm_digest(),
            "rows": rows, "bfile_text": text}


def _load_checkpoint(path):
    def reject_constant(value):
        raise ValueError("nonfinite JSON number")
    def unique_object(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError("duplicate JSON key")
            d[k] = v
        return d
    state = json.loads(_read_bytes(path), parse_constant=reject_constant,
                       object_pairs_hook=unique_object)
    if type(state) is not dict or set(state) != {"payload", "sha256"}:
        raise ValueError("invalid checkpoint envelope")
    data = state["payload"]
    if (type(data) is not dict or set(data) != {"schema", "algorithm", "rows", "bfile_text"}
            or data["schema"] != SCHEMA or data["algorithm"] != _algorithm_digest()
            or type(data["bfile_text"]) is not str
            or len(data["bfile_text"].encode("utf-8")) > MAX_FILE_BYTES
            or state["sha256"] != hashlib.sha256(_canonical(data)).hexdigest()):
        raise ValueError("checkpoint schema, algorithm, or checksum mismatch")
    _payload(data["rows"], data["bfile_text"])
    return data["rows"], data["bfile_text"]


def _atomic_write(path, data):
    name = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix="." + path.name + ".",
                                         delete=False) as fp:
            name = fp.name
            fp.write(data)
            fp.flush()
            os.fsync(fp.fileno())
        os.replace(name, path)
        name = None
        fd = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        if name is not None:
            with contextlib.suppress(FileNotFoundError):
                os.unlink(name)


class OutputStore:
    """Own the canonical output lock before any load, recovery, or write."""
    def __init__(self, path):
        candidate = Path(path).expanduser()
        reserved = (".lock", ".checkpoint.json")
        # Reserve the complete sidecar namespace, including case variants and
        # symlink targets, before creating or opening any output artifacts.
        if candidate.name.casefold().endswith(reserved):
            raise ValueError("output names ending in .lock or .checkpoint.json are reserved")
        self.path = candidate.resolve()
        if self.path.name.casefold().endswith(reserved):
            raise ValueError("output target is a reserved lock or checkpoint name")
        self.checkpoint = Path(str(self.path) + ".checkpoint.json")
        self.lock_path = Path(str(self.path) + ".lock")
        self.fd = None

    def __enter__(self):
        import fcntl
        flags = os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW
        fd = os.open(self.lock_path, flags, 0o600)
        try:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                raise ValueError("invalid output lock file")
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise RuntimeError("output is locked by another process") from exc
            self.fd = fd
            return self
        except BaseException:
            os.close(fd)
            raise

    def __exit__(self, *args):
        if self.fd is not None:
            os.close(self.fd)
            self.fd = None

    def _require_lock(self):
        if self.fd is None:
            raise RuntimeError("output lock is required")

    def load(self, verify_existing=False):
        self._require_lock()
        if self.checkpoint.exists() or self.checkpoint.is_symlink():
            rows, text = _load_checkpoint(self.checkpoint)
            expected = text.encode("utf-8")
            if self.path.exists():
                current = _read_bytes(self.path)
                if current == expected:
                    return rows, text
                # A missing suffix or an interrupted final line can be rebuilt
                # from the authoritative state. Never discard an extra row.
                if not expected.startswith(current):
                    raise ValueError("b-file does not match its checkpoint; unchanged")
            _atomic_write(self.path, expected)
            return rows, text
        if not self.path.exists():
            return [], ""
        text = _read_bytes(self.path).decode("utf-8")
        values = _parse_bfile(text)
        if len(values) == 1 and not text.strip():
            return [], text
        if not verify_existing:
            raise ValueError("legacy b-file has no checkpoint; unchanged; "
                             "use --verify-existing to verify and import it")
        rows = []
        for n, expected_value in enumerate(values[1:], 1):
            previous = rows[-1]["value"] if rows else 0
            A = independent_search(n, previous + 1)
            value = previous + (A is not None)
            if value != expected_value:
                raise ValueError("legacy b-file is incorrect at N=%d; unchanged" % n)
            row = {"n": n, "value": value,
                   "witness": A if A is not None else list(rows[-1]["witness"]),
                   "proof": "increase-witness" if A is not None else "independent-no-increase"}
            check_witness(n, value, row["witness"])
            rows.append(row)
        self.save(rows, text)
        return rows, text

    def save(self, rows, text):
        self._require_lock()
        for path in (self.path, self.checkpoint):
            if path.exists() or path.is_symlink():
                _read_bytes(path)  # reject symlinks, hard links, and oversized files
        if self.checkpoint.exists() or self.checkpoint.is_symlink():
            old_rows, old_text = _load_checkpoint(self.checkpoint)
            if (len(rows) < len(old_rows) or rows[:len(old_rows)] != old_rows
                    or not text.startswith(old_text)):
                raise ValueError("refusing to shorten or replace a verified prefix")
        data = _payload(rows, text)
        state = {"payload": data, "sha256": hashlib.sha256(_canonical(data)).hexdigest()}
        encoded = _canonical(state) + b"\n"
        if len(encoded) > MAX_FILE_BYTES:
            raise ValueError("checkpoint exceeds the size limit")
        _atomic_write(self.checkpoint, encoded)
        _atomic_write(self.path, text.encode("utf-8"))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-v", action="store_true", help="tabular stdout and stderr diagnostics")
    parser.add_argument("-c", type=int, default=0, metavar="K", help="extra exhaustive checks, including cached terms")
    parser.add_argument("-b", type=Path, metavar="FILE", help="b-file plus authoritative checkpoint")
    parser.add_argument("--verify-existing", action="store_true", help="explicitly verify/import a legacy b-file")
    parser.add_argument("M", nargs="?", type=int, default=100)
    args = parser.parse_args(argv)
    if not 1 <= args.M <= MAX_N or not 0 <= args.c <= MAX_N:
        parser.error("need 1 <= M <= %d and 0 <= K <= %d" % (MAX_N, MAX_N))
    if args.verify_existing and args.b is None:
        parser.error("--verify-existing requires -b FILE")
    manager = OutputStore(args.b) if args.b is not None else contextlib.nullcontext(None)
    with manager as store:
        rows, text = store.load(args.verify_existing) if store else ([], "")
        # -c applies to requested cached rows too, before printing any of them.
        for i, row in enumerate(rows[:min(args.c, args.M)]):
            check_exhaustive(row, rows[i - 1]["value"] if i else 0)
        first = True
        for row in rows[:args.M]:
            print(("%d %d" % (row["n"], row["value"])) if args.v
                  else ("" if first else ", ") + str(row["value"]),
                  end="\n" if args.v else "", flush=True)
            first = False
        start = time.monotonic()
        for N in range(len(rows) + 1, args.M + 1):
            t = time.monotonic()
            row = compute_next(N, rows)
            if N <= args.c:
                check_exhaustive(row, rows[-1]["value"] if rows else 0)
            new_rows = rows + [row]
            new_text = text + ("\n" if text and not text.endswith("\n") else "")
            new_text += "%d %d\n" % (N, row["value"])
            if store:
                store.save(new_rows, new_text)
            rows, text = new_rows, new_text
            if args.v:
                print("[N=%d: a(N)=%d; %s; set %s; %.2fs, total %.2fs]" %
                      (N, row["value"], row["proof"], " ".join(map(str, row["witness"])),
                       time.monotonic() - t, time.monotonic() - start), file=sys.stderr)
            print(("%d %d" % (N, row["value"])) if args.v
                  else ("" if first else ", ") + str(row["value"]),
                  end="\n" if args.v else "", flush=True)
            first = False
        if not args.v:
            print()
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\nInterrupted; resume from the last saved checkpoint.", file=sys.stderr)
        sys.exit(130)
    except (OSError, ValueError, RuntimeError, RecursionError) as exc:
        print("Error: %s" % exc, file=sys.stderr)
        sys.exit(1)
