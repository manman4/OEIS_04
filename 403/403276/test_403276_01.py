"""Regression tests using temporary files only. Run with the OR-tools Python:
python3 -B test_403276_01.py
"""
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SOURCE = Path(__file__).with_name("403276_01.py")
spec = importlib.util.spec_from_file_location("sequence403276", SOURCE)
seq = importlib.util.module_from_spec(spec)
spec.loader.exec_module(seq)


def direct(A):
    S = set(A)
    return all(sum(A[i:j]) not in S for i in range(len(A))
               for j in range(i + 2, len(A) + 1))


def make_rows(n):
    rows = []
    for k in range(1, n + 1):
        previous = rows[-1]["value"] if rows else 0
        A = seq.independent_search(k, previous + 1)
        rows.append({"n": k, "value": previous + (A is not None),
                     "witness": A if A is not None else rows[-1]["witness"].copy(),
                     "proof": "increase-witness" if A is not None else "independent-no-increase"})
    return rows


def text_of(rows):
    return "".join("%d %d\n" % (r["n"], r["value"]) for r in rows)


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="a403276-test-")
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / "bfile.txt"

    def run_main(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = seq.main(list(map(str, args)))
        self.assertEqual(status, 0)
        return out.getvalue(), err.getvalue()

    def seed(self, n=3):
        rows = make_rows(n)
        with seq.OutputStore(self.path) as store:
            store.save(rows, text_of(rows))
        return rows

    def test_direct_definition(self):
        for n in range(1, 15):
            sizes, optimum = set(), 0
            for mask in range(1 << n):
                A = [i + 1 for i in range(n) if mask >> i & 1]
                ok = direct(A)
                self.assertEqual(seq.is_valid(A), ok)
                if ok:
                    optimum = max(optimum, len(A))
                    if n in A:
                        sizes.add(len(A))
            for target in range(1, n + 1):
                for search in (seq.independent_search, seq.brute_force):
                    A = search(n, target)
                    self.assertEqual(A is not None, target in sizes)
                    if A is not None:
                        self.assertTrue(direct(A))
                        self.assertEqual(len(A), target)
                        self.assertIn(n, A)
            self.assertEqual(make_rows(n)[-1]["value"], optimum)

    def test_real_cp_sat_and_resume(self):
        expected = make_rows(25)
        output, _ = self.run_main("-v", "-c", 14, 25)
        self.assertEqual(output, text_of(expected))
        self.run_main("-b", self.path, 12)
        output, _ = self.run_main("-b", self.path, "-v", "-c", 14, 25)
        self.assertEqual(output, text_of(expected))
        before = self.path.read_bytes()
        with mock.patch.object(seq, "brute_force", wraps=seq.brute_force) as checks:
            output, _ = self.run_main("-b", self.path, "-c", 6, 6)
            self.assertEqual(checks.call_count, 6)
        self.assertEqual(output.strip(), ", ".join(str(r["value"]) for r in expected[:6]))
        self.assertEqual(self.path.read_bytes(), before)

    def test_solver_disagreement_does_not_advance(self):
        with mock.patch.object(seq, "search", return_value=None):
            with self.assertRaises(RuntimeError):
                self.run_main("-b", self.path, 1)
        self.assertFalse(self.path.exists())
        self.assertFalse(Path(str(self.path) + ".checkpoint.json").exists())

    def test_unknown_solver_does_not_advance(self):
        from ortools.sat.python import cp_model
        class Unknown:
            def __init__(self):
                self.parameters = type("Parameters", (), {})()
            def Solve(self, model):
                return cp_model.UNKNOWN
            def StatusName(self, status):
                return "UNKNOWN"
        with mock.patch.object(cp_model, "CpSolver", Unknown):
            with self.assertRaises(RuntimeError):
                self.run_main("-b", self.path, 1)
        self.assertFalse(self.path.exists())

    def test_legacy_requires_explicit_import(self):
        original = "# preserve this header\n1 1\n2 2"
        self.path.write_text(original)
        with self.assertRaises(ValueError):
            self.run_main("-b", self.path, 4)
        self.assertEqual(self.path.read_text(), original)
        self.run_main("-b", self.path, "--verify-existing", 4)
        self.assertTrue(self.path.read_text().startswith(original + "\n"))
        self.assertEqual(seq.read_bfile(self.path), [0, 1, 2, 2, 3])

    def test_bad_legacy_unchanged(self):
        for content in ("1 0\n", "1 1\n2 2\n3 3\n", "1 1\n2", "1 1 extra\n"):
            self.path.write_text(content)
            with self.assertRaises(ValueError):
                self.run_main("-b", self.path, "--verify-existing", "-c", 1, 1)
            self.assertEqual(self.path.read_text(), content)
            self.assertFalse(Path(str(self.path) + ".checkpoint.json").exists())

    def test_checkpoint_corruption_unchanged(self):
        self.seed()
        checkpoint = Path(str(self.path) + ".checkpoint.json")
        good = checkpoint.read_bytes()
        mirror = self.path.read_bytes()
        for key, value in (("value", True), ("value", 1.0), ("n", 151),
                           ("witness", [2, 1]), ("proof", "unchecked")):
            state = json.loads(good)
            state["payload"]["rows"][0][key] = value
            state["sha256"] = hashlib.sha256(seq._canonical(state["payload"])).hexdigest()
            broken = seq._canonical(state)
            checkpoint.write_bytes(broken)
            with self.assertRaises(ValueError):
                self.run_main("-b", self.path, 1)
            self.assertEqual(checkpoint.read_bytes(), broken)
            self.assertEqual(self.path.read_bytes(), mirror)
        checkpoint.write_bytes(good)

    def test_partial_or_missing_mirror_recovers(self):
        self.seed()
        expected = self.path.read_bytes()
        for partial in (b"", b"1 1\n", b"1 1\n2"):
            self.path.write_bytes(partial)
            self.run_main("-b", self.path, 1)
            self.assertEqual(self.path.read_bytes(), expected)
        self.path.unlink()
        self.run_main("-b", self.path, 1)
        self.assertEqual(self.path.read_bytes(), expected)
        self.path.write_bytes(expected + b"4 3\n")
        with self.assertRaises(ValueError):
            self.run_main("-b", self.path, 1)
        self.assertEqual(self.path.read_bytes(), expected + b"4 3\n")

    def test_failed_checkpoint_replace_keeps_old_state(self):
        self.seed(2)
        checkpoint = Path(str(self.path) + ".checkpoint.json")
        before = checkpoint.read_bytes(), self.path.read_bytes()
        rows = make_rows(3)
        with seq.OutputStore(self.path) as store:
            with mock.patch.object(seq.os, "replace", side_effect=OSError("test fault")):
                with self.assertRaises(OSError):
                    store.save(rows, text_of(rows))
        self.assertEqual((checkpoint.read_bytes(), self.path.read_bytes()), before)
        self.assertEqual(sorted(p.name for p in self.path.parent.iterdir()),
                         sorted([self.path.name, checkpoint.name, self.path.name + ".lock"]))

    def test_interrupt_after_checkpoint_commit_recovers(self):
        for index, failure in enumerate((OSError("mirror fault"), KeyboardInterrupt())):
            self.path = self.path.with_name("interruption-%d.txt" % index)
            self.seed(2)
            rows = make_rows(3)
            original_write = seq._atomic_write
            def fail_mirror(path, data):
                if path == self.path.resolve():
                    raise failure
                return original_write(path, data)
            with seq.OutputStore(self.path) as store:
                with mock.patch.object(seq, "_atomic_write", side_effect=fail_mirror):
                    with self.assertRaises(type(failure)):
                        store.save(rows, text_of(rows))
            self.run_main("-b", self.path, 1)
            self.assertEqual(self.path.read_text(), text_of(rows))

    def test_direct_save_cannot_shorten_prefix(self):
        self.seed(4)
        before = self.path.read_bytes()
        with seq.OutputStore(self.path) as store:
            short = make_rows(2)
            with self.assertRaises(ValueError):
                store.save(short, text_of(short))
        self.assertEqual(self.path.read_bytes(), before)

    def test_real_process_lock_and_symlink_alias(self):
        alias = self.path.with_name("alias.txt")
        alias.symlink_to(self.path)
        code = ("import importlib.util,sys; "
                "s=importlib.util.spec_from_file_location('s',sys.argv[1]); "
                "m=importlib.util.module_from_spec(s);s.loader.exec_module(m); "
                "m.OutputStore(sys.argv[2]).__enter__()")
        with seq.OutputStore(self.path):
            for path in (self.path, alias):
                r = subprocess.run([sys.executable, "-B", "-c", code, str(SOURCE), str(path)],
                                   text=True, capture_output=True, timeout=10)
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("locked by another process", r.stderr)
        with seq.OutputStore(alias):
            pass
        self.assertTrue(Path(str(self.path) + ".lock").exists())

    def test_reserved_output_names_cannot_replace_sidecars(self):
        self.seed()
        with seq.OutputStore(self.path) as store:
            before = {p: p.read_bytes() for p in
                      (store.path, store.lock_path, store.checkpoint)}
            lock_inode = os.fstat(store.fd).st_ino
            for target in (store.lock_path, store.checkpoint,
                           self.path.with_name("upper.LOCK"),
                           self.path.with_name("upper.CHECKPOINT.JSON")):
                with self.assertRaises(ValueError):
                    with seq.OutputStore(target):
                        self.fail("reserved output path was accepted")
                r = subprocess.run([sys.executable, "-B", str(SOURCE), "-b", str(target), "1"],
                                   text=True, capture_output=True, timeout=10)
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("reserved", r.stderr)
            alias = self.path.with_name("sidecar-alias.txt")
            alias.symlink_to(store.lock_path)
            with self.assertRaises(ValueError):
                seq.OutputStore(alias)
            self.assertEqual(store.lock_path.stat().st_ino, lock_inode)
            self.assertEqual({p: p.read_bytes() for p in before}, before)
            # The original lock must still exclude a separate process.
            r = subprocess.run([sys.executable, "-B", str(SOURCE), "-b", str(self.path), "1"],
                               text=True, capture_output=True, timeout=10)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("locked by another process", r.stderr)

    def test_digest_remains_bound_to_loaded_code_after_edit(self):
        copy_path = self.path.with_name("running_copy.py")
        original = SOURCE.read_text()
        copy_path.write_text(original)
        def load_copy(name):
            spec = importlib.util.spec_from_file_location(name, copy_path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        running = load_copy("running_copy")
        digest = running._algorithm_digest()
        self.assertEqual(digest, seq._algorithm_digest())
        changed = original.replace("    return visit(1, 0)", "    return None", 1)
        self.assertNotEqual(changed, original)
        copy_path.write_text(changed)
        self.assertEqual(running.independent_search(1, 1), [1])
        self.assertEqual(running._algorithm_digest(), digest)
        row = {"n": 1, "value": 1, "witness": [1], "proof": "increase-witness"}
        with running.OutputStore(self.path) as store:
            store.save([row], "1 1\n")
        checkpoint = Path(str(self.path) + ".checkpoint.json")
        self.assertEqual(json.loads(checkpoint.read_text())["payload"]["algorithm"], digest)
        restarted = load_copy("restarted_copy")
        self.assertNotEqual(restarted._algorithm_digest(), digest)
        before = checkpoint.read_bytes()
        with restarted.OutputStore(self.path) as store:
            with self.assertRaises(ValueError):
                store.load()
        self.assertEqual(checkpoint.read_bytes(), before)

    def test_digest_is_compatible_with_existing_ast_identity(self):
        import ast
        tree = ast.parse(SOURCE.read_text())
        names = {"is_valid", "independent_search", "check_witness", "compute_next"}
        body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in names]
        expected = hashlib.sha256(ast.dump(ast.Module(body=body, type_ignores=[]),
                                           include_attributes=False).encode()).hexdigest()
        self.assertEqual(seq._algorithm_digest(), expected)
        # A race during module loading is rejected, before any checkpoint I/O.
        with mock.patch.object(seq, "independent_search", lambda *args: None):
            with self.assertRaises(RuntimeError):
                seq._capture_algorithm_digest()

    def test_hardlinks_and_symlink_checkpoint_rejected(self):
        self.seed()
        hard = self.path.with_name("hard.txt")
        os.link(self.path, hard)
        with self.assertRaises(ValueError):
            self.run_main("-b", self.path, 1)
        hard.unlink()
        checkpoint = Path(str(self.path) + ".checkpoint.json")
        real = checkpoint.with_name("real.json")
        checkpoint.rename(real)
        checkpoint.symlink_to(real)
        with self.assertRaises(ValueError):
            self.run_main("-b", self.path, 1)

    def test_input_bounds_and_dependency_free_help(self):
        for args in ([0], [-1], [151], [10**100], ["-c", 151], ["--verify-existing"]):
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as error:
                    seq.main(list(map(str, args)))
            self.assertNotEqual(error.exception.code, 0)
        for search in (seq.search, seq.independent_search):
            with self.assertRaises(ValueError):
                search(151, 1, [0], set()) if search is seq.search else search(151, 1)
        r = subprocess.run([sys.executable, "-B", "-S", str(SOURCE), "--help"],
                           text=True, capture_output=True, timeout=10)
        self.assertEqual(r.returncode, 0)
        self.assertIn("403276_01.py", r.stdout)
        self.assertNotIn("erdos867_01.py", r.stdout)


if __name__ == "__main__":
    unittest.main()
