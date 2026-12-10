"""A broken shared module must never inherit its previous passing ledger rows."""
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
from io import StringIO
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
CHECK = ROOT / "experiments/exp-036-block-jacobi-review-2026-11-25/manuscript/check.py"
spec = importlib.util.spec_from_file_location("manuscript_check", CHECK)
ledger = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ledger)


class ManuscriptLedgerTests(unittest.TestCase):
    def test_failed_module_attributes_error_and_blocks_siblings(self):
        path = Path("lean/Research/Projects/BlockJacobi/MixedIteration.lean")
        lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
        location = next(i for i, s in enumerate(lines, 1) if s.startswith("theorem mixed_step "))
        diagnostic = f"error: {path.as_posix()}:{location}:8: unsolved goals"
        module = ledger.PREFIX + ".MixedIteration"

        def run(args):
            failed = args[0] == "bash" or args[-1] == module
            return subprocess.CompletedProcess(args, int(failed), diagnostic if failed else "")

        def audit(fresh_module, names):
            self.assertNotIn(fresh_module, [module, ledger.PREFIX + ".Manuscript"])
            return {name: ("proved", "") for name in names}

        output = StringIO()
        with patch.object(ledger, "run", run), patch.object(ledger, "audit", audit), \
                redirect_stdout(output), redirect_stderr(StringIO()):
            self.assertEqual(ledger.main(), 1)
        rows = output.getvalue().splitlines()
        self.assertTrue(any("One-step recurrence" in r and "| proof error | mixed_step at " in r for r in rows))
        self.assertTrue(any("Signed cancellation" in r and "| build blocked | mixed_step at " in r for r in rows))
        self.assertTrue(any("Asymptotic error floor" in r and "| proved |" in r for r in rows))

    def test_missing_and_unapproved_declarations(self):
        stdout = 'AUDIT ["good",["propext"]]\nAUDIT ["bad",["sorryAx"]]\n'
        with patch.object(ledger, "run", return_value=subprocess.CompletedProcess([], 0, stdout)):
            statuses = ledger.audit("Demo", ["good", "bad", "absent"])
        self.assertEqual({k: v[0] for k, v in statuses.items()},
                         {"good": "proved", "bad": "unapproved axioms", "absent": "missing theorem"})
