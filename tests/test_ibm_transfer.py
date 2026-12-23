"""Check the frozen five-round transfer comparison offline, without hardware packages."""
import csv
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "results" / "ibm_transfer"
with patch.object(sys, "path", [str(ROOT / "experiments"), *sys.path]):
    import ibm_transfer as transfer
    import summarize_ibm_transfer as tables


class TestIBMTransfer(unittest.TestCase):
    def test_rebuild(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            tables.build(SOURCE, out)
            for file in ("summary.json", "exploratory_six_intervals.json"):
                current = json.loads((out / file).read_text())
                saved = json.loads((SOURCE / file).read_text())
                if file == "summary.json":
                    self.assertEqual(current, saved)
                else:
                    self.assertEqual(set(current), set(saved))
                    for key in current:
                        np.testing.assert_allclose(current[key], saved[key], rtol=0, atol=1e-12)
            self.assertEqual((out / "configurations.csv").read_text(), (SOURCE / "configurations.csv").read_text())

    def test_cohort_and_estimands(self):
        with (SOURCE / "jobs.csv").open(newline="") as f:
            jobs = list(csv.DictReader(f))
        self.assertEqual(len(jobs), 53)
        self.assertEqual(len({r["bitstrings_sha256"] for r in jobs}), 53)
        for r in jobs:
            self.assertEqual(int(r["heldout_executions"]) * int(r["chains"]), int(r["heldout_chain_decisions"]))
        totals = {k: sum(int(r[k]) for r in jobs) for k in (
            "chains", "heldout_executions", "heldout_chain_decisions", "candidates", "retained",
            "errors_lag_one", "errors_full", "errors_loo20")}
        self.assertEqual(list(totals.values()), [262, 235978, 1091432, 12448, 2485, 7106, 5679, 5879])
        data = json.loads((SOURCE / "summary.json").read_text())
        self.assertAlmostEqual(data["primary_nine"]["gap_pp"], -0.002270944270529224)
        self.assertAlmostEqual(data["pooled_chain_decisions"]["gap_pp"], 100 * 200 / 1091432)
        self.assertAlmostEqual(data["pooled_chain_decisions"]["gain_retained_pct"], 100 * 1227 / 1427)
        self.assertIsNone(data["fez"]["gain_retained_pct"])
        self.assertEqual(data["counts"]["jobs_sparse_better_equal_worse"], [23, 4, 26])
        self.assertEqual(data["counts"]["configurations_sparse_better_equal_worse"], [4, 0, 5])

    def test_incomplete_input(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "jobs.csv").write_text((SOURCE / "jobs.csv").read_text().splitlines()[0])
            (path / "ibm_transfer.json").write_bytes((SOURCE / "ibm_transfer.json").read_bytes())
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                tables.build(path, path)
            with self.assertRaisesRegex(ValueError, "Index differs"):
                transfer.inventory(path / "jobs.csv")


if __name__ == "__main__":
    unittest.main()
