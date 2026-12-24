"""Regression checks for Figure 6f using only the archived results."""
import csv
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]):
    import make_main_figures as figures
    import plot_calibration_hardware as revised


class TestTransferPanel(unittest.TestCase):
    def test_gaps_and_weights(self):
        results = ROOT / "results"
        summary = json.loads((results / "ibm_transfer" / "summary.json").read_text())
        data = json.loads((results / "ibm_transfer" / "ibm_transfer.json").read_text())["configurations"]
        fig = figures.plt.figure(figsize=(9.4, 8.6))
        self.addCleanup(figures.plt.close, fig)
        figures._ibm_transfer_panel(fig, results)
        ax = fig.axes[-1]
        labels = {t.get_text() for t in ax.texts}
        mean_rows = [summary["primary_nine"], summary["pooled_chain_decisions"]]
        for row in mean_rows:
            for key in ("full", "loo20"):
                self.assertIn(f"{row[key]:.4f}", labels)
        diamonds = [line.get_xdata()[0] for line in ax.lines if line.get_marker() == "D"]
        np.testing.assert_allclose(diamonds, [row["gap_pp"] for row in mean_rows], atol=1e-12)
        dots = [line.get_xdata() for line in ax.lines if line.get_marker() == "o"]
        keys = [f"ibm_{dev}/d{d}_r5" for dev in ("kingston", "pittsburgh", "fez") for d in (7, 9, 11)]
        np.testing.assert_allclose([x[0] for x in dots if len(x) == 1],
                                   [data[k]["sparse_minus_full_pp"] for k in keys])
        np.testing.assert_allclose([x for x in dots if len(x) == 2],
                                   [data[k]["snapshot_differences_pp"] for k in keys[-3:]])
        np.testing.assert_allclose([col.get_segments()[0][:, 0] for col in ax.collections],
                                   [data[k]["paired_snapshot_95_pp"] for k in keys[:6]])

    def test_revised_rankings_and_weights(self):
        """Rebuild all 44 rate cells and the two signed gaps from paired job counts."""
        results = ROOT / "results"
        with (results / "ibm_transfer" / "jobs.csv").open(newline="") as src:
            jobs = list(csv.DictReader(src))
        self.assertEqual(len(jobs), 53)
        keys = [f"ibm_{dev}/d{d}_r5" for dev in ("kingston", "pittsburgh", "fez") for d in (7, 9, 11)]
        methods = ["loo20", "prob20", "random20", "full"]

        def rates(rows):
            n = sum(int(r["heldout_chain_decisions"]) for r in rows)
            return np.array([100 * sum(float(r["errors_" + m]) for r in rows) / n for m in methods])

        grid = np.array([rates([r for r in jobs if r["path"].startswith(key + "/")]) for key in keys])
        summary = np.array([grid.mean(axis=0), rates(jobs)])
        self.assertEqual((grid[:, 0] < grid[:, 1]).sum(), 7)
        self.assertEqual((grid[:, 0] < grid[:, 2]).sum(), 7)
        self.assertTrue((summary[:, :1] < summary[:, 1:3]).all())

        fig = revised.plt.figure(figsize=(revised.WIDTH / 72, 611 / 72))
        self.addCleanup(revised.plt.close, fig)
        revised._ibm_transfer_panel(fig, results)
        panel, axis = fig.axes
        headers = {"LOO", "Prob.", "Random", "Full"}
        self.assertEqual([t.get_text() for t in sorted(panel.texts, key=lambda t: t.get_position()[0])
                          if t.get_text() in headers], ["LOO", "Prob.", "Random", "Full"])
        cells = sorted((t.get_position()[1], t.get_position()[0], t.get_text()) for t in axis.texts
                       if t.get_text().partition(".")[2].isdigit())
        expected = [f"{value:.3f}" for value in grid.flat] + [f"{value:.4f}" for value in summary.flat]
        self.assertEqual([value for _, _, value in cells], expected)
        diamonds = [line.get_xdata()[0] for line in axis.lines if line.get_marker() == "D"]
        np.testing.assert_allclose(diamonds, summary[:, 0] - summary[:, -1], atol=1e-12)
