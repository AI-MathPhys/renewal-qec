"""Regression checks for Figure 6f using only the archived results."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]):
    import make_main_figures as figures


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
