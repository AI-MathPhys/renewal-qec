"""Figures 3, S5 and S7 are generated from tables only."""
from pathlib import Path
import json
import subprocess
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
RESULTS = ROOT / "results"
EXPECTED = {
    "fig3_memory_hierarchy.pdf",
    "figS_uniform_controls.pdf",
    "figS6_exact_bayes_validation.pdf",
}


class TestTheorem3Figures(unittest.TestCase):
    def test_latex_replots(self):
        """Both entry points must generate the same three LaTeX files."""
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        tmp_path = Path(tmp.name)
        combined, separate = tmp_path / "combined", tmp_path / "separate"
        for name, folder, flags in [
            ("plot_theorem3", combined, []),
            ("make_main_figures", separate, ["--figures", "3"]),
            ("make_supplementary_figures", separate, ["--latex-names", "--figures", "S5", "S7"]),
        ]:
            subprocess.run([sys.executable, str(SCRIPTS / f"{name}.py"),
                            "--out-dir", str(folder), *flags], cwd=tmp_path, check=True)
        for folder in (combined, separate):
            assert {p.name for p in folder.iterdir()} == EXPECTED
        for name in EXPECTED:
            data = (combined / name).read_bytes()
            assert data.startswith(b"%PDF-") and len(data) > 4096
            assert data == (separate / name).read_bytes()

    def test_spatial_sharing_and_surface_sweeps(self):
        """Check the plotted contrasts and transfer of the four distance sweeps."""
        with patch.object(sys, "path", [str(SCRIPTS), *sys.path]):
            import plot_theorem3 as plots

        def draw(builder):
            with patch.object(plots, "_save") as save:
                builder(RESULTS, Path("."))
                fig = save.call_args.args[0]
                self.addCleanup(plots.plt.close, fig)
                return fig

        main = draw(plots.build_fig3_memory_hierarchy)
        supp = draw(plots.build_figS7_exact)
        self.assertEqual(len(main.axes), 6)
        self.assertEqual(len(supp.axes), 6)

        accuracy, gains = main.axes[4:]
        np.testing.assert_allclose(accuracy.lines[0].get_ydata()[[0, -1]],
                                   [59.01, 69.58], atol=.005)
        plotted = {series.get_label(): series.lines[0].get_ydata()
                   for series in gains.containers}
        np.testing.assert_allclose(plotted["Shared"] - plotted["Independent"],
                                   plotted["Difference"], atol=1e-10)
        np.testing.assert_allclose([plotted[k][-1] for k in
                                    ("Shared", "Independent", "Difference")],
                                   [5.60, -2.20, 7.80], atol=.005)
        # Check every plotted series directly against the experiment, including
        # the order of the four panels and the physical distances on the x axis.
        regimes = json.loads((RESULTS / "memory_hierarchy_summary.json").read_text())["regimes"]
        keys = ("lag2_shared_x", "lag2_indep_x", "lag3_shared_x", "nominal_shared_x")
        for ax, key in zip(supp.axes[2:], keys):
            reg = regimes[key]
            ds = reg["spec"]["distances"]
            self.assertEqual(len(ax.lines), len(reg["arms"]))
            for line, arm in zip(ax.lines, reg["arms"]):
                ys = [reg["distances"][str(d)]["error_rate_pct"][arm]["mean_pp"] for d in ds]
                np.testing.assert_array_equal(line.get_xdata(), ds)
                np.testing.assert_array_equal(line.get_ydata(), ys)

    def test_theorem3_data_and_guards(self):
        with patch.object(sys, "path", [str(SCRIPTS), *sys.path]):
            import plot_theorem3 as plots
            import make_supplementary_figures as supp

        assert list(supp.BUILDERS) == [f"S{i}" for i in range(1, 16)]
        for number in ("S5", "S7"):
            assert supp.BUILDERS[number] is plots.BUILDERS[number]
        for i in (6, 8, 15):
            assert supp.BUILDERS[f"S{i}"].__name__ == f"build_figS{i}"

        vc = plots._cutoff()
        assert np.isclose(vc, .11034792156322704)
        for lo, expected in [(.03, [.18568827, .36512803]), (vc, [.07329448, .03380269])]:
            rows = plots._interval(RESULTS, lo)
            assert np.allclose([float(rows[i]["scanned_upper"]) for i in (0, -1)], expected)
        for family, expected in [("fixed", .03144968), ("moving", .317036)]:
            last = plots._budget(RESULTS, family)[-1]
            assert np.isclose(float(last["two_extra"]), expected)
        with self.assertRaisesRegex(ValueError, "duplicate distances"):
            plots._ordered([{"d": "15"}, {"d": "15"}], [15, 31], "test")
        with self.assertRaisesRegex(ValueError, "archived figures"):
            plots._save(plots.plt.figure(), ROOT / "figures" / "nested", "test")
