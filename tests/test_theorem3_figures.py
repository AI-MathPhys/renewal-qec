"""Revised Theorem 3 figures are generated from tables only."""
from pathlib import Path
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
    "figS_companion_chains.pdf",
}


class TestTheorem3Figures(unittest.TestCase):
    def test_revised_replots(self):
        """Both entry points must generate the same four LaTeX files."""
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        tmp_path = Path(tmp.name)
        combined, separate = tmp_path / "combined", tmp_path / "separate"
        for name, folder, flags in [
            ("plot_theorem3", combined, []),
            ("make_main_figures", separate, ["--revised", "--figures", "3"]),
            ("make_supplementary_figures", separate, ["--revised", "--figures", "S5", "S7", "S16"]),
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
        archived = draw(plots.build_fig3_archive)
        self.assertEqual(len(main.axes), 6)
        self.assertEqual(len(supp.axes), 6)
        self.assertEqual(len(archived.axes), 8)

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
        for before, after in zip(archived.axes[4:], supp.axes[2:]):
            self.assertEqual(len(before.lines), len(after.lines))
            self.assertEqual(len(before.collections), len(after.collections))
            for old, new in zip(before.lines, after.lines):
                self.assertEqual(old.get_label(), new.get_label())
                np.testing.assert_array_equal(old.get_xydata(), new.get_xydata())

    def test_theorem3_data_and_guards(self):
        with patch.object(sys, "path", [str(SCRIPTS), *sys.path]):
            import plot_theorem3 as plots
            import make_supplementary_figures as supp

        assert list(supp.BUILDERS) == [f"S{i}" for i in range(1, 14)]
        revised = supp._revised_builders()
        assert list(revised) == [f"S{i}" for i in range(1, 17)]
        for number in ("S5", "S7", "S16"):
            assert revised[number] is plots.BUILDERS[number]
        assert revised["S6"].func is supp.BUILDERS["S5"]
        assert revised["S8"].func is supp.BUILDERS["S6"]
        assert revised["S15"].func is supp.BUILDERS["S13"]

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
