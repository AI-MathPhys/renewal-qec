"""Check that the committed paper and the analysis inputs travel together."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def test_offline_paper_index() -> None:
    subprocess.run([sys.executable, "scripts/check_paper.py"], cwd=ROOT, check=True)


def test_fig3_distance_panel() -> None:
    import importlib.util
    spec = importlib.util.spec_from_file_location("main_plots", ROOT / "scripts/make_main_figures.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    points = module.figure3_distances(ROOT / "results")
    assert [p["d"] for p in points] == list(range(3, 16, 2))
    assert round(points[0]["markov_over_oracle_B"], 3) == 1.484
    assert all(p["K"] == 2 and p["p"] == 0.03 for p in points)
