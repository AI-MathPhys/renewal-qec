"""Check that the committed paper and the analysis inputs travel together."""
import json
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]


def test_offline_paper_index() -> None:
    subprocess.run([sys.executable, "scripts/check_paper.py"], cwd=ROOT, check=True)


def test_fig3_distance_panel(monkeypatch) -> None:
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    import make_main_figures as module
    points = module.figure3_distances(ROOT / "results")
    assert [p["d"] for p in points] == list(range(3, 16, 2))
    assert round(points[0]["markov_over_oracle_B"], 3) == 1.484
    assert all(p["K"] == 2 and p["p"] == 0.03 for p in points)


def test_article_labels_and_burst_rounding(monkeypatch) -> None:
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    import check_paper

    paper = json.loads((ROOT / "manuscript/paper.json").read_text(encoding="utf-8"))
    labels = paper["labels"]
    for key, number in {
        "thm:calibration_budgets": "4", "thm:finite_lists": "S7",
        "prop:decision_conflict": "S1", "prop:distance_css": "S3",
        "tab:supp_calibration_ladder": "S2", "tab:distance_policies": "S3",
        "fig:supp_companions": "3", "fig:supp_exact_gain": "S7",
    }.items():
        assert labels[key]["number"] == number
    rows = paper["burst_table"]
    check_paper.check_bursts(rows)
    rows[-1][3] = "36.329"
    with pytest.raises(ValueError, match="A.6.2"):
        check_paper.check_bursts(rows)
