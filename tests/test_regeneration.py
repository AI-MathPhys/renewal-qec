"""Live regeneration tests (independent of cached figure/table artifacts).

Unlike ``test_paper_reproduction.py``, which validates the tracked JSON archives
in ``results/``, this module executes the public reproduction scripts and
figure/table generators from scratch into temporary directories to verify that
end-to-end regeneration succeeds in a clean checkout.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=False)
    assert res.returncode == 0, f"Command failed: {' '.join(cmd)}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    return res


def test_regenerate_experiment_02_quick(tmp_path: Path) -> None:
    out_json = tmp_path / "exp02.json"
    _run([sys.executable, "experiments/02_general_theory_and_mle.py", "--quick", "--out", str(out_json)])
    data = json.loads(out_json.read_text(encoding="utf-8"))
    mle = data["mle_calibration"]
    assert mle["crlb"]["law_a"]["noisy_2rds_N5pct"] == 195
    assert mle["crlb"]["law_b"]["noisy_2rds_N5pct"] == 395
    assert "r1_0.005" in mle["interior_r1_crlb_sensitivity"]["law_a"]
    row0 = mle["empirical"]["law_a"][0]
    for key in ("err_con", "err_unc", "frac_r1_at_boundary", "wald95_cov_con", "wald95_cov_unc"):
        assert key in row0


def test_regenerate_experiment_03_quick() -> None:
    res = _run([sys.executable, "experiments/03_css_and_qldpc_verification.py", "--quick"])
    assert "Single-Logical Random CSS Audit (6 codes)" in res.stdout
    assert "0 violations" in res.stdout


@pytest.mark.circuit
def test_regenerate_experiment_04_quick() -> None:
    res = _run([sys.executable, "experiments/04_exact_bayes_d3_surface.py", "--quick"])
    assert "FWHT vs brute-force 32^3 max abs error" in res.stdout
    assert "lag2_indep_z_t4_q002" in res.stdout


def test_regenerate_all_figures_and_tables(tmp_path: Path) -> None:
    fig_dir = tmp_path / "figures"
    tab_dir = tmp_path / "tables"

    _run([sys.executable, "scripts/make_main_figures.py", "--out-dir", str(fig_dir)])
    _run([sys.executable, "scripts/make_supplementary_figures.py", "--out-dir", str(fig_dir)])
    _run([sys.executable, "scripts/make_supplementary_tables.py", "--out-dir", str(tab_dir), "--latex"])

    expected_figs = [
        "fig1_witness.pdf",
        "fig1_witness.png",
        "fig2_general_theory.pdf",
        "fig3_memory_hierarchy.pdf",
        "fig4_scaling_phase_diagram.pdf",
        "fig5_hardware_transfer.pdf",
        "figS1_recurrence_switching.pdf",
        "figS2_css_verification.pdf",
        "figS3_calibration_reliability.pdf",
        "figS4_threshold_robustness.pdf",
        "figS5_geometry_and_suppression.pdf",
        "figS6_matched_memory_models.pdf",
        "figS7_geometry_and_inference_schedule.pdf",
        "figS8_latent_memory_and_detector_correlations.pdf",
        "figS9_experimental_robustness.pdf",
    ]
    for fname in expected_figs:
        fpath = fig_dir / fname
        assert fpath.is_file() and fpath.stat().st_size > 4096, f"Missing or empty figure: {fname}"

    for tid in ("S1", "S3", "S4", "S5", "S6", "S7", "S9", "S16", "S18"):
        assert (tab_dir / f"table_{tid}.md").is_file()
        assert (tab_dir / f"table_{tid}.tex").is_file()
    t5 = (tab_dir / "table_S5.md").read_text(encoding="utf-8")
    assert "22.26%" in t5 and "+1.58" in t5 and "+1.55" in t5
