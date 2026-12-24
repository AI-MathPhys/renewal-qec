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


def test_regenerate_witness_tolerance_quick(tmp_path: Path) -> None:
    out_json = tmp_path / "witness_tol.json"
    _run([sys.executable, "experiments/witness_tolerance_check.py", "--replicates", "20", "--out", str(out_json)])
    data = json.loads(out_json.read_text(encoding="utf-8"))["results"]
    assert abs(data["ideal"]["initial_equal_prior_worst_rel_excess_pct"] - 6.682) < 0.002
    assert data["ideal"]["tolerances"]["10pct"]["Law_A"]["mean_rounds"] == 0.0
    assert abs(data["ideal"]["kl_lower_bound_alpha05_beta05"]["Law_A_rounds"] - 26.97) < 0.02


def test_regenerate_experiment_20_quick(tmp_path: Path) -> None:
    out_json = tmp_path / "exp20.json"
    _run([sys.executable, "experiments/20_noisy_and_correlated_theory.py", "--quick", "--out", str(out_json)])
    data = json.loads(out_json.read_text(encoding="utf-8"))
    assert data["metadata"]["fwht_vs_bruteforce_max_err"] < 1e-14
    assert data["metadata"]["k_round_indistinguishability_max_err"] < 1e-15
    assert data["part_c_spatially_correlated_and_combined"]["effective_distances"]["surf9_col_perpendicular"] == 3
    assert data["part_c_spatially_correlated_and_combined"]["effective_distances"]["surf9_row_parallel"] == 2
    assert len(data["part_d_css_noisy_witness_invariants"]) == 7


def test_regenerate_all_figures_and_tables(tmp_path: Path) -> None:
    fig_dir = tmp_path / "figures"
    tab_dir = tmp_path / "tables"

    _run([sys.executable, "scripts/make_main_figures.py", "--out-dir", str(fig_dir)])
    _run([sys.executable, "scripts/make_supplementary_figures.py", "--out-dir", str(fig_dir)])
    _run([sys.executable, "scripts/make_supplementary_tables.py", "--out-dir", str(tab_dir), "--latex"])

    # Match the names and numbers used by the bundled article.
    expected_figs = [p.name for p in (ROOT / "figures").iterdir() if p.suffix in (".pdf", ".png")]
    assert sum(name.endswith(".pdf") for name in expected_figs) == 21
    assert "fig1_witness.png" in expected_figs
    for fname in expected_figs:
        fpath = fig_dir / fname
        assert fpath.is_file() and fpath.stat().st_size > 4096, f"Missing or empty figure: {fname}"
    assert sorted(p.name for p in fig_dir.iterdir()) == sorted(expected_figs)

    expected_tables = tuple(f"S{i}" for i in range(1, 17))
    for tid in expected_tables:
        assert (tab_dir / f"table_{tid}.md").is_file()
        assert (tab_dir / f"table_{tid}.tex").is_file()
    t4 = (tab_dir / "table_S4.md").read_text(encoding="utf-8")
    assert "22.26%" in t4 and "+1.58" in t4 and "+1.55" in t4
    t9 = (tab_dir / "table_S9.md").read_text(encoding="utf-8")
    assert "26.97" in t9 and "63.90" in t9 and "69.86" in t9
    t13 = (tab_dir / "table_S13.md").read_text(encoding="utf-8")
    assert "86.7" in t13 and "1.127" in t13 and "-0.294" in t13
    t14 = (tab_dir / "table_S14.md").read_text(encoding="utf-8")
    assert "0.427" in t14 and "0.336" in t14 and "0.465" in t14 and "0.362" in t14

    ibm = (tab_dir / "table_S15.md").read_text(encoding="utf-8")
    assert "0.6393" in ibm and "0.6416" in ibm
    assert "0.5387" in ibm and "+0.0183" in ibm and "(-0.061,-0.046)" in ibm
    assert "Google" in (tab_dir / "table_S16.md").read_text(encoding="utf-8")

    assert "66228968" in (tab_dir / "table_S2.md").read_text(encoding="utf-8").replace(",", "")
    t3 = (tab_dir / "table_S3.md").read_text(encoding="utf-8")
    assert "| R7 | Circuit | 0.00 | 5.66 | 6.90 | 174.25 | 26.17 | 18.46 |" in t3


@pytest.mark.parametrize("module", ["make_main_figures", "make_supplementary_figures"])
def test_replots_protect_archived_artwork(module: str, monkeypatch: pytest.MonkeyPatch) -> None:
    from importlib import import_module

    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    save = import_module(module)._save
    for folder in (ROOT / "figures", ROOT / "figures" / "nested"):
        with pytest.raises(ValueError, match="archived figures"):
            save(None, folder, "test")
