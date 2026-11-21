"""End-to-end empirical verification tests for scaling, matched replay, and hardware transfer."""

from __future__ import annotations

import importlib.util
from pathlib import Path
from typing import Any

from renewal_qec.hardware import summarize_hardware_archive

ROOT = Path(__file__).resolve().parents[1]


def _load_script(name: str) -> Any:
    path = ROOT / "scripts" / name
    spec = importlib.util.spec_from_file_location(name[:-3], path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_surface_code_scaling_summary() -> None:
    """Verify the 9-condition and 36-cell surface-code scaling archive."""
    mod02 = _load_script("02_run_circuit_scaling.py")
    summary = mod02.verify_scaling_study(
        ROOT / "data/scaling_summary/scaling_analysis.json"
    )
    assert summary["archive_sha256_verified"] is True
    assert summary["calibration_batches"] == 120
    assert summary["total_test_circuits"] == 276480
    assert summary["independent_cells_hmm_lower_error"] == "16/18"
    assert summary["shared_x_cells_renewal_lower_error"] == "9/9"


def test_matched_four_arm_circuit_replay() -> None:
    """Verify the 5,120-circuit 4-arm matched replay error counts and contrasts."""
    mod03 = _load_script("03_run_matched_replay.py")
    summary = mod03.score_circuit_replay(ROOT / "data/circuit_replay/batches")

    c7 = summary["7"]
    assert c7["shots"] == 2560
    assert c7["arms"]["renewal"]["errors"] == 241
    assert c7["arms"]["hmm"]["errors"] == 241
    assert c7["arms"]["renewal_off"]["errors"] == 299
    assert c7["arms"]["hmm_off"]["errors"] == 300
    assert c7["arms"]["archived_hmm"]["errors"] == 305
    assert abs(c7["contrasts"]["renewal_temporal_gain"]["point_pp"] - 2.265625) < 1e-5
    assert abs(c7["contrasts"]["hmm_temporal_gain"]["point_pp"] - 2.3046875) < 1e-5
    assert abs(c7["contrasts"]["renewal_vs_hmm"]["point_pp"] - 0.0) < 1e-9

    c11 = summary["11"]
    assert c11["shots"] == 2560
    assert c11["arms"]["renewal"]["errors"] == 172
    assert c11["arms"]["hmm"]["errors"] == 170
    assert c11["arms"]["renewal_off"]["errors"] == 302
    assert c11["arms"]["hmm_off"]["errors"] == 305
    assert c11["arms"]["archived_hmm"]["errors"] == 275
    assert abs(c11["contrasts"]["renewal_temporal_gain"]["point_pp"] - 5.078125) < 1e-5
    assert abs(c11["contrasts"]["hmm_temporal_gain"]["point_pp"] - 5.2734375) < 1e-5
    assert abs(c11["contrasts"]["renewal_vs_hmm"]["point_pp"] - (-0.078125)) < 1e-5


def test_hardware_transfer_reproduction() -> None:
    """Verify the 8,192-shot distance-29 repetition-code hardware transfer metrics."""
    hw = summarize_hardware_archive(ROOT / "data/hardware_replay")
    assert hw["test_shots"] == 8192
    assert hw["detector_decisions"] == 229376000
    assert abs(hw["static_logloss"] - 0.196279626) < 1e-6
    assert abs(hw["lag1_logloss"] - 0.179728273) < 1e-6
    assert abs(hw["age_logloss"] - 0.179659923) < 1e-6
    assert hw["subcode_d5"]["static_errors"] == 1671
    assert hw["subcode_d5"]["age_errors"] == 1674
    assert hw["subcode_d5"]["rescued"] == 226
    assert hw["subcode_d5"]["spoiled"] == 229
    assert hw["full_d29"]["static_errors"] == 0
    assert hw["full_d29"]["age_errors"] == 0
