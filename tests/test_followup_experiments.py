"""Unit and regression tests for Section G follow-up experiments:
- Experiment 21: Exact Stim circuit-level robustness (src/renewal_qec/circuit_exact.py)
- Experiment 22: Spatial-correlation mechanism transition & scaling exponents
- Experiment 23: Controlled intermediate readout degradation on hardware
- Experiment 24: Geometry-aware hardware indicators & budget-matched edge selection
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

import numpy as np
import pytest

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def test_circuit_exact_indistinguishability_and_direct_conv_parity() -> None:
    """Verify exact K-round indistinguishability and FWHT vs direct XOR convolution."""
    p = 1e-2
    c = 1.0
    spec = rq.extract_stim_circuit_spec(
        task="repetition_code:memory",
        distance=3,
        K=2,
        option="standard_K_plus_1",
        det_subset="all",
    )
    w0_fw, w1_fw = rq.exact_circuit_coset_weights(spec, p=p, v=0.75, p_base=c * p)
    w0_dc, w1_dc = rq.exact_circuit_coset_weights_direct_conv(spec, p=p, v=0.75, p_base=c * p)
    assert float(np.max(np.abs(w0_fw - w0_dc))) < 1e-16
    assert float(np.max(np.abs(w1_fw - w1_dc))) < 1e-16
    assert abs(float(np.sum(w0_fw + w1_fw)) - 1.0) < 1e-15

    w0a, w1a, w0b, w1b = rq.exact_circuit_coset_weights_pair(spec, p=p, v_a=p, v_b=0.75, p_base=c * p)
    indist_err = rq.verify_circuit_k_round_indistinguishability(spec, w0a, w1a, w0b, w1b)
    assert indist_err < 1e-16

    st = rq.exact_minimax_lp(w0a, w1a, w0b, w1b)
    assert 3.4 < 100.0 * st["minimax_rel_excess"] < 3.8


def test_circuit_exact_decimal50_audit_and_surf9_survival() -> None:
    """Verify 80-bit longdouble FWHT vs 50-digit Decimal at p=1e-5 and Surf [[9,1,3]] survival."""
    p = 1e-5
    spec_rep = rq.extract_stim_circuit_spec(
        task="repetition_code:memory",
        distance=3,
        K=2,
        option="standard_K_plus_1",
        det_subset="all",
    )
    w0a, w1a, w0b, w1b = rq.exact_circuit_coset_weights_pair(spec_rep, p=p, v_a=p, v_b=0.75, p_base=p)
    st_ld = rq.exact_minimax_lp(w0a, w1a, w0b, w1b)

    w0a_d, w1a_d = rq.exact_circuit_coset_weights_decimal(spec_rep, p_str="1e-5", v_str="1e-5", p_base_str="1e-5", prec=50)
    w0b_d, w1b_d = rq.exact_circuit_coset_weights_decimal(spec_rep, p_str="1e-5", v_str="0.75", p_base_str="1e-5", prec=50)
    st_dec = rq.exact_minimax_lp(
        np.array([np.longdouble(str(x)) for x in w0a_d]),
        np.array([np.longdouble(str(x)) for x in w1a_d]),
        np.array([np.longdouble(str(x)) for x in w0b_d]),
        np.array([np.longdouble(str(x)) for x in w1b_d]),
    )
    assert abs(100.0 * st_ld["minimax_rel_excess"] - 100.0 * st_dec["minimax_rel_excess"]) < 1e-7
    assert abs(100.0 * st_ld["minimax_rel_excess"] - 3.9003) < 0.01

    # Rotated surface [[9,1,3]] Z-marginalized full Stim circuit at c=1, p=1e-5 survives (>2.8%)
    spec_surf = rq.extract_stim_circuit_spec(
        task="surface_code:rotated_memory_z",
        distance=3,
        K=2,
        option="terminal_K",
        det_subset="z_only",
    )
    s0a, s1a, s0b, s1b = rq.exact_circuit_coset_weights_pair(spec_surf, p=p, v_a=p, v_b=0.75, p_base=p)
    assert rq.verify_circuit_k_round_indistinguishability(spec_surf, s0a, s1a, s0b, s1b) < 1e-16
    st_surf = rq.exact_minimax_lp(s0a, s1a, s0b, s1b)
    assert 2.8 < 100.0 * st_surf["minimax_rel_excess"] < 3.1


def test_archived_exp21_circuit_level_robustness_parity() -> None:
    """Validate archived Experiment 21 JSON matches Section G reported plateaus and audits."""
    path = RESULTS / "circuit_level_robustness.json"
    assert path.is_file()
    cl = json.loads(path.read_text(encoding="utf-8"))
    assert cl["precision_audit"]["direct_xor_conv_vs_fwht_max_err_p1e2_c1"] < 1e-17
    for row in cl["precision_audit"]["decimal50_vs_fwht_at_p1e5"]:
        assert row["abs_rel_diff_ld_vs_dec50_pp"] < 1e-7

    # Exact K-round indistinguishability across all 12 Stim sweeps
    assert len(cl["sweeps"]) >= 10
    for sw in cl["sweeps"].values():
        assert sw["max_k_round_indist_err"] < 1e-17

    def _p1e5(sweep_key: str, c_target: float) -> float:
        by_c = {round(r["c_ratio"], 2): r["points"][-1]["minimax_rel_excess_pct"] for r in cl["sweeps"][sweep_key]["by_c"]}
        return float(by_c[round(c_target, 2)])

    assert abs(_p1e5("rep_d3_K2_std", 0.0) - 28.571) < 0.01
    assert abs(_p1e5("rep_d3_K2_std", 1.0) - 3.900) < 0.01
    assert abs(_p1e5("rep_d3_K3_std", 1.0) - 3.216) < 0.01
    assert abs(_p1e5("rep_d3_K4_std", 1.0) - 2.525) < 0.01
    assert abs(_p1e5("surf_d3_K2_term_all", 1.0) - 2.672) < 0.01
    assert abs(_p1e5("surf_d3_K2_term_all", 5.0) - 0.041) < 0.005
    assert abs(_p1e5("surf_d3_K2_std_z", 1.0) - 3.182) < 0.01
    assert abs(_p1e5("surf_d3_K4_term_z", 1.0) - 1.555) < 0.01


def test_archived_exp22_spatial_mechanism_transition_parity() -> None:
    """Validate archived Experiment 22 JSON matches the sharp three-regime exponent transition."""
    path = RESULTS / "spatial_mechanism_transition.json"
    assert path.is_file()
    sm = json.loads(path.read_text(encoding="utf-8"))
    fams = sm["families"]
    for key in (
        "rep3_single_pair",
        "rep3_symmetric_pairs",
        "rep3_single_pair_q1p",
        "surf9_parallel_pairs",
        "surf9_parallel_pairs_q1p",
        "surf9_perp_pairs_control",
    ):
        assert key in fams

    def _sc(fam_key: str, lam: float) -> dict:
        return next(r for r in fams[fam_key]["scaling_exponents"] if abs(r["lambda"] - lam) < 1e-9)

    # Surf [[9,1,3]] parallel pairs (d_eff=2): sharp transition into Theta(p) window (0.25, 1)
    s0 = _sc("surf9_parallel_pairs", 0.0)
    s01 = _sc("surf9_parallel_pairs", 0.1)
    s05 = _sc("surf9_parallel_pairs", 0.5)
    s10 = _sc("surf9_parallel_pairs", 1.0)
    assert abs(s0["exponent_bayes_a"] - 2.0) < 0.05 and abs(s0["exponent_global_abs_minimax"] - 2.0) < 0.05
    assert abs(s01["exponent_bayes_a"] - 1.0) < 0.05 and abs(s01["exponent_global_abs_minimax"] - 2.0) < 0.05
    assert abs(s05["exponent_bayes_a"] - 1.0) < 0.05 and abs(s05["exponent_global_abs_minimax"] - 1.0) < 0.05
    assert abs(s05["rel_pct_at_p1e5"] - 28.566) < 0.02
    assert s05["orig_rel_pct_at_p1e5"] < 0.01 and abs(s05["new_rel_pct_at_p1e5"] - 28.566) < 0.02
    assert abs(s10["exponent_global_abs_minimax"] - 2.0) < 0.05 and s10["rel_pct_at_p1e5"] < 0.01

    # Immunity of Theta(p) mechanism to q=p readout noise
    s05q = _sc("surf9_parallel_pairs_q1p", 0.5)
    assert abs(s05q["rel_pct_at_p1e5"] - 28.563) < 0.02

    # Perpendicular control (d_eff=3): stays (2.0, 2.0) throughout
    for lam in (0.0, 0.25, 0.5, 1.0):
        sc = _sc("surf9_perp_pairs_control", lam)
        assert abs(sc["exponent_bayes_a"] - 2.0) < 0.05
        assert abs(sc["exponent_global_abs_minimax"] - 2.0) < 0.05
        assert sc["rel_pct_at_p1e5"] > 14.0


def test_regenerate_exp22_live(tmp_path: Path) -> None:
    """Live regeneration of Experiment 22 (~9s) matches exact analytical 2/7 peak."""
    out_json = tmp_path / "exp22.json"
    res = subprocess.run(
        [sys.executable, "experiments/22_spatial_mechanism_transition.py", "--out", str(out_json)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stderr
    sm = json.loads(out_json.read_text(encoding="utf-8"))
    s05 = next(r for r in sm["families"]["rep3_single_pair"]["scaling_exponents"] if abs(r["lambda"] - 0.5) < 1e-9)
    assert abs(s05["rel_pct_at_p1e5"] - 200.0 / 7.0) < 0.01
    assert abs(s05["exponent_global_abs_minimax"] - 1.0) < 0.02


def test_archived_exp23_hardware_readout_degradation_parity() -> None:
    """Validate archived Experiment 23 JSON double dissociation across IBM, Rigetti, and Google."""
    path = RESULTS / "hardware_readout_degradation.json"
    assert path.is_file()
    d = json.loads(path.read_text(encoding="utf-8"))
    assert len(d["ibm_conditions"]) == 5
    assert len(d["rigetti_conditions"]) == 10
    assert len(d["google_conditions"]) == 6

    s = d["summary"]
    # IBM Heron (reset-based): monotonic collapse with intermediate readout degradation
    ibm3_0 = s["ibm_o3_curve"][0]["mean_gain_pp"]
    ibm3_10 = s["ibm_o3_curve"][-1]["mean_gain_pp"]
    assert abs(ibm3_0 - 0.443) < 0.01 and abs(ibm3_10 - 0.156) < 0.01 and ibm3_10 < ibm3_0

    # Rigetti double dissociation: with_resets collapses to ~0, without_resets amplifies 3.7x
    rig_yes_0 = s["rigetti_with_reset_curve"][0]["mean_gain_pp"]
    rig_yes_10 = s["rigetti_with_reset_curve"][-1]["mean_gain_pp"]
    rig_no_0 = s["rigetti_no_reset_curve"][0]["mean_gain_pp"]
    rig_no_10 = s["rigetti_no_reset_curve"][-1]["mean_gain_pp"]
    assert abs(rig_yes_0 - 0.106) < 0.01 and abs(rig_yes_10 - 0.003) < 0.01
    assert abs(rig_no_0 - 1.127) < 0.01 and abs(rig_no_10 - 4.175) < 0.01
    assert abs(s["rigetti_reset_interaction_curve"][0]["delta_reset_pp"] - 1.020) < 0.01
    assert abs(s["rigetti_reset_interaction_curve"][-1]["delta_reset_pp"] - 4.172) < 0.01


def test_archived_exp24_hardware_geometry_selection_parity() -> None:
    """Validate archived Experiment 24 JSON geometry indicators and IBM budget-matched selection."""
    path = RESULTS / "hardware_geometry_selection.json"
    assert path.is_file()
    gs = json.loads(path.read_text(encoding="utf-8"))
    assert len(gs["ibm_conditions"]) == 12
    assert len(gs["rigetti_conditions"]) == 10
    assert len(gs["google_conditions"]) == 8

    # Part A: within-IBM failure of |r(2)| vs strong Pearson correlation of unlabeled decision flip
    w_ibm = gs["part_a_indicator_correlations"]["within_ibm_12c_gain_pp"]
    assert w_ibm["abs_r2"]["spearman_rho"] < 0.0
    assert w_ibm["unlab_decision_flip_pct"]["spearman_rho"] > 0.40
    assert w_ibm["unlab_decision_flip_pct"]["pearson_r"] > 0.60
    assert w_ibm["unlab_decision_flip_pct"]["pearson_p"] < 0.03

    # Part B: unlabeled decision-LOO beats strongest_corr on ALL 5 IBM configs at 10% and 20% budgets
    b_ibm = gs["part_b_aggregate_budget_curves"]["ibm_5_swept_configs"]
    assert abs(b_ibm["10pct"]["unlab_loo_decision"]["mean_gain_pp"] - 0.427) < 0.01
    assert abs(b_ibm["10pct"]["strongest_corr"]["mean_gain_pp"] - 0.336) < 0.01
    assert abs(b_ibm["20pct"]["mean_unlab_loo_adv_over_corr_pp"] - 0.103) < 0.01
    assert b_ibm["10pct"]["unlab_loo_decision"]["mean_sum_pe"] < 0.5 * b_ibm["10pct"]["strongest_corr"]["mean_sum_pe"]

    swept_ibm = [c for c in gs["ibm_conditions"] if c["budget_sweep"]]
    assert len(swept_ibm) == 5
    for c in swept_ibm:
        assert c["budget_sweep"]["10pct"]["unlab_loo_vs_corr"]["advantage_pp"] > 0.0
        assert c["budget_sweep"]["20pct"]["unlab_loo_vs_corr"]["advantage_pp"] > 0.0
        # Ensure CIs bracket the point estimate cleanly (catches continuous-array truncation bugs)
        for fk in ("10pct", "20pct"):
            lr = c["budget_sweep"][fk]["unlab_loo_vs_random"]
            assert lr["ci95_pp"][0] <= lr["advantage_pp"] + 0.05
            assert lr["advantage_pp"] - 0.05 <= lr["ci95_pp"][1]


