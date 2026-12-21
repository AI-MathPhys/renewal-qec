#!/usr/bin/env python3
"""Experiment 15: Robust decision-oriented calibration under model misspecification.

Implements and validates the three successive algorithmic robustness upgrades:
  A. Heterogeneous expanded candidate family (memoryless, lag-1..5 renewals,
     non-renewal 2-regime HMMs, persistent burst HMMs, renewal mixtures, and
     asymmetric readout noise), tested on BOTH the 4 previously failed regimes
     AND 3 strictly withheld out-of-family generators.
  B. Low-dimensional sequential model-adequacy guard (LowDimAdequacyGuard with
     disjoint 25% calibration/validation splitting and alpha-spent exact
     Bernstein bounds over marginal, overlapping-check, lagged, triple-run,
     and dispersion syndrome statistics).
  C. Model-free reference-decoder safety guard (Proposition S5:
     R(delta_1) - R(delta_0) <= P(delta_1(Y) != delta_0(Y))) with exact
     Clopper-Pearson upper confidence bound U_dis <= eps_safe, plus an
     explicitly separate small-budget labeled calibration gate on hardware
     (strictly within the calibration half; never touching held-out test labels).
  D. Conventional-calibration stopping baselines (predictive TV tolerance,
     predictive KL tolerance, and fixed parameter-estimation tolerance) on the
     repetition-code multi-lag benchmark.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import time
from typing import Any

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np
import pymatching
import stim

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "robust_adaptive_calibration.json"


# =============================================================================
# Part A & B: Exact 3-Qubit Repetition Libraries & Generators
# =============================================================================


def _make_burst_hmm(p_target: float, p_lo: float, p_hi: float, down: float) -> rq.EdgeHMM:
    hf = (p_target - p_lo) / (p_hi - p_lo)
    up = down * hf / (1.0 - hf)
    pmat = np.array([[1.0 - up, up], [down, 1.0 - down]], dtype=float)
    em = np.array([p_lo, p_hi], dtype=float)
    return rq.EdgeHMM(np.stack([(1.0 - em[:, None]) * pmat, em[:, None] * pmat]), rq.stationary_distribution(pmat))


def _make_withheld_3state_hmm(p_target: float = 0.03) -> rq.EdgeHMM:
    """Truly withheld 3-state non-renewal cyclic/bursty HMM (NOT in expanded library)."""
    # State 0: quiet (0.003), State 1: moderate (0.045), State 2: hot burst (0.38)
    pmat = np.array(
        [
            [0.94, 0.05, 0.01],
            [0.12, 0.80, 0.08],
            [0.25, 0.15, 0.60],
        ],
        dtype=float,
    )
    stat = rq.stationary_distribution(pmat)
    # Tune emission rates proportionally to match exact stationary rate p_target
    base_em = np.array([0.003, 0.045, 0.38], dtype=float)
    scale = p_target / float(stat @ base_em)
    em = np.clip(base_em * scale, 1e-4, 0.49)
    return rq.EdgeHMM(np.stack([(1.0 - em[:, None]) * pmat, em[:, None] * pmat]), stat)


def _build_renewal_16_specs(p: float = 0.03) -> list[dict[str, Any]]:
    specs: list[dict[str, Any]] = [
        {"name": "memoryless", "family": "memoryless", "lag": 0, "v": p, "q_l": 0.0, "q_r": 0.0,
         "hmm": rq.EdgeHMM.from_renewal(np.array([p]))}
    ]
    for lag in (1, 2, 3, 4, 5):
        for v in (0.25, 0.50, 0.75):
            specs.append(
                {
                    "name": f"lag{lag}_v{int(round(100*v))}",
                    "family": "renewal",
                    "lag": lag,
                    "v": v,
                    "q_l": 0.0,
                    "q_r": 0.0,
                    "hmm": rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, lag, v)),
                }
            )
    return specs


def _build_heterogeneous_specs(p: float = 0.03) -> list[dict[str, Any]]:
    """Expanded heterogeneous candidate family spanning renewal, non-renewal HMM,
    persistent bursts, renewal mixtures, and asymmetric noisy readout."""
    specs = _build_renewal_16_specs(p)
    # Non-renewal 2-regime HMMs (varying switching speed & contrast)
    specs.append({"name": "hmm_regime_default", "family": "nonrenewal_hmm", "q_l": 0.0, "q_r": 0.0, "hmm": rq.regime_hmm(p)})
    specs.append({"name": "hmm_regime_fast", "family": "nonrenewal_hmm", "q_l": 0.0, "q_r": 0.0, "hmm": _make_burst_hmm(p, 0.008, 0.22, 0.25)})
    # Persistent burst HMMs
    specs.append({"name": "hmm_burst_strong", "family": "burst_hmm", "q_l": 0.0, "q_r": 0.0, "hmm": _make_burst_hmm(p, 0.004, 0.45, 0.08)})
    specs.append({"name": "hmm_burst_mod", "family": "burst_hmm", "q_l": 0.0, "q_r": 0.0, "hmm": _make_burst_hmm(p, 0.006, 0.30, 0.15)})
    # Renewal mixtures (50/50 memoryless + delayed lag)
    hmm_mem = rq.EdgeHMM.from_renewal(np.array([p]))
    for lag in (2, 3, 5):
        hmm_lk = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, lag, 0.75))
        specs.append(
            {
                "name": f"mix_mem_lag{lag}",
                "family": "mixture",
                "q_l": 0.0,
                "q_r": 0.0,
                "mix": (hmm_mem, hmm_lk, 0.5),
            }
        )
    # Asymmetric readout noise candidates across key temporal regimes
    for ql, qr, qtag in [(0.02, 0.04, "q2_4"), (0.05, 0.10, "q5_10")]:
        for base_name, hmm_obj in [
            ("mem", hmm_mem),
            ("lag2_v75", rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 2, 0.75))),
            ("lag3_v75", rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 3, 0.75))),
            ("burst", _make_burst_hmm(p, 0.004, 0.45, 0.08)),
        ]:
            specs.append(
                {
                    "name": f"{base_name}_{qtag}",
                    "family": "noisy_readout",
                    "q_l": ql,
                    "q_r": qr,
                    "hmm": hmm_obj,
                }
            )
    return specs


def _spec_word_probs(sp: dict[str, Any], rounds: int) -> np.ndarray:
    if "mix" in sp:
        h1, h2, w1 = sp["mix"]
        return w1 * rq.single_site_word_probs_from_hmm(h1, rounds) + (1.0 - w1) * rq.single_site_word_probs_from_hmm(h2, rounds)
    return rq.single_site_word_probs_from_hmm(sp["hmm"], rounds)


def _compile_library(
    specs: list[dict[str, Any]],
    deploy_rounds: int = 6,
    cal_horizons: tuple[int, ...] = (2, 3, 4, 5, 6),
) -> tuple[rq.ExactCosetDecisionProblem, rq.DiscreteObservationModel]:
    w0_list, w1_list = [], []
    obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_horizons}
    for sp in specs:
        ql, qr = float(sp.get("q_l", 0.0)), float(sp.get("q_r", 0.0))
        pw_d = _spec_word_probs(sp, deploy_rounds)
        w0, w1 = rq.exact_repetition3_cosets(pw_d, rounds=deploy_rounds, q_l=ql, q_r=qr)
        w0_list.append(w0)
        w1_list.append(w1)
        for h in cal_horizons:
            pw_c = pw_d if h == deploy_rounds else _spec_word_probs(sp, h)
            obs_by_h[f"T{h}"].append(rq.exact_repetition3_syndrome_probs(pw_c, rounds=h, q_l=ql, q_r=qr))
    dec = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack(w0_list, axis=0),
        np.stack(w1_list, axis=0),
        model_names=tuple(s["name"] for s in specs),
    )
    obs = rq.DiscreteObservationModel({k: np.stack(v, axis=0) for k, v in obs_by_h.items()})
    return dec, obs


def _build_test_generators(p: float = 0.03, cal_horizons: tuple[int, ...] = (2, 3, 4, 5, 6)) -> dict[str, dict[str, Any]]:
    """Build all 8 generators: 4 failed Check-1/3b cases + 3 truly withheld + 1 in-family control."""
    hmm_mem = rq.EdgeHMM.from_renewal(np.array([p]))
    hmm_l1 = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 1, 0.50))
    hmm_l2 = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 2, 0.75))
    hmm_l3 = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 3, 0.75))
    hmm_l4 = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(p, 4, 0.75))
    hmm_reg = rq.regime_hmm(p)
    hmm_burst = _make_burst_hmm(p, 0.004, 0.45, 0.08)
    hmm_3st = _make_withheld_3state_hmm(p)

    gens_raw: dict[str, tuple[str, dict[int, np.ndarray], float, float]] = {
        # 4 previously failed regimes
        "nonrenewal_regime_hmm": ("failed_prev", {h: rq.single_site_word_probs_from_hmm(hmm_reg, h) for h in cal_horizons}, 0.0, 0.0),
        "persistent_burst_hmm": ("failed_prev", {h: rq.single_site_word_probs_from_hmm(hmm_burst, h) for h in cal_horizons}, 0.0, 0.0),
        "mixture_mem_lag3": (
            "failed_prev",
            {h: 0.5 * rq.single_site_word_probs_from_hmm(hmm_mem, h) + 0.5 * rq.single_site_word_probs_from_hmm(hmm_l3, h) for h in cal_horizons},
            0.0, 0.0,
        ),
        "noisy_readout_005_010": ("failed_prev", {h: rq.single_site_word_probs_from_hmm(hmm_l2, h) for h in cal_horizons}, 0.05, 0.10),
        # 3 truly withheld out-of-family generators (absent from BOTH 16-law AND 31-law expanded libraries!)
        "withheld_3state_cyclic_hmm": ("withheld_oof", {h: rq.single_site_word_probs_from_hmm(hmm_3st, h) for h in cal_horizons}, 0.0, 0.0),
        "withheld_asym_mix_lag1_lag4": (
            "withheld_oof",
            {h: 0.65 * rq.single_site_word_probs_from_hmm(hmm_l1, h) + 0.35 * rq.single_site_word_probs_from_hmm(hmm_l4, h) for h in cal_horizons},
            0.0, 0.0,
        ),
        "withheld_extreme_noisy_readout": ("withheld_oof", {h: rq.single_site_word_probs_from_hmm(hmm_l3, h) for h in cal_horizons}, 0.12, 0.02),
        # 1 in-family control
        "infamily_lag3_v75": ("infamily_ctrl", {h: rq.single_site_word_probs_from_hmm(hmm_l3, h) for h in cal_horizons}, 0.0, 0.0),
    }

    out = {}
    for name, (cat, pw_map, ql, qr) in gens_raw.items():
        w0_t, w1_t = rq.exact_repetition3_cosets(pw_map[6], rounds=6, q_l=ql, q_r=qr)
        r_opt = float(1.0 - np.maximum(w0_t, w1_t).sum())
        obs_t = {f"T{h}": rq.exact_repetition3_syndrome_probs(pw, rounds=h, q_l=ql, q_r=qr) for h, pw in pw_map.items()}
        out[name] = {"category": cat, "w0": w0_t, "w1": w1_t, "r_opt": r_opt, "obs": obs_t}
    return out


def _eval_rule_under_truth(dec_lib: rq.ExactCosetDecisionProblem, post: np.ndarray, w0_t: np.ndarray, w1_t: np.ndarray) -> tuple[float, np.ndarray]:
    """Return ``(true_risk, decision_bit_vector)`` for posterior-optimal rule from ``dec_lib``."""
    w_bar0 = post @ dec_lib.weights[:, :, 0]
    w_bar1 = post @ dec_lib.weights[:, :, 1]
    diff = w_bar0 - w_bar1
    tot = w_bar0 + w_bar1
    ties = np.abs(diff) <= 1e-13 * np.maximum(tot, 1e-300)
    choose_0 = (~ties) & (diff > 0.0)
    choose_1 = (~ties) & (diff < 0.0)
    err = np.zeros_like(w0_t)
    err[choose_0] = w1_t[choose_0]
    err[choose_1] = w0_t[choose_1]
    err[ties] = 0.5 * (w0_t[ties] + w1_t[ties])
    dec_bits = np.where(choose_1, 1, 0).astype(np.uint8)
    return float(err.sum()), dec_bits


_SYN_SHARED: dict[str, Any] = {}


def _run_synthetic_variant_job(job: tuple[str, str, int, int, int]) -> tuple[str, str, dict[str, Any]]:
    gname, variant, n_reps, n_mc, seed = job
    gen = _SYN_SHARED["gens"][gname]
    w0_t, w1_t, r_opt, obs_t = gen["w0"], gen["w1"], gen["r_opt"], gen["obs"]
    cal_hs = (2, 3, 4, 5, 6)
    actions = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=32) for h in cal_hs]
    horizons_map = {f"T{h}": h for h in cal_hs}

    if variant in ("v0_renewal_unguarded", "v1_renewal_lowdim_guard"):
        dec_lib = _SYN_SHARED["dec_ren"]
        obs_lib = _SYN_SHARED["obs_ren"]
    else:
        dec_lib = _SYN_SHARED["dec_het"]
        obs_lib = _SYN_SHARED["obs_het"]

    prior = np.full(dec_lib.n_models, 1.0 / dec_lib.n_models, dtype=float)
    # Reference decoder = memoryless (index 0 in both libraries)
    ref_post = np.zeros(dec_lib.n_models, dtype=float)
    ref_post[0] = 1.0
    r_ref, ref_bits = _eval_rule_under_truth(dec_lib, ref_post, w0_t, w1_t)

    use_ld_guard = variant in ("v1_renewal_lowdim_guard", "v2_heterogeneous_lowdim_guard", "v3_heterogeneous_plus_ref_guard")
    use_ref_guard = variant == "v3_heterogeneous_plus_ref_guard"
    use_ref_fallback_on_uncert = variant != "v0_renewal_unguarded"

    def _eval_fn(post: np.ndarray) -> tuple[float, float]:
        r_dep, _ = _eval_rule_under_truth(dec_lib, post, w0_t, w1_t)
        return r_dep, r_opt

    n_cert = 0
    n_cert_valid = 0
    n_inadequate = 0
    n_fallback_ref = 0
    n_ref_guard_blocked = 0
    costs = []
    deployed_risks = []
    rel_excess_list = []
    deteriorations_vs_ref = []
    stop_reasons: dict[str, int] = {}

    n_val_adeq = 1024  # independent pre-certification unlabeled T6 validation shots for low-dim adequacy
    n_val_ref = 512  # independent unlabeled validation shots for Proposition S5 guard
    eps_safe = 0.01  # 1.0 pp conservative reference safety tolerance
    p_true_t6 = obs_t["T6"]
    cdf_t6 = np.cumsum(p_true_t6)
    cdf_t6[-1] = 1.0

    for rep in range(n_reps):
        ld_guard = (
            rq.LowDimAdequacyGuard(obs_lib.likelihoods, horizons_map, alpha_adequacy=0.01)
            if use_ld_guard
            else None
        )
        traj = rq.run_calibration_episode(
            policy="decision_oriented",
            actions=actions,
            obs_model=obs_lib,
            decision_problem=dec_lib,
            prior=prior,
            budget_cost=24000.0,
            tolerance=0.10,
            alpha=0.05,
            true_model_idx=None,
            true_model_name=gname,
            true_obs_probs=obs_t,
            true_eval_fn=_eval_fn,
            n_mc_per_model=n_mc,
            seed=seed + rep * 97,
            record_steps=False,
            lowdim_adequacy_guard=ld_guard,
            adequacy_split_fraction=0.25 if use_ld_guard else 0.0,
        )
        cost = traj.total_cost
        sr = traj.stop_reason
        certified = bool(traj.certified)
        r_dep, cand_bits = _eval_rule_under_truth(dec_lib, traj.final_posterior, w0_t, w1_t)
        fell_back = False

        # Dedicated independent pre-certification low-dimensional adequacy validation batch:
        # prevents premature certification after 1-2 short calibration batches (where n_val is tiny)
        # by verifying that at least one surviving model in C_t passes exact finite-sample Bernstein
        # moment bounds over detector marginals, overlap, lags 1..4, triple-runs, and dispersion.
        if use_ld_guard and certified:
            rng_ad = np.random.default_rng(seed + rep * 97 + 555555)
            u_ad = rng_ad.random(n_val_adeq)
            syn_ad = np.minimum(np.searchsorted(cdf_t6, u_ad), len(p_true_t6) - 1)
            cnt_ad = np.bincount(syn_ad, minlength=len(p_true_t6))
            pre_guard = rq.LowDimAdequacyGuard(obs_lib.likelihoods, horizons_map, alpha_adequacy=0.01)
            ad_res = pre_guard.update_and_check("T6", cnt_ad)
            cost += float(n_val_adeq * 6)  # honestly account for pre-certification validation rounds!
            cset_ad = np.intersect1d(traj.final_confidence_set, ad_res["adequate_models"])
            if cset_ad.size == 0:
                certified = False
                sr = "model_inadequate"

        if sr == "model_inadequate":
            n_inadequate += 1

        # If uncertified under safety-enabled variants, fall back to reference decoder
        if (not certified) and use_ref_fallback_on_uncert:
            r_dep = r_ref
            fell_back = True
            n_fallback_ref += 1

        # Proposition S5 reference-decoder disagreement safety guard (model-free!)
        if use_ref_guard and (not fell_back):
            rng_val = np.random.default_rng(seed + rep * 97 + 777777)
            u = rng_val.random(n_val_ref)
            syn_val = np.searchsorted(cdf_t6, u)
            syn_val = np.minimum(syn_val, len(p_true_t6) - 1)
            dis_cnt = int(np.sum(cand_bits[syn_val] != ref_bits[syn_val]))
            rg = rq.ReferenceDecoderSafetyGuard(eps_safe=eps_safe, alpha_safe=0.05, sequential=False)
            rg_res = rg.evaluate(dis_cnt, n_val_ref)
            cost += float(n_val_ref * 6)  # account fully for validation rounds!
            if not rg_res["deploy_candidate"]:
                r_dep = r_ref
                fell_back = True
                certified = False
                sr = "ref_guard_fallback"
                n_ref_guard_blocked += 1
                n_fallback_ref += 1

        stop_reasons[sr] = stop_reasons.get(sr, 0) + 1
        ex = max(r_dep - r_opt, 0.0)
        rel = ex / max(r_opt, 1e-12)
        if certified:
            n_cert += 1
            if rel <= 0.10 + 1e-12:
                n_cert_valid += 1
        costs.append(cost)
        deployed_risks.append(r_dep)
        rel_excess_list.append(rel)
        deteriorations_vs_ref.append(r_dep - r_ref)

    return gname, variant, {
        "category": gen["category"],
        "replicates": n_reps,
        "certified_rate": float(n_cert / n_reps),
        "spurious_cert_rate": float((n_cert - n_cert_valid) / n_reps),
        "cert_valid_rate": float(n_cert_valid / n_cert) if n_cert > 0 else None,
        "inadequate_rate": float(n_inadequate / n_reps),
        "fallback_to_ref_rate": float(n_fallback_ref / n_reps),
        "ref_guard_blocked_rate": float(n_ref_guard_blocked / n_reps),
        "median_cost": float(np.median(costs)),
        "true_bayes_risk_pct": 100.0 * r_opt,
        "ref_risk_pct": 100.0 * r_ref,
        "mean_deployed_risk_pct": 100.0 * float(np.mean(deployed_risks)),
        "mean_rel_excess_pct": 100.0 * float(np.mean(rel_excess_list)),
        "mean_deterioration_vs_ref_pp": 100.0 * float(np.mean(deteriorations_vs_ref)),
        "max_deterioration_vs_ref_pp": 100.0 * float(np.max(deteriorations_vs_ref)),
        "stop_reasons": stop_reasons,
    }


# =============================================================================
# Part D: Conventional Stopping Baselines (TV, KL, Parameter Tolerance)
# =============================================================================


def _run_conventional_stopping_job(job: tuple[str, str, int, int, int]) -> tuple[str, str, dict[str, Any]]:
    tname, mode_tag, n_reps, n_mc, seed = job
    dec = _SYN_SHARED["dec_ren"]
    obs = _SYN_SHARED["obs_ren"]
    specs = _SYN_SHARED["specs_ren"]
    n2i = {s["name"]: i for i, s in enumerate(specs)}
    tidx = n2i[tname]
    cal_hs = (2, 3, 4, 5, 6)
    actions = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=32) for h in cal_hs]
    prior = np.full(len(specs), 1.0 / len(specs), dtype=float)
    # Parameter vector [lag/5.0, return_prob] normalized to [0, 1]
    pvecs = np.array([[float(s["lag"]) / 5.0, float(s["v"])] for s in specs], dtype=float)

    cfg_map = {
        "decision_oriented": ("decision_oriented", "decision", {}),
        "fixed_full_dec": ("fixed_full", "decision", {}),
        "info_gain_dec": ("info_gain", "decision", {}),
        "info_gain_tv_001": ("info_gain", "tv_tol", {"tv_tol": 0.01}),
        "info_gain_tv_0005": ("info_gain", "tv_tol", {"tv_tol": 0.005}),
        "info_gain_kl_5e4": ("info_gain", "kl_tol", {"kl_tol": 5e-4}),
        "info_gain_param_tol_15": ("info_gain", "param_tol", {"param_vectors": pvecs, "param_tol": 0.15}),
        "info_gain_single_law": ("info_gain", "param_ident", {}),
    }
    pol, sm, kw = cfg_map[mode_tag]
    trajs = [
        rq.run_calibration_episode(
            policy=pol,
            actions=actions,
            obs_model=obs,
            decision_problem=dec,
            prior=prior,
            budget_cost=60000.0,
            tolerance=0.10,
            alpha=0.05,
            true_model_idx=tidx,
            true_model_name=tname,
            n_mc_per_model=n_mc,
            seed=seed + r * 37,
            record_steps=False,
            stop_mode=sm,
            **kw,
        )
        for r in range(n_reps)
    ]
    costs = np.array([t.total_cost for t in trajs], dtype=float)
    rels = np.array([t.true_rel_excess_risk for t in trajs], dtype=float)
    ents = np.array([rq.posterior_entropy(t.final_posterior) for t in trajs], dtype=float)
    return tname, mode_tag, {
        "replicates": n_reps,
        "median_cost": float(np.median(costs)),
        "mean_cost": float(np.mean(costs)),
        "iqr_cost": [float(np.quantile(costs, 0.25)), float(np.quantile(costs, 0.75))],
        "certified_rate": float(np.mean([t.certified for t in trajs])),
        "coverage_rate": float(np.mean([bool(t.true_in_confidence_set) for t in trajs])),
        "mean_rel_excess_pct": 100.0 * float(np.mean(rels)),
        "mean_final_entropy": float(np.mean(ents)),
    }


# =============================================================================
# Part C: Real Hardware Safety Gate Verification (IBM, Rigetti, Willow 2026, Dynamic)
# =============================================================================


def _load_exp14_helpers():
    sp = importlib.util.spec_from_file_location("exp14", ROOT / "experiments" / "14_cross_hardware_benchmark.py")
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def _eval_hardware_safety_condition(
    label: str,
    vendor: str,
    pred_ref_val: np.ndarray,
    pred_cand_val: np.ndarray,
    obs_val: np.ndarray,
    pred_ref_test: np.ndarray,
    pred_cand_test: np.ndarray,
    obs_test: np.ndarray,
    unlabeled_ll_gain_mnats: float,
    unprotected_selected_ext: bool,
    n_labeled_budget: int = 1000,
    eps_safe_grid: tuple[float, ...] = (0.005, 0.01, 0.02),
    seed: int = 0,
) -> dict[str, Any]:
    """Evaluate Proposition S5 unlabeled disagreement guard + separate labeled calibration gate.

    Strict anti-leakage:
      - Unlabeled guard uses ONLY ``pred_ref_val != pred_cand_val`` (zero logical labels!).
      - Separate labeled calibration gate uses ONLY the first ``n_labeled_budget`` calibration
        validation records ``obs_val[:n_labeled_budget]`` (never ``obs_test``!).
      - Final scoring uses ONLY ``obs_test``!
    """
    n_val = len(pred_ref_val)
    dis_cnt = int(np.sum(pred_ref_val != pred_cand_val))
    err_ref_test = (pred_ref_test != obs_test).astype(np.uint8)
    err_cand_test = (pred_cand_test != obs_test).astype(np.uint8)
    ref_pct = 100.0 * float(err_ref_test.mean())
    cand_pct = 100.0 * float(err_cand_test.mean())

    # 1. Unprotected adaptive selector
    err_unprot = err_cand_test if unprotected_selected_ext else err_ref_test

    # 2. Strictly unlabeled safety-guarded selector (Proposition S5) across eps_safe thresholds
    unlabeled_modes = {}
    for eps_s in eps_safe_grid:
        rg = rq.ReferenceDecoderSafetyGuard(eps_safe=eps_s, alpha_safe=0.05, sequential=False)
        res = rg.evaluate(dis_cnt, n_val)
        # Deploy candidate only when BOTH unlabeled log-loss > 0 AND U_dis <= eps_safe
        deploy = bool(unprotected_selected_ext and unlabeled_ll_gain_mnats > 0.05 and res["deploy_candidate"])
        err_dep = err_cand_test if deploy else err_ref_test
        unlabeled_modes[f"eps_{int(round(1000*eps_s)):02d}"] = {
            "eps_safe_pct": 100.0 * eps_s,
            "deploy_candidate": deploy,
            "p_hat_dis_pct": 100.0 * res["p_hat_dis"],
            "u_dis_pct": 100.0 * res["u_dis"],
            "heldout_err_pct": 100.0 * float(err_dep.mean()),
            "gain_vs_ref_pp": 100.0 * float(err_ref_test.mean() - err_dep.mean()),
        }

    # 3. Separate two-stage hybrid gate (unlabeled screening + small labeled calibration gate ONLY if U_dis > 0.5%)
    rg05 = rq.ReferenceDecoderSafetyGuard(eps_safe=0.005, alpha_safe=0.05, sequential=False).evaluate(dis_cnt, n_val)
    labeled_shots_spent = 0
    if not unprotected_selected_ext or unlabeled_ll_gain_mnats <= 0.05:
        hybrid_deploy = False
        hybrid_reason = "screened_out_unlabeled"
        gate_info = None
    elif rg05["deploy_candidate"]:
        hybrid_deploy = True
        hybrid_reason = "approved_unlabeled_disagreement_bound"
        gate_info = None
    else:
        n_lab = min(n_labeled_budget, n_val)
        labeled_shots_spent = n_lab
        err_ref_cal = (pred_ref_val[:n_lab] != obs_val[:n_lab]).astype(np.uint8)
        err_cand_cal = (pred_cand_val[:n_lab] != obs_val[:n_lab]).astype(np.uint8)
        gate_info = rq.labeled_calibration_gate(err_ref_cal, err_cand_cal, alpha=0.05, min_gain=0.0)
        hybrid_deploy = bool(gate_info["deploy_candidate"])
        hybrid_reason = "approved_labeled_cal_gate" if hybrid_deploy else "blocked_labeled_cal_gate"

    err_hyb = err_cand_test if hybrid_deploy else err_ref_test
    boot_hyb = rq.stratified_block_bootstrap([(err_ref_test, err_hyb)], block_size=min(500, max(50, len(obs_test) // 20)), n_boot=2000, seed=seed)

    return {
        "label": label,
        "vendor": vendor,
        "n_val_unlabeled": n_val,
        "n_test": len(obs_test),
        "unlabeled_ll_gain_mnats": float(unlabeled_ll_gain_mnats),
        "p_hat_dis_pct": 100.0 * float(dis_cnt / max(n_val, 1)),
        "u_dis_pct": 100.0 * float(rg05["u_dis"]),
        "ref_err_pct": ref_pct,
        "cand_err_pct": cand_pct,
        "unprotected_gain_vs_ref_pp": 100.0 * float(err_ref_test.mean() - err_unprot.mean()),
        "unlabeled_safety_guard": unlabeled_modes,
        "hybrid_labeled_gate": {
            "deploy_candidate": hybrid_deploy,
            "reason": hybrid_reason,
            "labeled_cal_shots_spent": labeled_shots_spent,
            "heldout_err_pct": 100.0 * float(err_hyb.mean()),
            "gain_vs_ref_pp": float(boot_hyb["delta_pp"]),
            "ci95_pp": boot_hyb["boot_ci95_pp"],
            "gate_details": gate_info,
        },
    }


def _fast_ll_gain_beyond_lag1_mnats(grid_tr: np.ndarray, grid_val: np.ndarray) -> float:
    """Fast vectorized out-of-sample elapsed-age renewal vs lag-1 Markov log-loss gain (mnats).

    Matches ``exp14._temporal_spectrum_and_models`` without running the slow unused 2-state HMM.
    Input arrays have shape ``(N, T, S)`` with binary entries in ``{0, 1}``.
    """
    tr = (grid_tr > 0).astype(np.int64)
    va = (grid_val > 0).astype(np.int64)
    t_len = tr.shape[1]
    if t_len < 3:
        return 0.0
    max_age = min(16, t_len)
    y_tr = tr[:, 1:, :].astype(np.float64)
    y_va = va[:, 1:, :].astype(np.float64)
    p1_tr = tr[:, :-1, :]
    p1_va = va[:, :-1, :]

    # Lag-1 Markov NLL on validation
    p_l1 = np.array([(y_tr[p1_tr == k].sum() + 1.0) / ((p1_tr == k).sum() + 2.0) for k in (0, 1)], dtype=float)
    q_l1 = np.clip(p_l1[p1_va], 1e-6, 1.0 - 1e-6)
    nll_l1 = float(-np.mean(y_va * np.log(q_l1) + (1.0 - y_va) * np.log(1.0 - q_l1)))

    # Elapsed-age renewal hazard NLL on validation
    age_tr = np.full(tr.shape, max_age, dtype=np.int64)
    age_va = np.full(va.shape, max_age, dtype=np.int64)
    for t in range(1, t_len):
        age_tr[:, t, :] = np.where(tr[:, t - 1, :] == 1, 1, np.minimum(age_tr[:, t - 1, :] + 1, max_age))
        age_va[:, t, :] = np.where(va[:, t - 1, :] == 1, 1, np.minimum(age_va[:, t - 1, :] + 1, max_age))
    a_tr = age_tr[:, 1:, :] - 1
    a_va = age_va[:, 1:, :] - 1
    p_ren = np.array([(y_tr[a_tr == k].sum() + 1.0) / ((a_tr == k).sum() + 2.0) for k in range(max_age)], dtype=float)
    q_ren = np.clip(p_ren[a_va], 1e-6, 1.0 - 1e-6)
    nll_ren = float(-np.mean(y_va * np.log(q_ren) + (1.0 - y_va) * np.log(1.0 - q_ren)))
    return float(1e3 * (nll_l1 - nll_ren))


def _run_hardware_safety_suite(seed: int) -> list[dict[str, Any]]:
    """Run Proposition S5 & hybrid labeled calibration gate across IBM, Rigetti, Willow 2026, & Google dynamic."""
    exp14 = _load_exp14_helpers()
    exp12_sp = importlib.util.spec_from_file_location("exp12", ROOT / "experiments" / "12_adaptive_hardware.py")
    exp12 = importlib.util.module_from_spec(exp12_sp)
    exp12_sp.loader.exec_module(exp12)

    results: list[dict[str, Any]] = []

    # --- 1. IBM Heron (kingston, pittsburgh, fez at d=5, 7, 9, 11 — strictly per-chain!) ---
    ibm_root = ROOT / "data" / "raw_external" / "ibm_20768087"
    for dev in ("ibm_kingston", "ibm_pittsburgh", "ibm_fez"):
        dev_dir = ibm_root / dev
        if not dev_dir.exists():
            continue
        for d in (5, 7, 9, 11):
            cfg_dir = dev_dir / f"d{d}_r{d}"
            if not cfg_dir.exists():
                matches = sorted(dev_dir.glob(f"*d{d}_r{d}*"))
                if not matches:
                    continue
                cfg_dir = matches[0]
            job_paths = sorted(cfg_dir.glob("job_*/bitstrings.json"))[:8]
            if not job_paths:
                continue
            all_r_val, all_c_val, all_o_val = [], [], []
            all_r_tst, all_c_tst, all_o_tst = [], [], []
            ll_gains = []
            for jp in job_paths:
                bs = json.loads(jp.read_text())
                chain_dets: dict[str, list[np.ndarray]] = {}
                chain_obs: dict[str, list[np.ndarray]] = {}
                d_val, r_val = d, d
                for entry in bs:
                    d_val = int(entry["metadata"]["D"])
                    r_val = int(entry["metadata"]["n_syndrome_rounds"])
                    ls = int(entry["metadata"]["logical_state"])
                    cregs = entry["per_shot_cregs"]
                    for dk in sorted(k for k in cregs if k.startswith("c_data_")):
                        sk = dk.replace("c_data_", "c_syndrome_")
                        data = np.array(cregs[dk], dtype=np.uint8)
                        syn = np.array(cregs[sk], dtype=np.uint8).reshape(-1, r_val, d_val - 1)[:, ::-1, :]
                        det = np.concatenate(
                            [
                                syn[:, 0:1, :],
                                syn[:, 1:, :] ^ syn[:, :-1, :],
                                (syn[:, -1, :] ^ (data[:, :-1] ^ data[:, 1:]))[:, None, :],
                            ],
                            axis=1,
                        )
                        obs = (data[:, 0] ^ ls).astype(np.uint8)
                        chain_dets.setdefault(dk, []).append(det)
                        chain_obs.setdefault(dk, []).append(obs)

                for dk in sorted(chain_dets):
                    d_list, o_list = chain_dets[dk], chain_obs[dk]
                    if len(d_list) == 2 and len(d_list[0]) == len(d_list[1]):
                        n_half = len(d_list[0]) // 2
                        det_cal = np.concatenate([d_list[0][:n_half], d_list[1][:n_half]], axis=0)
                        obs_cal = np.concatenate([o_list[0][:n_half], o_list[1][:n_half]], axis=0)
                        det_te = np.concatenate([d_list[0][n_half:], d_list[1][n_half:]], axis=0)
                        obs_te = np.concatenate([o_list[0][n_half:], o_list[1][n_half:]], axis=0)
                    else:
                        det_c = np.concatenate(d_list, axis=0)
                        obs_c = np.concatenate(o_list, axis=0)
                        n_half = len(obs_c) // 2
                        det_cal, obs_cal = det_c[:n_half], obs_c[:n_half]
                        det_te, obs_te = det_c[n_half:], obs_c[n_half:]
                    if len(obs_cal) < 200:
                        continue
                    n_fit = int(0.65 * len(obs_cal))
                    df3, dv3 = det_cal[:n_fit], det_cal[n_fit:]
                    ov = obs_cal[n_fit:]
                    ll_gains.append(_fast_ll_gain_beyond_lag1_mnats(df3, dv3))
                    _, t_len, n_chk = df3.shape
                    yf = df3.reshape(len(df3), t_len * n_chk)
                    yv = dv3.reshape(len(dv3), t_len * n_chk)
                    yt = det_te.reshape(len(det_te), t_len * n_chk)
                    mu = yf.mean(axis=0).astype(float)
                    yc = yf.astype(float) - mu[None, :]
                    cov = (yc.T @ yc) / float(len(yf))
                    dem1 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=1)
                    dem2 = exp14._build_ibm_rep_dem(mu, cov, t_len, n_chk, max_dt=2)
                    m1 = pymatching.Matching.from_detector_error_model(dem1)
                    m2 = pymatching.Matching.from_detector_error_model(dem2)
                    all_r_val.append(m1.decode_batch(yv)[:, 0].astype(np.uint8))
                    all_c_val.append(m2.decode_batch(yv)[:, 0].astype(np.uint8))
                    all_o_val.append(ov)
                    all_r_tst.append(m1.decode_batch(yt)[:, 0].astype(np.uint8))
                    all_c_tst.append(m2.decode_batch(yt)[:, 0].astype(np.uint8))
                    all_o_tst.append(obs_te)
            if not all_o_tst:
                continue
            r = _eval_hardware_safety_condition(
                label=f"{dev}_d{d}_r{d}",
                vendor="IBM",
                pred_ref_val=np.concatenate(all_r_val),
                pred_cand_val=np.concatenate(all_c_val),
                obs_val=np.concatenate(all_o_val),
                pred_ref_test=np.concatenate(all_r_tst),
                pred_cand_test=np.concatenate(all_c_tst),
                obs_test=np.concatenate(all_o_tst),
                unlabeled_ll_gain_mnats=float(np.mean(ll_gains)),
                unprotected_selected_ext=True,
                n_labeled_budget=1000,
                seed=seed + len(results) * 101,
            )
            results.append(r)

    # --- 2. Rigetti Ankaa-2 (with_resets & without_resets across matched rounds 8..24) ---
    rig_dir = ROOT / "data" / "raw_external" / "rigetti_15364358" / "extracted_npz"
    for arm in ("without_resets", "with_resets"):
        for fp in sorted(rig_dir.glob(f"{arm}_circuit_*.npz")):
            dat = np.load(fp)
            rnum = int(dat["rounds"])
            if rnum not in (8, 12, 16, 20, 24):
                continue
            circ = stim.Circuit(str(dat["stim_circuit"]))
            hard = dat["hard"].astype(np.bool_)
            dets, obs = circ.compile_m2d_converter().convert(measurements=hard, separate_observables=True)
            obs = obs[:, 0].astype(np.uint8)
            n = len(obs)
            n_tr = n // 2
            n_fit = int(0.80 * n_tr)
            df, dv, dt = dets[:n_fit], dets[n_fit:n_tr], dets[n_tr:]
            ov, ot = obs[n_fit:n_tr], obs[n_tr:]
            # Build native topology DEM
            noisy = stim.Circuit()
            for inst in circ:
                if inst.name == "CZ":
                    noisy.append(inst)
                    noisy.append("DEPOLARIZE2", inst.targets_copy(), 0.01)
                elif inst.name == "M":
                    noisy.append("X_ERROR", inst.targets_copy(), 0.02)
                    noisy.append(inst)
                elif inst.name in ("SQRT_X", "SQRT_X_DAG"):
                    noisy.append(inst)
                    noisy.append("DEPOLARIZE1", inst.targets_copy(), 0.002)
                else:
                    noisy.append(inst)
            dem0 = noisy.detector_error_model(decompose_errors=True, ignore_decomposition_failures=True).flattened()
            coords = circ.get_detector_coordinates()
            n_det = circ.num_detectors
            by_xy: dict[tuple[float, float], dict[int, int]] = {}
            for di in range(n_det):
                x, y, t = coords[di][:3]
                by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
            sites = sorted(by_xy.keys())
            ts_common = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))
            grid_f = np.stack([df[:, [by_xy[s][t] for s in sites]] for t in ts_common], axis=1)
            grid_v = np.stack([dv[:, [by_xy[s][t] for s in sites]] for t in ts_common], axis=1)
            ll_rig_mnats = _fast_ll_gain_beyond_lag1_mnats(grid_f, grid_v)

            mu = df.mean(axis=0).astype(float)
            yc = df.astype(float) - mu[None, :]
            cov = (yc.T @ yc) / float(len(df))

            def _build_rig_spitz(max_dt: int) -> stim.DetectorErrorModel:
                dem_s = stim.DetectorErrorModel()
                seen: set[tuple[int, int]] = set()
                for inst in dem0:
                    if inst.type != "error":
                        continue
                    tgs = inst.targets_copy()
                    ds = [t.val for t in tgs if t.is_relative_detector_id()]
                    if len(ds) == 2:
                        a, b = ds
                        dt_v = abs(int(round(coords[a][2])) - int(round(coords[b][2])))
                        if dt_v > max_dt:
                            continue
                        pe = rq.spitz_lag_edge_prob(float(mu[a]), float(mu[b]), float(cov[a, b]))
                        dem_s.append("error", float(np.clip(pe if pe > 0 else 1e-4, 1e-4, 0.45)), tgs)
                        seen.add((min(a, b), max(a, b)))
                    elif len(ds) == 1:
                        a = ds[0]
                        dem_s.append("error", float(np.clip(mu[a] * 0.25, 1e-4, 0.45)), tgs)
                if max_dt >= 2:
                    for a in range(n_det):
                        for b in range(a + 1, n_det):
                            if (a, b) in seen:
                                continue
                            if coords[a][:2] == coords[b][:2]:
                                dt_v = abs(int(round(coords[a][2])) - int(round(coords[b][2])))
                                if 2 <= dt_v <= max_dt and cov[a, b] > 0:
                                    pe = rq.spitz_lag_edge_prob(float(mu[a]), float(mu[b]), float(cov[a, b]))
                                    if pe > 0.005:
                                        dem_s.append(
                                            "error",
                                            float(np.clip(pe, 1e-4, 0.45)),
                                            [stim.target_relative_detector_id(a), stim.target_relative_detector_id(b)],
                                        )
                return dem_s

            m1 = pymatching.Matching.from_detector_error_model(_build_rig_spitz(1))
            m2 = pymatching.Matching.from_detector_error_model(_build_rig_spitz(2))
            r = _eval_hardware_safety_condition(
                label=f"rigetti_{arm}_r{rnum:02d}",
                vendor="Rigetti",
                pred_ref_val=m1.decode_batch(dv)[:, 0].astype(np.uint8),
                pred_cand_val=m2.decode_batch(dv)[:, 0].astype(np.uint8),
                obs_val=ov,
                pred_ref_test=m1.decode_batch(dt)[:, 0].astype(np.uint8),
                pred_cand_test=m2.decode_batch(dt)[:, 0].astype(np.uint8),
                obs_test=ot,
                unlabeled_ll_gain_mnats=ll_rig_mnats,
                unprotected_selected_ext=True,
                n_labeled_budget=1000,
                seed=seed + len(results) * 101,
            )
            results.append(r)

    # --- 3. Google 2026 Willow RL (SI1000 & Freq — the previously failed hardware regime!) ---
    raw_2026 = exp12._resolve_raw_dir("google_2026_rl_qec/surface_code_distance_3_5_7")
    for p_label, dem_rel in [
        ("SI1000", "decoding_results/sparse_blossom_decoder_with_si1000_prior/error_model.dem"),
        ("Freq", "decoding_results/tesseract_decoder_with_frequency_calibrated_prior/error_model.dem"),
    ]:
        for cal_dir, patch, basis, rdir in exp12.RL_4:
            d_dir = raw_2026 / cal_dir / patch / basis / rdir
            circ = stim.Circuit.from_file(str(d_dir / "circuit_ideal.stim"))
            dem = exp12._decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(d_dir / dem_rel)))
            obs_all = np.frombuffer((d_dir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
            dets_all = exp12._load_b8_dets(d_dir / "detection_events.b8", len(obs_all), circ.num_detectors)
            n_cal = len(obs_all) // 2
            n_fit = int(0.75 * 4000)
            df, dv, dt = dets_all[:n_fit], dets_all[n_fit:4000], dets_all[n_cal:]
            ov, ot = obs_all[n_fit:4000], obs_all[n_cal:]
            n_det, det_s, det_t, t_min, n_t, sites, site_dets, xy_to_t = exp12._extract_site_geometry(circ)
            edges = exp12._parse_dem_edges(dem, det_s, det_t)
            base_r, ac1 = exp12._fit_tls_stats(df, site_dets)
            spitz_e, _ = exp12._fit_spitz_lag23_edges(df, sites, xy_to_t, n_t)
            ll_val = exp12._detector_logloss_validation(df, dv, sites, site_dets, xy_to_t, n_t, base_r, ac1)
            dem_sp = exp12._scale_dem(edges, np.ones(len(sites)), extra_edges=spitz_e)
            m_st, uc_st = exp12._make_matcher(dem)
            m_sp, uc_sp = exp12._make_matcher(dem_sp)
            lbl = f"willow2026_{p_label}_{'rl' if 'rl' in cal_dir else 'trad'}_{basis}"
            r = _eval_hardware_safety_condition(
                label=lbl,
                vendor="Google_Willow2026",
                pred_ref_val=exp12._decode(m_st, dv, uc_st),
                pred_cand_val=exp12._decode(m_sp, dv, uc_sp),
                obs_val=ov,
                pred_ref_test=exp12._decode(m_st, dt, uc_st),
                pred_cand_test=exp12._decode(m_sp, dt, uc_sp),
                obs_test=ot,
                unlabeled_ll_gain_mnats=1e3 * float(ll_val["lag2_over_lag1_gain"]),
                unprotected_selected_ext=True,
                n_labeled_budget=1000,
                seed=seed + len(results) * 101,
            )
            results.append(r)

    # --- 4. Google 2025 Dynamic Surface Codes (walking, hexagonal, iswap) ---
    dyn_dir = ROOT / "data" / "raw_external" / "google_14238907"
    for p_circ in sorted(dyn_dir.rglob("circuit_ideal.stim")):
        cdir = p_circ.parent
        dem_p = cdir / "decoding_results" / "correlated_matching_decoder_with_rl_optimized_prior" / "error_model.dem"
        if not dem_p.exists():
            dem_p = next(cdir.rglob("error_model.dem"), None)
        if dem_p is None or not (cdir / "detection_events.b8").exists():
            continue
        circ = stim.Circuit.from_file(str(p_circ))
        dem = exp12._decompose_dem_for_matching(stim.DetectorErrorModel.from_file(str(dem_p)))
        obs_all = np.frombuffer((cdir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
        dets_all = exp12._load_b8_dets(cdir / "detection_events.b8", len(obs_all), circ.num_detectors)
        n_cal = len(obs_all) // 2
        n_val = min(4000, n_cal // 4)
        n_fit = n_cal - n_val
        df, dv, dt = dets_all[:n_fit], dets_all[n_fit:n_cal], dets_all[n_cal:]
        ov, ot = obs_all[n_fit:n_cal], obs_all[n_cal:]
        n_det, det_s, det_t, t_min, n_t, sites, site_dets, xy_to_t = exp12._extract_site_geometry(circ)
        edges = exp12._parse_dem_edges(dem, det_s, det_t)
        base_r, ac1 = exp12._fit_tls_stats(df, site_dets)
        spitz_e, _ = exp12._fit_spitz_lag23_edges(df, sites, xy_to_t, n_t)
        # Compute unlabeled temporal log-loss gain on sites with longest temporal tracks
        by_xy = xy_to_t
        max_len = max(len(tm) for tm in by_xy.values())
        s_full = sorted([xy for xy, tm in by_xy.items() if len(tm) >= max(4, max_len - 2)])
        min_t = min(len(by_xy[s]) for s in s_full) if s_full else 0
        if s_full and min_t >= 4:
            gf = np.stack([np.stack([df[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_t]], axis=1) for s in s_full], axis=2)
            gv = np.stack([np.stack([dv[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_t]], axis=1) for s in s_full], axis=2)
            ll_mnats = _fast_ll_gain_beyond_lag1_mnats(gf, gv)
        else:
            ll_mnats = 0.0
        dem_sp = exp12._scale_dem(edges, np.ones(len(sites)), extra_edges=spitz_e)
        m_st, uc_st = exp12._make_matcher(dem)
        m_sp, uc_sp = exp12._make_matcher(dem_sp)
        rel_name = "_".join(cdir.relative_to(dyn_dir).parts)
        r = _eval_hardware_safety_condition(
            label=f"g25_{rel_name}",
            vendor="Google_Dynamic2025",
            pred_ref_val=exp12._decode(m_st, dv, uc_st),
            pred_cand_val=exp12._decode(m_sp, dv, uc_sp),
            obs_val=ov,
            pred_ref_test=exp12._decode(m_st, dt, uc_st),
            pred_cand_test=exp12._decode(m_sp, dt, uc_sp),
            obs_test=ot,
            unlabeled_ll_gain_mnats=ll_mnats,
            unprotected_selected_ext=True,
            n_labeled_budget=1000,
            seed=seed + len(results) * 101,
        )
        results.append(r)

    return results


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=200)
    parser.add_argument("--workers", type=int, default=min(32, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261217)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    n_reps = 20 if args.quick else args.replicates
    n_mc = 16 if args.quick else 32
    print(f"=== Experiment 15: Robust Adaptive Calibration & Safety Guards (reps={n_reps}, workers={args.workers}) ===", flush=True)

    specs_ren = _build_renewal_16_specs(0.03)
    specs_het = _build_heterogeneous_specs(0.03)
    dec_ren, obs_ren = _compile_library(specs_ren)
    dec_het, obs_het = _compile_library(specs_het)
    gens = _build_test_generators(0.03)

    _SYN_SHARED.clear()
    _SYN_SHARED.update(
        {
            "specs_ren": specs_ren,
            "specs_het": specs_het,
            "dec_ren": dec_ren,
            "obs_ren": obs_ren,
            "dec_het": dec_het,
            "obs_het": obs_het,
            "gens": gens,
        }
    )

    # Part A+B: Synthetic misspecification rescue & withheld OOF tests
    variants = [
        "v0_renewal_unguarded",
        "v1_renewal_lowdim_guard",
        "v2_heterogeneous_lowdim_guard",
        "v3_heterogeneous_plus_ref_guard",
    ]
    syn_jobs = [
        (gname, var, n_reps, n_mc, args.seed + gi * 10000 + vi * 1000)
        for gi, gname in enumerate(gens.keys())
        for vi, var in enumerate(variants)
    ]
    syn_out: dict[str, dict[str, Any]] = {g: {} for g in gens}
    import multiprocessing
    ctx = multiprocessing.get_context("fork")
    with ctx.Pool(min(args.workers, len(syn_jobs))) as pool:
        for gname, var, res in pool.imap_unordered(_run_synthetic_variant_job, syn_jobs):
            syn_out[gname][var] = res
            print(
                f"  [Syn {gname:30s} | {var:31s}] cert={100*res['certified_rate']:5.1f}% "
                f"spur={100*res['spurious_cert_rate']:5.1f}% inadeq={100*res['inadequate_rate']:5.1f}% "
                f"fb={100*res['fallback_to_ref_rate']:5.1f}% relEx={res['mean_rel_excess_pct']:6.2f}% "
                f"det_ref={res['mean_deterioration_vs_ref_pp']:+.3f}pp",
                flush=True,
            )

    # Part D: Conventional stopping baselines (TV, KL, parameter tolerance)
    conv_laws = ["memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag4_v75", "lag5_v75"]
    conv_modes = [
        "decision_oriented",
        "fixed_full_dec",
        "info_gain_dec",
        "info_gain_tv_001",
        "info_gain_tv_0005",
        "info_gain_kl_5e4",
        "info_gain_param_tol_15",
        "info_gain_single_law",
    ]
    conv_jobs = [
        (lk, mk, n_reps, n_mc, args.seed + 500000 + li * 10000 + mi * 1000)
        for li, lk in enumerate(conv_laws)
        for mi, mk in enumerate(conv_modes)
    ]
    conv_out: dict[str, dict[str, Any]] = {lk: {} for lk in conv_laws}
    with ctx.Pool(min(args.workers, len(conv_jobs))) as pool:
        for lk, mk, res in pool.imap_unordered(_run_conventional_stopping_job, conv_jobs):
            conv_out[lk][mk] = res
    print(f"  [Part D conventional stopping baselines done in {time.time()-t0:.1f}s]", flush=True)

    # Part C: Real hardware safety-guard evaluation
    t_hw = time.time()
    hw_out = _run_hardware_safety_suite(args.seed + 900000)
    print(f"  [Part C hardware safety guards ({len(hw_out)} conditions) done in {time.time()-t_hw:.1f}s]", flush=True)

    # Summarize hardware safety suite by vendor
    hw_summary: dict[str, Any] = {}
    for v in sorted({r["vendor"] for r in hw_out}):
        sub = [r for r in hw_out if r["vendor"] == v]
        hw_summary[v] = {
            "n_conditions": len(sub),
            "mean_unprotected_gain_pp": float(np.mean([r["unprotected_gain_vs_ref_pp"] for r in sub])),
            "min_unprotected_gain_pp": float(np.min([r["unprotected_gain_vs_ref_pp"] for r in sub])),
            "mean_unlabeled_eps10_gain_pp": float(np.mean([r["unlabeled_safety_guard"]["eps_10"]["gain_vs_ref_pp"] for r in sub])),
            "min_unlabeled_eps10_gain_pp": float(np.min([r["unlabeled_safety_guard"]["eps_10"]["gain_vs_ref_pp"] for r in sub])),
            "mean_hybrid_gain_pp": float(np.mean([r["hybrid_labeled_gate"]["gain_vs_ref_pp"] for r in sub])),
            "min_hybrid_gain_pp": float(np.min([r["hybrid_labeled_gate"]["gain_vs_ref_pp"] for r in sub])),
            "hybrid_deploy_rate": float(np.mean([r["hybrid_labeled_gate"]["deploy_candidate"] for r in sub])),
            "mean_labeled_cal_shots": float(np.mean([r["hybrid_labeled_gate"]["labeled_cal_shots_spent"] for r in sub])),
        }

    payload = {
        "metadata": {
            "script": "experiments/15_robust_adaptive_calibration.py",
            "replicates": n_reps,
            "n_renewal_library": len(specs_ren),
            "n_heterogeneous_library": len(specs_het),
            "seed": args.seed,
            "quick": bool(args.quick),
            "elapsed_sec": float(time.time() - t0),
        },
        "part_a_b_synthetic_robustness": syn_out,
        "part_c_hardware_safety_guards": {
            "vendor_summary": hw_summary,
            "conditions": hw_out,
        },
        "part_d_conventional_stopping_baselines": conv_out,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
