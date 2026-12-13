#!/usr/bin/env python3
"""Experiment 13: Comprehensive robustness suite for decision-oriented adaptive calibration.

Implements all 9 robustness checks:
  1. Model misspecification: non-renewal 2-state HMM (``regime_hmm``), strong persistent
     burst HMM, and mixed-lag processes outside the renewal library (with and without
     Krichevsky-Trofimov universal adequacy guard).
  2. Off-grid renewal parameters between candidate grid points.
  3. Unknown asymmetric readout errors (readout-aware vs misspecified ideal-readout library).
  4. Prior sensitivity (uniform vs deliberately misspecified 85%-wrong prior).
  5. Calibration cost-model overhead sensitivity (c_0 in {0, 1, 5}).
  6. Acquisition batch-size sensitivity (N_a in {16, 32, 64, 128}).
  7. Relative risk-tolerance trade-off (epsilon in {5%, 10%, 20%}).
  8. Optional-stopping empirical certification coverage across nominal levels
     (90%, 95%, 99%) with exact Clopper-Pearson 95% binomial CIs (1,000 replicates).
  9. Maximum-horizon failure and explicit abstention when permitted horizons cannot
     identify the true recurrence lag.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import os
from pathlib import Path
import time
from typing import Any

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np
import yaml

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CONFIG = ROOT / "configs" / "adaptive_calibration.yaml"
OUT_JSON = ROOT / "results" / "adaptive_robustness.json"


def _build_base_library(p: float = 0.03, deploy_rounds: int = 6, cal_horizons=(2, 3, 4, 5, 6), q_l=0.0, q_r=0.0):
    specs: list[dict[str, Any]] = [
        {"name": "memoryless", "lag": 0, "v": 0.0, "oracle_horizon": 2, "hazards": np.array([p])}
    ]
    for lag in (1, 2, 3, 4, 5):
        for v in (0.25, 0.50, 0.75):
            specs.append(
                {
                    "name": f"lag{lag}_v{int(round(100 * v)):02d}",
                    "lag": lag,
                    "v": v,
                    "oracle_horizon": min(deploy_rounds, max(2, lag + 1)),
                    "hazards": rq.lag_k_renewal_hazards(p, lag=lag, return_prob=v),
                }
            )
    w0_list, w1_list = [], []
    obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_horizons}
    for sp in specs:
        hmm = rq.EdgeHMM.from_renewal(sp["hazards"])
        pw_d = rq.single_site_word_probs_from_hmm(hmm, deploy_rounds)
        w0, w1 = rq.exact_repetition3_cosets(pw_d, rounds=deploy_rounds, q_l=q_l, q_r=q_r)
        w0_list.append(w0)
        w1_list.append(w1)
        for h_c in cal_horizons:
            pw_c = pw_d if h_c == deploy_rounds else rq.single_site_word_probs_from_hmm(hmm, h_c)
            obs_by_h[f"T{h_c}"].append(rq.exact_repetition3_syndrome_probs(pw_c, rounds=h_c, q_l=q_l, q_r=q_r))

    dec = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack(w0_list, axis=0),
        np.stack(w1_list, axis=0),
        model_names=tuple(sp["name"] for sp in specs),
    )
    obs = rq.DiscreteObservationModel({k: np.stack(v, axis=0) for k, v in obs_by_h.items()})
    return specs, dec, obs


def _external_law_oracle(
    word_probs_by_h: dict[int, np.ndarray],
    deploy_rounds: int,
    dec_lib: rq.ExactCosetDecisionProblem,
    q_l: float = 0.0,
    q_r: float = 0.0,
):
    """Build true observation distributions & exact held-out evaluator for an out-of-family law."""
    w0_t, w1_t = rq.exact_repetition3_cosets(word_probs_by_h[deploy_rounds], rounds=deploy_rounds, q_l=q_l, q_r=q_r)
    r_opt = float(1.0 - np.maximum(w0_t, w1_t).sum())
    obs_t = {
        f"T{h}": rq.exact_repetition3_syndrome_probs(pw, rounds=h, q_l=q_l, q_r=q_r)
        for h, pw in word_probs_by_h.items()
    }

    def _eval(post: np.ndarray) -> tuple[float, float]:
        # Evaluate the posterior-optimal recovery rule delta_pi(y) from dec_lib under true (w0_t, w1_t)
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
        return float(err.sum()), r_opt

    return obs_t, _eval, r_opt


def _summarize(trajs: list[rq.EpisodeTrajectory]) -> dict[str, Any]:
    n = len(trajs)
    costs = np.array([t.total_cost for t in trajs], dtype=float)
    cert = np.array([t.certified for t in trajs], dtype=bool)
    n_cert = int(cert.sum())
    reasons: dict[str, int] = {}
    for t in trajs:
        reasons[t.stop_reason] = reasons.get(t.stop_reason, 0) + 1
    rel = np.array([t.true_rel_excess_risk if np.isfinite(t.true_rel_excess_risk) else np.nan for t in trajs], dtype=float)
    ex = np.array([t.true_excess_risk for t in trajs], dtype=float)
    cov_flags = [t.true_in_confidence_set for t in trajs if t.true_in_confidence_set is not None]
    n_cov = int(sum(1 for v in cov_flags if v))
    cov_ci = list(rq.clopper_pearson_ci(n_cov, len(cov_flags))) if cov_flags else None
    val_flags = [t.certificate_valid_for_truth for t in trajs if t.certified and t.certificate_valid_for_truth is not None]
    n_ok = int(sum(1 for v in val_flags if v))
    n_bad = len(val_flags) - n_ok
    bad_ci = list(rq.clopper_pearson_ci(n_bad, len(val_flags))) if val_flags else None
    return {
        "replicates": n,
        "certified_count": n_cert,
        "certified_rate": float(n_cert / max(n, 1)),
        "stop_reasons": reasons,
        "median_cost": float(np.median(costs)),
        "mean_cost": float(costs.mean()),
        "mean_max_horizon": float(np.mean([t.max_horizon_used for t in trajs])),
        "mean_excess_risk_pp": float(100.0 * ex.mean()),
        "mean_rel_excess_pct": float(100.0 * np.nanmean(rel)) if np.any(np.isfinite(rel)) else None,
        "median_rel_excess_pct": float(100.0 * np.nanmedian(rel)) if np.any(np.isfinite(rel)) else None,
        "true_bayes_risk_pct": float(100.0 * trajs[0].true_bayes_risk),
        "coverage_rate": float(n_cov / len(cov_flags)) if cov_flags else None,
        "coverage_ci95": cov_ci,
        "cert_valid_rate": float(n_ok / len(val_flags)) if val_flags else None,
        "cert_error_count": n_bad,
        "cert_error_rate": float(n_bad / len(val_flags)) if val_flags else None,
        "cert_error_ci95": bad_ci,
    }


def _coverage_worker(job: tuple[Any, ...]) -> tuple[str, dict[str, Any]]:
    key, pol, alpha, actions, obs, dec, prior, budget, tol, true_indices, n_reps, n_mc, seed = job
    trajs = [
        rq.run_calibration_episode(
            policy=pol,
            actions=actions,
            obs_model=obs,
            decision_problem=dec,
            prior=prior,
            budget_cost=budget,
            tolerance=tol,
            alpha=alpha,
            true_model_idx=int(true_indices[r % len(true_indices)]),
            true_model_name=dec.model_names[int(true_indices[r % len(true_indices)])],
            n_mc_per_model=n_mc,
            seed=seed + r,
            record_steps=False,
        )
        for r in range(n_reps)
    ]
    return key, _summarize(trajs)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    parser.add_argument("--workers", type=int, default=min(24, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261215)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    cfg = yaml.safe_load(args.config.read_text(encoding="utf-8"))
    rcfg = cfg["robustness"]
    n_reps = 20 if args.quick else int(rcfg["replicates"])
    n_cov_reps = 60 if args.quick else int(rcfg["coverage_replicates"])
    n_mc = 16 if args.quick else 32
    cal_hs = (2, 3, 4, 5, 6)
    budget = 60000.0
    tol_default = 0.10
    alpha_default = 0.05

    t0 = time.time()
    print(f"=== Experiment 13: Adaptive Calibration Robustness Suite (reps={n_reps}, cov_reps={n_cov_reps}) ===", flush=True)
    specs, dec, obs = _build_base_library(p=0.03, deploy_rounds=6, cal_horizons=cal_hs)
    n2i = {s["name"]: i for i, s in enumerate(specs)}
    prior_unif = np.full(len(specs), 1.0 / len(specs), dtype=float)
    actions_std = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=32) for h in cal_hs]

    # ------------------------------------------------------------------
    # 1. Model Misspecification: Non-renewal HMM & Persistent Bursts
    # ------------------------------------------------------------------
    misspec_laws: dict[str, dict[int, np.ndarray]] = {}
    hmm_reg = rq.regime_hmm(0.03)
    misspec_laws["nonrenewal_regime_hmm"] = {h: rq.single_site_word_probs_from_hmm(hmm_reg, h) for h in cal_hs}
    # Strong persistent burst HMM
    h_b = np.array([0.004, 0.45])
    hf = (0.03 - h_b[0]) / (h_b[1] - h_b[0])
    down = 0.08
    up = down * hf / (1.0 - hf)
    pmat = np.array([[1.0 - up, up], [down, 1.0 - down]])
    hmm_burst = rq.EdgeHMM(np.stack([(1.0 - h_b[:, None]) * pmat, h_b[:, None] * pmat]), rq.stationary_distribution(pmat))
    misspec_laws["persistent_burst_hmm"] = {h: rq.single_site_word_probs_from_hmm(hmm_burst, h) for h in cal_hs}
    # Mixture of memoryless + lag-3 renewal
    hmm_mem = rq.EdgeHMM.from_renewal(np.array([0.03]))
    hmm_l3 = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, 3, 0.75))
    misspec_laws["mixture_mem_lag3"] = {
        h: 0.5 * rq.single_site_word_probs_from_hmm(hmm_mem, h) + 0.5 * rq.single_site_word_probs_from_hmm(hmm_l3, h)
        for h in cal_hs
    }

    misspec_out: dict[str, Any] = {}
    for lname, pw_map in misspec_laws.items():
        obs_t, eval_fn, _ = _external_law_oracle(pw_map, 6, dec)
        res_guard: dict[str, Any] = {}
        for glabel, adeq_a in [("unguarded", 0.0), ("kt_adequacy_001", 0.01)]:
            pol_map = {}
            for pi, pol in enumerate(["decision_oriented", "info_gain", "fixed_full"]):
                trajs = [
                    rq.run_calibration_episode(
                        policy=pol,
                        actions=actions_std,
                        obs_model=obs,
                        decision_problem=dec,
                        prior=prior_unif,
                        budget_cost=budget,
                        tolerance=tol_default,
                        alpha=alpha_default,
                        adequacy_alpha=adeq_a,
                        true_model_idx=None,
                        true_model_name=lname,
                        true_obs_probs=obs_t,
                        true_eval_fn=eval_fn,
                        n_mc_per_model=n_mc,
                        seed=args.seed + pi * 10000 + rep + (0 if adeq_a == 0 else 50000),
                        record_steps=False,
                    )
                    for rep in range(n_reps)
                ]
                pol_map[pol] = _summarize(trajs)
            res_guard[glabel] = pol_map
        misspec_out[lname] = res_guard
    print(f"  [Check 1 done in {time.time()-t0:.1f}s] Model misspecification complete.", flush=True)

    # ------------------------------------------------------------------
    # 2. Off-Grid Renewal Parameters
    # ------------------------------------------------------------------
    offgrid_defs = {
        "offgrid_lag2_p028_v62": rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.028, 2, 0.62)),
        "offgrid_lag3_p032_v63": rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.032, 3, 0.63)),
        "offgrid_lag5_p030_v60": rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.030, 5, 0.60)),
    }
    offgrid_out: dict[str, Any] = {}
    for lname, hmm_og in offgrid_defs.items():
        pw_map = {h: rq.single_site_word_probs_from_hmm(hmm_og, h) for h in cal_hs}
        obs_t, eval_fn, _ = _external_law_oracle(pw_map, 6, dec)
        pol_map = {}
        for pi, pol in enumerate(["decision_oriented", "info_gain", "fixed_full"]):
            trajs = [
                rq.run_calibration_episode(
                    policy=pol,
                    actions=actions_std,
                    obs_model=obs,
                    decision_problem=dec,
                    prior=prior_unif,
                    budget_cost=budget,
                    tolerance=tol_default,
                    alpha=alpha_default,
                    true_model_idx=None,
                    true_model_name=lname,
                    true_obs_probs=obs_t,
                    true_eval_fn=eval_fn,
                    n_mc_per_model=n_mc,
                    seed=args.seed + 100000 + pi * 10000 + rep,
                    record_steps=False,
                )
                for rep in range(n_reps)
            ]
            pol_map[pol] = _summarize(trajs)
        offgrid_out[lname] = pol_map
    print(f"  [Check 2 done in {time.time()-t0:.1f}s] Off-grid parameters complete.", flush=True)

    # ------------------------------------------------------------------
    # 3. Unknown Readout Errors (misspecified ideal library vs readout-aware)
    # ------------------------------------------------------------------
    readout_out: dict[str, Any] = {}
    for rname, (ql, qr) in [("noisy_002_004", (0.02, 0.04)), ("noisy_005_010", (0.05, 0.10))]:
        hmm_true = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, 2, 0.75))
        pw_map = {h: rq.single_site_word_probs_from_hmm(hmm_true, h) for h in cal_hs}
        # (a) Evaluated against ideal-only library (misspecified readout!) with KT adequacy guard
        obs_t, eval_fn, _ = _external_law_oracle(pw_map, 6, dec, q_l=ql, q_r=qr)
        # (b) Evaluated against readout-aware library built with true (ql, qr)
        specs_q, dec_q, obs_q = _build_base_library(p=0.03, deploy_rounds=6, cal_horizons=cal_hs, q_l=ql, q_r=qr)
        idx_l2 = [i for i, s in enumerate(specs_q) if s["name"] == "lag2_v75"][0]
        readout_out[rname] = {
            "readout_rates": [ql, qr],
            "readout_aware_decision_oriented": _summarize(
                [
                    rq.run_calibration_episode(
                        policy="decision_oriented",
                        actions=actions_std,
                        obs_model=obs_q,
                        decision_problem=dec_q,
                        prior=prior_unif,
                        budget_cost=budget,
                        tolerance=tol_default,
                        alpha=alpha_default,
                        true_model_idx=idx_l2,
                        true_model_name="lag2_v75",
                        n_mc_per_model=n_mc,
                        seed=args.seed + 200000 + rep,
                        record_steps=False,
                    )
                    for rep in range(n_reps)
                ]
            ),
            "misspecified_ideal_lib_guarded": _summarize(
                [
                    rq.run_calibration_episode(
                        policy="decision_oriented",
                        actions=actions_std,
                        obs_model=obs,
                        decision_problem=dec,
                        prior=prior_unif,
                        budget_cost=budget,
                        tolerance=tol_default,
                        alpha=alpha_default,
                        adequacy_alpha=0.01,
                        true_model_idx=None,
                        true_model_name=f"lag2_v75_{rname}",
                        true_obs_probs=obs_t,
                        true_eval_fn=eval_fn,
                        n_mc_per_model=n_mc,
                        seed=args.seed + 250000 + rep,
                        record_steps=False,
                    )
                    for rep in range(n_reps)
                ]
            ),
        }
    print(f"  [Check 3 done in {time.time()-t0:.1f}s] Unknown readout errors complete.", flush=True)

    # ------------------------------------------------------------------
    # 4. Prior Sensitivity (Uniform vs Deliberately Misspecified Prior)
    # ------------------------------------------------------------------
    prior_out: dict[str, Any] = {}
    for tname in ["memoryless", "lag2_v75", "lag3_v75"]:
        tidx = n2i[tname]
        wrong_idx = n2i["lag5_v75"] if tname != "lag5_v75" else n2i["memoryless"]
        prior_bad = np.full(len(specs), 0.14 / (len(specs) - 2), dtype=float)
        prior_bad[wrong_idx] = 0.85
        prior_bad[tidx] = 0.01
        prior_bad /= prior_bad.sum()
        prior_out[tname] = {}
        for plabel, pr in [("uniform", prior_unif), ("adversarial_85pct_wrong", prior_bad)]:
            prior_out[tname][plabel] = _summarize(
                [
                    rq.run_calibration_episode(
                        policy="decision_oriented",
                        actions=actions_std,
                        obs_model=obs,
                        decision_problem=dec,
                        prior=pr,
                        budget_cost=budget,
                        tolerance=tol_default,
                        alpha=alpha_default,
                        true_model_idx=tidx,
                        true_model_name=tname,
                        n_mc_per_model=n_mc,
                        seed=args.seed + 300000 + rep,
                        record_steps=False,
                    )
                    for rep in range(n_reps)
                ]
            )
    print(f"  [Check 4 done in {time.time()-t0:.1f}s] Prior sensitivity complete.", flush=True)

    # ------------------------------------------------------------------
    # 5, 6, 7. Cost Overhead c0, Batch Size N_a, and Tolerance epsilon
    # ------------------------------------------------------------------
    c0_out: dict[str, Any] = {}
    for c0 in [0.0, 1.0, 5.0]:
        acts = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=32, cost_overhead=c0) for h in cal_hs]
        c0_out[f"c0_{int(c0)}"] = {}
        for tname in ["memoryless", "lag2_v75", "lag3_v75"]:
            tidx = n2i[tname]
            c0_out[f"c0_{int(c0)}"][tname] = {
                pol: _summarize(
                    [
                        rq.run_calibration_episode(
                            policy=pol,
                            actions=acts,
                            obs_model=obs,
                            decision_problem=dec,
                            prior=prior_unif,
                            budget_cost=budget * (1.0 + c0 / 4.0),
                            tolerance=tol_default,
                            alpha=alpha_default,
                            true_model_idx=tidx,
                            true_model_name=tname,
                            n_mc_per_model=n_mc,
                            seed=args.seed + 400000 + int(c0) * 10000 + rep,
                            record_steps=False,
                        )
                        for rep in range(n_reps)
                    ]
                )
                for pol in ["decision_oriented", "info_gain", "fixed_full"]
            }

    batch_out: dict[str, Any] = {}
    for bs in [16, 32, 64, 128]:
        acts = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=bs) for h in cal_hs]
        batch_out[f"batch_{bs}"] = {
            pol: _summarize(
                [
                    rq.run_calibration_episode(
                        policy=pol,
                        actions=acts,
                        obs_model=obs,
                        decision_problem=dec,
                        prior=prior_unif,
                        budget_cost=budget,
                        tolerance=tol_default,
                        alpha=alpha_default,
                        true_model_idx=n2i["lag2_v75"],
                        true_model_name="lag2_v75",
                        n_mc_per_model=n_mc,
                        seed=args.seed + 500000 + bs * 1000 + rep,
                        record_steps=False,
                    )
                    for rep in range(n_reps)
                ]
            )
            for pol in ["decision_oriented", "info_gain", "fixed_full"]
        }

    tol_out: dict[str, Any] = {}
    for tol in [0.05, 0.10, 0.20]:
        tol_out[f"tol_{int(round(100*tol))}pct"] = {
            tname: {
                pol: _summarize(
                    [
                        rq.run_calibration_episode(
                            policy=pol,
                            actions=actions_std,
                            obs_model=obs,
                            decision_problem=dec,
                            prior=prior_unif,
                            budget_cost=budget,
                            tolerance=tol,
                            alpha=alpha_default,
                            true_model_idx=n2i[tname],
                            true_model_name=tname,
                            n_mc_per_model=n_mc,
                            seed=args.seed + 600000 + int(100 * tol) * 1000 + rep,
                            record_steps=False,
                        )
                        for rep in range(n_reps)
                    ]
                )
                for pol in ["decision_oriented", "info_gain", "fixed_full"]
            }
            for tname in ["memoryless", "lag2_v75", "lag3_v75"]
        }
    print(f"  [Checks 5-7 done in {time.time()-t0:.1f}s] Cost, batch-size, and tolerance sweeps complete.", flush=True)

    # ------------------------------------------------------------------
    # 8. Optional-Stopping Empirical Coverage across Nominal Levels (90%, 95%, 99%)
    # ------------------------------------------------------------------
    cov_jobs = []
    target_pool = [n2i[k] for k in ["memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag5_v75"]]
    ji = 0
    for alpha_val in [0.10, 0.05, 0.01]:
        for pol in ["decision_oriented", "info_gain", "fixed_full"]:
            ck = f"alpha_{int(round(100 * alpha_val)):02d}__{pol}"
            cov_jobs.append(
                (
                    ck,
                    pol,
                    alpha_val,
                    actions_std,
                    obs,
                    dec,
                    prior_unif,
                    budget,
                    tol_default,
                    target_pool,
                    n_cov_reps,
                    n_mc,
                    args.seed + 700000 + ji * 10000,
                )
            )
            ji += 1
    coverage_out: dict[str, Any] = {}
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(min(args.workers, len(cov_jobs))) as pool:
        for ck, summ in pool.imap_unordered(_coverage_worker, cov_jobs):
            coverage_out[ck] = summ
    print(f"  [Check 8 done in {time.time()-t0:.1f}s] Optional-stopping coverage complete.", flush=True)

    # ------------------------------------------------------------------
    # 9. Maximum-Horizon Failure & Explicit Abstention
    # ------------------------------------------------------------------
    abstention_out: dict[str, Any] = {}
    # Case A: Witness Laws A & B restricted to T=2 only
    pa2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 2)
    pb2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 2)
    pa3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 3)
    pb3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 3)
    w0a, w1a = rq.exact_repetition3_cosets(pa3, 3)
    w0b, w1b = rq.exact_repetition3_cosets(pb3, 3)
    dec_w = rq.ExactCosetDecisionProblem.from_binary_cosets(np.stack([w0a, w0b]), np.stack([w1a, w1b]))
    obs_w2 = rq.DiscreteObservationModel({"T2": np.stack([rq.exact_repetition3_syndrome_probs(pa2, 2), rq.exact_repetition3_syndrome_probs(pb2, 2)])})
    acts_w2 = [rq.CalibrationAction("T2", horizon=2, batch_size=32)]
    abstention_out["witness_T2_only"] = _summarize(
        [
            rq.run_calibration_episode(
                policy="decision_oriented",
                actions=acts_w2,
                obs_model=obs_w2,
                decision_problem=dec_w,
                prior=np.array([0.5, 0.5]),
                budget_cost=4000.0,
                tolerance=0.05,
                true_model_idx=rep % 2,
                true_model_name=f"Law_{rep%2}",
                stop_on_zero_utility=True,
                seed=args.seed + 800000 + rep,
                record_steps=False,
            )
            for rep in range(n_reps)
        ]
    )
    # Case B: T=6 deployment with lag-3 true law restricted to max horizon T=2 or T=3
    for max_h in (2, 3):
        acts_cap = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=32) for h in range(2, max_h + 1)]
        abstention_out[f"lag3_capped_Tmax{max_h}"] = _summarize(
            [
                rq.run_calibration_episode(
                    policy="decision_oriented",
                    actions=acts_cap,
                    obs_model=obs,
                    decision_problem=dec,
                    prior=prior_unif,
                    budget_cost=12000.0,
                    tolerance=0.05,
                    true_model_idx=n2i["lag3_v75"],
                    true_model_name="lag3_v75",
                    n_mc_per_model=n_mc,
                    seed=args.seed + 850000 + max_h * 1000 + rep,
                    record_steps=False,
                )
                for rep in range(n_reps)
            ]
        )

    payload = {
        "metadata": {
            "script": "experiments/13_adaptive_robustness.py",
            "replicates": n_reps,
            "coverage_replicates": n_cov_reps,
            "seed": args.seed,
            "quick": bool(args.quick),
            "elapsed_sec": float(time.time() - t0),
        },
        "check1_model_misspecification": misspec_out,
        "check2_offgrid_parameters": offgrid_out,
        "check3_unknown_readout": readout_out,
        "check4_prior_sensitivity": prior_out,
        "check5_cost_overhead": c0_out,
        "check6_batch_size": batch_out,
        "check7_tolerance_tradeoff": tol_out,
        "check8_optional_stopping_coverage": coverage_out,
        "check9_max_horizon_abstention": abstention_out,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
