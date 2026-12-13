#!/usr/bin/env python3
"""Experiment 10: Decision-oriented adaptive calibration in three-qubit repetition codes.

Validates:
1. Mandatory sanity check on Figure 1 Witness Laws A & B (T=2 indistinguishable vs T=3
   identifiable), under both ideal and noisy intermediate readout.
2. Multi-lag discovery at deployment horizon T=6 with calibration horizons T_a in {2,3,4,5,6}
   across memoryless, immediate recurrence (lag 1), and delayed recurrence (lags 2, 3, 4, 5),
   stationary fault rates p in {0.005, 0.01, 0.03, 0.05}, and return probabilities v in {0.25, 0.50, 0.75}.
3. Unknown noisy readout + unknown rate nuisance benchmark separating parameter learning
   (information gain) from decision-sufficient calibration (decision-oriented).
4. Sensitivity across relative-risk tolerances (5%, 10%, 20%) and cost overheads c_0 in {0, 1, 5}.

All true logical risks and Bayes-optimal risks are computed by exact enumeration over all 4^T
syndrome histories (zero Monte Carlo evaluation error).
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
OUT_JSON = ROOT / "results" / "adaptive_repetition.json"

ALL_POLICIES = [
    "decision_oriented",
    "info_gain",
    "fixed_short",
    "fixed_full",
    "uniform",
    "random",
    "progressive",
    "oracle_horizon",
    "oracle_decoder",
    "info_gain_param_stop",
    "fixed_full_param_stop",
]


def _build_witness_problem(q_l: float = 0.0, q_r: float = 0.0):
    pa2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 2)
    pb2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 2)
    pa3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 3)
    pb3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 3)

    s_a2 = rq.exact_repetition3_syndrome_probs(pa2, rounds=2, q_l=q_l, q_r=q_r)
    s_b2 = rq.exact_repetition3_syndrome_probs(pb2, rounds=2, q_l=q_l, q_r=q_r)
    w0_a3, w1_a3 = rq.exact_repetition3_cosets(pa3, rounds=3, q_l=q_l, q_r=q_r)
    w0_b3, w1_b3 = rq.exact_repetition3_cosets(pb3, rounds=3, q_l=q_l, q_r=q_r)

    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack([w0_a3, w0_b3], axis=0),
        np.stack([w1_a3, w1_b3], axis=0),
        model_names=("Law_A", "Law_B"),
    )
    obs = rq.DiscreteObservationModel(
        {
            "T2": np.stack([s_a2, s_b2], axis=0),
            "T3": np.stack([w0_a3 + w1_a3, w0_b3 + w1_b3], axis=0),
        }
    )
    return dec_prob, obs


def _build_multilag_library(
    p: float,
    deploy_rounds: int = 6,
    cal_horizons: tuple[int, ...] = (2, 3, 4, 5, 6),
    lags: tuple[int, ...] = (1, 2, 3, 4, 5),
    return_probs: tuple[float, ...] = (0.25, 0.50, 0.75),
    q_l: float = 0.0,
    q_r: float = 0.0,
) -> tuple[list[dict[str, Any]], rq.ExactCosetDecisionProblem, rq.DiscreteObservationModel]:
    """Build exact renewal candidate library at stationary rate ``p``."""
    specs: list[dict[str, Any]] = [
        {"name": "memoryless", "lag": 0, "v": 0.0, "p": p, "oracle_horizon": 2, "hazards": np.array([p])}
    ]
    for lag in lags:
        for v in return_probs:
            h = rq.lag_k_renewal_hazards(p, lag=lag, return_prob=v)
            specs.append(
                {
                    "name": f"lag{lag}_v{int(round(100 * v)):02d}",
                    "lag": lag,
                    "v": v,
                    "p": p,
                    "oracle_horizon": min(deploy_rounds, max(2, lag + 1)),
                    "hazards": h,
                }
            )

    w0_list, w1_list = [], []
    obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_horizons}
    for sp in specs:
        hmm = rq.EdgeHMM.from_renewal(sp["hazards"])
        pw_dep = rq.single_site_word_probs_from_hmm(hmm, deploy_rounds)
        w0, w1 = rq.exact_repetition3_cosets(pw_dep, rounds=deploy_rounds, q_l=q_l, q_r=q_r)
        w0_list.append(w0)
        w1_list.append(w1)
        for h_cal in cal_horizons:
            pw_c = (
                pw_dep
                if h_cal == deploy_rounds
                else rq.single_site_word_probs_from_hmm(hmm, h_cal)
            )
            obs_by_h[f"T{h_cal}"].append(
                rq.exact_repetition3_syndrome_probs(pw_c, rounds=h_cal, q_l=q_l, q_r=q_r)
            )

    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack(w0_list, axis=0),
        np.stack(w1_list, axis=0),
        model_names=tuple(sp["name"] for sp in specs),
    )
    obs_model = rq.DiscreteObservationModel(
        {k: np.stack(v, axis=0) for k, v in obs_by_h.items()}
    )
    return specs, dec_prob, obs_model


def _build_joint_nuisance_library(
    deploy_rounds: int = 6,
    cal_horizons: tuple[int, ...] = (2, 3, 4, 5, 6),
    rates: tuple[float, ...] = (0.01, 0.03, 0.05),
    readout_pairs: tuple[tuple[float, float], ...] = ((0.0, 0.0), (0.03, 0.03), (0.05, 0.08)),
) -> tuple[list[dict[str, Any]], rq.ExactCosetDecisionProblem, rq.DiscreteObservationModel]:
    """Build library with simultaneous unknown rate, lag, and asymmetric readout error (nuisance)."""
    specs: list[dict[str, Any]] = []
    regimes = [
        ("memoryless", 0, 0.0, 2),
        ("lag1_v50", 1, 0.50, 2),
        ("lag2_v75", 2, 0.75, 3),
        ("lag3_v75", 3, 0.75, 4),
        ("lag5_v75", 5, 0.75, 6),
    ]
    w0_list, w1_list = [], []
    obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_horizons}

    for p in rates:
        for rname, lag, v, oh in regimes:
            haz = np.array([p]) if lag == 0 else rq.lag_k_renewal_hazards(p, lag=lag, return_prob=v)
            hmm = rq.EdgeHMM.from_renewal(haz)
            pw_cache = {h_c: rq.single_site_word_probs_from_hmm(hmm, h_c) for h_c in set(cal_horizons) | {deploy_rounds}}
            for ql, qr in readout_pairs:
                name = f"{rname}_p{int(round(1000 * p)):02d}_q{int(round(100 * ql))}_{int(round(100 * qr))}"
                specs.append(
                    {
                        "name": name,
                        "regime": rname,
                        "lag": lag,
                        "v": v,
                        "p": p,
                        "q_l": ql,
                        "q_r": qr,
                        "oracle_horizon": oh,
                    }
                )
                w0, w1 = rq.exact_repetition3_cosets(pw_cache[deploy_rounds], rounds=deploy_rounds, q_l=ql, q_r=qr)
                w0_list.append(w0)
                w1_list.append(w1)
                for h_c in cal_horizons:
                    obs_by_h[f"T{h_c}"].append(
                        rq.exact_repetition3_syndrome_probs(pw_cache[h_c], rounds=h_c, q_l=ql, q_r=qr)
                    )

    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack(w0_list, axis=0),
        np.stack(w1_list, axis=0),
        model_names=tuple(sp["name"] for sp in specs),
    )
    obs_model = rq.DiscreteObservationModel({k: np.stack(v, axis=0) for k, v in obs_by_h.items()})
    return specs, dec_prob, obs_model


def _summarize_trajectories(
    trajs: list[rq.EpisodeTrajectory],
    cost_grid: np.ndarray | None = None,
) -> dict[str, Any]:
    n = len(trajs)
    costs = np.array([t.total_cost for t in trajs], dtype=float)
    shots = np.array([t.total_shots for t in trajs], dtype=float)
    rounds = np.array([t.total_rounds for t in trajs], dtype=float)
    max_h = np.array([t.max_horizon_used for t in trajs], dtype=float)
    ex_risk = np.array([t.true_excess_risk for t in trajs], dtype=float)
    rel_risk = np.array(
        [t.true_rel_excess_risk if np.isfinite(t.true_rel_excess_risk) else np.nan for t in trajs],
        dtype=float,
    )
    dep_risk = np.array([t.true_deployed_risk for t in trajs], dtype=float)
    opt_risk = float(trajs[0].true_bayes_risk)
    ent = np.array([float(rq.posterior_entropy(t.final_posterior)) for t in trajs], dtype=float)
    comp_ms = np.array([1000.0 * t.compute_time_sec for t in trajs], dtype=float)

    cert_flags = np.array([t.certified for t in trajs], dtype=bool)
    n_cert = int(cert_flags.sum())
    cert_valid_flags = [t.certificate_valid_for_truth for t in trajs if t.certified and t.certificate_valid_for_truth is not None]
    n_cert_bad = int(sum(1 for v in cert_valid_flags if not v))
    cov_flags = [t.true_in_confidence_set for t in trajs if t.true_in_confidence_set is not None]
    n_cov = int(sum(1 for v in cov_flags if v))
    cov_lo, cov_hi = rq.clopper_pearson_ci(n_cov, len(cov_flags)) if cov_flags else (None, None)
    bad_lo, bad_hi = rq.clopper_pearson_ci(n_cert_bad, len(cert_valid_flags)) if cert_valid_flags else (None, None)

    # Distribution of acquired horizons across all steps
    h_counts: dict[str, int] = {}
    for t in trajs:
        for st in t.steps:
            nh = st.get("next_horizon")
            if nh is not None:
                k = str(nh)
                h_counts[k] = h_counts.get(k, 0) + 1

    # Cost-vs-risk curve interpolated onto cost_grid
    curve = None
    if cost_grid is not None and any(t.steps for t in trajs):
        mat_ex = np.zeros((n, len(cost_grid)), dtype=float)
        mat_rel = np.zeros((n, len(cost_grid)), dtype=float)
        mat_ent = np.zeros((n, len(cost_grid)), dtype=float)
        for i, t in enumerate(trajs):
            sc = np.array([s["cost"] for s in t.steps], dtype=float)
            se = np.array([s["true_excess_risk"] for s in t.steps], dtype=float)
            sr = np.array(
                [s["true_rel_excess_risk"] if s["true_rel_excess_risk"] is not None else 0.0 for s in t.steps],
                dtype=float,
            )
            sh = np.array([s["entropy"] for s in t.steps], dtype=float)
            idx = np.clip(np.searchsorted(sc, cost_grid, side="right") - 1, 0, len(sc) - 1)
            mat_ex[i] = se[idx]
            mat_rel[i] = sr[idx]
            mat_ent[i] = sh[idx]
        curve = {
            "cost_grid": [float(x) for x in cost_grid],
            "mean_excess_risk_pp": [float(100.0 * x) for x in mat_ex.mean(axis=0)],
            "mean_rel_excess_pct": [float(100.0 * x) for x in mat_rel.mean(axis=0)],
            "median_rel_excess_pct": [float(100.0 * x) for x in np.median(mat_rel, axis=0)],
            "mean_entropy": [float(x) for x in mat_ent.mean(axis=0)],
        }

    cert_costs = costs[cert_flags] if n_cert > 0 else np.array([], dtype=float)
    return {
        "replicates": n,
        "certified_count": n_cert,
        "certified_rate": float(n_cert / max(n, 1)),
        "mean_cost": float(costs.mean()),
        "median_cost": float(np.median(costs)),
        "iqr_cost": [float(np.percentile(costs, 25)), float(np.percentile(costs, 75))],
        "certified_median_cost": float(np.median(cert_costs)) if cert_costs.size else None,
        "mean_shots": float(shots.mean()),
        "median_shots": float(np.median(shots)),
        "mean_rounds": float(rounds.mean()),
        "median_rounds": float(np.median(rounds)),
        "mean_max_horizon": float(max_h.mean()),
        "median_max_horizon": float(np.median(max_h)),
        "horizon_step_counts": h_counts,
        "true_bayes_risk_pct": float(100.0 * opt_risk),
        "mean_deployed_risk_pct": float(100.0 * dep_risk.mean()),
        "mean_excess_risk_pp": float(100.0 * ex_risk.mean()),
        "median_excess_risk_pp": float(100.0 * np.median(ex_risk)),
        "mean_rel_excess_pct": float(100.0 * np.nanmean(rel_risk)) if np.any(np.isfinite(rel_risk)) else None,
        "median_rel_excess_pct": float(100.0 * np.nanmedian(rel_risk)) if np.any(np.isfinite(rel_risk)) else None,
        "mean_final_entropy": float(ent.mean()),
        "coverage_rate": float(n_cov / len(cov_flags)) if cov_flags else None,
        "coverage_ci95": [cov_lo, cov_hi] if cov_lo is not None else None,
        "cert_error_count": n_cert_bad,
        "cert_error_rate": float(n_cert_bad / len(cert_valid_flags)) if cert_valid_flags else None,
        "cert_error_ci95": [bad_lo, bad_hi] if bad_lo is not None else None,
        "mean_compute_ms": float(comp_ms.mean()),
        "curve": curve,
    }


def _eval_single_policy_worker(args: tuple[Any, ...]) -> tuple[str, str, dict[str, Any]]:
    (
        cond_key,
        pol,
        actions,
        obs_model,
        dec_prob,
        prior,
        budget_cost,
        tolerance,
        alpha,
        true_idx,
        true_name,
        oracle_h,
        n_reps,
        n_mc,
        seed_base,
        cost_grid,
    ) = args
    base_pol = pol.replace("_param_stop", "")
    stop_mode = "param_ident" if pol.endswith("_param_stop") else "decision"
    trajs = [
        rq.run_calibration_episode(
            policy=base_pol,
            actions=actions,
            obs_model=obs_model,
            decision_problem=dec_prob,
            prior=prior,
            budget_cost=budget_cost,
            tolerance=tolerance,
            alpha=alpha,
            true_model_idx=true_idx,
            true_model_name=true_name,
            oracle_horizon=oracle_h,
            n_mc_per_model=n_mc,
            seed=seed_base + rep,
            record_steps=True,
            stop_mode=stop_mode,
        )
        for rep in range(n_reps)
    ]
    return cond_key, pol, _summarize_trajectories(trajs, cost_grid=cost_grid)


def _run_parallel_policy_jobs(
    jobs: list[tuple[Any, ...]],
    workers: int,
) -> dict[str, dict[str, Any]]:
    """Run ``(cond_key, pol, ...)`` jobs across ``workers`` processes and regroup by ``cond_key``."""
    grouped: dict[str, dict[str, Any]] = {}
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(min(workers, max(1, len(jobs)))) as pool:
        for cond_key, pol, summary in pool.imap_unordered(_eval_single_policy_worker, jobs, chunksize=1):
            grouped.setdefault(cond_key, {})[pol] = summary
    return grouped


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    parser.add_argument("--replicates", type=int, default=None)
    parser.add_argument("--workers", type=int, default=min(32, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261212)
    parser.add_argument("--quick", action="store_true", help="Fast smoke test")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    cfg = yaml.safe_load(args.config.read_text(encoding="utf-8"))
    rcfg = cfg["repetition_code"]
    ccfg = cfg["certification"]
    n_reps = 20 if args.quick else int(args.replicates or rcfg["replicates"])
    n_reps_sweep = 15 if args.quick else min(150, n_reps)
    alpha = float(ccfg["alpha"])
    tol_default = float(ccfg["default_tolerance"])
    batch_size = int(rcfg["batch_size"])
    budget_cost = float(rcfg["budget_cost"])
    n_mc = 16 if args.quick else int(rcfg["n_mc_per_model"])

    t_start = time.time()
    print(f"=== Experiment 10: Adaptive Repetition-Code Calibration (replicates={n_reps}, workers={args.workers}) ===", flush=True)

    # ------------------------------------------------------------------
    # Part 1: Mandatory Figure 1 Witness Sanity Check (Laws A & B, T=3)
    # ------------------------------------------------------------------
    witness_out: dict[str, Any] = {}
    for wlabel, (ql, qr) in [("ideal", (0.0, 0.0)), ("noisy_005_010", (0.05, 0.10))]:
        dec_w, obs_w = _build_witness_problem(q_l=ql, q_r=qr)
        acts_w = [
            rq.CalibrationAction("T2", horizon=2, batch_size=batch_size, cost_overhead=0.0),
            rq.CalibrationAction("T3", horizon=3, batch_size=batch_size, cost_overhead=0.0),
        ]
        prior_w = np.array([0.5, 0.5])
        # Exact single-shot acquisition utility verification
        s2_exact = rq.score_action_exact(
            rq.CalibrationAction("T2", 2, 1), prior_w, obs_w, dec_w, objective="decision_oriented"
        )
        s3_exact = rq.score_action_exact(
            rq.CalibrationAction("T3", 3, 1), prior_w, obs_w, dec_w, objective="decision_oriented"
        )
        grid_w = np.linspace(0.0, 6000.0, 25)
        w_jobs = []
        for idx, lname in [(0, "Law_A"), (1, "Law_B")]:
            for pi_idx, pol in enumerate(ALL_POLICIES):
                w_jobs.append(
                    (
                        lname,
                        pol,
                        acts_w,
                        obs_w,
                        dec_w,
                        prior_w,
                        12000.0,
                        0.05,
                        alpha,
                        idx,
                        lname,
                        3,
                        n_reps,
                        n_mc,
                        args.seed + idx * 100000 + pi_idx * 10000 + (0 if ql == 0 else 500000),
                        grid_w,
                    )
                )
        per_law = _run_parallel_policy_jobs(w_jobs, args.workers)
        witness_out[wlabel] = {
            "readout_noise": [ql, qr],
            "exact_1shot_utility_T2": s2_exact,
            "exact_1shot_utility_T3": s3_exact,
            "max_abs_diff_T2_syndrome": float(np.max(np.abs(obs_w.likelihoods["T2"][0] - obs_w.likelihoods["T2"][1]))),
            "max_abs_diff_T3_syndrome": float(np.max(np.abs(obs_w.likelihoods["T3"][0] - obs_w.likelihoods["T3"][1]))),
            "laws": per_law,
        }
    print(f"  [Part 1 done in {time.time()-t_start:.1f}s] Witness Laws A/B validated.", flush=True)

    # ------------------------------------------------------------------
    # Part 2: Primary Multi-Lag Benchmark at T=6 (p=0.03, 16 candidates)
    # ------------------------------------------------------------------
    cal_hs = tuple(rcfg["calibration_horizons"])
    specs_main, dec_main, obs_main = _build_multilag_library(
        p=0.03, deploy_rounds=6, cal_horizons=cal_hs
    )
    name_to_idx = {sp["name"]: i for i, sp in enumerate(specs_main)}
    acts_main = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=batch_size, cost_overhead=0.0) for h in cal_hs]
    prior_main = np.full(len(specs_main), 1.0 / len(specs_main), dtype=float)
    cost_grid_main = np.array([0, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 60000], dtype=float)

    representative_targets = [
        "memoryless",
        "lag1_v50",
        "lag2_v75",
        "lag3_v75",
        "lag4_v75",
        "lag5_v75",
        "lag2_v25",
        "lag2_v50",
        "lag3_v50",
    ]
    if args.quick:
        representative_targets = ["memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag5_v75"]

    jobs = []
    for ti, tname in enumerate(representative_targets):
        tidx = name_to_idx[tname]
        for pi_idx, pol in enumerate(ALL_POLICIES):
            jobs.append(
                (
                    tname,
                    pol,
                    acts_main,
                    obs_main,
                    dec_main,
                    prior_main,
                    budget_cost,
                    tol_default,
                    alpha,
                    tidx,
                    tname,
                    specs_main[tidx]["oracle_horizon"],
                    n_reps,
                    n_mc,
                    args.seed + 1_000_000 + ti * 100000 + pi_idx * 10000,
                    cost_grid_main,
                )
            )

    grouped_main = _run_parallel_policy_jobs(jobs, args.workers)
    main_multilag = {
        tname: {
            "spec": {k: v for k, v in specs_main[name_to_idx[tname]].items() if k != "hazards"},
            "policies": grouped_main[tname],
        }
        for tname in representative_targets
    }
    print(f"  [Part 2 done in {time.time()-t_start:.1f}s] Primary multi-lag T=6 complete.", flush=True)

    # ------------------------------------------------------------------
    # Part 3: Fault-Rate Sweep (p in {0.005, 0.01, 0.03, 0.05})
    # ------------------------------------------------------------------
    rate_sweep: dict[str, Any] = {}
    sweep_rates = [0.01, 0.03] if args.quick else [0.005, 0.01, 0.03, 0.05]
    sweep_policies = [
        "decision_oriented",
        "info_gain",
        "fixed_short",
        "fixed_full",
        "progressive",
        "oracle_horizon",
        "info_gain_param_stop",
        "fixed_full_param_stop",
    ]
    sweep_targets = ["memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag5_v75"]
    rate_jobs = []
    rate_meta: dict[str, tuple[float, str]] = {}
    for ri, p_val in enumerate(sweep_rates):
        sp_r, dec_r, obs_r = _build_multilag_library(p=p_val, deploy_rounds=6, cal_horizons=cal_hs)
        n2i_r = {s["name"]: i for i, s in enumerate(sp_r)}
        prior_r = np.full(len(sp_r), 1.0 / len(sp_r), dtype=float)
        b_rate = budget_cost * (4.0 if p_val <= 0.005 else (2.0 if p_val <= 0.01 else 1.0))
        bs_rate = 64 if p_val <= 0.01 else batch_size
        acts_r = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=bs_rate, cost_overhead=0.0) for h in cal_hs]
        for ti, tname in enumerate(sweep_targets):
            ck = f"p{p_val:.3f}__{tname}"
            rate_meta[ck] = (p_val, tname)
            tidx = n2i_r[tname]
            for pi_idx, pol in enumerate(sweep_policies):
                rate_jobs.append(
                    (
                        ck,
                        pol,
                        acts_r,
                        obs_r,
                        dec_r,
                        prior_r,
                        b_rate,
                        tol_default,
                        alpha,
                        tidx,
                        tname,
                        sp_r[tidx]["oracle_horizon"],
                        n_reps_sweep,
                        n_mc,
                        args.seed + 2_000_000 + ri * 200000 + ti * 20000 + pi_idx * 2000,
                        None,
                    )
                )
    grouped_rate = _run_parallel_policy_jobs(rate_jobs, args.workers)
    for ck, res_dict in grouped_rate.items():
        p_val, tname = rate_meta[ck]
        rate_sweep.setdefault(f"{p_val:.3f}", {})[tname] = res_dict
    print(f"  [Part 3 done in {time.time()-t_start:.1f}s] Fault-rate sweep complete.", flush=True)

    # ------------------------------------------------------------------
    # Part 4: Joint Unknown Rate + Lag + Unknown Asymmetric Readout Noise
    # ------------------------------------------------------------------
    specs_nuis, dec_nuis, obs_nuis = _build_joint_nuisance_library(deploy_rounds=6, cal_horizons=cal_hs)
    n2i_nuis = {s["name"]: i for i, s in enumerate(specs_nuis)}
    prior_nuis = np.full(len(specs_nuis), 1.0 / len(specs_nuis), dtype=float)
    nuis_targets = [
        "memoryless_p30_q5_8",
        "lag1_v50_p30_q5_8",
        "lag2_v75_p30_q5_8",
        "lag3_v75_p30_q5_8",
        "lag5_v75_p30_q5_8",
        "memoryless_p10_q3_3",
        "lag2_v75_p50_q0_0",
    ]
    if args.quick:
        nuis_targets = ["memoryless_p30_q5_8", "lag2_v75_p30_q5_8", "lag5_v75_p30_q5_8"]
    nuis_jobs = []
    for ti, tname in enumerate(nuis_targets):
        tidx = n2i_nuis[tname]
        for pi_idx, pol in enumerate(sweep_policies):
            nuis_jobs.append(
                (
                    tname,
                    pol,
                    acts_main,
                    obs_nuis,
                    dec_nuis,
                    prior_nuis,
                    budget_cost,
                    tol_default,
                    alpha,
                    tidx,
                    tname,
                    specs_nuis[tidx]["oracle_horizon"],
                    n_reps_sweep,
                    n_mc,
                    args.seed + 3_000_000 + ti * 100000 + pi_idx * 10000,
                    cost_grid_main,
                )
            )
    grouped_nuis = _run_parallel_policy_jobs(nuis_jobs, args.workers)
    joint_nuisance = {
        ck: {"spec": specs_nuis[n2i_nuis[ck]], "policies": grouped_nuis[ck]}
        for ck in nuis_targets
    }
    print(f"  [Part 4 done in {time.time()-t_start:.1f}s] Joint nuisance (unknown readout) complete.", flush=True)

    # ------------------------------------------------------------------
    # Part 5: Tolerance (5%, 10%, 20%) & Cost-Overhead (c_0 in {0, 1, 5}) Sweep
    # ------------------------------------------------------------------
    sens_jobs = []
    sens_meta: dict[str, tuple[float, float, str]] = {}
    tols = [0.10] if args.quick else [0.05, 0.10, 0.20]
    c0s = [0.0, 5.0] if args.quick else [0.0, 1.0, 5.0]
    sens_targets = ["memoryless", "lag2_v75", "lag3_v75", "lag5_v75"]
    sens_pols = ["decision_oriented", "info_gain", "fixed_full", "progressive"]
    ji = 0
    for tol in tols:
        for c0 in c0s:
            acts_c0 = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=batch_size, cost_overhead=c0) for h in cal_hs]
            b_c0 = budget_cost * (1.0 + c0 / 4.0)
            for tname in sens_targets:
                ck = f"tol{int(round(100*tol))}_c{int(c0)}_{tname}"
                sens_meta[ck] = (tol, c0, tname)
                tidx = name_to_idx[tname]
                for pi_idx, pol in enumerate(sens_pols):
                    sens_jobs.append(
                        (
                            ck,
                            pol,
                            acts_c0,
                            obs_main,
                            dec_main,
                            prior_main,
                            b_c0,
                            tol,
                            alpha,
                            tidx,
                            tname,
                            specs_main[tidx]["oracle_horizon"],
                            n_reps_sweep,
                            n_mc,
                            args.seed + 4_000_000 + ji * 10000 + pi_idx * 1000,
                            None,
                        )
                    )
                ji += 1
    grouped_sens = _run_parallel_policy_jobs(sens_jobs, args.workers)
    sensitivity: dict[str, Any] = {}
    for ck, res_dict in grouped_sens.items():
        tol, c0, tname = sens_meta[ck]
        sensitivity.setdefault(f"tol_{int(round(100*tol))}pct", {}).setdefault(f"c0_{int(c0)}", {})[tname] = res_dict

    payload = {
        "metadata": {
            "script": "experiments/10_adaptive_repetition.py",
            "replicates_primary": n_reps,
            "replicates_sweep": n_reps_sweep,
            "alpha": alpha,
            "default_tolerance": tol_default,
            "batch_size": batch_size,
            "budget_cost": budget_cost,
            "seed": args.seed,
            "quick": bool(args.quick),
            "elapsed_sec": float(time.time() - t_start),
        },
        "witness_sanity_check": witness_out,
        "primary_multilag_p003": main_multilag,
        "fault_rate_sweep": rate_sweep,
        "joint_unknown_readout_nuisance": joint_nuisance,
        "tolerance_and_cost_overhead_sweep": sensitivity,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    # Compact console summary
    print(f"\nSaved {args.out} ({time.time()-t_start:.1f}s)")
    print("Primary p=0.03 T=6 Summary (median cost in rounds | cert rate | rel excess %):")
    for tname in representative_targets:
        pdict = main_multilag[tname]["policies"]
        do = pdict["decision_oriented"]
        ig = pdict["info_gain"]
        ff = pdict["fixed_full"]
        fs = pdict["fixed_short"]
        print(
            f"  {tname:12s} | DO={do['median_cost']:7.0f} ({do['certified_rate']*100:5.1f}%, h={do['mean_max_horizon']:.2f}) "
            f"| IG={ig['median_cost']:7.0f} ({ig['certified_rate']*100:5.1f}%) "
            f"| Full={ff['median_cost']:7.0f} ({ff['certified_rate']*100:5.1f}%) "
            f"| Short={fs['median_cost']:7.0f} ({fs['certified_rate']*100:5.1f}%) "
            f"| Ratio Full/DO={ff['median_cost']/max(do['median_cost'],1):.2f}x IG/DO={ig['median_cost']/max(do['median_cost'],1):.2f}x"
        )


if __name__ == "__main__":
    main()
