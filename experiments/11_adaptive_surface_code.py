#!/usr/bin/env python3
"""Experiment 11: Decision-oriented adaptive calibration in rotated surface codes.

Two-stage evaluation:
- Stage A (Exact d=3 rotated surface code):
    Uses ``renewal_qec.exact_bayes.exact_coset_weights_fwht`` to compute exact
    logical-coset masses over all 2^{|D|} syndromes at deployment horizon T=4
    (65,536 syndromes) and exact calibration syndrome likelihoods at horizons
    T_a in {2, 3, 4} across fault rates p in {0.01, 0.03, 0.06} and readout
    noise q in {0.0, 0.002}, over a 12-law library covering independent and
    spatially coupled memoryless, nominal burst, lag-1, lag-2, and lag-3 laws.

- Stage B (Scalable circuit-level surface codes, d in {5, 7, 9, 11}, T = d):
    Uses the exact two-pass ``FastExchange`` decoder from ``renewal_qec.fast_exchange``
    across an 8-law candidate library (memoryless/nominal/lag-1/lag-2/lag-3,
    independent and spatially coupled). Maintains strict three-way data separation:
      1. Risk-matrix dataset (2,048 matched circuits/law/d) estimates the
         cross-decoding risk matrix R[i, j] = P_{theta_i}(delta_j(Y) != L).
      2. Calibration syndrome model + freshly simulated episode calibration shots
         at horizons T_a in {2, 3, 4, 5} drive posterior updates and acquisition
         without ever accessing logical labels.
      3. Independent held-out dataset (2,048 matched circuits/law/d) scores the
         selected decoder on unseen circuits.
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
from renewal_qec.exact_bayes import exact_coset_weights_fwht, make_phenom_circuit
from renewal_qec.fast_exchange import (
    FastExchange,
    RotatedMemoryCircuit,
    stationary_coupled_block,
)

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CONFIG = ROOT / "configs" / "adaptive_calibration.yaml"
OUT_JSON = ROOT / "results" / "adaptive_surface_code.json"
CACHE_DIR = ROOT / "data" / "adaptive_surface_code"

STAGE_A_POLICIES = [
    "decision_oriented",
    "info_gain",
    "fixed_short",
    "fixed_full",
    "progressive",
    "oracle_horizon",
    "oracle_decoder",
    "info_gain_param_stop",
    "fixed_full_param_stop",
]

STAGE_B_POLICIES = [
    "decision_oriented",
    "info_gain",
    "fixed_short",
    "fixed_full",
    "progressive",
    "oracle_horizon",
    "oracle_decoder",
    "info_gain_param_stop",
    "fixed_full_param_stop",
]


def _stage_a_library_specs(p: float) -> list[dict[str, Any]]:
    """12-law candidate library for exact d=3 surface code."""
    specs = []
    base = [
        ("memoryless", "mem", 0, 0.0, 2),
        ("nominal", "burst", 1, 0.40, 2),
        ("lag1_v50", "lag_k", 1, 0.50, 2),
        ("lag2_v50", "lag_k", 2, 0.50, 3),
        ("lag2_v75", "lag_k", 2, 0.75, 3),
        ("lag3_v75", "lag_k", 3, 0.75, 4),
    ]
    for bname, kind, lag, v, oh in base:
        for coup, theta in [("indep", 0.0), ("coupled", 0.60)]:
            if kind == "mem":
                h = np.array([p], dtype=float)
            elif kind == "burst":
                h = rq.burst_hazards(p, 0.40, 0.10)
            else:
                h = rq.lag_k_renewal_hazards(p, lag=lag, return_prob=v)
            specs.append(
                {
                    "name": f"{bname}_{coup}",
                    "base": bname,
                    "kind": kind,
                    "lag": lag,
                    "v": v,
                    "p": p,
                    "theta": theta,
                    "shared": theta > 0.0,
                    "oracle_horizon": oh,
                    "hazards": h,
                }
            )
    return specs


def _build_stage_a_exact_d3(
    p: float,
    q_meas: float,
    deploy_rounds: int = 4,
    cal_horizons: tuple[int, ...] = (2, 3, 4),
) -> tuple[list[dict[str, Any]], rq.ExactCosetDecisionProblem, rq.DiscreteObservationModel]:
    specs = _stage_a_library_specs(p)
    circs = {h: make_phenom_circuit(3, h, q_meas=q_meas, basis="x") for h in set(cal_horizons) | {deploy_rounds}}
    blks_indep = {h: circs[h].horizontal_blocks(False) for h in circs}
    blks_shared = {h: circs[h].horizontal_blocks(True) for h in circs}

    w0_dep, w1_dep = [], []
    obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_horizons}

    for sp in specs:
        loc = rq.EdgeHMM.from_renewal(sp["hazards"])
        shared = sp["shared"]
        widths = (1, 2) if shared else (1,)
        laws = {w: stationary_coupled_block(loc, w, sp["theta"]) for w in widths}
        blks_map = blks_shared if shared else blks_indep

        for h in sorted(circs):
            w0, w1, _ = exact_coset_weights_fwht(circs[h], blks_map[h], laws)
            if h == deploy_rounds:
                w0_dep.append(w0)
                w1_dep.append(w1)
            if h in cal_horizons:
                psyn = w0 + w1
                obs_by_h[f"T{h}"].append(psyn / psyn.sum())

    w0_arr = np.stack(w0_dep, axis=0)
    w1_arr = np.stack(w1_dep, axis=0)
    n_syn = w0_arr.shape[1]
    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        w0_arr,
        w1_arr,
        model_names=tuple(sp["name"] for sp in specs),
        acq_prune_tol=1e-8 if n_syn > 100000 else 0.0,
        risk_prune_tol=1e-9 if n_syn > 100000 else 0.0,
    )
    obs_model = rq.DiscreteObservationModel({k: np.stack(v, axis=0) for k, v in obs_by_h.items()})
    return specs, dec_prob, obs_model


def _summarize_episodes(
    trajs: list[rq.EpisodeTrajectory],
    cost_grid: np.ndarray | None = None,
) -> dict[str, Any]:
    n = len(trajs)
    costs = np.array([t.total_cost for t in trajs], dtype=float)
    shots = np.array([t.total_shots for t in trajs], dtype=float)
    rounds = np.array([t.total_rounds for t in trajs], dtype=float)
    max_h = np.array([t.max_horizon_used for t in trajs], dtype=float)
    dep = np.array([t.true_deployed_risk for t in trajs], dtype=float)
    opt = float(trajs[0].true_bayes_risk)
    ex = np.array([t.true_excess_risk for t in trajs], dtype=float)
    rel = np.array([t.true_rel_excess_risk if np.isfinite(t.true_rel_excess_risk) else np.nan for t in trajs], dtype=float)
    ent = np.array([float(rq.posterior_entropy(t.final_posterior)) for t in trajs], dtype=float)
    cert = np.array([t.certified for t in trajs], dtype=bool)
    n_cert = int(cert.sum())
    cov_flags = [t.true_in_confidence_set for t in trajs if t.true_in_confidence_set is not None]
    n_cov = int(sum(1 for v in cov_flags if v))
    cov_lo, cov_hi = rq.clopper_pearson_ci(n_cov, len(cov_flags)) if cov_flags else (None, None)
    bad_flags = [t.certificate_valid_for_truth for t in trajs if t.certified and t.certificate_valid_for_truth is not None]
    n_bad = int(sum(1 for v in bad_flags if not v))

    curve = None
    if cost_grid is not None and any(t.steps for t in trajs):
        mat_dep = np.zeros((n, len(cost_grid)), dtype=float)
        mat_ex = np.zeros((n, len(cost_grid)), dtype=float)
        for i, t in enumerate(trajs):
            sc = np.array([s["cost"] for s in t.steps], dtype=float)
            se = np.array([s["true_excess_risk"] for s in t.steps], dtype=float)
            idx = np.clip(np.searchsorted(sc, cost_grid, side="right") - 1, 0, len(sc) - 1)
            mat_ex[i] = se[idx]
            mat_dep[i] = opt + se[idx]
        curve = {
            "cost_grid": [float(x) for x in cost_grid],
            "mean_deployed_risk_pct": [float(100.0 * x) for x in mat_dep.mean(axis=0)],
            "mean_excess_risk_pp": [float(100.0 * x) for x in mat_ex.mean(axis=0)],
        }

    return {
        "replicates": n,
        "certified_rate": float(n_cert / max(n, 1)),
        "mean_cost": float(costs.mean()),
        "median_cost": float(np.median(costs)),
        "iqr_cost": [float(np.percentile(costs, 25)), float(np.percentile(costs, 75))],
        "mean_shots": float(shots.mean()),
        "mean_rounds": float(rounds.mean()),
        "mean_max_horizon": float(max_h.mean()),
        "oracle_risk_pct": float(100.0 * opt),
        "mean_deployed_risk_pct": float(100.0 * dep.mean()),
        "mean_excess_risk_pp": float(100.0 * ex.mean()),
        "mean_rel_excess_pct": float(100.0 * np.nanmean(rel)) if np.any(np.isfinite(rel)) else None,
        "mean_final_entropy": float(ent.mean()),
        "coverage_rate": float(n_cov / len(cov_flags)) if cov_flags else None,
        "coverage_ci95": [cov_lo, cov_hi] if cov_lo is not None else None,
        "cert_error_rate": float(n_bad / len(bad_flags)) if bad_flags else None,
        "curve": curve,
    }


_STAGE_A_SHARED: tuple[Any, ...] | None = None


def _run_stage_a_policy_job(job: tuple[Any, ...]) -> tuple[str, str, str, dict[str, Any]]:
    assert _STAGE_A_SHARED is not None
    actions, obs_model, dec_prob, prior, budget_cost, tol, alpha, n_reps, n_mc, cost_grid = _STAGE_A_SHARED
    cond_key, tname, pol, tidx, oracle_h, seed = job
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
            tolerance=tol,
            alpha=alpha,
            true_model_idx=tidx,
            true_model_name=tname,
            oracle_horizon=oracle_h,
            n_mc_per_model=n_mc,
            seed=seed + rep,
            record_steps=True,
            stop_mode=stop_mode,
        )
        for rep in range(n_reps)
    ]
    return cond_key, tname, pol, _summarize_episodes(trajs, cost_grid=cost_grid)


def _run_stage_a_all(
    rates_a: list[float],
    qs_a: list[float],
    targets_a: list[str],
    n_reps: int,
    batch_size: int,
    budget_cost: float,
    tol: float,
    alpha: float,
    n_mc: int,
    workers: int,
    seed: int,
) -> dict[str, Any]:
    """Build exact d=3 FWHT problems in parent, then zero-copy fork across workers."""
    global _STAGE_A_SHARED
    actions = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=batch_size) for h in (2, 3, 4)]
    cost_grid = np.array([0, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768], dtype=float)
    out: dict[str, Any] = {}
    ctx = multiprocessing.get_context("fork")
    ci = 0
    for p in rates_a:
        for q in qs_a:
            t_c = time.time()
            ck = f"p{int(round(1000*p)):02d}_q{int(round(1000*q)):02d}"
            specs, dec_prob, obs_model = _build_stage_a_exact_d3(p=p, q_meas=q, deploy_rounds=4, cal_horizons=(2, 3, 4))
            n2i = {s["name"]: i for i, s in enumerate(specs)}
            prior = np.full(len(specs), 1.0 / len(specs), dtype=float)
            _STAGE_A_SHARED = (actions, obs_model, dec_prob, prior, budget_cost, tol, alpha, n_reps, n_mc, cost_grid)
            jobs = []
            for ti, tname in enumerate(targets_a):
                tidx = n2i[tname]
                for pi_idx, pol in enumerate(STAGE_A_POLICIES):
                    jobs.append(
                        (
                            ck,
                            tname,
                            pol,
                            tidx,
                            specs[tidx]["oracle_horizon"],
                            seed + ci * 1_000_000 + ti * 100000 + pi_idx * 10000,
                        )
                    )
            res_targets: dict[str, Any] = {
                tname: {
                    "oracle_horizon": specs[n2i[tname]]["oracle_horizon"],
                    "oracle_bayes_risk_pct": float(100.0 * dec_prob.bayes_risk[n2i[tname]]),
                    "policies": {},
                }
                for tname in targets_a
            }
            with ctx.Pool(min(workers, len(jobs))) as pool:
                for _, tname, pol, summ in pool.imap_unordered(_run_stage_a_policy_job, jobs, chunksize=1):
                    res_targets[tname]["policies"][pol] = summ
            _STAGE_A_SHARED = None
            out[ck] = {
                "p": p,
                "q_meas": q,
                "n_candidates": len(specs),
                "candidate_names": [s["name"] for s in specs],
                "targets": res_targets,
            }
            print(f"  [Stage A {ck}] done in {time.time()-t_c:.1f}s", flush=True)
            ci += 1
    return out


# =============================================================================
# Stage B: Scalable Circuit-Level Rotated Surface Codes (d = 5, 7, 9, 11)
# =============================================================================


def _stage_b_library_specs(p: float = 0.03) -> list[dict[str, Any]]:
    """8-law scalable surface-code candidate library matching Experiment 05 regimes."""
    return [
        {"name": "memoryless_indep", "lag": 0, "theta": 0.0, "shared": False, "oracle_horizon": 2, "hazards": np.array([p])},
        {"name": "memoryless_shared", "lag": 0, "theta": 0.60, "shared": True, "oracle_horizon": 2, "hazards": np.array([p])},
        {"name": "nominal_shared", "lag": 1, "theta": 0.60, "shared": True, "oracle_horizon": 2, "hazards": rq.burst_hazards(p, 0.40, 0.10)},
        {"name": "lag1_shared", "lag": 1, "theta": 0.60, "shared": True, "oracle_horizon": 2, "hazards": rq.lag_k_renewal_hazards(p, 1, 0.50)},
        {"name": "lag2_indep", "lag": 2, "theta": 0.0, "shared": False, "oracle_horizon": 3, "hazards": rq.lag_k_renewal_hazards(p, 2, 0.75)},
        {"name": "lag2_shared", "lag": 2, "theta": 0.60, "shared": True, "oracle_horizon": 3, "hazards": rq.lag_k_renewal_hazards(p, 2, 0.75)},
        {"name": "lag3_indep", "lag": 3, "theta": 0.0, "shared": False, "oracle_horizon": 4, "hazards": rq.lag_k_renewal_hazards(p, 3, 0.75)},
        {"name": "lag3_shared", "lag": 3, "theta": 0.60, "shared": True, "oracle_horizon": 4, "hazards": rq.lag_k_renewal_hazards(p, 3, 0.75)},
    ]


def _laws_from_spec(sp: dict[str, Any]) -> dict[int, rq.BlockHMM]:
    loc = rq.EdgeHMM.from_renewal(sp["hazards"])
    widths = (1, 2) if sp["shared"] else (1,)
    return {w: stationary_coupled_block(loc, w, sp["theta"]) for w in widths}


def _extract_pair_syndrome_indices(circ: RotatedMemoryCircuit, det: np.ndarray) -> np.ndarray:
    """Extract canonical local spatial-temporal pair syndrome pattern (length 2*T bits) per shot.

    Uses the first interior pair of horizontally adjacent active X-stabilizer sites across
    all ``rounds`` so every calibration shot yields a discrete syndrome observation in
    ``0 .. 4^T - 1`` strictly without touching logical observables.
    """
    coords = circ.base.get_detector_coordinates()
    # Active-basis detectors (those linked to data-qubit fault mechanisms)
    active_set = sorted({d for ds in circ._det_lists for d in ds})
    by_xy: dict[tuple[float, float], dict[int, int]] = {}
    for d in active_set:
        x, y, t = coords[d][:3]
        by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = d
    # Find sites present in all T rounds (or T interior rounds)
    full_sites = sorted([xy for xy, tm in by_xy.items() if len(tm) >= circ.rounds], key=lambda xy: (xy[1], xy[0]))
    if len(full_sites) < 2:
        full_sites = sorted(by_xy.keys(), key=lambda xy: (-len(by_xy[xy]), xy[1], xy[0]))
    # Pick a horizontally adjacent pair near the center of the patch
    pair = (full_sites[0], full_sites[1])
    for i, a in enumerate(full_sites):
        for b in full_sites[i + 1 :]:
            if abs(a[1] - b[1]) < 1e-6 and abs(a[0] - b[0] - 2.0) < 0.5:
                pair = (a, b)
                break
        else:
            continue
        break
    s1, s2 = pair
    t1 = sorted(by_xy[s1].keys())[: circ.rounds]
    t2 = sorted(by_xy[s2].keys())[: circ.rounds]
    idx1 = [by_xy[s1][t] for t in t1]
    idx2 = [by_xy[s2][t] for t in t2]
    b1 = det[:, idx1].astype(np.int32)
    b2 = det[:, idx2].astype(np.int32)
    code = np.zeros(det.shape[0], dtype=np.int32)
    for r in range(min(len(idx1), len(idx2))):
        code = (code << 2) | (b1[:, r] << 1) | b2[:, r]
    return code


def _compute_cross_matrix_row(job: tuple[Any, ...]) -> tuple[int, np.ndarray, np.ndarray]:
    """Compute one row (generating law i) of BOTH risk-matrix set and disjoint held-out set."""
    (
        i_gen,
        d,
        rounds,
        p_base,
        basis,
        bp_iters,
        msg_damping,
        n_rmat_shots,
        n_held_shots,
        specs,
        seed,
    ) = job
    circ = RotatedMemoryCircuit(d, rounds, p_base, basis)
    blks_sh = circ.horizontal_blocks(True)
    blks_in = circ.horizontal_blocks(False)

    gen_sp = specs[i_gen]
    gen_laws = _laws_from_spec(gen_sp)
    gen_blks = blks_sh if gen_sp["shared"] else blks_in

    # Disjoint Dataset 1 (risk-matrix estimation) and Dataset 3 (held-out evaluation)
    det_rm, obs_rm = circ.sample(gen_blks, gen_laws, n_rmat_shots, seed=seed + i_gen * 1009 + 11)
    det_ho, obs_ho = circ.sample(gen_blks, gen_laws, n_held_shots, seed=seed + i_gen * 1009 + 9973)

    m = len(specs)
    row_rm = np.zeros(m, dtype=np.float64)
    row_ho = np.zeros(m, dtype=np.float64)

    for j_dec, dec_sp in enumerate(specs):
        dec_laws = _laws_from_spec(dec_sp)
        dec_blks = blks_sh if dec_sp["shared"] else blks_in
        dec = FastExchange(
            circ, dec_blks, dec_laws, iterations=bp_iters, always_pass2=True, msg_damping=msg_damping
        )
        pred_rm = dec.decode_batch(det_rm)
        pred_ho = dec.decode_batch(det_ho)
        row_rm[j_dec] = float(np.mean(pred_rm != obs_rm))
        row_ho[j_dec] = float(np.mean(pred_ho != obs_ho))

    return i_gen, row_rm, row_ho


def _calibrate_stage_b_obs_table(
    d_cal: int,
    cal_horizons: tuple[int, ...],
    p_base: float,
    basis: str,
    specs: list[dict[str, Any]],
    n_table_shots: int,
    seed: int,
) -> dict[str, np.ndarray]:
    """Estimate circuit-level local-pair syndrome distributions at each calibration horizon T_a."""
    tables: dict[str, np.ndarray] = {}
    for h in cal_horizons:
        circ = RotatedMemoryCircuit(d_cal, h, p_base, basis)
        blks_sh = circ.horizontal_blocks(True)
        blks_in = circ.horizontal_blocks(False)
        n_bins = 1 << (2 * h)
        mat = np.zeros((len(specs), n_bins), dtype=np.float64)
        for i, sp in enumerate(specs):
            laws = _laws_from_spec(sp)
            blks = blks_sh if sp["shared"] else blks_in
            det, _ = circ.sample(blks, laws, n_table_shots, seed=seed + h * 10000 + i * 131)
            codes = _extract_pair_syndrome_indices(circ, det)
            counts = np.bincount(codes, minlength=n_bins).astype(np.float64)
            # Small Laplace smoothing to avoid spurious -inf on rare tail patterns
            mat[i] = (counts + 0.5) / (float(n_table_shots) + 0.5 * n_bins)
        tables[f"T{h}"] = mat
    return tables


def _run_stage_b_distance(
    d: int,
    specs: list[dict[str, Any]],
    p_base: float,
    basis: str,
    bp_iters: int,
    msg_damping: float,
    n_rmat_shots: int,
    n_held_shots: int,
    n_reps: int,
    batch_size: int,
    budget_cost: float,
    tol: float,
    alpha: float,
    n_mc: int,
    workers: int,
    seed: int,
    quick: bool,
) -> dict[str, Any]:
    t0 = time.time()
    rounds = d
    cache_path = CACHE_DIR / f"stage_b_d{d:02d}_rm{n_rmat_shots}_ho{n_held_shots}_s{seed}.npz"
    if cache_path.exists():
        dat = np.load(cache_path)
        rmat = dat["rmat"]
        hmat = dat["hmat"]
        print(f"  [Stage B d={d}] Loaded cached risk/heldout matrices from {cache_path.name}", flush=True)
    else:
        jobs = [
            (i, d, rounds, p_base, basis, bp_iters, msg_damping, n_rmat_shots, n_held_shots, specs, seed + d * 100000)
            for i in range(len(specs))
        ]
        rmat = np.zeros((len(specs), len(specs)), dtype=np.float64)
        hmat = np.zeros((len(specs), len(specs)), dtype=np.float64)
        ctx = multiprocessing.get_context("spawn")
        with ctx.Pool(min(workers, len(jobs))) as pool:
            for i_gen, r_rm, r_ho in pool.imap_unordered(_compute_cross_matrix_row, jobs):
                rmat[i_gen] = r_rm
                hmat[i_gen] = r_ho
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(cache_path, rmat=rmat, hmat=hmat)
        print(f"  [Stage B d={d}] Computed {len(specs)}x{len(specs)} risk & held-out matrices in {time.time()-t0:.1f}s", flush=True)

    cal_horizons = (2, 3, 4, 5)
    n_table_shots = 20000 if quick else 80000
    obs_cache = CACHE_DIR / f"stage_b_obs_d{d:02d}_n{n_table_shots}_s{seed}.npz"
    if obs_cache.exists():
        od = np.load(obs_cache)
        obs_tables = {f"T{h}": od[f"T{h}"] for h in cal_horizons}
    else:
        obs_tables = _calibrate_stage_b_obs_table(
            d_cal=d,
            cal_horizons=cal_horizons,
            p_base=p_base,
            basis=basis,
            specs=specs,
            n_table_shots=n_table_shots,
            seed=seed + d * 50000 + 777,
        )
        obs_cache.parent.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(obs_cache, **obs_tables)

    # Also simulate an independent fresh pool of calibration syndrome observations per law & horizon
    # (strictly separate from obs_tables, risk matrix, and held-out test set!)
    n_pool_shots = 8000 if quick else 24000
    pool_tables: dict[str, np.ndarray] = {}
    for h in cal_horizons:
        circ = RotatedMemoryCircuit(d, h, p_base, basis)
        blks_sh = circ.horizontal_blocks(True)
        blks_in = circ.horizontal_blocks(False)
        n_bins = 1 << (2 * h)
        mat = np.zeros((len(specs), n_bins), dtype=np.float64)
        for i, sp in enumerate(specs):
            laws = _laws_from_spec(sp)
            blks = blks_sh if sp["shared"] else blks_in
            det, _ = circ.sample(blks, laws, n_pool_shots, seed=seed + d * 90000 + h * 3000 + i * 71)
            codes = _extract_pair_syndrome_indices(circ, det)
            counts = np.bincount(codes, minlength=n_bins).astype(np.float64)
            mat[i] = counts / float(n_pool_shots)
        pool_tables[f"T{h}"] = mat

    dec_prob = rq.CrossDecodingRiskProblem(
        risk_matrix=rmat,
        model_names=tuple(sp["name"] for sp in specs),
        decoder_names=tuple(sp["name"] for sp in specs),
    )
    obs_model = rq.DiscreteObservationModel(obs_tables)
    actions = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=batch_size) for h in cal_horizons]
    prior = np.full(len(specs), 1.0 / len(specs), dtype=float)
    cost_grid = np.array([0, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 60000], dtype=float)

    targets = ["memoryless_indep", "nominal_shared", "lag2_indep", "lag2_shared", "lag3_shared"]
    n2i = {sp["name"]: i for i, sp in enumerate(specs)}
    target_out: dict[str, Any] = {}

    for ti, tname in enumerate(targets):
        tidx = n2i[tname]
        # Independent held-out evaluation callback (never seen by calibration!)
        ho_row = hmat[tidx]
        ho_best = float(np.min(ho_row))

        def _heldout_eval(post: np.ndarray, _ho_row=ho_row, _ho_best=ho_best) -> tuple[float, float]:
            j_sel = dec_prob.select_decoder(post)
            return float(_ho_row[j_sel]), _ho_best

        true_obs_h = {f"T{h}": pool_tables[f"T{h}"][tidx] for h in cal_horizons}
        pol_res: dict[str, Any] = {}
        for pi_idx, pol in enumerate(STAGE_B_POLICIES):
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
                    tolerance=tol,
                    alpha=alpha,
                    true_model_idx=tidx,
                    true_model_name=tname,
                    true_obs_probs=true_obs_h,
                    true_eval_fn=_heldout_eval,
                    oracle_horizon=specs[tidx]["oracle_horizon"],
                    n_mc_per_model=n_mc,
                    seed=seed + d * 1_000_000 + ti * 100000 + pi_idx * 10000 + rep,
                    record_steps=True,
                    stop_mode=stop_mode,
                )
                for rep in range(n_reps)
            ]
            pol_res[pol] = _summarize_episodes(trajs, cost_grid=cost_grid)
        target_out[tname] = {
            "oracle_horizon": specs[tidx]["oracle_horizon"],
            "heldout_best_in_library_pct": 100.0 * ho_best,
            "heldout_diagonal_pct": 100.0 * float(ho_row[tidx]),
            "policies": pol_res,
        }

    return {
        "distance": d,
        "rounds": rounds,
        "p_base": p_base,
        "risk_matrix_shots": n_rmat_shots,
        "heldout_shots": n_held_shots,
        "candidate_names": [sp["name"] for sp in specs],
        "risk_matrix_pct": [[float(100.0 * x) for x in row] for row in rmat],
        "heldout_matrix_pct": [[float(100.0 * x) for x in row] for row in hmat],
        "targets": target_out,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, default=DEFAULT_CONFIG)
    parser.add_argument("--distances", type=int, nargs="+", default=[3, 5, 7, 9, 11])
    parser.add_argument("--replicates", type=int, default=None)
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261213)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    cfg = yaml.safe_load(args.config.read_text(encoding="utf-8"))
    scfg_a = cfg["surface_code"]["stage_a_exact_d3"]
    scfg_b = cfg["surface_code"]["stage_b_scalable"]
    alpha = float(cfg["certification"]["alpha"])

    t0 = time.time()
    print(f"=== Experiment 11: Adaptive Surface-Code Calibration (distances={args.distances}, quick={args.quick}) ===", flush=True)

    stage_a_out: dict[str, Any] = {}
    if 3 in args.distances:
        n_reps_a = 15 if args.quick else int(args.replicates or scfg_a["replicates"])
        rates_a = [0.03] if args.quick else [float(x) for x in scfg_a["fault_rates"]]
        qs_a = [0.0, 0.002]
        targets_a = (
            ["memoryless_indep", "nominal_coupled", "lag2_v75_coupled", "lag3_v75_coupled"]
            if args.quick
            else [
                "memoryless_indep",
                "memoryless_coupled",
                "nominal_coupled",
                "lag1_v50_coupled",
                "lag2_v75_indep",
                "lag2_v75_coupled",
                "lag3_v75_indep",
                "lag3_v75_coupled",
            ]
        )
        stage_a_out = _run_stage_a_all(
            rates_a=rates_a,
            qs_a=qs_a,
            targets_a=targets_a,
            n_reps=n_reps_a,
            batch_size=int(scfg_a["batch_size"]),
            budget_cost=float(scfg_a["budget_cost"]),
            tol=float(scfg_a["tolerance"]),
            alpha=alpha,
            n_mc=16 if args.quick else 32,
            workers=args.workers,
            seed=args.seed,
        )
        print(f"  [Stage A exact d=3 done in {time.time()-t0:.1f}s]", flush=True)

    stage_b_out: dict[str, Any] = {}
    b_dists = [d for d in args.distances if d >= 5]
    if b_dists:
        specs_b = _stage_b_library_specs(p=0.03)
        n_rm = 512 if args.quick else int(scfg_b["risk_matrix_shots"])
        n_ho = 512 if args.quick else int(scfg_b["heldout_shots"])
        n_reps_b = 15 if args.quick else int(args.replicates or scfg_b["replicates"])
        for d in b_dists:
            stage_b_out[str(d)] = _run_stage_b_distance(
                d=d,
                specs=specs_b,
                p_base=float(scfg_b["p_base"]),
                basis=str(scfg_b["basis"]),
                bp_iters=int(scfg_b["bp_iters"]),
                msg_damping=float(scfg_b["msg_damping"]),
                n_rmat_shots=n_rm,
                n_held_shots=n_ho,
                n_reps=n_reps_b,
                batch_size=int(scfg_b["cal_batch_size"]),
                budget_cost=float(scfg_b["budget_cost"]),
                tol=float(scfg_b["tolerance"]),
                alpha=alpha,
                n_mc=16 if args.quick else 32,
                workers=args.workers,
                seed=args.seed,
                quick=args.quick,
            )

    payload = {
        "metadata": {
            "script": "experiments/11_adaptive_surface_code.py",
            "distances": args.distances,
            "alpha": alpha,
            "seed": args.seed,
            "quick": bool(args.quick),
            "elapsed_sec": float(time.time() - t0),
        },
        "stage_a_exact_d3": stage_a_out,
        "stage_b_scalable": stage_b_out,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
