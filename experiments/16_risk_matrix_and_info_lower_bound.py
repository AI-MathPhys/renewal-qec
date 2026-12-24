#!/usr/bin/env python3
"""Experiment 16: Uncertainty-aware cross-decoding risk certification (Theorem S14)
and sequential calibration information lower bounds (Theorem S13).

Part A — Risk-Matrix Certification Audit (Theorem S14):
  - Simulates paired decoder error tensors (M, J, N) on d=5 (N in {2048, 8192, 32768})
    and d=7 (N in {2048, 8192}), plus a targeted high-shot audit on d=11 lag2_indep
    (where R ~ 0.29%, ~6 errors in 2048 shots), strictly disjoint from calibration and
    held-out test splits.
  - Compares plug-in (uncorrected), marginal simultaneous Clopper-Pearson bounds, and
    sharper paired simultaneous difference bounds at alpha_cal = alpha_R = 0.025
    (total failure <= 0.05) under BOTH pure relative (eps_rel = 10%) and combined
    absolute+relative (eps_abs in {0.2pp, 0.5pp}, eps_rel = 10%) criteria.
  - Quantifies the exact shot-budget requirement for rigorous relative certification
    at large distances, framing Stage B honestly.

Part B — Sequential Calibration Information Lower Bound (Theorem S13):
  - Evaluates exact pairwise minimax excess risk (verifying disjoint acceptable rule
    sets even over randomized decoders) and exact KL change-of-measure lower bounds
    E_A[C] >= kl(1 - alpha - beta, alpha) / max_a [I_a(A, B) / c(a)] on:
      1. Witness Laws A & B (ideal & noisy readout) at T=2 only (LB = inf) vs T in {2,3}.
      2. Multi-lag T=6 repetition-code pairs across p in {0.005, 0.01, 0.03, 0.05},
         comparing the exact information-theoretic floor directly against observed
         mean/median calibration costs from Experiment 10.
"""

from __future__ import annotations

import argparse
import importlib.util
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
OUT_JSON = ROOT / "results" / "risk_matrix_and_info_bounds.json"


def _load_exp11():
    sp = importlib.util.spec_from_file_location("exp11", ROOT / "experiments" / "11_adaptive_surface_code.py")
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def _eval_paired_cell(job: tuple[Any, ...]) -> tuple[int, int, np.ndarray]:
    i_gen, j_dec, d, rounds, p_base, basis, bp_iters, msg_damping, n_shots, specs, seed_d = job
    exp11 = _load_exp11()
    circ = exp11.RotatedMemoryCircuit(d, rounds, p_base, basis)
    blks_sh = circ.horizontal_blocks(True)
    blks_in = circ.horizontal_blocks(False)

    gen_sp = specs[i_gen]
    gen_laws = exp11._laws_from_spec(gen_sp)
    gen_blks = blks_sh if gen_sp["shared"] else blks_in
    det, obs = circ.sample(gen_blks, gen_laws, n_shots, seed=seed_d + i_gen * 2003 + 77)

    dec_sp = specs[j_dec]
    dec_laws = exp11._laws_from_spec(dec_sp)
    dec_blks = blks_sh if dec_sp["shared"] else blks_in
    dec = exp11.FastExchange(circ, dec_blks, dec_laws, iterations=bp_iters, always_pass2=True, msg_damping=msg_damping)
    pred = dec.decode_batch(det)
    return i_gen, j_dec, (pred != obs).astype(np.uint8)


def _audit_distance_risk_uncertainty(
    d: int,
    shot_ladder: list[int],
    n_reps: int,
    workers: int,
    seed: int,
) -> dict[str, Any]:
    exp11 = _load_exp11()
    cfg = yaml.safe_load((ROOT / "configs" / "adaptive_calibration.yaml").read_text())
    scfg_b = cfg["surface_code"]["stage_b_scalable"]
    p_base = float(scfg_b["p_base"])
    basis = str(scfg_b["basis"])
    bp_iters = int(scfg_b["bp_iters"])
    msg_damping = float(scfg_b["msg_damping"])
    specs = exp11._stage_b_library_specs(p=0.03)
    m = len(specs)
    max_n = max(shot_ladder)

    # Load independent held-out matrix and obs table from Stage B cache (strictly disjoint!)
    ho_cache = exp11.CACHE_DIR / f"stage_b_d{d:02d}_rm2048_ho2048_s20261213.npz"
    obs_cache = exp11.CACHE_DIR / f"stage_b_obs_d{d:02d}_n80000_s20261213.npz"
    hmat = np.load(ho_cache)["hmat"]
    od = np.load(obs_cache)
    cal_hs = (2, 3, 4, 5)
    obs_tables = {f"T{h}": od[f"T{h}"] for h in cal_hs}
    obs_model = rq.DiscreteObservationModel(obs_tables)

    # Simulate fresh independent paired error tensor of size max_n across all 64 (i, j) pairs
    t0 = time.time()
    seed_d = seed + d * 100000
    jobs = [
        (i, j, d, d, p_base, basis, bp_iters, msg_damping, max_n, specs, seed_d)
        for i in range(m)
        for j in range(m)
    ]
    err_tensor = np.zeros((m, m, max_n), dtype=np.uint8)
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(min(workers, len(jobs))) as pool:
        for i, j, ev in pool.imap_unordered(_eval_paired_cell, jobs):
            err_tensor[i, j] = ev
    print(f"  [Part A d={d}] Simulated {m}x{m}x{max_n} paired error tensor in {time.time()-t0:.1f}s", flush=True)

    # Evaluate certification across shot ladder N in shot_ladder using prefix [:N]
    actions = [rq.CalibrationAction(f"T{h}", horizon=h, batch_size=64) for h in cal_hs]
    prior = np.full(m, 1.0 / m, dtype=float)
    n2i = {sp["name"]: i for i, sp in enumerate(specs)}
    targets = ["nominal_shared", "lag2_indep", "lag2_shared", "lag3_shared"]

    ladder_out: dict[str, Any] = {}
    for n_rm in shot_ladder:
        sub_e = err_tensor[:, :, :n_rm]
        prob_pair = rq.UncertainCrossDecodingRiskProblem.from_error_outcomes(
            sub_e,
            model_names=tuple(sp["name"] for sp in specs),
            decoder_names=tuple(sp["name"] for sp in specs),
            alpha_risk=0.025,
            bound_mode="paired",
        )
        prob_marg = rq.UncertainCrossDecodingRiskProblem.from_error_outcomes(
            sub_e,
            model_names=tuple(sp["name"] for sp in specs),
            decoder_names=tuple(sp["name"] for sp in specs),
            alpha_risk=0.025,
            bound_mode="marginal",
        )
        prob_plug = rq.CrossDecodingRiskProblem(
            risk_matrix=sub_e.mean(axis=2),
            model_names=tuple(sp["name"] for sp in specs),
            decoder_names=tuple(sp["name"] for sp in specs),
        )

        # Report sharp diagnostic bounds at singleton true law (best possible case even with infinite calibration!)
        singleton_diag = {}
        for tname in targets:
            ti = n2i[tname]
            p_one = np.zeros(m, dtype=float)
            p_one[ti] = 1.0
            um = prob_marg.worst_case_regret_uncertain(p_one, [ti], eps_rel=0.10, eps_abs=0.0, mode="marginal")
            up = prob_pair.worst_case_regret_uncertain(p_one, [ti], eps_rel=0.10, eps_abs=0.0, mode="paired")
            up_c2 = prob_pair.worst_case_regret_uncertain(p_one, [ti], eps_rel=0.10, eps_abs=0.002, mode="paired")
            up_c5 = prob_pair.worst_case_regret_uncertain(p_one, [ti], eps_rel=0.10, eps_abs=0.005, mode="paired")
            singleton_diag[tname] = {
                "emp_diag_err_pct": 100.0 * float(prob_pair.risk_matrix[ti, ti]),
                "marginal_worst_abs_pp": 100.0 * float(um["worst_abs"]),
                "marginal_worst_rel_pct": 100.0 * float(um["worst_rel"]) if np.isfinite(um["worst_rel"]) else None,
                "paired_worst_abs_pp": 100.0 * float(up["worst_abs"]),
                "paired_worst_rel_pct": 100.0 * float(up["worst_rel"]) if np.isfinite(up["worst_rel"]) else None,
                "paired_cert_pure_rel10": bool(np.isfinite(up["worst_rel"]) and up["worst_rel"] <= 0.10),
                "paired_cert_comb_02pp_10pct": bool(up_c2["combined_certified"]),
                "paired_cert_comb_05pp_10pct": bool(up_c5["combined_certified"]),
            }

        # Run actual adaptive episodes (alpha_cal = 0.025, alpha_R = 0.025 -> alpha_total <= 0.05)
        ep_out: dict[str, Any] = {}
        for ti_idx, tname in enumerate(targets):
            ti = n2i[tname]
            ho_row = hmat[ti]
            ho_best = float(np.min(ho_row))

            def _ho_eval(post: np.ndarray, _row=ho_row, _best=ho_best, _dp=prob_plug) -> tuple[float, float]:
                j_s = _dp.select_decoder(post)
                return float(_row[j_s]), _best

            ep_modes = {}
            for mlabel, dp_obj, a_cal, rel_flag, tol_v in [
                ("plugin_rel10", prob_plug, 0.05, True, 0.10),
                ("marginal_rel10", prob_marg, 0.025, True, 0.10),
                ("paired_rel10", prob_pair, 0.025, True, 0.10),
                ("paired_abs05pp", prob_pair, 0.025, False, 0.005),
            ]:
                trajs = [
                    rq.run_calibration_episode(
                        policy="decision_oriented",
                        actions=actions,
                        obs_model=obs_model,
                        decision_problem=dp_obj,
                        prior=prior,
                        budget_cost=60000.0,
                        tolerance=tol_v,
                        relative=rel_flag,
                        alpha=a_cal,
                        true_model_idx=ti,
                        true_model_name=tname,
                        true_eval_fn=_ho_eval,
                        n_mc_per_model=24,
                        seed=seed + d * 10000 + n_rm + ti_idx * 500 + r,
                        record_steps=False,
                    )
                    for r in range(n_reps)
                ]
                ep_modes[mlabel] = {
                    "certified_rate": float(np.mean([t.certified for t in trajs])),
                    "median_cost": float(np.median([t.total_cost for t in trajs])),
                    "mean_heldout_err_pct": 100.0 * float(np.mean([t.true_deployed_risk for t in trajs])),
                    "heldout_best_pct": 100.0 * ho_best,
                    "coverage_rate": float(np.mean([bool(t.true_in_confidence_set) for t in trajs])),
                }
            ep_out[tname] = ep_modes

        ladder_out[str(n_rm)] = {
            "n_risk_shots": n_rm,
            "alpha_risk": 0.025,
            "singleton_bounds": singleton_diag,
            "adaptive_episodes": ep_out,
        }

    return {"distance": d, "rounds": d, "ladder": ladder_out}


def _d11_sample_complexity_audit() -> dict[str, Any]:
    """Exact analytical & Clopper-Pearson sample complexity audit for d=11 lag2_indep (R ~ 0.29%)."""
    # From Stage B d=11 heldout cache: lag2_indep matched = 6/2048 = 0.293%
    r_hat = 6.0 / 2048.0
    m, j = 8, 8
    alpha_r = 0.025
    delta_pair = (0.5 * alpha_r) / float(m * j * (j - 1))
    delta_lo = (0.5 * alpha_r) / float(m * j)
    rows = []
    for n in (2048, 8192, 32768, 131072, 524288, 2097152):
        k_hat = int(round(r_hat * n))
        # Best-case paired scenario: matched decoder has 0 discordant failures (n_10=0) vs best rival!
        u_pair_zero = rq.clopper_pearson_upper(0, n, 0.5 * delta_pair)
        l_star = rq.clopper_pearson_lower(k_hat, n, delta_lo)
        rel_ub_best = (u_pair_zero / l_star) if l_star > 0 else float("inf")
        rows.append(
            {
                "n_shots": n,
                "expected_errors_at_029pct": k_hat,
                "oracle_lb_pct": 100.0 * l_star,
                "paired_abs_ub_zero_disc_pp": 100.0 * u_pair_zero,
                "paired_rel_ub_zero_disc_pct": 100.0 * rel_ub_best if np.isfinite(rel_ub_best) else None,
                "certifies_pure_rel10": bool(np.isfinite(rel_ub_best) and rel_ub_best <= 0.10),
                "certifies_comb_02pp_10pct": bool(u_pair_zero <= 0.002 + 0.10 * l_star),
                "certifies_comb_05pp_10pct": bool(u_pair_zero <= 0.005 + 0.10 * l_star),
            }
        )
    return {
        "regime": "d11_lag2_indep",
        "observed_rate_pct": 100.0 * r_hat,
        "one_shot_increment_pp_at_2048": 100.0 / 2048.0,
        "ten_pct_relative_tol_pp": 10.0 * r_hat,
        "alpha_risk": alpha_r,
        "sample_size_progression": rows,
    }


def _part_b_information_lower_bounds() -> dict[str, Any]:
    """Exact sequential KL change-of-measure lower bounds (Theorem S13) vs Experiment 10 costs."""
    rep_json = json.loads((ROOT / "results" / "adaptive_repetition.json").read_text())
    out: dict[str, Any] = {}

    # 1. Witness Laws A & B (ideal and noisy q=(0.05, 0.10))
    witness_out = {}
    for mode, (ql, qr) in [("ideal", (0.0, 0.0)), ("noisy_005_010", (0.05, 0.10))]:
        wA2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=2)
        wB2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=2)
        wA3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=3)
        wB3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=3)
        p2 = np.stack(
            [rq.exact_repetition3_syndrome_probs(wA2, 2, ql, qr), rq.exact_repetition3_syndrome_probs(wB2, 2, ql, qr)],
            axis=0,
        )
        p3 = np.stack(
            [rq.exact_repetition3_syndrome_probs(wA3, 3, ql, qr), rq.exact_repetition3_syndrome_probs(wB3, 3, ql, qr)],
            axis=0,
        )
        cA = np.stack(rq.exact_repetition3_cosets(wA3, 3, ql, qr), axis=-1)
        cB = np.stack(rq.exact_repetition3_cosets(wB3, 3, ql, qr), axis=-1)
        dec = rq.ExactCosetDecisionProblem(np.stack([cA, cB], axis=0), model_names=("Law_A", "Law_B"))
        mm_abs = rq.pairwise_minimax_excess_risk(dec, 0, 1, relative=False)
        mm_rel = rq.pairwise_minimax_excess_risk(dec, 0, 1, relative=True)

        lb_t2 = rq.calibration_cost_lower_bound({"T2": p2}, {"T2": 64.0}, {"T2": 32}, 0, 1, alpha=0.05, beta=0.05)
        lb_a = rq.calibration_cost_lower_bound(
            {"T2": p2, "T3": p3}, {"T2": 64.0, "T3": 96.0}, {"T2": 32, "T3": 32}, 0, 1, alpha=0.05, beta=0.05
        )
        lb_b = rq.calibration_cost_lower_bound(
            {"T2": p2, "T3": p3}, {"T2": 64.0, "T3": 96.0}, {"T2": 32, "T3": 32}, 1, 0, alpha=0.05, beta=0.05
        )
        lb_a_b0 = rq.calibration_cost_lower_bound(
            {"T2": p2, "T3": p3}, {"T2": 64.0, "T3": 96.0}, {"T2": 32, "T3": 32}, 0, 1, alpha=0.05, beta=0.0
        )
        lb_b_b0 = rq.calibration_cost_lower_bound(
            {"T2": p2, "T3": p3}, {"T2": 64.0, "T3": 96.0}, {"T2": 32, "T3": 32}, 1, 0, alpha=0.05, beta=0.0
        )
        obs_a = rep_json["witness_sanity_check"][mode]["laws"]["Law_A"]["decision_oriented"]
        obs_b = rep_json["witness_sanity_check"][mode]["laws"]["Law_B"]["decision_oriented"]
        witness_out[mode] = {
            "minimax_abs_excess_pp": 100.0 * mm_abs,
            "minimax_rel_excess_pct": 100.0 * mm_rel,
            "disjoint_at_tol_2pct": bool(mm_rel > 0.02),
            "alpha": 0.05,
            "beta": 0.05,
            "kl_numerator_nats": float(lb_a["kl_numerator"]),
            "T2_only_kl_nats": lb_t2["per_action"]["T2"]["kl_1shot_nats"],
            "T2_only_lower_bound": "inf",
            "Law_A": {
                "kl_T3_1shot_nats": lb_a["per_action"]["T3"]["kl_1shot_nats"],
                "info_rate_nats_per_round": lb_a["max_info_per_cost"],
                "lower_bound_rounds": lb_a["expected_cost_lower_bound"],
                "lower_bound_rounds_beta0": lb_a_b0["expected_cost_lower_bound"],
                "observed_do_mean_rounds": obs_a["mean_cost"],
                "observed_do_median_rounds": obs_a["median_cost"],
                "ratio_mean_to_lb": obs_a["mean_cost"] / lb_a["expected_cost_lower_bound"],
            },
            "Law_B": {
                "kl_T3_1shot_nats": lb_b["per_action"]["T3"]["kl_1shot_nats"],
                "info_rate_nats_per_round": lb_b["max_info_per_cost"],
                "lower_bound_rounds": lb_b["expected_cost_lower_bound"],
                "lower_bound_rounds_beta0": lb_b_b0["expected_cost_lower_bound"],
                "observed_do_mean_rounds": obs_b["mean_cost"],
                "observed_do_median_rounds": obs_b["median_cost"],
                "ratio_mean_to_lb": obs_b["mean_cost"] / lb_b["expected_cost_lower_bound"],
            },
        }
    out["witness_laws_AB"] = witness_out

    # 2. Multi-lag T=6 repetition-code pairs across p in {0.005, 0.01, 0.03, 0.05}
    multilag_out = {}
    cal_hs = (2, 3, 4, 5, 6)
    for p_val in (0.005, 0.01, 0.03, 0.05):
        pk = f"{p_val:.3f}"
        # Build all 16 laws at rate p_val
        specs = [{"name": "memoryless", "hazards": np.array([p_val])}]
        for lag in (1, 2, 3, 4, 5):
            for v in (0.25, 0.50, 0.75):
                specs.append({"name": f"lag{lag}_v{int(round(100*v))}", "hazards": rq.lag_k_renewal_hazards(p_val, lag, v)})
        w0s, w1s = [], []
        obs_by_h: dict[str, list[np.ndarray]] = {f"T{h}": [] for h in cal_hs}
        for sp in specs:
            hmm = rq.EdgeHMM.from_renewal(sp["hazards"])
            pw6 = rq.single_site_word_probs_from_hmm(hmm, 6)
            w0, w1 = rq.exact_repetition3_cosets(pw6, 6)
            w0s.append(w0)
            w1s.append(w1)
            for h in cal_hs:
                pwh = pw6 if h == 6 else rq.single_site_word_probs_from_hmm(hmm, h)
                obs_by_h[f"T{h}"].append(rq.exact_repetition3_syndrome_probs(pwh, h))
        dec = rq.ExactCosetDecisionProblem.from_binary_cosets(
            np.stack(w0s, axis=0), np.stack(w1s, axis=0), model_names=tuple(s["name"] for s in specs)
        )
        obs_mats = {k: np.stack(v, axis=0) for k, v in obs_by_h.items()}
        costs = {f"T{h}": float(32 * h) for h in cal_hs}
        bsizes = {f"T{h}": 32 for h in cal_hs}
        n2i = {s["name"]: i for i, s in enumerate(specs)}

        # For each target law A, find the HARDEST disjoint rival B (maximizing the KL lower bound!)
        p_rows = {}
        for tname in ("memoryless", "lag1_v50", "lag2_v75", "lag3_v75", "lag5_v75"):
            ia = n2i[tname]
            hardest_lb = 0.0
            hardest_rival = None
            hardest_info = None
            n_disjoint = 0
            for ib, sp_b in enumerate(specs):
                if ib == ia:
                    continue
                mm = rq.pairwise_minimax_excess_risk(dec, ia, ib, relative=True)
                if mm > 0.10:  # strictly disjoint at eps = 10%
                    n_disjoint += 1
                    lb_res = rq.calibration_cost_lower_bound(obs_mats, costs, bsizes, ia, ib, alpha=0.05, beta=0.05)
                    if lb_res["expected_cost_lower_bound"] > hardest_lb:
                        hardest_lb = lb_res["expected_cost_lower_bound"]
                        hardest_rival = sp_b["name"]
                        hardest_info = {
                            "minimax_rel_excess_pct": 100.0 * mm,
                            "best_action": lb_res["best_action"],
                            "info_rate_nats_per_round": lb_res["max_info_per_cost"],
                            "t2_kl_nats": lb_res["per_action"]["T2"]["kl_1shot_nats"],
                        }

            # Look up observed Experiment 10 costs
            if pk in rep_json["fault_rate_sweep"] and tname in rep_json["fault_rate_sweep"][pk]:
                m_do = rep_json["fault_rate_sweep"][pk][tname]["decision_oriented"]
                m_igp = rep_json["fault_rate_sweep"][pk][tname]["info_gain_param_stop"]
            else:
                m_do = rep_json["primary_multilag_p003"][tname]["policies"]["decision_oriented"]
                m_igp = rep_json["primary_multilag_p003"][tname]["policies"]["info_gain_param_stop"]

            p_rows[tname] = {
                "n_disjoint_rivals_at_10pct": n_disjoint,
                "hardest_disjoint_rival": hardest_rival,
                "hardest_rival_details": hardest_info,
                "exact_kl_lower_bound_rounds": float(hardest_lb),
                "observed_do_mean_rounds": float(m_do["mean_cost"]),
                "observed_do_median_rounds": float(m_do["median_cost"]),
                "observed_ig_stat_median_rounds": float(m_igp["median_cost"]),
                "ratio_do_mean_to_lb": float(m_do["mean_cost"] / hardest_lb) if hardest_lb > 0 else None,
                "ratio_do_median_to_lb": float(m_do["median_cost"] / hardest_lb) if hardest_lb > 0 else None,
            }
        multilag_out[pk] = p_rows
    out["multilag_T6_hardest_rival"] = multilag_out
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=40)
    parser.add_argument("--workers", type=int, default=min(48, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print(f"=== Experiment 16: Risk-Matrix Uncertainty (Thm S14) & Calibration Cost Lower Bounds (Thm S13) ===", flush=True)

    # Part B is fast and exact — run first so we see numbers immediately
    t_b = time.time()
    part_b = _part_b_information_lower_bounds()
    print(f"  [Part B Theorem S13 KL lower bounds done in {time.time()-t_b:.1f}s]", flush=True)
    for pk, rows in part_b["multilag_T6_hardest_rival"].items():
        for lk, rv in rows.items():
            if pk == "0.030":
                rat_s = f"{rv['ratio_do_mean_to_lb']:.2f}x" if rv["ratio_do_mean_to_lb"] is not None else "n/a"
                print(
                    f"    p={pk} {lk:12s}: rival={str(rv['hardest_disjoint_rival']):12s} "
                    f"LB={rv['exact_kl_lower_bound_rounds']:6.1f}  DO_mean={rv['observed_do_mean_rounds']:6.1f} "
                    f"({rat_s} LB)  DO_med={rv['observed_do_median_rounds']:5.0f}",
                    flush=True,
                )

    # Part A: Paired risk-matrix certification audit on d=5 (2048, 8192, 32768) & d=7 (2048, 8192) + d=11 analytical
    n_reps = 15 if args.quick else args.replicates
    ladder_d5 = [2048, 8192] if args.quick else [2048, 8192, 32768]
    ladder_d7 = [2048] if args.quick else [2048, 8192]
    part_a = {
        "d5": _audit_distance_risk_uncertainty(5, ladder_d5, n_reps, args.workers, args.seed),
        "d7": _audit_distance_risk_uncertainty(7, ladder_d7, n_reps, args.workers, args.seed + 10000),
        "d11_sample_complexity": _d11_sample_complexity_audit(),
    }

    payload = {
        "metadata": {
            "script": "experiments/16_risk_matrix_and_info_lower_bound.py",
            "replicates": n_reps,
            "seed": args.seed,
            "quick": bool(args.quick),
            "elapsed_sec": float(time.time() - t0),
        },
        "part_a_risk_matrix_certification_audit": part_a,
        "part_b_information_lower_bounds": part_b,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
