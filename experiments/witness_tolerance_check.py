#!/usr/bin/env python3
"""Matched-tolerance verification for the three-round witness (Table S5 / Section D.3 / Table S14).

Compares 10%, 5%, and 2% relative excess-risk tolerances on the two-law three-round
witness (Laws A and B, ideal and unequal noisy readout q_L=0.05, q_R=0.10) under the
identical fixed-full three-round acquisition protocol (32-shot multinomial batches,
equal prior, alpha=0.05, 12,000-round cap, 300 episodes per law/readout/tolerance,
common random streams across tolerances with seed = 314159 + 1000*i_q + 100*i_h).

Also evaluates the exact pairwise randomized minimax excess risk (3.863% ideal,
4.109% noisy), verifying that acceptable sets are disjoint at 2% tolerance (where
Theorem S2 gives exact KL lower bounds 26.97/32.24 ideal and 63.90/68.47 noisy
rounds for alpha=beta=0.05), whereas at 10% the initial equal-prior rule certifies
immediately at zero cost.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import time
from typing import Any

import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "witness_tolerance_check.json"


def run_witness_tolerance_check(
    replicates: int = 300,
    batch_size: int = 32,
    alpha: float = 0.05,
    beta: float = 0.05,
    budget_rounds: float = 12000.0,
    tolerances: tuple[float, ...] = (0.10, 0.05, 0.02),
) -> dict[str, Any]:
    """Run exact enumeration and matched-stream sequential stopping on Witness Laws A & B."""
    p_a3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=3)
    p_b3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=3)
    p_a2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=2)
    p_b2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=2)

    readout_settings = [
        ("ideal", 0.0, 0.0),
        ("noisy_005_010", 0.05, 0.10),
    ]
    prior = np.array([0.5, 0.5], dtype=np.float64)
    out: dict[str, Any] = {}

    for i_q, (rlabel, ql, qr) in enumerate(readout_settings):
        w0_a, w1_a = rq.exact_repetition3_cosets(p_a3, rounds=3, q_l=ql, q_r=qr)
        w0_b, w1_b = rq.exact_repetition3_cosets(p_b3, rounds=3, q_l=ql, q_r=qr)
        weights = np.stack([np.stack([w0_a, w1_a], axis=-1), np.stack([w0_b, w1_b], axis=-1)], axis=0)
        dec = rq.ExactCosetDecisionProblem(weights=weights, model_names=("Law_A", "Law_B"))

        obs_t2 = np.vstack([
            rq.exact_repetition3_syndrome_probs(p_a2, rounds=2, q_l=ql, q_r=qr),
            rq.exact_repetition3_syndrome_probs(p_b2, rounds=2, q_l=ql, q_r=qr),
        ])
        obs_t3 = np.vstack([
            rq.exact_repetition3_syndrome_probs(p_a3, rounds=3, q_l=ql, q_r=qr),
            rq.exact_repetition3_syndrome_probs(p_b3, rounds=3, q_l=ql, q_r=qr),
        ])
        obs_model = rq.DiscreteObservationModel(
            likelihoods={"T2": obs_t2, "T3": obs_t3},
        )
        act_t3 = rq.CalibrationAction("T3", horizon=3, batch_size=batch_size)

        # Initial equal-prior worst-case relative excess risk and randomized minimax value
        init_wc = dec.worst_case_regret(prior, np.array([0, 1], dtype=int), relative=True)
        mm_rel = rq.pairwise_minimax_excess_risk(dec, 0, 1, relative=True)
        mm_abs = rq.pairwise_minimax_excess_risk(dec, 0, 1, relative=False)

        # Exact Theorem S2 KL lower bounds (alpha=0.05, beta=0.05 -> kl(0.90, 0.05) = 2.3762054)
        lb_a = rq.calibration_cost_lower_bound(
            {"T2": obs_t2, "T3": obs_t3},
            {"T2": 2.0 * batch_size, "T3": 3.0 * batch_size},
            {"T2": batch_size, "T3": batch_size},
            idx_a=0,
            idx_b=1,
            alpha=alpha,
            beta=beta,
        )
        lb_b = rq.calibration_cost_lower_bound(
            {"T2": obs_t2, "T3": obs_t3},
            {"T2": 2.0 * batch_size, "T3": 3.0 * batch_size},
            {"T2": batch_size, "T3": batch_size},
            idx_a=1,
            idx_b=0,
            alpha=alpha,
            beta=beta,
        )

        # Simulate common random multinomial streams across tolerances for each generating law
        max_batches = int(budget_rounds // (3 * batch_size))
        by_tol: dict[str, Any] = {f"{int(round(100 * tol))}pct": {} for tol in tolerances}

        for i_h, hname in enumerate(("Law_A", "Law_B")):
            p_true = obs_t3[i_h]
            lp_t3 = obs_model.log_likelihoods["T3"]

            for tol in tolerances:
                rng = np.random.default_rng(314159 + 1000 * i_q + 100 * i_h)
                costs = []
                n_cert = 0
                n_err_cert = 0
                n_cov = 0
                for _ in range(replicates):
                    cert = rq.SequentialCertifier(prior=prior, alpha=alpha)
                    # Check initial certificate at 0 rounds
                    st = cert.check_certificate(dec, tolerance=tol, relative=True)
                    spent = 0.0
                    if not st.certified:
                        for _b in range(max_batches):
                            cnt = rng.multinomial(batch_size, p_true)
                            dll = cnt @ lp_t3.T
                            cert.update(dll)
                            spent += float(3 * batch_size)
                            st = cert.check_certificate(dec, tolerance=tol, relative=True)
                            if st.certified or st.reason == "empty_confidence_set":
                                break
                    costs.append(spent)
                    if i_h in st.confidence_set:
                        n_cov += 1
                    if st.certified:
                        n_cert += 1
                        post = cert.posterior()
                        rel_ex = float(dec.excess_risks(post)[i_h] / dec.bayes_risk[i_h])
                        if rel_ex > tol + 1e-12:
                            n_err_cert += 1
                c_arr = np.asarray(costs, dtype=np.float64)
                by_tol[f"{int(round(100 * tol))}pct"][hname] = {
                    "replicates": replicates,
                    "mean_rounds": float(c_arr.mean()),
                    "median_rounds": float(np.median(c_arr)),
                    "iqr_rounds": [float(np.quantile(c_arr, 0.25)), float(np.quantile(c_arr, 0.75))],
                    "certified_rate": float(n_cert / replicates),
                    "abstention_count": int(replicates - n_cert),
                    "erroneous_cert_count": int(n_err_cert),
                    "coverage_rate": float(n_cov / replicates),
                }

        out[rlabel] = {
            "readout_q": [ql, qr],
            "initial_equal_prior_worst_rel_excess_pct": 100.0 * float(init_wc["worst_rel"]),
            "randomized_minimax_rel_excess_pct": 100.0 * float(mm_rel),
            "randomized_minimax_abs_excess_pp": 100.0 * float(mm_abs),
            "kl_lower_bound_alpha05_beta05": {
                "kl_numerator_nats": float(lb_a["kl_numerator"]),
                "Law_A_rounds": float(lb_a["expected_cost_lower_bound"]),
                "Law_B_rounds": float(lb_b["expected_cost_lower_bound"]),
                "Law_A_info_rate_nats_per_round": float(lb_a["max_info_per_cost"]),
                "Law_B_info_rate_nats_per_round": float(lb_b["max_info_per_cost"]),
            },
            "tolerances": by_tol,
        }

    return {
        "metadata": {
            "script": "experiments/witness_tolerance_check.py",
            "replicates": replicates,
            "batch_size": batch_size,
            "alpha": alpha,
            "beta": beta,
            "budget_rounds": budget_rounds,
            "tolerances": list(tolerances),
            "seed_formula": "314159 + 1000*i_q + 100*i_h",
        },
        "results": out,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=300)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    payload = run_witness_tolerance_check(replicates=args.replicates)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    for rlabel, entry in payload["results"].items():
        lb = entry["kl_lower_bound_alpha05_beta05"]
        print(
            f"[{rlabel:13s}] init_wc={entry['initial_equal_prior_worst_rel_excess_pct']:.3f}% "
            f"minimax={entry['randomized_minimax_rel_excess_pct']:.3f}% | "
            f"LB(alpha=beta=0.05): A={lb['Law_A_rounds']:.2f} B={lb['Law_B_rounds']:.2f}"
        )
        for tkey, laws in entry["tolerances"].items():
            a, b = laws["Law_A"], laws["Law_B"]
            print(
                f"  tol={tkey:5s} | A: mean={a['mean_rounds']:6.2f} med={a['median_rounds']:5.1f} err={a['erroneous_cert_count']}/{a['replicates']} | "
                f"B: mean={b['mean_rounds']:6.2f} med={b['median_rounds']:5.1f} err={b['erroneous_cert_count']}/{b['replicates']}"
            )
    print(f"Saved {args.out} ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
