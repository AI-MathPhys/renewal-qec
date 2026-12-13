#!/usr/bin/env python3
"""Experiment 04: Exact Bayesian logical-coset decoding on the [[9, 1, 3]] rotated
surface code via MacWilliams Walsh-Hadamard duality, plus detector-level burst
mapping and 3-round renewal-cone MLE admissibility audit.

Reproduces ``results/exact_bayes_d3_validation.json`` using ``renewal_qec.exact_bayes``,
``renewal_qec.exact``, ``renewal_qec.calibration``, and ``renewal_qec.fast_exchange``.
"""

from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import time
from typing import Any

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np

import renewal_qec as rq
from renewal_qec.exact_bayes import (
    active_sector_info,
    block_word_probabilities,
    exact_bayes_risk,
    exact_coset_weights_fwht,
    make_phenom_circuit,
)
from renewal_qec.fast_exchange import FastExchange, RotatedMemoryCircuit, stationary_coupled_block

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "exact_bayes_d3_validation.json"


def brute_force_crosscheck_d3_t3() -> float:
    """Cross-check MacWilliams FWHT against direct 32^3 coset enumeration on d=3, T=3 Shared X."""
    c = make_phenom_circuit(distance=3, rounds=3, q_meas=0.0, basis="x")
    blocks = c.horizontal_blocks(True)
    hz = rq.lag_k_renewal_hazards(rate_target=0.03, lag=2, return_prob=0.75)
    local = rq.EdgeHMM.from_renewal(hz)
    laws = {w: stationary_coupled_block(local, width=w, theta=0.60) for w in (1, 2)}
    w0_fwht, w1_fwht, active_dets = exact_coset_weights_fwht(c, blocks, laws)
    d_to_bit = {d: i for i, d in enumerate(active_dets)}

    h_mat = np.zeros((4, 9), dtype=np.uint8)
    l_vec = np.zeros(9, dtype=np.uint8)
    r0_dets = sorted({d for i in range(9) for d in c._det_lists[i]})
    r0_map = {d: j for j, d in enumerate(r0_dets)}
    for i in range(9):
        for d in c._det_lists[i]:
            h_mat[r0_map[d], i] = 1
        l_vec[i] = int(c._obs_arr[i])

    all9 = ((np.arange(512, dtype=np.uint16)[:, None] >> np.arange(9)) & 1).astype(np.uint8)
    syn9 = (all9 @ h_mat.T) & 1
    ker = all9[np.all(syn9 == 0, axis=1)]
    ker_l = (ker @ l_vec) & 1

    reps = {}
    for v, sv in zip(all9, syn9):
        key = int(sum(int(sv[j]) << j for j in range(4)))
        if key not in reps:
            reps[key] = v

    round_det_bits = [
        [sum(1 << d_to_bit[d] for d in c._det_lists[t * 9 + i]) for i in range(9)]
        for t in range(3)
    ]
    pb_by_w = {w: block_word_probabilities(laws[w], 3) for w in (1, 2)}
    rng = np.random.default_rng(12345)
    max_err = 0.0
    k0 = np.repeat(np.arange(32), 1024)
    k1 = np.tile(np.repeat(np.arange(32), 32), 32)
    k2 = np.tile(np.arange(32), 1024)
    for _ in range(24):
        s_rnds = [int(rng.integers(0, 16)) for _ in range(3)]
        z0 = reps[s_rnds[0]][None, :] ^ ker[k0]
        z1 = reps[s_rnds[1]][None, :] ^ ker[k1]
        z2 = reps[s_rnds[2]][None, :] ^ ker[k2]
        s_idx = 0
        for t, zt in enumerate((z0[0], z1[0], z2[0])):
            for i in range(9):
                if zt[i]:
                    s_idx ^= round_det_bits[t][i]
        p_traj = np.ones(32768, dtype=np.float64)
        for b in blocks:
            w = len(b)
            idx_w = np.zeros(32768, dtype=np.int32)
            for t, zt in enumerate((z0, z1, z2)):
                for ki, site in enumerate(b):
                    idx_w |= zt[:, site].astype(np.int32) << (t * w + ki)
            p_traj *= pb_by_w[w][idx_w]
        obs_par = (
            int(reps[s_rnds[0]] @ l_vec)
            ^ int(reps[s_rnds[1]] @ l_vec)
            ^ int(reps[s_rnds[2]] @ l_vec)
            ^ ker_l[k0]
            ^ ker_l[k1]
            ^ ker_l[k2]
        ) & 1
        w0_bf = float(p_traj[obs_par == 0].sum())
        w1_bf = float(p_traj[obs_par == 1].sum())
        max_err = max(max_err, abs(w0_bf - w0_fwht[s_idx]), abs(w1_bf - w1_fwht[s_idx]))
    assert max_err < 1e-13, f"FWHT crosscheck failed: {max_err}"
    return float(max_err)


def build_prior_arms(
    local: rq.EdgeHMM, theta: float, shared: bool, orders: tuple[int, ...]
) -> dict[str, dict[int, rq.BlockHMM]]:
    widths = (1, 2) if shared else (1,)
    full_laws = {
        w: stationary_coupled_block(local, width=w, theta=theta if shared else 0.0)
        for w in widths
    }
    p_marg = float(full_laws[1].initial @ full_laws[1].matrices[1].sum(axis=1))
    ind_laws = {1: stationary_coupled_block(rq.EdgeHMM.from_renewal([p_marg]), width=1, theta=0.0)}
    arms: dict[str, dict[int, rq.BlockHMM]] = {"independent": ind_laws}
    if shared:
        arms["spatial_only"] = {w: rq.markov_surrogate(full_laws[w], 0) for w in widths}
    for k in orders:
        arms[f"markov_{k}"] = {w: rq.markov_surrogate(full_laws[w], k) for w in widths}
    arms["full"] = full_laws
    return arms


def paired_ci_pp(e_a: np.ndarray, e_b: np.ndarray) -> dict[str, float | int]:
    a = e_a.astype(bool)
    b = e_b.astype(bool)
    r = int((a & ~b).sum())
    s = int((~a & b).sum())
    n = len(a)
    dm = 100.0 * (r - s) / n
    se = 100.0 * math.sqrt(max(r + s - (r - s) ** 2 / n, 0.0)) / n
    return {
        "delta_pp": round(dm, 4),
        "se_pp": round(se, 4),
        "ci95_lo_pp": round(dm - 1.96 * se, 4),
        "ci95_hi_pp": round(dm + 1.96 * se, 4),
        "rescued": r,
        "spoiled": s,
    }


def run_part_a_exact_bayes(n_shots: int = 16384, quick: bool = False) -> dict[str, Any]:
    t0 = time.time()
    max_bf_err = brute_force_crosscheck_d3_t3()
    print(f"[Part A] FWHT vs brute-force 32^3 max abs error = {max_bf_err:.3e}")

    paired_specs = [
        ("lag2_shared_x_t3_q000", "x", 3, True, 0.60, 2, 0.03, 0.75, 0.000, (1, 2)),
        ("lag2_shared_x_t3_q002", "x", 3, True, 0.60, 2, 0.03, 0.75, 0.002, (1, 2)),
        ("lag2_shared_x_t3_q010", "x", 3, True, 0.60, 2, 0.03, 0.75, 0.010, (1, 2)),
        ("lag2_shared_x_t4_q002", "x", 4, True, 0.60, 2, 0.03, 0.75, 0.002, (1, 2)),
        ("lag2_shared_x_p05_t4_q002", "x", 4, True, 0.60, 2, 0.05, 0.75, 0.002, (1, 2)),
        ("lag2_indep_x_t3_q002", "x", 3, False, 0.00, 2, 0.03, 0.75, 0.002, (1, 2)),
        ("lag2_indep_z_t3_q002", "z", 3, False, 0.00, 2, 0.03, 0.75, 0.002, (1, 2)),
        ("lag2_indep_z_t4_q002", "z", 4, False, 0.00, 2, 0.03, 0.75, 0.002, (1, 2)),
        ("lag2_indep_z_p06_t4_q002", "z", 4, False, 0.00, 2, 0.06, 0.75, 0.002, (1, 2)),
        ("lag3_shared_x_t4_q002", "x", 4, True, 0.60, 3, 0.03, 0.75, 0.002, (1, 2, 3)),
        ("nominal_shared_x_t3_q002", "x", 3, True, 0.60, 0, 0.03, 0.00, 0.002, (1, 2)),
    ]
    if quick:
        paired_specs = [paired_specs[0], paired_specs[7]]
        n_shots = min(n_shots, 512)

    paired_results: dict[str, Any] = {}
    for idx, (name, basis, rounds, shared, theta, lag, p, v, q_meas, orders) in enumerate(paired_specs):
        c = make_phenom_circuit(distance=3, rounds=rounds, q_meas=q_meas, basis=basis)
        blocks_shared = c.horizontal_blocks(shared)
        blocks_ind = c.horizontal_blocks(False)
        hz = (
            rq.burst_hazards(rate_target=p, first=0.40, second=0.10)
            if lag == 0
            else rq.lag_k_renewal_hazards(rate_target=p, lag=lag, return_prob=v)
        )
        local = rq.EdgeHMM.from_renewal(hz)
        arms = build_prior_arms(local, theta=theta, shared=shared, orders=orders)

        _, _, bg_m = active_sector_info(c)
        w0_star, w1_star, active_dets = exact_coset_weights_fwht(c, blocks_shared, arms["full"])
        n_histories = 1 << (9 * rounds + len(bg_m))

        det, obs = c.sample(blocks_shared, arms["full"], n_shots=n_shots, seed=15000 + idx)
        s_idx = np.zeros(n_shots, dtype=np.int32)
        for bit_j, d_id in enumerate(active_dets):
            s_idx |= det[:, d_id].astype(np.int32) << bit_j

        p1_cache_shared = None
        arm_out: dict[str, Any] = {}
        err_bayes: dict[str, np.ndarray] = {}
        err_fe: dict[str, np.ndarray] = {}
        rng_tie = np.random.default_rng(99000 + idx)

        for aname, laws in arms.items():
            blks = blocks_ind if aname == "independent" else blocks_shared
            w0_q, w1_q, _ = exact_coset_weights_fwht(c, blks, laws)
            r_exact = exact_bayes_risk(w0_star, w1_star, w0_q, w1_q)

            dq = w0_q[s_idx] - w1_q[s_idx]
            tol = 1e-13 * np.maximum(w0_q[s_idx] + w1_q[s_idx], 1e-300)
            pred_b = (dq < -tol).astype(np.uint8)
            ties = np.abs(dq) <= tol
            if np.any(ties):
                pred_b[ties] = rng_tie.integers(0, 2, size=int(ties.sum()), dtype=np.uint8)
            eb = pred_b != obs
            err_bayes[aname] = eb

            fe = FastExchange(c, blks, laws, iterations=20, always_pass2=True, msg_damping=0.8)
            if aname != "independent" and p1_cache_shared is None:
                p1_cache_shared = fe.pass1_batch(det)
            pred_fe = fe.decode_batch(det, pass1_cache=None if aname == "independent" else p1_cache_shared)
            efe = pred_fe != obs
            err_fe[aname] = efe

            arm_out[aname] = {
                "exact_bayes_pop_pct": round(100.0 * r_exact, 5),
                "exact_bayes_samp_pct": round(100.0 * float(eb.mean()), 4),
                "fast_exchange_pct": round(100.0 * float(efe.mean()), 4),
                "approx_gap_fe_minus_bayes": paired_ci_pp(efe, eb),
            }

        intrinsic_exact_pp = round(
            arm_out["markov_1"]["exact_bayes_pop_pct"] - arm_out["full"]["exact_bayes_pop_pct"], 5
        )
        fe_trunc_samp = paired_ci_pp(err_fe["markov_1"], err_fe["full"])
        fe_approx_full = paired_ci_pp(err_fe["full"], err_bayes["full"])
        decomp: dict[str, Any] = {
            "intrinsic_trunc_m1_minus_full_exact_pp": intrinsic_exact_pp,
            "intrinsic_trunc_m1_over_full_exact": round(
                arm_out["markov_1"]["exact_bayes_pop_pct"]
                / max(arm_out["full"]["exact_bayes_pop_pct"], 1e-12),
                4,
            ),
            "intrinsic_trunc_m1_minus_full_samp": paired_ci_pp(err_bayes["markov_1"], err_bayes["full"]),
            "fe_trunc_m1_minus_full_samp": fe_trunc_samp,
            "fe_approx_gap_full": fe_approx_full,
            "fe_approx_gap_m1": paired_ci_pp(err_fe["markov_1"], err_bayes["markov_1"]),
            "fe_share_intrinsic_pct": (
                round(100.0 * float(fe_trunc_samp["delta_pp"]) / intrinsic_exact_pp, 2)
                if intrinsic_exact_pp > 0.05
                else None
            ),
            "paired_inference_gap_full_pp": float(fe_approx_full["delta_pp"]),
            "fe_minus_bayes_full_pop_pp": round(
                arm_out["full"]["fast_exchange_pct"] - arm_out["full"]["exact_bayes_pop_pct"], 4
            ),
            "fe_minus_bayes_full_pop_table_s5_pp": round(
                round(arm_out["full"]["fast_exchange_pct"], 2)
                - round(arm_out["full"]["exact_bayes_pop_pct"], 2),
                2,
            ),
        }
        if lag == 3:
            decomp["intrinsic_trunc_m2_minus_full_exact_pp"] = round(
                arm_out["markov_2"]["exact_bayes_pop_pct"] - arm_out["full"]["exact_bayes_pop_pct"], 5
            )
            decomp["intrinsic_trunc_m2_minus_full_samp"] = paired_ci_pp(
                err_bayes["markov_2"], err_bayes["full"]
            )
            decomp["fe_trunc_m2_minus_full_samp"] = paired_ci_pp(err_fe["markov_2"], err_fe["full"])

        paired_results[name] = {
            "spec": {
                "basis": basis,
                "rounds": rounds,
                "shared": shared,
                "theta": theta,
                "lag": lag,
                "p": p,
                "v": v,
                "q_meas": q_meas,
                "n_shots": n_shots,
                "n_active_det": len(active_dets),
                "n_syndromes_exact": 1 << len(active_dets),
                "n_histories_data_plus_meas": int(n_histories),
            },
            "arms": arm_out,
            "decomposition": decomp,
        }
        print(
            f"  {name:26s} | Bayes M1={arm_out['markov_1']['exact_bayes_pop_pct']:.3f}% "
            f"Full={arm_out['full']['exact_bayes_pop_pct']:.3f}% "
            f"({decomp['intrinsic_trunc_m1_over_full_exact']:.2f}x) | "
            f"FE M1={arm_out['markov_1']['fast_exchange_pct']:.3f}% "
            f"Full={arm_out['full']['fast_exchange_pct']:.3f}%"
        )

    exact_sweeps: dict[str, list[dict[str, float]]] = {}
    t5_checks: dict[str, Any] = {}
    if not quick:
        p_sweep_grid = [0.005, 0.01, 0.02, 0.03, 0.05, 0.08]
        for sname, basis, rounds, shared, theta, q_meas in [
            ("lag2_shared_x_t4_q002", "x", 4, True, 0.60, 0.002),
            ("lag2_indep_z_t4_q002", "z", 4, False, 0.00, 0.002),
            ("lag2_shared_x_t3_q000", "x", 3, True, 0.60, 0.000),
        ]:
            c = make_phenom_circuit(distance=3, rounds=rounds, q_meas=q_meas, basis=basis)
            blks = c.horizontal_blocks(shared)
            blks_i = c.horizontal_blocks(False)
            rows = []
            for pv in p_sweep_grid:
                local = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(pv, lag=2, return_prob=0.75))
                arms = build_prior_arms(local, theta=theta, shared=shared, orders=(1, 2))
                w0s, w1s, _ = exact_coset_weights_fwht(c, blks, arms["full"])
                row = {"p": pv}
                for an in arms:
                    w0q, w1q, _ = exact_coset_weights_fwht(
                        c, blks_i if an == "independent" else blks, arms[an]
                    )
                    row[f"{an}_pct"] = round(100.0 * exact_bayes_risk(w0s, w1s, w0q, w1q), 6)
                row["m1_minus_full_pp"] = round(row["markov_1_pct"] - row["full_pct"], 6)
                row["m1_over_full"] = round(row["markov_1_pct"] / max(row["full_pct"], 1e-12), 4)
                rows.append(row)
            exact_sweeps[sname] = rows

        for sname, basis, shared, theta, lag in [
            ("lag2_shared_x_t5_q000", "x", True, 0.60, 2),
            ("lag2_indep_z_t5_q000", "z", False, 0.00, 2),
            ("lag3_shared_x_t5_q000", "x", True, 0.60, 3),
        ]:
            c = make_phenom_circuit(distance=3, rounds=5, q_meas=0.0, basis=basis)
            blks = c.horizontal_blocks(shared)
            local = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, lag=lag, return_prob=0.75))
            arms = build_prior_arms(local, theta=theta, shared=shared, orders=(1, 2, 3) if lag == 3 else (1, 2))
            w0s, w1s, ad = exact_coset_weights_fwht(c, blks, arms["full"])
            rec: dict[str, Any] = {"n_syndromes": 1 << len(ad), "n_histories_str": "2^45 (~3.52e13)"}
            for an in ("markov_1", "markov_2", "full") + (("markov_3",) if lag == 3 else ()):
                w0q, w1q, _ = exact_coset_weights_fwht(c, blks, arms[an])
                rec[f"{an}_pct"] = round(100.0 * exact_bayes_risk(w0s, w1s, w0q, w1q), 5)
            rec["m1_minus_full_pp"] = round(rec["markov_1_pct"] - rec["full_pct"], 5)
            rec["m1_over_full"] = round(rec["markov_1_pct"] / max(rec["full_pct"], 1e-12), 4)
            t5_checks[sname] = rec

    return {
        "fwht_vs_bruteforce_max_err": max_bf_err,
        "paired_16384_shots": paired_results,
        "exact_p_sweeps": exact_sweeps,
        "exact_t5_checks": t5_checks,
        "elapsed_s": round(time.time() - t0, 2),
    }


def run_part_b_detector_vs_fault_l2(n_shots: int = 8192) -> dict[str, Any]:
    val = json.loads((ROOT / "results" / "validation_css_burst_bootstrap.json").read_text())
    regs = val["part2_hw_informed_burst"]["regimes"]
    c = RotatedMemoryCircuit(distance=5, rounds=11, p_base=0.002, basis="z")
    blks = c.horizontal_blocks(False)
    coords = c.base.get_detector_coordinates()
    active = {d for ds in c._det_lists for d in ds}
    by_xy: dict[tuple[float, float], list[tuple[float, int]]] = {}
    for d in active:
        x, y, t = coords[d][:3]
        by_xy.setdefault((round(x, 2), round(y, 2)), []).append((t, d))
    site_chains = [
        [d for _, d in sorted(lst)[1:-1]] for _, lst in sorted(by_xy.items()) if len(lst) >= 7
    ]

    out: dict[str, Any] = {}
    for rkey, rv in regs.items():
        hp = rv["hmm_params"]
        p0, p1, a01, a10 = hp["p0"], hp["p1"], hp["a01"], hp["a10"]
        tr = np.array([[1.0 - a01, a01], [a10, 1.0 - a10]], dtype=float)
        d0 = np.diag([1.0 - p0, 1.0 - p1]) @ tr
        d1 = np.diag([p0, p1]) @ tr
        bh = rq.BlockHMM(np.stack([d0, d1], axis=0), rq.stationary_distribution(tr), width=1)
        det, _ = c.sample(blks, {1: bh}, n_shots=n_shots, seed=25000 + len(out))
        r1s, r2s, r3s = [], [], []
        for chain in site_chains:
            arr = det[:, chain].astype(np.float64)
            for lag, bucket in ((1, r1s), (2, r2s), (3, r3s)):
                x, y = arr[:, :-lag].ravel(), arr[:, lag:].ravel()
                vx, vy = x.var(), y.var()
                if vx > 0 and vy > 0:
                    bucket.append(float(np.mean((x - x.mean()) * (y - y.mean())) / math.sqrt(vx * vy)))
        out[rkey] = {
            "fault_L2": round(float(hp["r_lag2"]), 4),
            "fault_L1": round(float(hp["r_lag2"] / hp["lam"]), 4),
            "det_L1_mean": round(float(np.mean(r1s)), 5),
            "det_L2_mean": round(float(np.mean(r2s)), 5),
            "det_L2_min": round(float(np.min(r2s)), 5),
            "det_L2_max": round(float(np.max(r2s)), 5),
            "det_L3_mean": round(float(np.mean(r3s)), 5),
            "ratio_det_over_fault_L2": round(float(np.mean(r2s) / hp["r_lag2"]), 3),
        }
    return {"distance": 5, "rounds": 11, "n_shots": n_shots, "n_sites": len(site_chains), "regimes": out}


def run_part_c_renewal_cone_audit(n_trials: int = 600) -> dict[str, Any]:
    """Audit 3-round renewal-cone admissibility across discrete 64-bin MLE trials."""
    true_a = (1.0 / 3.0, 0.0, 2.0 / 3.0, 0.05, 0.10)
    true_b = (1.0 / 3.0, 0.0, 8.0 / 9.0, 0.05, 0.10)
    assert rq.is_renewal_admissible_3round(*true_a[:3]) == (True, True)
    assert rq.is_renewal_admissible_3round(*true_b[:3]) == (True, True)

    rng = np.random.default_rng(202612)
    out: dict[str, Any] = {}
    for lname, theta0, true_sign in (("law_a", true_a, -1), ("law_b", true_b, +1)):
        p_true = rq.exact_64bin_probs(*theta0, all_three_noisy=False)
        rows = []
        for n_sh in (200, 500, 750, 1000, 2000):
            counts_all = rng.multinomial(n_sh, p_true, size=n_trials)
            n_words_ok = n_cone_ok = n_err_box = 0
            for tr_i in range(n_trials):
                fit = rq.fit_64bin_mle(counts_all[tr_i], constrained=True)
                wok, cok = rq.is_renewal_admissible_3round(fit["p"], fit["r1"], fit["r2"])
                n_words_ok += int(wok)
                n_cone_ok += int(cok)
                if fit["G_y"] * true_sign <= 0.0:
                    n_err_box += 1
            rows.append({
                "N": n_sh,
                "n_trials": n_trials,
                "frac_words_nonneg": round(n_words_ok / n_trials, 4),
                "frac_exact_renewal_cone": round(n_cone_ok / n_trials, 4),
                "err_box_pct": round(100.0 * n_err_box / n_trials, 3),
            })
        out[lname] = rows
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="Fast smoke test (~3s)")
    parser.add_argument("--write-json", action="store_true", help="Overwrite results/exact_bayes_d3_validation.json")
    args = parser.parse_args()

    t_start = time.time()
    part_a = run_part_a_exact_bayes(quick=args.quick)
    part_b = run_part_b_detector_vs_fault_l2(n_shots=512 if args.quick else 8192)
    part_c = run_part_c_renewal_cone_audit(n_trials=20 if args.quick else 600)
    payload = {
        "part_a_exact_bayes_d3": part_a,
        "part_b_detector_vs_fault_l2": part_b,
        "part_c_renewal_cone_mle_audit": part_c,
        "total_elapsed_s": round(time.time() - t_start, 2),
    }
    if args.write_json and not args.quick:
        OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {OUT_JSON}")
    print(f"Experiment 04 completed in {payload['total_elapsed_s']:.1f}s")


if __name__ == "__main__":
    main()
