#!/usr/bin/env python3
"""Experiment 08: Experimental superconducting hardware evaluation across 1.57B+
held-out detector decisions (Google Quantum AI Willow 2024 d=29 repetition code,
2024 d=5/7 surface codes, and 2026 RL surface codes), stratified block-bootstrap
inference, matched 2x2 factorial (BP hyperedges vs. causal TLS tracking), and
phenomenologically hardware-informed Markov-modulated burst simulations.

Uses ``renewal_qec.hardware``, ``renewal_qec.stats``, ``renewal_qec.models``,
and ``renewal_qec.fast_exchange``.

Pass ``--summarize-only`` to verify all cached hardware error vectors and burst
batches directly without downloading multi-GB raw Zenodo binaries.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
import os
from pathlib import Path
import time

for _ev in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_ev, "1")

import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
HW_REP_DIR = ROOT / "data" / "hardware_replay"
HW_JOINT_DIR = ROOT / "data" / "hardware_joint_temporal"
BURST_CACHE = ROOT / "data" / "hw_informed_burst"

BURST_REGIMES = [
    ("willow_mean_L2_004", 0.004),
    ("willow_max_L2_021", 0.021),
    ("elevated_L2_060", 0.060),
    ("strong_L2_120", 0.120),
    ("severe_L2_200", 0.200),
]


def make_burst_edge_hmm(
    p_mean: float = 0.045, r_lag2: float = 0.021, lam: float = 0.72, p_burst: float = 0.35
) -> tuple[rq.EdgeHMM, dict]:
    """2-state Markov-modulated binary fault process matching rate p_mean, lag-2 r_lag2, decay lam."""
    var_y = p_mean * (1.0 - p_mean)
    v_state = (r_lag2 * var_y) / (lam * lam)
    p1_min = p_mean + v_state / (0.95 * p_mean)
    p1 = max(p_burst, min(p1_min + 0.02, 0.495))
    if p1 <= p1_min:
        p1 = min(0.499, p1_min + 1e-4)
    d1 = p1 - p_mean
    d0 = v_state / d1
    p0 = p_mean - d0
    pi1 = d0 / (d0 + d1)
    a01, a10 = pi1 * (1.0 - lam), (1.0 - pi1) * (1.0 - lam)
    tr = np.array([[1.0 - a01, a01], [a10, 1.0 - a10]], dtype=float)
    em0 = np.array([1.0 - p0, 1.0 - p1], dtype=float)
    em1 = np.array([p0, p1], dtype=float)
    d_mat = np.stack([em0[:, None] * tr, em1[:, None] * tr], axis=0)
    hmm = rq.EdgeHMM(d_mat, rq.stationary_distribution(d_mat.sum(axis=0)))
    return hmm, {"p_mean": p_mean, "r_lag2": r_lag2, "lam": lam, "p0": float(p0), "p1": float(p1), "pi1": float(pi1)}


def _run_burst_chunk(job: tuple) -> str:
    from renewal_qec.fast_exchange import FastExchange, RotatedMemoryCircuit, stationary_coupled_block

    tag, d, r_lag2, p_mean, lam, ci, n_shots, seed = job
    out_p = BURST_CACHE / tag / f"c{ci:02d}.npz"
    if out_p.exists():
        return f"skip {tag}/c{ci:02d}"
    loc, _ = make_burst_edge_hmm(p_mean=p_mean, r_lag2=r_lag2, lam=lam)
    lf = {1: stationary_coupled_block(loc, 1, 0.0)}
    l0 = {1: rq.markov_surrogate(lf[1], 0)}
    l1 = {1: rq.markov_surrogate(lf[1], 1)}
    l2 = {1: rq.markov_surrogate(lf[1], 2)}
    circ = RotatedMemoryCircuit(d, max(d, 7), 0.002, "z")
    blks = circ.horizontal_blocks(False)
    det, obs = circ.sample(blks, lf, n_shots, seed=seed)
    d0 = FastExchange(circ, blks, l0, iterations=20, always_pass2=True, msg_damping=0.8)
    p1 = d0.pass1_batch(det)
    e0 = (d0.decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
    e1 = (FastExchange(circ, blks, l1, iterations=20, always_pass2=True, msg_damping=0.8).decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
    e2 = (FastExchange(circ, blks, l2, iterations=20, always_pass2=True, msg_damping=0.8).decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
    ef = (FastExchange(circ, blks, lf, iterations=20, always_pass2=True, msg_damping=0.8).decode_batch(det, pass1_cache=p1) != obs).astype(np.uint8)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_p.with_suffix(".tmp.npz")
    np.savez_compressed(tmp, e0=e0, e1=e1, e2=e2, ef=ef)
    tmp.replace(out_p)
    return f"done {tag}/c{ci:02d}"


def summarize_hardware_and_bursts(n_boot: int = 10000) -> dict:
    # 1. Distance-29 repetition-code transfer archive
    rep_sum = rq.summarize_hardware_archive(HW_REP_DIR)
    assert abs(rep_sum["static_logloss"] - 0.196280) < 1e-6
    assert rep_sum["subcode_d5"]["static_errors"] == 1671
    assert rep_sum["subcode_d5"]["age_errors"] == 1674

    # 2. Stratified block-bootstrap across 2024 Willow (12 memories, 300k held-out shots)
    keys_12 = sorted(p.stem[2:] for p in HW_JOINT_DIR.glob("A_*.json"))
    data_a = {k: np.load(HW_JOINT_DIR / f"A_{k}_errs.npz") for k in keys_12}
    boot_2024 = {
        "lag23_corr": rq.stratified_block_bootstrap(
            [(data_a[k]["e_cor"].astype(bool), data_a[k]["e_lag_c"].astype(bool)) for k in keys_12],
            block_size=500, n_boot=n_boot, seed=11,
        ),
        "tls_shrunk_corr": rq.stratified_block_bootstrap(
            [(data_a[k]["e_cor"].astype(bool), data_a[k]["e_sh_c"].astype(bool)) for k in keys_12],
            block_size=500, n_boot=n_boot, seed=11,
        ),
        "tls_unshrunk_corr": rq.stratified_block_bootstrap(
            [(data_a[k]["e_cor"].astype(bool), data_a[k]["e_un_c"].astype(bool)) for k in keys_12],
            block_size=500, n_boot=n_boot, seed=11,
        ),
    }

    # 3. 2026 RL Willow (4 d=7 memories, 200k held-out shots)
    keys_2026 = sorted(p.stem[2:] for p in HW_JOINT_DIR.glob("B_*.json"))
    boot_2026 = {}
    for pname in ("si1000", "freq_cal"):
        pairs = [
            (
                np.load(HW_JOINT_DIR / f"B_{k}_{pname}_errs.npz")["e_cor"].astype(bool),
                np.load(HW_JOINT_DIR / f"B_{k}_{pname}_errs.npz")["e_un"].astype(bool),
            )
            for k in keys_2026
        ]
        boot_2026[f"{pname}_tls_unshrunk"] = rq.stratified_block_bootstrap(
            pairs, block_size=500, n_boot=n_boot, seed=21
        )

    # 4. Matched 2x2 factorial on identical 32,768 shots (4 core 2024 Willow memories)
    core_4 = ["d5_at_q6_5_Z_r50", "d5_at_q6_5_X_r50", "d7_at_q6_7_Z_r70", "d7_at_q6_7_X_r70"]
    pairs_ab, pairs_ac, pairs_cd, pairs_ad = [], [], [], []
    for k in core_4:
        ea = data_a[k]["e_cor"][:8192].astype(bool)
        eb = data_a[k]["e_sh_c"][:8192].astype(bool)
        cfs = [np.load(HW_JOINT_DIR / f"C_{k}_c{ci:02d}.npz") for ci in range(16)]
        ec = np.concatenate([f["e_bm_stat"].astype(bool) for f in cfs])
        ed = np.concatenate([f["e_bm_tls"].astype(bool) for f in cfs])
        pairs_ab.append((ea, eb))
        pairs_ac.append((ea, ec))
        pairs_cd.append((ec, ed))
        pairs_ad.append((ea, ed))
    factorial = {
        "A_minus_B_tls_in_pm": rq.stratified_block_bootstrap(pairs_ab, block_size=512, n_boot=n_boot, seed=41),
        "A_minus_C_hyperedge_bp": rq.stratified_block_bootstrap(pairs_ac, block_size=512, n_boot=n_boot, seed=42),
        "C_minus_D_tls_in_bm": rq.stratified_block_bootstrap(pairs_cd, block_size=512, n_boot=n_boot, seed=43),
        "A_minus_D_combined": rq.stratified_block_bootstrap(pairs_ad, block_size=512, n_boot=n_boot, seed=45),
    }

    # 5. Hardware-informed Markov-modulated burst sweep (d=11 summary)
    burst_d11 = {}
    for rk, r2 in BURST_REGIMES:
        fs = sorted((BURST_CACHE / f"{rk}_d11").glob("c*.npz"))
        e1 = np.concatenate([np.load(f)["e1"].astype(bool) for f in fs])
        ef = np.concatenate([np.load(f)["ef"].astype(bool) for f in fs])
        n = len(e1)
        r_1f, s_1f = int((e1 & ~ef).sum()), int((~e1 & ef).sum())
        burst_d11[rk] = {
            "fault_L2": r2,
            "m1_pct": round(100.0 * float(e1.mean()), 2),
            "full_pct": round(100.0 * float(ef.mean()), 2),
            "m1_minus_full_pp": round(100.0 * (r_1f - s_1f) / n, 2),
        }

    return {
        "repetition_d29": rep_sum,
        "willow_2024_300k": boot_2024,
        "willow_2026_200k": boot_2026,
        "factorial_2x2_32k": factorial,
        "burst_sweep_d11": burst_d11,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summarize-only", action="store_true", help="Re-verify cached hardware & burst outputs")
    parser.add_argument("--quick", action="store_true", help="Use 1,000 block-bootstrap resamples")
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    args = parser.parse_args()

    t0 = time.time()
    if not args.summarize_only:
        jobs = []
        for ri, (rk, r2) in enumerate(BURST_REGIMES):
            for d in (5, 7, 9, 11):
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((f"{rk}_d{d:02d}", d, r2, 0.045, 0.72, ci, csz, 8800000 + ri * 10000 + d * 100 + ci * 19))
        ctx = multiprocessing.get_context("spawn")
        with ctx.Pool(args.workers) as pool:
            for _ in pool.imap_unordered(_run_burst_chunk, jobs, chunksize=1):
                pass

    res = summarize_hardware_and_bursts(n_boot=1000 if args.quick else 10000)
    print(f"Experiment 08 — Experimental Hardware & Burst Analysis ({time.time() - t0:.1f}s)")
    rep = res["repetition_d29"]
    print(
        f"  d=29 rep code (229M dets): log-loss {rep['static_logloss']:.6f} -> {rep['age_logloss']:.6f} "
        f"({100*rep['logloss_gain']['lag1_share']:.1f}% lag-1); d=5 MWPM {rep['subcode_d5']['static_errors']} vs {rep['subcode_d5']['age_errors']}"
    )
    b24 = res["willow_2024_300k"]["tls_shrunk_corr"]
    b26 = res["willow_2026_200k"]["si1000_tls_unshrunk"]
    fac = res["factorial_2x2_32k"]
    print(f"  2024 Willow 300k (TLS shrunk): {b24['delta_pp']:+.3f} pp CI95={[round(x, 3) for x in b24['boot_ci95_pp']]}")
    print(f"  2026 Willow 200k (SI1000 TLS): {b26['delta_pp']:+.3f} pp CI95={[round(x, 3) for x in b26['boot_ci95_pp']]}")
    print(
        f"  2x2 Factorial (32,768 shots): BP hyperedge={fac['A_minus_C_hyperedge_bp']['delta_pp']:+.3f} pp, "
        f"TLS in BM={fac['C_minus_D_tls_in_bm']['delta_pp']:+.3f} pp"
    )
    print("  Hardware-informed burst d=11 (M1 - Full pp):", {k: v["m1_minus_full_pp"] for k, v in res["burst_sweep_d11"].items()})


if __name__ == "__main__":
    main()
