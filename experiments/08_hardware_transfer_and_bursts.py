#!/usr/bin/env python3
"""Experiment 08: Experimental superconducting hardware evaluation across 1.57B+
held-out detector decisions (Google Quantum AI Willow 2024 d=29 repetition code,
2024 d=5/7 surface codes, and 2026 RL surface codes), stratified block-bootstrap
subgroup and block-length sensitivity analyses (Supplementary Fig. S8e and
Tables S15-S18), matched 2x2 factorial (static BP hyperedges vs. sequential rate
tracking using preceding records in file order), and phenomenologically
hardware-informed Markov-modulated burst simulations (d = 5..11).

Uses ``renewal_qec.hardware``, ``renewal_qec.stats``, ``renewal_qec.models``,
and ``renewal_qec.fast_exchange``.

Pass ``--summarize-only`` to verify all cached hardware error vectors and burst
batches directly without downloading multi-GB raw Zenodo binaries.
"""

from __future__ import annotations

import argparse
import json
import math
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

    burst_root, tag, d, r_lag2, p_mean, lam, ci, n_shots, seed = job
    out_p = Path(burst_root) / tag / f"c{ci:02d}.npz"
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


def _paired_ci_pp(e_a: np.ndarray, e_b: np.ndarray) -> dict[str, float | int]:
    r = int((e_a & ~e_b).sum())
    s = int((~e_a & e_b).sum())
    n = len(e_a)
    dm = 100.0 * (r - s) / float(n)
    se = 100.0 * math.sqrt(max(r + s - (r - s) ** 2 / float(n), 0.0)) / float(n)
    return {
        "delta_pp": round(dm, 3),
        "ci95_lo_pp": round(dm - 1.96 * se, 3),
        "ci95_hi_pp": round(dm + 1.96 * se, 3),
        "rescued": r,
        "spoiled": s,
    }


def summarize_hardware_and_bursts(
    n_boot: int = 10000,
    data_dir: Path | None = None,
    block_sizes_hw: tuple[int, ...] = (250, 500, 1000, 2500),
    block_sizes_fac: tuple[int, ...] = (256, 512, 1024),
) -> dict:
    """Reproduce all hardware subgroup analyses, block-length sensitivities, 2x2 factorial, and bursts."""
    hw_rep_dir = (data_dir / "hardware_replay") if data_dir else HW_REP_DIR
    hw_joint_dir = (data_dir / "hardware_joint_temporal") if data_dir else HW_JOINT_DIR
    burst_cache = (data_dir / "hw_informed_burst") if data_dir else BURST_CACHE

    # 1. Distance-29 repetition-code transfer archive
    rep_sum = rq.summarize_hardware_archive(hw_rep_dir)
    assert abs(rep_sum["static_logloss"] - 0.196280) < 1e-6
    assert rep_sum["subcode_d5"]["static_errors"] == 1671
    assert rep_sum["subcode_d5"]["age_errors"] == 1674

    # 2. Stratified block-bootstrap across 2024 Willow subgroups and block lengths
    keys_12 = sorted(p.stem[2:] for p in hw_joint_dir.glob("A_*.json"))
    data_a = {k: np.load(hw_joint_dir / f"A_{k}_errs.npz") for k in keys_12}
    subgroups_2024 = [
        ("all_12_300k", keys_12),
        ("d5_8_200k", [k for k in keys_12 if k.startswith("d5_")]),
        ("d7_4_100k", [k for k in keys_12 if k.startswith("d7_")]),
        ("Z_basis_150k", [k for k in keys_12 if "_Z_" in k]),
        ("X_basis_150k", [k for k in keys_12 if "_X_" in k]),
    ]
    boot_2024: dict[str, dict] = {}
    for gname, ks in subgroups_2024:
        boot_2024[gname] = {}
        for an, fk in (
            ("lag23_corr", "e_lag_c"),
            ("tls_shrunk_corr", "e_sh_c"),
            ("tls_unshrunk_corr", "e_un_c"),
        ):
            pairs = [(data_a[k]["e_cor"].astype(bool), data_a[k][fk].astype(bool)) for k in ks]
            for bi, bsz in enumerate(block_sizes_hw):
                seed = 11 if bsz == 500 else (12 if bsz == 1000 else 100 + bi)
                boot_2024[gname][f"{an}_b{bsz}"] = rq.stratified_block_bootstrap(
                    pairs, block_size=bsz, n_boot=n_boot, seed=seed
                )

    # 3. 2026 RL Willow subgroups (all_4, trad_2, rl_2) across priors, shrinkage, and block lengths
    keys_2026 = sorted(p.stem[2:] for p in hw_joint_dir.glob("B_*.json"))
    subgroups_2026 = [
        ("all_4_200k", keys_2026),
        ("trad_2_100k", [k for k in keys_2026 if k.startswith("trad_")]),
        ("rl_2_100k", [k for k in keys_2026 if k.startswith("rl_")]),
    ]
    boot_2026: dict[str, dict] = {}
    for gname, ks in subgroups_2026:
        boot_2026[gname] = {}
        for pname in ("si1000", "freq_cal"):
            for an, fk in (("tls_shrunk", "e_sh"), ("tls_unshrunk", "e_un")):
                pairs = [
                    (
                        np.load(hw_joint_dir / f"B_{k}_{pname}_errs.npz")["e_cor"].astype(bool),
                        np.load(hw_joint_dir / f"B_{k}_{pname}_errs.npz")[fk].astype(bool),
                    )
                    for k in ks
                ]
                for bi, bsz in enumerate(block_sizes_hw):
                    seed = 21 if bsz == 500 else (22 if bsz == 1000 else 200 + bi)
                    boot_2026[gname][f"{pname}_{an}_b{bsz}"] = rq.stratified_block_bootstrap(
                        pairs, block_size=bsz, n_boot=n_boot, seed=seed
                    )

    # 4. Matched 2x2 factorial on identical 32,768 shots (4 core 2024 Willow memories)
    core_4 = ["d5_at_q6_5_Z_r50", "d5_at_q6_5_X_r50", "d7_at_q6_7_Z_r70", "d7_at_q6_7_X_r70"]
    pairs_ab, pairs_ac, pairs_cd, pairs_bd, pairs_ad, pairs_pub_c, pairs_pub_d = [], [], [], [], [], [], []
    a_all, b_all, c_all, d_all, h_all, p_all = [], [], [], [], [], []
    per_memory_fac: dict[str, dict] = {}
    for k in core_4:
        ea = data_a[k]["e_cor"][:8192].astype(bool)
        eb = data_a[k]["e_sh_c"][:8192].astype(bool)
        ep = data_a[k]["e_pub"][:8192].astype(bool)
        cfs = [np.load(hw_joint_dir / f"C_{k}_c{ci:02d}.npz") for ci in range(16)]
        ec = np.concatenate([f["e_bm_stat"].astype(bool) for f in cfs])
        ed = np.concatenate([f["e_bm_tls"].astype(bool) for f in cfs])
        eh = np.concatenate([f["e_hmm"].astype(bool) for f in cfs])
        a_all.append(ea); b_all.append(eb); c_all.append(ec); d_all.append(ed); h_all.append(eh); p_all.append(ep)
        pairs_ab.append((ea, eb)); pairs_ac.append((ea, ec)); pairs_cd.append((ec, ed))
        pairs_bd.append((eb, ed)); pairs_ad.append((ea, ed))
        pairs_pub_c.append((ep, ec)); pairs_pub_d.append((ep, ed))
        per_memory_fac[k] = {
            "A_pm_static_pct": 100.0 * float(ea.mean()),
            "B_pm_tls_pct": 100.0 * float(eb.mean()),
            "C_bm_static_pct": 100.0 * float(ec.mean()),
            "D_bm_tls_pct": 100.0 * float(ed.mean()),
            "within_shot_hmm_bm_pct": 100.0 * float(eh.mean()),
            "pub_corr_rl_pct": 100.0 * float(ep.mean()),
            "A_minus_B": rq.stratified_block_bootstrap([(ea, eb)], block_size=512, n_boot=n_boot, seed=31),
            "A_minus_C": rq.stratified_block_bootstrap([(ea, ec)], block_size=512, n_boot=n_boot, seed=32),
            "C_minus_D": rq.stratified_block_bootstrap([(ec, ed)], block_size=512, n_boot=n_boot, seed=33),
            "A_minus_D": rq.stratified_block_bootstrap([(ea, ed)], block_size=512, n_boot=n_boot, seed=34),
        }

    fac_by_block: dict[str, dict] = {}
    for bi, bsz in enumerate(block_sizes_fac):
        off = 0 if bsz == 512 else 300 + 20 * bi
        fac_by_block[f"b{bsz}"] = {
            "A_minus_B_tls_in_pm": rq.stratified_block_bootstrap(pairs_ab, block_size=bsz, n_boot=n_boot, seed=41 + off),
            "A_minus_C_hyperedge_bp": rq.stratified_block_bootstrap(pairs_ac, block_size=bsz, n_boot=n_boot, seed=42 + off),
            "C_minus_D_tls_in_bm": rq.stratified_block_bootstrap(pairs_cd, block_size=bsz, n_boot=n_boot, seed=43 + off),
            "B_minus_D_bp_with_tls": rq.stratified_block_bootstrap(pairs_bd, block_size=bsz, n_boot=n_boot, seed=44 + off),
            "A_minus_D_combined": rq.stratified_block_bootstrap(pairs_ad, block_size=bsz, n_boot=n_boot, seed=45 + off),
            "pub_minus_C_bm_static": rq.stratified_block_bootstrap(pairs_pub_c, block_size=bsz, n_boot=n_boot, seed=46 + off),
            "pub_minus_D_bm_tls": rq.stratified_block_bootstrap(pairs_pub_d, block_size=bsz, n_boot=n_boot, seed=47 + off),
        }
    factorial = {
        "n_shots_per_memory": 8192,
        "n_shots_total": 32768,
        "pooled_rates_pct": {
            "A_pm_static": 100.0 * float(np.concatenate(a_all).mean()),
            "B_pm_tls": 100.0 * float(np.concatenate(b_all).mean()),
            "C_bm_static": 100.0 * float(np.concatenate(c_all).mean()),
            "D_bm_tls": 100.0 * float(np.concatenate(d_all).mean()),
            "within_shot_hmm_bm": 100.0 * float(np.concatenate(h_all).mean()),
            "pub_corr_rl": 100.0 * float(np.concatenate(p_all).mean()),
        },
        "per_memory": per_memory_fac,
        "pooled_contrasts_by_block": fac_by_block,
        # Convenience alias matching primary b=512 Table S18 reporting
        "pooled_contrasts_b512": fac_by_block["b512"],
    }

    # 5. Hardware-informed Markov-modulated burst sweep across ALL distances d = 5, 7, 9, 11
    burst_sweep: dict[str, dict] = {}
    for rk, r2 in BURST_REGIMES:
        by_d: dict[str, dict] = {}
        for d in (5, 7, 9, 11):
            fs = sorted((burst_cache / f"{rk}_d{d:02d}").glob("c*.npz"))
            if not fs:
                continue
            e0 = np.concatenate([np.load(f)["e0"].astype(bool) for f in fs])
            e1 = np.concatenate([np.load(f)["e1"].astype(bool) for f in fs])
            e2 = np.concatenate([np.load(f)["e2"].astype(bool) for f in fs])
            ef = np.concatenate([np.load(f)["ef"].astype(bool) for f in fs])
            by_d[str(d)] = {
                "n_shots": int(len(e1)),
                "independent_pct": round(100.0 * float(e0.mean()), 3),
                "markov_1_pct": round(100.0 * float(e1.mean()), 3),
                "markov_2_pct": round(100.0 * float(e2.mean()), 3),
                "full_pct": round(100.0 * float(ef.mean()), 3),
                "m1_minus_full": _paired_ci_pp(e1, ef),
            }
        burst_sweep[rk] = {"fault_L2": r2, "by_distance": by_d}

    return {
        "repetition_d29": rep_sum,
        "willow_2024_subgroups": boot_2024,
        "willow_2026_subgroups": boot_2026,
        "factorial_2x2_32k": factorial,
        "burst_sweep": burst_sweep,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summarize-only", action="store_true", help="Re-verify cached hardware & burst outputs")
    parser.add_argument("--quick", action="store_true", help="Use 1,000 block-bootstrap resamples across b in {500, 1000}")
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    parser.add_argument("--data-dir", type=Path, default=None, help="Override data/ directory")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    burst_cache = (args.data_dir / "hw_informed_burst") if args.data_dir else BURST_CACHE
    t0 = time.time()
    if not args.summarize_only:
        jobs = []
        for ri, (rk, r2) in enumerate(BURST_REGIMES):
            for d in (5, 7, 9, 11):
                csz = 256 if d >= 11 else 512
                for ci in range(1024 // csz):
                    jobs.append((str(burst_cache), f"{rk}_d{d:02d}", d, r2, 0.045, 0.72, ci, csz, 8800000 + ri * 10000 + d * 100 + ci * 19))
        ctx = multiprocessing.get_context("spawn")
        with ctx.Pool(args.workers) as pool:
            for _ in pool.imap_unordered(_run_burst_chunk, jobs, chunksize=1):
                pass

    res = summarize_hardware_and_bursts(
        n_boot=1000 if args.quick else 10000,
        data_dir=args.data_dir,
        block_sizes_hw=(500, 1000) if args.quick else (250, 500, 1000, 2500),
        block_sizes_fac=(512,) if args.quick else (256, 512, 1024),
    )
    print(f"Experiment 08 — Experimental Hardware Subgroups, Block Sensitivity & Burst Analysis ({time.time() - t0:.1f}s)")
    rep = res["repetition_d29"]
    print(
        f"  d=29 rep code (229M dets): log-loss {rep['static_logloss']:.6f} -> {rep['age_logloss']:.6f} "
        f"({100*rep['logloss_gain']['lag1_share']:.1f}% lag-1); d=5 MWPM {rep['subcode_d5']['static_errors']} vs {rep['subcode_d5']['age_errors']}"
    )
    for gname in ("all_12_300k", "d7_4_100k", "Z_basis_150k"):
        b500 = res["willow_2024_subgroups"][gname]["tls_shrunk_corr_b500"]
        b1000 = res["willow_2024_subgroups"][gname]["tls_shrunk_corr_b1000"]
        print(
            f"  2024 {gname:13s} (TLS shr.): {b500['delta_pp']:+.3f} pp | "
            f"b=500 CI={[round(x, 3) for x in b500['boot_ci95_pp']]} (p={b500['boot_p_two']:.4f}) | "
            f"b=1000 CI={[round(x, 3) for x in b1000['boot_ci95_pp']]} (p={b1000['boot_p_two']:.4f})"
        )
    for gname in ("all_4_200k", "trad_2_100k", "rl_2_100k"):
        b500 = res["willow_2026_subgroups"][gname]["si1000_tls_shrunk_b500"]
        b1000 = res["willow_2026_subgroups"][gname]["si1000_tls_shrunk_b1000"]
        print(
            f"  2026 {gname:13s} (SI1000 shr.): {b500['delta_pp']:+.3f} pp | "
            f"b=500 CI={[round(x, 3) for x in b500['boot_ci95_pp']]} (p={b500['boot_p_two']:.4f}) | "
            f"b=1000 CI={[round(x, 3) for x in b1000['boot_ci95_pp']]} (p={b1000['boot_p_two']:.4f})"
        )
    fac = res["factorial_2x2_32k"]["pooled_contrasts_b512"]
    print(
        f"  2x2 Factorial (32,768 shots, b=512): BP hyperedge={fac['A_minus_C_hyperedge_bp']['delta_pp']:+.3f} pp, "
        f"TLS in BM={fac['C_minus_D_tls_in_bm']['delta_pp']:+.3f} pp"
    )
    print(
        "  Hardware-informed burst d=11 (M1 - Full pp):",
        {k: v["by_distance"]["11"]["m1_minus_full"]["delta_pp"] for k, v in res["burst_sweep"].items() if "11" in v["by_distance"]},
    )
    if args.out:
        args.out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {args.out}")


if __name__ == "__main__":
    main()
