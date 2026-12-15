#!/usr/bin/env python3
"""Experiment 22: Spatial-correlation mechanism transition (suppression vs. emergence).

Systematically varies the linear-rate correlated pair-fault amplitude ``p_pair = lam * p``
on the three-qubit repetition code ``[[3,1,3]]`` and rotated distance-3 surface code
``[[9,1,3]]`` (both distance-reducing parallel pairs with ``d_eff = 2`` and
distance-preserving perpendicular pairs with ``d_eff = 3`` as a geometric control).

Separately measures and decomposes:
  1. Global randomized minimax absolute and relative excess risk.
  2. Contribution of the original ``O(p^2)`` temporal witness records (those reversing at ``lam = 0``),
     both as standalone minimax risk and as exact additive share under the global minimax decoder.
  3. Contribution of newly emerging reversing syndrome records (``Y_rev(lam) \\ Y_orig``),
     including the order-``Theta(p)`` single-increment boundary records of Proposition S4(iii).
  4. Exact asymptotic scaling exponents ``d log(R_A*) / d log(p)`` and ``d log(Delta_abs) / d log(p)``
     across ``p in [1e-2, 1e-5]``, demonstrating the sharp three-regime transition:
       - ``lam = 0``: ``(alpha_Bayes, alpha_minimax) = (2, 2)`` (original witness)
       - ``0 < lam < 1 - v_B``: ``(1, 2)`` (witness suppressed, relative risk ``O(p) -> 0``)
       - ``1 - v_B < lam < 1``: ``(1, 1)`` (new ``Theta(p)`` mechanism emerges, relative risk ``Theta(1)``)
       - ``lam >= 1``: ``(1, 2)`` (super-window collapse, relative risk ``O(p) -> 0``)

Outputs ``results/spatial_mechanism_transition.json``.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import time
from typing import Any, Sequence

import numpy as np

import renewal_qec as rq
from renewal_qec.circuit_exact import exact_minimax_lp, fwht_inplace_generic
from renewal_qec.css import CSSCode
from renewal_qec.noisy_correlated import effective_hyperedge_distance, logical_z_basis

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "spatial_mechanism_transition.json"

LAMBDA_DENSE = [
    0.0, 0.05, 0.10, 0.15, 0.20, 0.24, 0.25, 0.26, 0.30, 0.35, 0.40,
    0.50, 0.60, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 0.99, 1.00, 1.05, 1.20, 1.50,
]
LAMBDA_EXPONENTS = [0.0, 0.10, 0.25, 0.35, 0.50, 0.75, 0.90, 1.00, 1.25]
P_SCALING_GRID = [1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5]
V_B_DEFAULT = 0.75


def _bit_parity_u32(arr: np.ndarray, mask: int) -> np.ndarray:
    x = arr & np.uint32(mask)
    x ^= x >> np.uint32(16)
    x ^= x >> np.uint32(8)
    x ^= x >> np.uint32(4)
    x ^= x >> np.uint32(2)
    x ^= x >> np.uint32(1)
    return (x & np.uint32(1)).astype(np.int32)


def exact_css_cosets_ld(
    hz: np.ndarray,
    lz: np.ndarray,
    K: int,
    p: float,
    v: float,
    q_meas: float = 0.0,
    bg_hyperedges: Sequence[tuple[Sequence[int], float]] = (),
) -> tuple[np.ndarray, np.ndarray]:
    """80-bit ``np.longdouble`` MacWilliams FWHT for cancellation-free low-p accuracy."""
    dt = np.longdouble
    hz_i = np.asarray(hz, dtype=np.int64) % 2
    lz_i = np.asarray(lz, dtype=np.int64).reshape(-1) % 2
    r, n = hz_i.shape
    T = K + 1
    m_bits = r * T
    n_syn = 1 << m_bits
    p_d, v_d = dt(p), dt(v)

    wp = np.zeros(1 << T, dtype=dt)
    wp[0] = dt(1) - dt(T) * p_d + p_d * v_d
    wp[1 << 0] = p_d * (dt(1) - v_d)
    wp[1 << K] = p_d * (dt(1) - v_d)
    for t in range(1, K):
        wp[1 << t] = p_d
    wp[(1 << 0) | (1 << K)] = p_d * v_d
    phat = fwht_inplace_generic(wp.copy())

    idx = np.arange(n_syn, dtype=np.uint32)
    f_sum = np.ones(n_syn, dtype=dt)
    f_diff = np.ones(n_syn, dtype=dt)

    def effect_mask(syn_vec: np.ndarray, start_t: int) -> int:
        mask = 0
        for tau in range(start_t, T):
            for c in range(r):
                if syn_vec[c]:
                    mask |= 1 << (tau * r + c)
        return mask

    full_t_mask = (1 << T) - 1
    for j in range(n):
        sj = hz_i[:, j]
        u0 = np.zeros(n_syn, dtype=np.int32)
        for t in range(T):
            m_jt = effect_mask(sj, t)
            if m_jt:
                u0 |= _bit_parity_u32(idx, m_jt) << t
        f_sum *= phat[u0]
        f_diff *= phat[u0 ^ full_t_mask] if lz_i[j] else phat[u0]

    if q_meas > 0.0:
        fac = dt(1) - dt(2) * dt(q_meas)
        for t in range(K):
            for c in range(r):
                hit = (idx & np.uint32(1 << (t * r + c))) != 0
                f_sum[hit] *= fac
                f_diff[hit] *= fac

    for e_qubits, p_e in bg_hyperedges:
        if p_e <= 0.0:
            continue
        fac = dt(1) - dt(2) * dt(p_e)
        ev = np.zeros(n, dtype=np.int64)
        ev[list(e_qubits)] = 1
        se = (hz_i @ ev) % 2
        le = int((lz_i @ ev) % 2)
        for t in range(T):
            m_et = effect_mask(se, t)
            h0 = _bit_parity_u32(idx, m_et) != 0
            f_sum[h0] *= fac
            h1 = ~h0 if le else h0
            f_diff[h1] *= fac

    P = fwht_inplace_generic(f_sum) / dt(n_syn)
    D = fwht_inplace_generic(f_diff) / dt(n_syn)
    W0 = np.maximum(dt(0), dt(0.5) * (P + D))
    W1 = np.maximum(dt(0), dt(0.5) * (P - D))
    return W0, W1


def decomposed_minimax_metrics(
    w0_a: np.ndarray,
    w1_a: np.ndarray,
    w0_b: np.ndarray,
    w1_b: np.ndarray,
    orig_witness_mask: np.ndarray,
    tie_tol: float = 1e-26,
) -> dict[str, Any]:
    """Compute global minimax excess risk AND separate original-witness vs newly-emerging contributions.

    Returns both:
      - Standalone minimax excess risk restricted solely to ``orig_witness_mask``
        and solely to newly emerging reversing records ``rev & ~orig_witness_mask``
        (normalized by the global Bayes risks ``R_A*, R_B*``).
      - Exact additive decomposition of the global minimax-optimal randomized
        decoder ``delta*`` into ``orig_share`` + ``new_share = global`` (max over A, B
        equals exact global value on BOTH laws because ``delta*`` equalizes A and B).
    """
    dt = np.longdouble
    w0a, w1a = np.asarray(w0_a, dtype=dt), np.asarray(w1_a, dtype=dt)
    w0b, w1b = np.asarray(w0_b, dtype=dt), np.asarray(w1_b, dtype=dt)

    ra_star = np.sum(np.minimum(w0a, w1a))
    rb_star = np.sum(np.minimum(w0b, w1b))
    da = w1a - w0a
    db = w1b - w0b
    tol = dt(tie_tol)
    rev = (da * db < 0) & (np.abs(da) > tol) & (np.abs(db) > tol)
    rev_orig = rev & orig_witness_mask
    rev_new = rev & (~orig_witness_mask)

    def _subset_minimax(mask: np.ndarray, scale_a: np.longdouble, scale_b: np.longdouble) -> float:
        if not np.any(mask) or scale_a <= 0 or scale_b <= 0:
            return 0.0
        a_vec = np.abs(da[mask]) / scale_a
        b_vec = np.abs(db[mask]) / scale_b
        order = np.argsort(a_vec / b_vec)
        a_s, b_s = a_vec[order], b_vec[order]
        zero = np.array([dt(0.0)], dtype=dt)
        cum_a = np.concatenate([zero, np.cumsum(a_s)])
        cum_b_rem = np.sum(b_s) - np.concatenate([zero, np.cumsum(b_s)])
        idx_ge = int(np.searchsorted(cum_a - cum_b_rem, dt(0.0), side="left"))
        if idx_ge == 0:
            return float(max(cum_a[0], cum_b_rem[0]))
        if idx_ge > len(a_s):
            return float(max(cum_a[-1], cum_b_rem[-1]))
        k = idx_ge - 1
        denom = a_s[k] + b_s[k]
        t = min(max((cum_b_rem[k] - cum_a[k]) / denom if denom > 0 else dt(0.0), dt(0.0)), dt(1.0))
        return float(max(dt(0.0), max(cum_a[k] + t * a_s[k], cum_b_rem[k] - t * b_s[k])))

    # Also compute exact global minimax decoder's per-record t_i in [0, 1] for additive decomposition
    glob_rel = _subset_minimax(rev, ra_star, rb_star)
    glob_abs = _subset_minimax(rev, dt(1.0), dt(1.0))
    orig_standalone_rel = _subset_minimax(rev_orig, ra_star, rb_star)
    orig_standalone_abs = _subset_minimax(rev_orig, dt(1.0), dt(1.0))
    new_standalone_rel = _subset_minimax(rev_new, ra_star, rb_star)
    new_standalone_abs = _subset_minimax(rev_new, dt(1.0), dt(1.0))

    # Additive share under the global relative-minimax decoder delta*
    orig_add_a = orig_add_b = new_add_a = new_add_b = 0.0
    if np.any(rev) and ra_star > 0 and rb_star > 0:
        rev_idx = np.flatnonzero(rev)
        a_vec = np.abs(da[rev_idx]) / ra_star
        b_vec = np.abs(db[rev_idx]) / rb_star
        order = np.argsort(a_vec / b_vec)
        a_s, b_s = a_vec[order], b_vec[order]
        is_orig_s = orig_witness_mask[rev_idx[order]]
        zero = np.array([dt(0.0)], dtype=dt)
        cum_a = np.concatenate([zero, np.cumsum(a_s)])
        cum_b_rem = np.sum(b_s) - np.concatenate([zero, np.cumsum(b_s)])
        idx_ge = int(np.searchsorted(cum_a - cum_b_rem, dt(0.0), side="left"))
        t_vec = np.zeros(len(a_s), dtype=dt)
        if idx_ge > 0:
            k = min(idx_ge - 1, len(a_s) - 1)
            t_vec[:k] = dt(1.0)
            denom = a_s[k] + b_s[k]
            t_vec[k] = min(max((cum_b_rem[k] - cum_a[k]) / denom if denom > 0 else dt(0.0), dt(0.0)), dt(1.0))
        orig_add_a = float(np.sum(t_vec[is_orig_s] * a_s[is_orig_s]))
        orig_add_b = float(np.sum((dt(1.0) - t_vec[is_orig_s]) * b_s[is_orig_s]))
        new_add_a = float(np.sum(t_vec[~is_orig_s] * a_s[~is_orig_s]))
        new_add_b = float(np.sum((dt(1.0) - t_vec[~is_orig_s]) * b_s[~is_orig_s]))

    return {
        "bayes_risk_a": float(ra_star),
        "bayes_risk_b": float(rb_star),
        "global_abs_excess": glob_abs,
        "global_rel_excess_pct": 100.0 * glob_rel,
        "orig_witness_standalone_abs": orig_standalone_abs,
        "orig_witness_standalone_rel_pct": 100.0 * orig_standalone_rel,
        "new_records_standalone_abs": new_standalone_abs,
        "new_records_standalone_rel_pct": 100.0 * new_standalone_rel,
        "global_decoder_orig_share_a_pct": 100.0 * orig_add_a,
        "global_decoder_orig_share_b_pct": 100.0 * orig_add_b,
        "global_decoder_new_share_a_pct": 100.0 * new_add_a,
        "global_decoder_new_share_b_pct": 100.0 * new_add_b,
        "n_reversing_total": int(np.sum(rev)),
        "n_reversing_orig": int(np.sum(rev_orig)),
        "n_reversing_new": int(np.sum(rev_new)),
    }


def _fit_log_slope(ps: list[float], ys: list[float]) -> float | None:
    """Fit power-law scaling exponent y ~ C * p^alpha on the low-p tail (p <= 1e-3)."""
    pts = [(p, y) for p, y in zip(ps, ys) if p <= 1e-3 + 1e-12 and y > 1e-22]
    if len(pts) < 2:
        return None
    lx = np.log10([a for a, _ in pts])
    ly = np.log10([b for _, b in pts])
    slope, _ = np.polyfit(lx, ly, 1)
    return float(slope)


def _run_code_family(
    name: str,
    code: CSSCode,
    pairs: list[tuple[int, int]],
    K: int = 2,
    v_b: float = V_B_DEFAULT,
    p_dense: float = 1e-4,
    q_ratio: float = 0.0,
) -> dict[str, Any]:
    hz = code.hz.astype(np.int64) % 2
    lz = logical_z_basis(code)[0]
    d_eff = effective_hyperedge_distance(code, pairs)

    # Identify the exact original lambda=0 reversing witness record mask at p_dense
    w0a_0, w1a_0 = exact_css_cosets_ld(hz, lz, K, p_dense, p_dense, q_meas=q_ratio * p_dense)
    w0b_0, w1b_0 = exact_css_cosets_ld(hz, lz, K, p_dense, v_b, q_meas=q_ratio * p_dense)
    da0 = w1a_0 - w0a_0
    db0 = w1b_0 - w0b_0
    orig_mask = (da0 * db0 < 0) & (np.abs(da0) > np.longdouble(1e-24)) & (np.abs(db0) > np.longdouble(1e-24))
    # Restrict to leading O(p^2) witness records (those whose |da0| >= 0.01 * max(|da0|)) so tiny
    # higher-order O(p^3) reversals don't blur the witness classification!
    max_da0 = float(np.max(np.abs(da0[orig_mask]))) if np.any(orig_mask) else 0.0
    orig_leading_mask = orig_mask & (np.abs(da0) >= np.longdouble(0.01 * max_da0))

    # 1. Dense lambda sweep at p_dense (and p=1e-5 for asymptotic verification)
    dense_rows = []
    for lam in LAMBDA_DENSE:
        bg = [(e, lam * p_dense) for e in pairs] if lam > 0 else []
        w0a, w1a = exact_css_cosets_ld(hz, lz, K, p_dense, p_dense, q_meas=q_ratio * p_dense, bg_hyperedges=bg)
        w0b, w1b = exact_css_cosets_ld(hz, lz, K, p_dense, v_b, q_meas=q_ratio * p_dense, bg_hyperedges=bg)
        dec = decomposed_minimax_metrics(w0a, w1a, w0b, w1b, orig_leading_mask)
        dec["lambda"] = float(lam)
        dec["p"] = float(p_dense)
        dense_rows.append(dec)

    # 2. Power-law scaling exponent sweep across p in [1e-2 .. 1e-5] for representative lambdas
    scaling_rows = []
    for lam in LAMBDA_EXPONENTS:
        pts = []
        for p in P_SCALING_GRID:
            bg = [(e, lam * p) for e in pairs] if lam > 0 else []
            w0a, w1a = exact_css_cosets_ld(hz, lz, K, p, p, q_meas=q_ratio * p, bg_hyperedges=bg)
            w0b, w1b = exact_css_cosets_ld(hz, lz, K, p, v_b, q_meas=q_ratio * p, bg_hyperedges=bg)
            dec = decomposed_minimax_metrics(w0a, w1a, w0b, w1b, orig_leading_mask)
            dec["p"] = float(p)
            pts.append(dec)
        ps = [x["p"] for x in pts]
        exp_ra = _fit_log_slope(ps, [x["bayes_risk_a"] for x in pts])
        exp_rb = _fit_log_slope(ps, [x["bayes_risk_b"] for x in pts])
        exp_glob_abs = _fit_log_slope(ps, [x["global_abs_excess"] for x in pts])
        exp_orig_abs = _fit_log_slope(ps, [x["orig_witness_standalone_abs"] for x in pts])
        exp_new_abs = _fit_log_slope(ps, [x["new_records_standalone_abs"] for x in pts])
        scaling_rows.append(
            {
                "lambda": float(lam),
                "exponent_bayes_a": exp_ra,
                "exponent_bayes_b": exp_rb,
                "exponent_global_abs_minimax": exp_glob_abs,
                "exponent_orig_witness_abs": exp_orig_abs,
                "exponent_new_records_abs": exp_new_abs,
                "rel_pct_at_p1e5": pts[-1]["global_rel_excess_pct"],
                "orig_rel_pct_at_p1e5": pts[-1]["orig_witness_standalone_rel_pct"],
                "new_rel_pct_at_p1e5": pts[-1]["new_records_standalone_rel_pct"],
                "points": pts,
            }
        )

    print(
        f"  [{name:28s}] d_eff={d_eff} n_orig_lead={int(np.sum(orig_leading_mask))} | "
        + " | ".join(
            f"lam={r['lambda']:.2f}:rel={r['rel_pct_at_p1e5']:5.2f}%(aR={r['exponent_bayes_a']:.2f},aM={r['exponent_global_abs_minimax'] or 0:.2f})"
            for r in scaling_rows
            if r["lambda"] in (0.0, 0.10, 0.50, 1.00)
        ),
        flush=True,
    )
    return {
        "name": name,
        "code_name": code.name,
        "n": int(code.n),
        "r_z": int(hz.shape[0]),
        "K": K,
        "v_b": v_b,
        "q_ratio": q_ratio,
        "pairs": [list(e) for e in pairs],
        "d_eff": int(d_eff),
        "n_orig_leading_witness_records": int(np.sum(orig_leading_mask)),
        "dense_lambda_sweep": dense_rows,
        "scaling_exponents": scaling_rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 22: Spatial-Correlation Mechanism Transition ===", flush=True)

    rep3 = rq.repetition_code(3)
    surf9 = rq.rotated_surface_d3_code()

    # Distance-reducing parallel row pairs on rotated surface [[9,1,3]] (d_eff = 2)
    surf9_par_pairs = [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)]
    # Distance-preserving perpendicular column pairs on rotated surface [[9,1,3]] (d_eff = 3)
    surf9_perp_pairs = [(0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)]

    families = {
        "rep3_single_pair": _run_code_family("rep3_single_pair", rep3, [(0, 1)], K=2, q_ratio=0.0),
        "rep3_symmetric_pairs": _run_code_family("rep3_symmetric_pairs", rep3, [(0, 1), (1, 2)], K=2, q_ratio=0.0),
        "rep3_single_pair_q1p": _run_code_family("rep3_single_pair_q1p", rep3, [(0, 1)], K=2, q_ratio=1.0),
        "surf9_parallel_pairs": _run_code_family("surf9_parallel_pairs", surf9, surf9_par_pairs, K=2, q_ratio=0.0),
        "surf9_parallel_pairs_q1p": _run_code_family("surf9_parallel_pairs_q1p", surf9, surf9_par_pairs, K=2, q_ratio=1.0),
        "surf9_perp_pairs_control": _run_code_family("surf9_perp_pairs_control", surf9, surf9_perp_pairs, K=2, q_ratio=0.0),
    }

    payload = {
        "metadata": {
            "script": "experiments/22_spatial_mechanism_transition.py",
            "precision": "80-bit np.longdouble FWHT with closed-form LP minimax decomposition",
            "K": 2,
            "v_b": V_B_DEFAULT,
            "p_dense": 1e-4,
            "p_scaling_grid": P_SCALING_GRID,
            "elapsed_sec": float(time.time() - t0),
        },
        "families": families,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
