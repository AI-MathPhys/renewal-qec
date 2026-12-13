"""Experiment 19: Conditional, Cross-Device, Phase-Conditioned, and Capacity-Matched HMM Analysis.

Re-analyzes the 46 cross-hardware conditions from Experiment 14 (without collecting
new hardware datasets) to address four critical validity questions:

1. Within-vendor, within-processor, and within-circuit-family predictive performance
   (testing whether pooled correlations reflect between-vendor clustering).
2. Leave-One-Processor-Out (LOPO, 8 device groups) and Leave-One-Circuit-Family-Out
   (LOCFO, 5 architecture families) out-of-group transfer.
3. Incremental predictive value (nested OLS Delta-R^2, partial F-test, partial
   Spearman rho) beyond experimental covariates (distance, rounds, baseline error,
   dynamic periodicity, reset status, calibrated prior) and beyond lag-2 autocorr.
4. Phase-conditioned (t mod 2, t mod 4) analysis of Google 2025 dynamic surface-code
   circuits (walking, hexagonal, iSWAP) to separate alternating gate-schedule
   periodicity and already-modeled DEM correlations from unmodeled fault memory.
5. Capacity-matched K-state Baum-Welch EM HMM (K=2, 4, 8) and phase-conditioned
   Markov forecasting comparison against elapsed-age renewal forecasting on an
   8-condition multi-vendor subset (strictly out-of-sample held-out log-loss).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import time
from typing import Any

import numpy as np
from scipy import stats
import stim

ROOT = Path(__file__).resolve().parents[1]
RAW_EXT = ROOT / "data" / "raw_external"
RAW_GOOGLE = Path("/usr/local/google/home/apelissier/renewal-quantum-error/data/raw")
IN_XHW = ROOT / "results" / "cross_hardware_validation.json"
OUT_JSON = ROOT / "results" / "conditional_hardware_prediction.json"

INDICATORS = [
    "lag2_autocorr",
    "integrated_autocorr",
    "predictive_logloss_gain",
    "estimated_logical_regret_pp",
    "adaptive_acquisition_utility",
]


def _load_b8(path: Path, n_shots: int, n_bits: int) -> np.ndarray:
    n_bytes = (n_bits + 7) // 8
    raw = np.fromfile(path, dtype=np.uint8, count=n_shots * n_bytes).reshape(n_shots, n_bytes)
    return np.unpackbits(raw, axis=1, bitorder="little")[:, :n_bits].astype(np.bool_)


def _safe_spearman(x: np.ndarray, y: np.ndarray) -> tuple[float | None, float | None]:
    if len(x) < 3 or np.std(x) < 1e-12 or np.std(y) < 1e-12:
        return None, None
    r, p = stats.spearmanr(x, y)
    if np.isnan(r):
        return None, None
    return float(r), float(p)


def _safe_pearson(x: np.ndarray, y: np.ndarray) -> tuple[float | None, float | None]:
    if len(x) < 3 or np.std(x) < 1e-12 or np.std(y) < 1e-12:
        return None, None
    r, p = stats.pearsonr(x, y)
    if np.isnan(r):
        return None, None
    return float(r), float(p)


def _extract_target_gains(cond: dict[str, Any]) -> tuple[float, float]:
    """Return (prespecified_lag2_gain_pp, headline_best_ext_gain_pp)."""
    c = cond["contrasts"]
    g_lag2 = float(c["order1_vs_order2"]["gain_pp"])
    g_best = float(cond["predictive_indicators"]["actual_heldout_gain_pp"])
    return g_lag2, g_best


def _condition_covariates(cond: dict[str, Any]) -> dict[str, float]:
    sw = cond["memory_order_sweep_pct"]
    base_err = float(sw.get("order_1", sw.get("order_0", 0.0)))
    is_dynamic = 1.0 if cond["architecture"] == "surface_dynamic" else 0.0
    # Resets: Rigetti without_resets has 0.0; Rigetti with_resets, IBM, Google have 1.0
    # (note: IBM and Google circuits include mid-circuit ancilla resets by default)
    has_resets = 0.0 if cond["intervention"] == "without_resets" else 1.0
    # Already-calibrated temporal DEM prior: Google RL/calibrated priors (2024 Willow, 2025 Dynamic)
    # vs uncalibrated/SI1000/Spitz-from-scratch baselines
    has_cal_prior = 1.0 if cond["device"] in ("Willow_2024", "Google_Dynamic") else 0.0
    return {
        "distance": float(cond["distance"]),
        "rounds": float(cond["rounds"]),
        "baseline_err_pct": base_err,
        "log_baseline_err": float(np.log1p(max(base_err, 0.0))),
        "is_dynamic_periodic": is_dynamic,
        "has_resets": has_resets,
        "has_calibrated_prior": has_cal_prior,
    }


# =============================================================================
# Part 1: Within-Stratum, LOPO, LOCFO, and Incremental Predictive Value
# =============================================================================


def _ols_fit_predict(X_tr: np.ndarray, y_tr: np.ndarray, X_te: np.ndarray, ridge: float = 1e-6) -> np.ndarray:
    """Standardized ridge-stabilized OLS with intercept."""
    mu = X_tr.mean(axis=0)
    sd = np.where(X_tr.std(axis=0) > 1e-12, X_tr.std(axis=0), 1.0)
    Z_tr = (X_tr - mu) / sd
    Z_te = (X_te - mu) / sd
    A_tr = np.column_stack([np.ones(len(Z_tr)), Z_tr])
    A_te = np.column_stack([np.ones(len(Z_te)), Z_te])
    pen = np.eye(A_tr.shape[1]) * ridge
    pen[0, 0] = 0.0
    beta = np.linalg.solve(A_tr.T @ A_tr + pen, A_tr.T @ y_tr)
    return A_te @ beta


def _ols_stats(X: np.ndarray, y: np.ndarray) -> dict[str, Any]:
    """Exact OLS fit with intercept returning R^2, RSS, df, coefficients."""
    n = len(y)
    A = np.column_stack([np.ones(n), X])
    beta, _, rank, _ = np.linalg.lstsq(A, y, rcond=None)
    yhat = A @ beta
    resid = y - yhat
    rss = float(np.sum(resid ** 2))
    tss = float(np.sum((y - y.mean()) ** 2))
    r2 = float(1.0 - rss / max(tss, 1e-12))
    return {"beta": beta, "resid": resid, "rss": rss, "r2": r2, "rank": int(rank), "n": n}


def _nested_incremental_test(X_base: np.ndarray, x_add: np.ndarray, y: np.ndarray) -> dict[str, Any]:
    """Exact nested OLS F-test and partial Spearman rho for adding x_add to X_base."""
    base = _ols_stats(X_base, y)
    full = _ols_stats(np.column_stack([X_base, x_add]), y)
    delta_r2 = float(full["r2"] - base["r2"])
    df_num = max(full["rank"] - base["rank"], 1)
    df_den = max(len(y) - full["rank"], 1)
    f_stat = float(((base["rss"] - full["rss"]) / df_num) / max(full["rss"] / df_den, 1e-12))
    f_p = float(stats.f.sf(max(f_stat, 0.0), df_num, df_den))

    # Partial Spearman: residualize both x_add and y on X_base
    rx = _ols_stats(X_base, x_add)["resid"]
    ry = base["resid"]
    prho, pp = _safe_spearman(rx, ry)
    pr_lin, pr_p = _safe_pearson(rx, ry)
    return {
        "base_r2": base["r2"],
        "full_r2": full["r2"],
        "delta_r2": delta_r2,
        "f_stat": f_stat,
        "f_p": f_p,
        "partial_spearman_rho": prho,
        "partial_spearman_p": pp,
        "partial_pearson_r": pr_lin,
        "partial_pearson_p": pr_p,
    }


def _run_conditional_prediction_analysis(conditions: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(conditions)
    y_lag2 = np.array([_extract_target_gains(c)[0] for c in conditions], dtype=float)
    y_best = np.array([_extract_target_gains(c)[1] for c in conditions], dtype=float)
    X_ind = {
        ind: np.array([float(c["predictive_indicators"][ind]) for c in conditions], dtype=float)
        for ind in INDICATORS
    }
    cov_list = [_condition_covariates(c) for c in conditions]
    cov_names = ["distance", "rounds", "log_baseline_err", "is_dynamic_periodic", "has_resets", "has_calibrated_prior"]
    X_cov = np.column_stack([[cv[k] for cv in cov_list] for k in cov_names])

    # 1. Within-vendor, within-device, within-circuit-family correlations
    strata_defs: list[tuple[str, list[int]]] = [
        ("pooled_all_46", list(range(n))),
        ("vendor_IBM", [i for i, c in enumerate(conditions) if c["manufacturer"] == "IBM"]),
        ("vendor_Rigetti", [i for i, c in enumerate(conditions) if c["manufacturer"] == "Rigetti"]),
        ("vendor_Google", [i for i, c in enumerate(conditions) if c["manufacturer"] == "Google"]),
        ("family_repetition_IBM", [i for i, c in enumerate(conditions) if c["architecture"] == "repetition_code"]),
        ("family_stability_Rigetti", [i for i, c in enumerate(conditions) if c["architecture"] == "stability_8q"]),
        ("family_Rigetti_no_reset", [i for i, c in enumerate(conditions) if c["intervention"] == "without_resets"]),
        ("family_Rigetti_with_reset", [i for i, c in enumerate(conditions) if c["intervention"] == "with_resets"]),
        ("family_Google_surface_memory", [i for i, c in enumerate(conditions) if c["architecture"] == "surface_memory"]),
        ("family_Google_surface_dynamic", [i for i, c in enumerate(conditions) if c["architecture"] == "surface_dynamic"]),
        ("family_Google_non_dynamic", [i for i, c in enumerate(conditions) if c["manufacturer"] == "Google" and c["architecture"] != "surface_dynamic"]),
        ("device_ibm_kingston", [i for i, c in enumerate(conditions) if c["device"] == "ibm_kingston"]),
        ("device_ibm_pittsburgh", [i for i, c in enumerate(conditions) if c["device"] == "ibm_pittsburgh"]),
        ("device_ibm_fez", [i for i, c in enumerate(conditions) if c["device"] == "ibm_fez"]),
        ("device_Willow_2024", [i for i, c in enumerate(conditions) if c["device"] == "Willow_2024"]),
        ("device_Willow_2026_Stab", [i for i, c in enumerate(conditions) if c["device"] == "Willow_2026_Stab"]),
    ]

    within_strata: dict[str, Any] = {}
    for sname, idxs in strata_defs:
        idx_arr = np.array(idxs, dtype=int)
        entry: dict[str, Any] = {
            "n": len(idxs),
            "mean_lag2_gain_pp": float(y_lag2[idx_arr].mean()),
            "mean_best_ext_gain_pp": float(y_best[idx_arr].mean()),
            "indicators": {},
        }
        for ind in INDICATORS:
            x = X_ind[ind][idx_arr]
            sr_b, sp_b = _safe_spearman(x, y_best[idx_arr])
            sr_2, sp_2 = _safe_spearman(x, y_lag2[idx_arr])
            pr_b, pp_b = _safe_pearson(x, y_best[idx_arr])
            entry["indicators"][ind] = {
                "spearman_rho_best_ext": sr_b,
                "spearman_p_best_ext": sp_b,
                "spearman_rho_fixed_lag2": sr_2,
                "spearman_p_fixed_lag2": sp_2,
                "pearson_r_best_ext": pr_b,
                "pearson_p_best_ext": pp_b,
            }
        within_strata[sname] = entry

    # Vendor-demeaned pooled correlations (removes between-vendor mean shifts!)
    vendors = [c["manufacturer"] for c in conditions]
    vendor_demeaned: dict[str, Any] = {}
    y_best_dm = y_best.copy()
    y_lag2_dm = y_lag2.copy()
    for v in sorted(set(vendors)):
        mask = np.array([m == v for m in vendors])
        y_best_dm[mask] -= y_best_dm[mask].mean()
        y_lag2_dm[mask] -= y_lag2_dm[mask].mean()
    for ind in INDICATORS:
        x_dm = X_ind[ind].copy()
        for v in sorted(set(vendors)):
            mask = np.array([m == v for m in vendors])
            x_dm[mask] -= x_dm[mask].mean()
        sr_b, sp_b = _safe_spearman(x_dm, y_best_dm)
        sr_2, sp_2 = _safe_spearman(x_dm, y_lag2_dm)
        pr_b, pp_b = _safe_pearson(x_dm, y_best_dm)
        vendor_demeaned[ind] = {
            "spearman_rho_best_ext": sr_b,
            "spearman_p_best_ext": sp_b,
            "spearman_rho_fixed_lag2": sr_2,
            "spearman_p_fixed_lag2": sp_2,
            "pearson_r_best_ext": pr_b,
            "pearson_p_best_ext": pp_b,
        }

    # 2. LOPO (Leave-One-Processor-Out) and LOCFO (Leave-One-Circuit-Family-Out) transfer
    def _group_cv(group_key: str, y_target: np.ndarray) -> dict[str, Any]:
        groups = [str(c[group_key]) for c in conditions]
        uniq_groups = sorted(set(groups))
        out_models: dict[str, Any] = {}

        model_specs: list[tuple[str, np.ndarray]] = [
            ("covariates_only", X_cov),
        ]
        for ind in INDICATORS:
            model_specs.append((f"univariate_{ind}", X_ind[ind][:, None]))
            model_specs.append((f"cov_plus_{ind}", np.column_stack([X_cov, X_ind[ind]])))
        model_specs.append(
            ("cov_plus_r2_and_ll", np.column_stack([X_cov, X_ind["lag2_autocorr"], X_ind["predictive_logloss_gain"]]))
        )

        for mname, X_mat in model_specs:
            preds = np.zeros(n, dtype=float)
            per_grp: dict[str, Any] = {}
            for g in uniq_groups:
                te_mask = np.array([gr == g for gr in groups])
                tr_mask = ~te_mask
                yh = _ols_fit_predict(X_mat[tr_mask], y_target[tr_mask], X_mat[te_mask], ridge=1.0)
                preds[te_mask] = yh
                sr_g, _ = _safe_spearman(yh, y_target[te_mask])
                per_grp[g] = {
                    "n": int(te_mask.sum()),
                    "mae_pp": float(np.mean(np.abs(yh - y_target[te_mask]))),
                    "mean_pred_pp": float(yh.mean()),
                    "mean_true_pp": float(y_target[te_mask].mean()),
                    "spearman_rho": sr_g,
                }
            sr_all, sp_all = _safe_spearman(preds, y_target)
            pr_all, pp_all = _safe_pearson(preds, y_target)
            # Binary classification: gain > 0.10 pp
            y_pos = y_target > 0.10
            p_pos = preds > 0.10
            acc = float(np.mean(y_pos == p_pos))
            # Exact Mann-Whitney AUROC
            pos_s = preds[y_pos]
            neg_s = preds[~y_pos]
            auroc = float(np.mean((pos_s[:, None] > neg_s[None, :]) + 0.5 * (pos_s[:, None] == neg_s[None, :]))) if len(pos_s) and len(neg_s) else None
            out_models[mname] = {
                "oof_spearman_rho": sr_all,
                "oof_spearman_p": sp_all,
                "oof_pearson_r": pr_all,
                "oof_mae_pp": float(np.mean(np.abs(preds - y_target))),
                "oof_rmse_pp": float(np.sqrt(np.mean((preds - y_target) ** 2))),
                "oof_binary_acc_gt_0p1pp": acc,
                "oof_auroc_gt_0p1pp": auroc,
                "per_group": per_grp,
            }
        return {"group_key": group_key, "n_groups": len(uniq_groups), "groups": uniq_groups, "models": out_models}

    lopo_best = _group_cv("device", y_best)
    lopo_lag2 = _group_cv("device", y_lag2)
    locfo_best = _group_cv("architecture", y_best)
    locfo_lag2 = _group_cv("architecture", y_lag2)

    # 3. Incremental predictive value (nested OLS Delta-R^2 & partial Spearman)
    v_ibm = np.array([1.0 if c["manufacturer"] == "IBM" else 0.0 for c in conditions])
    v_rig = np.array([1.0 if c["manufacturer"] == "Rigetti" else 0.0 for c in conditions])
    X_vendor = np.column_stack([v_ibm, v_rig])
    X_cov_plus_r2 = np.column_stack([X_cov, X_ind["lag2_autocorr"]])
    X_vendor_plus_cov = np.column_stack([X_vendor, X_cov])

    # Baseline covariate model interpretation
    cov_fit_best = _ols_stats(X_cov, y_best)
    cov_fit_lag2 = _ols_stats(X_cov, y_lag2)
    cov_coefs_best = {k: float(cov_fit_best["beta"][i + 1]) for i, k in enumerate(cov_names)}
    cov_coefs_lag2 = {k: float(cov_fit_lag2["beta"][i + 1]) for i, k in enumerate(cov_names)}

    inc_beyond_cov: dict[str, Any] = {}
    inc_beyond_cov_and_r2: dict[str, Any] = {}
    inc_beyond_vendor_and_cov: dict[str, Any] = {}
    for ind in INDICATORS:
        inc_beyond_cov[ind] = {
            "target_best_ext": _nested_incremental_test(X_cov, X_ind[ind], y_best),
            "target_fixed_lag2": _nested_incremental_test(X_cov, X_ind[ind], y_lag2),
        }
        inc_beyond_vendor_and_cov[ind] = {
            "target_best_ext": _nested_incremental_test(X_vendor_plus_cov, X_ind[ind], y_best),
            "target_fixed_lag2": _nested_incremental_test(X_vendor_plus_cov, X_ind[ind], y_lag2),
        }
        if ind != "lag2_autocorr":
            inc_beyond_cov_and_r2[ind] = {
                "target_best_ext": _nested_incremental_test(X_cov_plus_r2, X_ind[ind], y_best),
                "target_fixed_lag2": _nested_incremental_test(X_cov_plus_r2, X_ind[ind], y_lag2),
            }

    return {
        "n_conditions": n,
        "within_strata": within_strata,
        "vendor_demeaned_pooled": vendor_demeaned,
        "lopo_device_best_ext": lopo_best,
        "lopo_device_fixed_lag2": lopo_lag2,
        "locfo_family_best_ext": locfo_best,
        "locfo_family_fixed_lag2": locfo_lag2,
        "covariate_baseline": {
            "covariate_names": cov_names,
            "r2_best_ext": cov_fit_best["r2"],
            "r2_fixed_lag2": cov_fit_lag2["r2"],
            "coefs_best_ext": cov_coefs_best,
            "coefs_fixed_lag2": cov_coefs_lag2,
        },
        "incremental_beyond_covariates": inc_beyond_cov,
        "incremental_beyond_covariates_and_r2": inc_beyond_cov_and_r2,
        "incremental_beyond_vendor_and_covariates": inc_beyond_vendor_and_cov,
    }


# =============================================================================
# Part 2: Phase-Conditioned Analysis of Google 2025 Dynamic Surface Codes
# =============================================================================


def _bernoulli_nll(y: np.ndarray, p: np.ndarray) -> float:
    pc = np.clip(p, 1e-6, 1.0 - 1e-6)
    return float(-np.mean(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc)))


def _eval_dynamic_phase_circuit(spec: tuple[str, str, str, int, int]) -> dict[str, Any]:
    cid, ddir_str, dem_sub, max_shots, seed = spec
    ddir = Path(ddir_str)
    circ = stim.Circuit.from_file(str(ddir / "circuit_ideal.stim"))
    obs_raw = np.frombuffer((ddir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
    n_shots = min(max_shots, len(obs_raw))
    n_det = circ.num_detectors
    dets = _load_b8(ddir / "detection_events.b8", n_shots, n_det)
    dem1 = stim.DetectorErrorModel.from_file(str(ddir / dem_sub))
    y_dem_sim, _, _ = dem1.compile_sampler(seed=seed).sample(min(25000, n_shots // 2))

    coords = circ.get_detector_coordinates()
    by_xy: dict[tuple[int, int], dict[int, int]] = {}
    for di in range(n_det):
        x, y, t = coords[di][:3]
        by_xy.setdefault((int(round(x)), int(round(y))), {})[int(round(t))] = di

    n_tr = n_shots // 2
    y_tr, y_te = dets[:n_tr].astype(float), dets[n_tr:].astype(float)
    y_sim = y_dem_sim.astype(float)

    # Compute raw, phase-2-conditioned (within even/odd round parity), phase-2-demeaned,
    # and DEM-residual lag-k correlations across physical rounds k=1..4
    def _lag_corr_profile(arr: np.ndarray, phase_period: int | None = None) -> dict[str, float]:
        # Precompute per-(site, t mod P) means if phase_period is set
        res: dict[str, float] = {}
        for k in (1, 2, 3, 4):
            vals = []
            for xy, tm in by_xy.items():
                if phase_period is None:
                    pairs = [(tm[t], tm[t + k]) for t in tm if (t + k) in tm]
                    if not pairs:
                        continue
                    ia = np.array([a for a, _ in pairs])
                    ib = np.array([b for _, b in pairs])
                    a = arr[:, ia]
                    b = arr[:, ib]
                    ma, mb = float(a.mean()), float(b.mean())
                    cov = float((a * b).mean() - ma * mb)
                    vals.append(cov / np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12)))
                else:
                    # Stratify strictly by starting round phase p = t mod P
                    for ph in range(phase_period):
                        pairs = [(tm[t], tm[t + k]) for t in tm if (t % phase_period == ph) and ((t + k) in tm)]
                        if not pairs:
                            continue
                        ia = np.array([a for a, _ in pairs])
                        ib = np.array([b for _, b in pairs])
                        a = arr[:, ia]
                        b = arr[:, ib]
                        ma, mb = float(a.mean()), float(b.mean())
                        cov = float((a * b).mean() - ma * mb)
                        vals.append(cov / np.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 1e-12)))
            if vals:
                res[str(k)] = float(np.mean(vals))
        return res

    raw_corr = _lag_corr_profile(y_tr, phase_period=None)
    phase2_corr = _lag_corr_profile(y_tr, phase_period=2)
    phase4_corr = _lag_corr_profile(y_tr, phase_period=4)
    dem_raw_corr = _lag_corr_profile(y_sim, phase_period=None)
    dem_phase2_corr = _lag_corr_profile(y_sim, phase_period=2)

    # Also measure temporal periodicity of defect rate across t mod 2 and t mod 4!
    t_vals = np.array([int(round(coords[di][2])) for di in range(n_det)])
    mu_det = y_tr.mean(axis=0)
    even_rate = float(mu_det[t_vals % 2 == 0].mean()) if np.any(t_vals % 2 == 0) else 0.0
    odd_rate = float(mu_det[t_vals % 2 == 1].mean()) if np.any(t_vals % 2 == 1) else 0.0
    phase4_rates = [float(mu_det[t_vals % 4 == p].mean()) if np.any(t_vals % 4 == p) else 0.0 for p in range(4)]

    # Build dense site sequential streams (keeping actual physical timestamp mod 2 & mod 4!)
    max_len = max(len(tm) for tm in by_xy.values())
    sites_full = sorted([xy for xy, tm in by_xy.items() if len(tm) >= max(6, max_len - 2)])
    min_t = min(len(by_xy[s]) for s in sites_full)
    # Extract (N, T_seq, S) and physical timestamps (T_seq, S)
    seq_tr = np.stack(
        [np.stack([y_tr[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_t]], axis=1) for s in sites_full],
        axis=2,
    )
    seq_te = np.stack(
        [np.stack([y_te[:, by_xy[s][t]] for t in sorted(by_xy[s].keys())[:min_t]], axis=1) for s in sites_full],
        axis=2,
    )
    phys_ts = np.stack([np.array(sorted(by_xy[s].keys())[:min_t], dtype=int) for s in sites_full], axis=1)  # (T_seq, S)
    step_dt = int(np.median(np.diff(phys_ts, axis=0)))  # 1 for hex/iswap, 2 for walking!

    # Out-of-sample held-out next-step NLL (evaluated for t >= 2 on seq_te)
    eval_tr = seq_tr[:, 2:, :]
    eval_te = seq_te[:, 2:, :]
    prev1_tr, prev2_tr = seq_tr[:, 1:-1, :], seq_tr[:, :-2, :]
    prev1_te, prev2_te = seq_te[:, 1:-1, :], seq_te[:, :-2, :]
    ph2_grid = np.broadcast_to((phys_ts[2:, :] % 2)[None, :, :], eval_tr.shape)
    ph4_grid = np.broadcast_to((phys_ts[2:, :] % 4)[None, :, :], eval_tr.shape)
    ph2_te = np.broadcast_to((phys_ts[2:, :] % 2)[None, :, :], eval_te.shape)
    ph4_te = np.broadcast_to((phys_ts[2:, :] % 4)[None, :, :], eval_te.shape)

    # 1. Static
    p_stat = float((eval_tr.sum() + 1.0) / (eval_tr.size + 2.0))
    nll_stat = _bernoulli_nll(eval_te, np.full_like(eval_te, p_stat))

    # 2. Phase-2 static & Phase-4 static
    def _cond_table_nll(keys_tr: np.ndarray, keys_te: np.ndarray, n_keys: int) -> float:
        p_tbl = np.zeros(n_keys, dtype=float)
        for k in range(n_keys):
            m = keys_tr == k
            p_tbl[k] = (eval_tr[m].sum() + 1.0) / (m.sum() + 2.0)
        return _bernoulli_nll(eval_te, p_tbl[keys_te])

    nll_ph2_stat = _cond_table_nll(ph2_grid, ph2_te, 2)
    nll_ph4_stat = _cond_table_nll(ph4_grid, ph4_te, 4)
    nll_lag1 = _cond_table_nll(prev1_tr.astype(int), prev1_te.astype(int), 2)
    nll_ph2_lag1 = _cond_table_nll(ph2_grid * 2 + prev1_tr.astype(int), ph2_te * 2 + prev1_te.astype(int), 4)
    nll_lag2 = _cond_table_nll(prev1_tr.astype(int) * 2 + prev2_tr.astype(int), prev1_te.astype(int) * 2 + prev2_te.astype(int), 4)
    nll_ph2_lag2 = _cond_table_nll(
        ph2_grid * 4 + prev1_tr.astype(int) * 2 + prev2_tr.astype(int),
        ph2_te * 4 + prev1_te.astype(int) * 2 + prev2_te.astype(int),
        8,
    )

    # Elapsed-age renewal (global & phase-2 conditioned)
    max_age = min(16, min_t)
    age_tr = np.full(seq_tr.shape, max_age, dtype=int)
    age_te = np.full(seq_te.shape, max_age, dtype=int)
    for t in range(1, min_t):
        age_tr[:, t, :] = np.where(seq_tr[:, t - 1, :] > 0.5, 1, np.minimum(age_tr[:, t - 1, :] + 1, max_age))
        age_te[:, t, :] = np.where(seq_te[:, t - 1, :] > 0.5, 1, np.minimum(age_te[:, t - 1, :] + 1, max_age))
    nll_renewal = _cond_table_nll(age_tr[:, 2:, :] - 1, age_te[:, 2:, :] - 1, max_age)
    nll_ph2_renewal = _cond_table_nll(
        ph2_grid * max_age + (age_tr[:, 2:, :] - 1),
        ph2_te * max_age + (age_te[:, 2:, :] - 1),
        2 * max_age,
    )

    return {
        "condition_id": cid,
        "modal_site_step_dt": step_dt,
        "n_sites_dense": len(sites_full),
        "n_seq_steps": min_t,
        "even_round_defect_rate": even_rate,
        "odd_round_defect_rate": odd_rate,
        "phase_parity_rate_diff": abs(even_rate - odd_rate),
        "phase4_defect_rates": phase4_rates,
        "raw_corr": raw_corr,
        "phase2_corr": phase2_corr,
        "phase4_corr": phase4_corr,
        "dem_raw_corr": dem_raw_corr,
        "dem_phase2_corr": dem_phase2_corr,
        "residual_over_dem_raw_r2": float(raw_corr.get("2", 0.0) - dem_raw_corr.get("2", 0.0)),
        "residual_over_dem_phase2_r2": float(phase2_corr.get("2", 0.0) - dem_phase2_corr.get("2", 0.0)),
        "heldout_nll": {
            "static": nll_stat,
            "phase2_static": nll_ph2_stat,
            "phase4_static": nll_ph4_stat,
            "lag1": nll_lag1,
            "phase2_lag1": nll_ph2_lag1,
            "lag2": nll_lag2,
            "phase2_lag2": nll_ph2_lag2,
            "renewal_age": nll_renewal,
            "phase2_renewal_age": nll_ph2_renewal,
        },
        "nll_gain_phase2_over_lag1": float(nll_lag1 - nll_ph2_lag1),
        "nll_gain_renewal_beyond_phase2_lag1": float(nll_ph2_lag1 - nll_ph2_renewal),
    }


# =============================================================================
# Part 3: Capacity-Matched K-State Baum-Welch EM HMM (K=2, 4, 8) vs Renewal
# =============================================================================


def _fit_binary_hmm_em(
    seqs_tr: np.ndarray,
    k_states: int,
    n_iters: int = 35,
    n_restarts: int = 2,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Vectorized scaled Baum-Welch EM for a K-state binary-emission HMM.

    seqs_tr: uint8/int array of shape (N, T) with values in {0, 1}.
    Returns (pi, A, emit_p1) maximizing training log-likelihood across restarts.
    """
    N, T = seqs_tr.shape
    obs = seqs_tr.astype(np.int64)
    rng = np.random.default_rng(seed)
    p_bar = float(np.clip(obs.mean(), 0.01, 0.99))

    best_ll = -np.inf
    best_params = None

    for r in range(n_restarts):
        pi = rng.dirichlet(np.ones(k_states) * 2.0)
        A = rng.dirichlet(np.ones(k_states) * 1.5, size=k_states)
        # Encourage slight stickiness on restart 0, diverse on restart 1
        if r == 0:
            A = 0.5 * np.eye(k_states) + 0.5 * A
            A /= A.sum(axis=1, keepdims=True)
        # Spread emission probabilities around empirical mean
        grid = np.linspace(max(0.005, p_bar * 0.25), min(0.95, p_bar * 2.5 + 0.05), k_states)
        emit1 = np.clip(grid + rng.normal(0.0, 0.02, size=k_states), 1e-3, 1.0 - 1e-3)

        prev_ll = -np.inf
        for _ in range(n_iters):
            # Emission matrix B[n, t, k] = P(obs[n, t] | z=k)
            emit0 = 1.0 - emit1
            alpha = np.empty((N, T, k_states), dtype=np.float64)
            scale = np.empty((N, T), dtype=np.float64)

            b0 = np.where(obs[:, 0:1] == 1, emit1[None, :], emit0[None, :])
            a_t = pi[None, :] * b0
            s_t = np.maximum(a_t.sum(axis=1), 1e-300)
            alpha[:, 0, :] = a_t / s_t[:, None]
            scale[:, 0] = s_t
            for t in range(1, T):
                bt = np.where(obs[:, t : t + 1] == 1, emit1[None, :], emit0[None, :])
                a_t = (alpha[:, t - 1, :] @ A) * bt
                s_t = np.maximum(a_t.sum(axis=1), 1e-300)
                alpha[:, t, :] = a_t / s_t[:, None]
                scale[:, t] = s_t

            ll = float(np.sum(np.log(scale)))

            # Backward pass (scaled)
            beta = np.ones((N, k_states), dtype=np.float64)
            xi_sum = np.zeros((k_states, k_states), dtype=np.float64)
            gamma_sum = np.zeros(k_states, dtype=np.float64)
            gamma_obs1 = np.zeros(k_states, dtype=np.float64)

            g_last = alpha[:, T - 1, :] * beta
            g_last /= np.maximum(g_last.sum(axis=1, keepdims=True), 1e-300)
            gamma_sum += g_last.sum(axis=0)
            gamma_obs1 += (g_last * (obs[:, T - 1 : T] == 1)).sum(axis=0)

            for t in range(T - 2, -1, -1):
                bt1 = np.where(obs[:, t + 1 : t + 2] == 1, emit1[None, :], emit0[None, :])
                w_next = bt1 * beta  # (N, K)
                # xi_sum += alpha[:, t].T @ w_next * A / scale[:, t+1]
                # Since alpha[:, t+1] was divided by scale[:, t+1], divide w_next by scale[:, t+1]
                w_scaled = w_next / scale[:, t + 1 : t + 2]
                xi_sum += (alpha[:, t, :].T @ w_scaled) * A
                beta = (w_scaled @ A.T)
                g_t = alpha[:, t, :] * beta
                g_t /= np.maximum(g_t.sum(axis=1, keepdims=True), 1e-300)
                gamma_sum += g_t.sum(axis=0)
                gamma_obs1 += (g_t * (obs[:, t : t + 1] == 1)).sum(axis=0)
                if t == 0:
                    gamma0 = g_t

            # M-step with mild Dirichlet/Beta smoothing (1e-3) to prevent degeneracy
            pi = (gamma0.sum(axis=0) + 1e-3) / (N + 1e-3 * k_states)
            A = xi_sum + 1e-3
            A /= A.sum(axis=1, keepdims=True)
            emit1 = np.clip((gamma_obs1 + 1e-3) / (gamma_sum + 2e-3), 1e-5, 1.0 - 1e-5)

            if abs(ll - prev_ll) < 1e-4 * N:
                break
            prev_ll = ll

        if prev_ll > best_ll:
            best_ll = prev_ll
            best_params = (pi.copy(), A.copy(), emit1.copy())

    assert best_params is not None
    return best_params


def _eval_binary_hmm_nll(seqs_te: np.ndarray, pi: np.ndarray, A: np.ndarray, emit1: np.ndarray, skip_t: int = 2) -> float:
    """Exact held-out per-step predictive NLL for t >= skip_t."""
    N, T = seqs_te.shape
    obs = seqs_te.astype(np.int64)
    emit0 = 1.0 - emit1
    k = len(pi)
    filt = np.broadcast_to(pi[None, :], (N, k)).copy()
    total_nll = 0.0
    n_eval = 0
    for t in range(T):
        if t > 0:
            filt = filt @ A
        p1 = np.clip(filt @ emit1, 1e-6, 1.0 - 1e-6)
        if t >= skip_t:
            y = obs[:, t].astype(np.float64)
            total_nll += float(-np.sum(y * np.log(p1) + (1.0 - y) * np.log(1.0 - p1)))
            n_eval += N
        lik = np.where(obs[:, t : t + 1] == 1, emit1[None, :], emit0[None, :])
        filt = filt * lik
        filt /= np.maximum(filt.sum(axis=1, keepdims=True), 1e-300)
    return float(total_nll / max(n_eval, 1))


def _load_subset_streams(spec: dict[str, Any], max_seqs: int = 12000, seed: int = 0) -> tuple[np.ndarray, np.ndarray]:
    """Load chronological (train, test) binary site sequences of shape (N_seq, T)."""
    rng = np.random.default_rng(seed)
    kind = spec["kind"]
    if kind == "ibm":
        cfg_dir = RAW_EXT / "ibm_20768087" / spec["device"] / spec["cfg"]
        tr_list, te_list = [], []
        for jp in sorted(cfg_dir.glob("job_*/bitstrings.json"))[:4]:
            bs = json.loads(jp.read_text(encoding="utf-8"))
            chain_dets: dict[str, list[np.ndarray]] = {}
            for entry in bs:
                d_val = int(entry["metadata"]["D"])
                r_val = int(entry["metadata"]["n_syndrome_rounds"])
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
                    chain_dets.setdefault(dk, []).append(det)
            for dk in sorted(chain_dets):
                det_c = np.concatenate(chain_dets[dk], axis=0)
                n_tr = det_c.shape[0] // 2
                # Reshape (N_shot, T, S) -> (N_shot * S, T)
                tr_list.append(det_c[:n_tr].transpose(0, 2, 1).reshape(-1, det_c.shape[1]))
                te_list.append(det_c[n_tr:].transpose(0, 2, 1).reshape(-1, det_c.shape[1]))
        tr = np.concatenate(tr_list, axis=0)
        te = np.concatenate(te_list, axis=0)
    elif kind == "rigetti":
        dat = np.load(RAW_EXT / "rigetti_15364358" / "extracted_npz" / spec["npz"])
        circ = stim.Circuit(str(dat["stim_circuit"]))
        dets, _ = circ.compile_m2d_converter().convert(measurements=dat["hard"].astype(np.bool_), separate_observables=True)
        coords = circ.get_detector_coordinates()
        by_xy: dict[tuple[float, float], dict[int, int]] = {}
        for di in range(circ.num_detectors):
            x, y, t = coords[di][:3]
            by_xy.setdefault((float(x), float(y)), {})[int(round(t))] = di
        sites = sorted(by_xy.keys())
        ts = sorted(set.intersection(*(set(by_xy[s].keys()) for s in sites)))
        grid = np.stack([dets[:, [by_xy[s][t] for s in sites]] for t in ts], axis=1).astype(np.uint8)
        n_tr = grid.shape[0] // 2
        tr = grid[:n_tr].transpose(0, 2, 1).reshape(-1, len(ts))
        te = grid[n_tr:].transpose(0, 2, 1).reshape(-1, len(ts))
    else:
        ddir = Path(spec["dir"])
        circ = stim.Circuit.from_file(str(ddir / "circuit_ideal.stim"))
        obs_raw = np.frombuffer((ddir / "obs_flips_actual.b8").read_bytes(), dtype=np.uint8)
        n_shots = min(spec.get("max_shots", 50000), len(obs_raw))
        dets = _load_b8(ddir / "detection_events.b8", n_shots, circ.num_detectors).astype(np.uint8)
        coords = circ.get_detector_coordinates()
        by_xy_g: dict[tuple[int, int], dict[int, int]] = {}
        for di in range(circ.num_detectors):
            x, y, t = coords[di][:3]
            by_xy_g.setdefault((int(round(x)), int(round(y))), {})[int(round(t))] = di
        max_len = max(len(tm) for tm in by_xy_g.values())
        sites = sorted([xy for xy, tm in by_xy_g.items() if len(tm) >= max(6, max_len - 2)])
        min_t = min(len(by_xy_g[s]) for s in sites)
        grid = np.stack(
            [np.stack([dets[:, by_xy_g[s][t]] for t in sorted(by_xy_g[s].keys())[:min_t]], axis=1) for s in sites],
            axis=2,
        )
        n_tr = grid.shape[0] // 2
        tr = grid[:n_tr].transpose(0, 2, 1).reshape(-1, min_t)
        te = grid[n_tr:].transpose(0, 2, 1).reshape(-1, min_t)

    if len(tr) > max_seqs:
        tr = tr[rng.choice(len(tr), size=max_seqs, replace=False)]
    if len(te) > max_seqs:
        te = te[rng.choice(len(te), size=max_seqs, replace=False)]
    return tr, te


def _eval_capacity_matched_one(job: tuple[dict[str, Any], int]) -> dict[str, Any]:
    spec, seed = job
    tr, te = _load_subset_streams(spec, max_seqs=10000, seed=seed)
    N_tr, T = tr.shape
    N_te = te.shape[0]

    # Evaluate all models on identical held-out target steps t = 2..T-1
    y_tr = tr[:, 2:].astype(float)
    y_te = te[:, 2:].astype(float)
    p1_tr, p2_tr = tr[:, 1:-1], tr[:, :-2]
    p1_te, p2_te = te[:, 1:-1], te[:, :-2]
    ph2_tr = np.broadcast_to((np.arange(2, T) % 2)[None, :], y_tr.shape)
    ph2_te = np.broadcast_to((np.arange(2, T) % 2)[None, :], y_te.shape)

    def _tbl_nll(ktr: np.ndarray, kte: np.ndarray, n_k: int) -> float:
        pt = np.zeros(n_k, dtype=float)
        for k in range(n_k):
            m = ktr == k
            pt[k] = (y_tr[m].sum() + 1.0) / (m.sum() + 2.0)
        return _bernoulli_nll(y_te, pt[kte])

    nll_static = _bernoulli_nll(y_te, np.full_like(y_te, (y_tr.sum() + 1.0) / (y_tr.size + 2.0)))
    nll_lag1 = _tbl_nll(p1_tr, p1_te, 2)
    nll_ph2_lag1 = _tbl_nll(ph2_tr * 2 + p1_tr, ph2_te * 2 + p1_te, 4)
    nll_lag2 = _tbl_nll(p1_tr * 2 + p2_tr, p1_te * 2 + p2_te, 4)
    nll_ph2_lag2 = _tbl_nll(ph2_tr * 4 + p1_tr * 2 + p2_tr, ph2_te * 4 + p1_te * 2 + p2_te, 8)

    # Empirical elapsed-age renewal hazard (capped at min(16, T))
    max_age = min(16, T)
    age_tr = np.full(tr.shape, max_age, dtype=int)
    age_te = np.full(te.shape, max_age, dtype=int)
    for t in range(1, T):
        age_tr[:, t] = np.where(tr[:, t - 1] == 1, 1, np.minimum(age_tr[:, t - 1] + 1, max_age))
        age_te[:, t] = np.where(te[:, t - 1] == 1, 1, np.minimum(age_te[:, t - 1] + 1, max_age))
    nll_renewal = _tbl_nll(age_tr[:, 2:] - 1, age_te[:, 2:] - 1, max_age)

    # Capacity-matched K-state Baum-Welch EM HMMs (K=2, 4, 8)
    hmm_nlls: dict[str, float] = {}
    hmm_params: dict[str, int] = {}
    for k in (2, 4, 8):
        pi, A, emit1 = _fit_binary_hmm_em(tr, k_states=k, n_iters=35, n_restarts=2, seed=seed + 100 * k)
        hmm_nlls[f"hmm_k{k}"] = _eval_binary_hmm_nll(te, pi, A, emit1, skip_t=2)
        hmm_params[f"hmm_k{k}"] = int((k - 1) + k * (k - 1) + k)

    models = {
        "static": {"nll": nll_static, "n_params": 1},
        "lag1_markov": {"nll": nll_lag1, "n_params": 2},
        "phase2_lag1_markov": {"nll": nll_ph2_lag1, "n_params": 4},
        "lag2_markov": {"nll": nll_lag2, "n_params": 4},
        "phase2_lag2_markov": {"nll": nll_ph2_lag2, "n_params": 8},
        "renewal_age": {"nll": nll_renewal, "n_params": max_age},
        "hmm_k2": {"nll": hmm_nlls["hmm_k2"], "n_params": hmm_params["hmm_k2"]},
        "hmm_k4": {"nll": hmm_nlls["hmm_k4"], "n_params": hmm_params["hmm_k4"]},
        "hmm_k8": {"nll": hmm_nlls["hmm_k8"], "n_params": hmm_params["hmm_k8"]},
    }
    best_model = min(models.keys(), key=lambda m: models[m]["nll"])
    best_hmm = min(("hmm_k2", "hmm_k4", "hmm_k8"), key=lambda m: models[m]["nll"])

    return {
        "condition_id": spec["condition_id"],
        "manufacturer": spec["manufacturer"],
        "n_train_seqs": int(N_tr),
        "n_test_seqs": int(N_te),
        "seq_length": int(T),
        "models": models,
        "best_model": best_model,
        "best_hmm": best_hmm,
        "hmm_minus_renewal_nats": float(models[best_hmm]["nll"] - models["renewal_age"]["nll"]),
        "renewal_beats_best_hmm": bool(models["renewal_age"]["nll"] < models[best_hmm]["nll"]),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--seed", type=int, default=20261220)
    parser.add_argument("--out", type=Path, default=OUT_JSON)
    args = parser.parse_args()

    t0 = time.time()
    print("=== Experiment 19: Conditional Prediction, Phase-Conditioned Dynamic Circuits & Capacity-Matched HMMs ===", flush=True)

    xhw = json.loads(IN_XHW.read_text(encoding="utf-8"))
    conditions = xhw["conditions"]

    # Part 1: Conditional, LOPO, LOCFO, Incremental prediction on the 46 conditions
    cond_pred = _run_conditional_prediction_analysis(conditions)
    print("\n  [Part 1] Within-Vendor & Vendor-Demeaned Spearman rho (vs best_ext / fixed_lag2):", flush=True)
    for ind in INDICATORS:
        v_ibm = cond_pred["within_strata"]["vendor_IBM"]["indicators"][ind]["spearman_rho_best_ext"]
        v_rig = cond_pred["within_strata"]["vendor_Rigetti"]["indicators"][ind]["spearman_rho_best_ext"]
        v_goo = cond_pred["within_strata"]["vendor_Google"]["indicators"][ind]["spearman_rho_best_ext"]
        v_dm = cond_pred["vendor_demeaned_pooled"][ind]["spearman_rho_best_ext"]
        lopo_r = cond_pred["lopo_device_best_ext"]["models"][f"univariate_{ind}"]["oof_spearman_rho"]
        locfo_r = cond_pred["locfo_family_best_ext"]["models"][f"univariate_{ind}"]["oof_spearman_rho"]
        dr2 = cond_pred["incremental_beyond_covariates"][ind]["target_best_ext"]["delta_r2"]
        fp = cond_pred["incremental_beyond_covariates"][ind]["target_best_ext"]["f_p"]
        print(
            f"    {ind:28s}: IBM={v_ibm:+.3f} Rig={v_rig:+.3f} Goo={v_goo:+.3f} | "
            f"VenDM={v_dm:+.3f} | LOPO={lopo_r:+.3f} LOCFO={locfo_r:+.3f} | dR2_cov={dr2:+.3f} (p={fp:.3g})",
            flush=True,
        )

    # Part 2: Phase-conditioned analysis of all 8 Google 2025 dynamic circuits
    dyn_specs = [
        ("g25_walk_d5_Z_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d5/Z/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 1),
        ("g25_walk_d5_X_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d5/X/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 2),
        ("g25_walk_d3_Z_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d3_east/Z/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 3),
        ("g25_walk_d3_X_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d3_east/X/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 4),
        ("g25_hex_d5_Z_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/hexagonal/d5/Z/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 5),
        ("g25_hex_d5_X_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/hexagonal/d5/X/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 100000, args.seed + 6),
        ("g25_iswp_d5_Z_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/iswap/d5/Z/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000, args.seed + 7),
        ("g25_iswp_d5_X_r48", str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/iswap/d5/X/r48"),
         "decoding_results/correlated_matching_decoder_with_rl_optimized_prior/error_model.dem", 50000, args.seed + 8),
    ]
    dyn_specs = [s for s in dyn_specs if Path(s[1]).exists()]
    with ProcessPoolExecutor(max_workers=min(args.workers, len(dyn_specs))) as ex:
        dyn_res = list(ex.map(_eval_dynamic_phase_circuit, dyn_specs))

    print("\n  [Part 2] Phase-Conditioned Google 2025 Dynamic Circuits:", flush=True)
    for r in dyn_res:
        print(
            f"    {r['condition_id']:20s} dt={r['modal_site_step_dt']} | "
            f"raw_r2={r['raw_corr'].get('2', 0.0):+.4f} ph2_r2={r['phase2_corr'].get('2', 0.0):+.4f} "
            f"dem_r2={r['dem_raw_corr'].get('2', 0.0):+.4f} res_r2={r['residual_over_dem_raw_r2']:+.4f} | "
            f"parity_diff={r['phase_parity_rate_diff']:.4f} | "
            f"dNLL_ph2={r['nll_gain_phase2_over_lag1']*1e4:+.2f}e-4 dNLL_ren={r['nll_gain_renewal_beyond_phase2_lag1']*1e4:+.2f}e-4",
            flush=True,
        )

    # Part 3: Capacity-matched K-state Baum-Welch EM HMM (K=2, 4, 8) vs Renewal & Phase-Markov
    cap_specs = [
        {"condition_id": "ibm_kingston_d7_r7", "manufacturer": "IBM", "kind": "ibm", "device": "ibm_kingston", "cfg": "d7_r7"},
        {"condition_id": "ibm_pittsburgh_d7_r7", "manufacturer": "IBM", "kind": "ibm", "device": "ibm_pittsburgh", "cfg": "d7_r7"},
        {"condition_id": "ibm_fez_d7_r7", "manufacturer": "IBM", "kind": "ibm", "device": "ibm_fez", "cfg": "d7_r7"},
        {"condition_id": "rigetti_without_resets_r20", "manufacturer": "Rigetti", "kind": "rigetti", "npz": "without_resets_circuit_18.npz"},
        {"condition_id": "rigetti_with_resets_r20", "manufacturer": "Rigetti", "kind": "rigetti", "npz": "with_resets_circuit_18.npz"},
        {"condition_id": "g24_willow_d5_Z_r50", "manufacturer": "Google", "kind": "google",
         "dir": str(RAW_GOOGLE / "google_105Q_surface_code_d3_d5_d7/d5_at_q6_5/Z/r50"), "max_shots": 40000},
        {"condition_id": "g25_walk_d5_Z_r48", "manufacturer": "Google", "kind": "google",
         "dir": str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/walking/d5/Z/r48"), "max_shots": 40000},
        {"condition_id": "g25_iswp_d5_Z_r48", "manufacturer": "Google", "kind": "google",
         "dir": str(RAW_EXT / "google_14238907/google_dynamic_circuits_d3_d5/iswap/d5/Z/r48"), "max_shots": 40000},
    ]
    cap_jobs = [(s, args.seed + 500 + i * 37) for i, s in enumerate(cap_specs)]
    with ProcessPoolExecutor(max_workers=min(args.workers, len(cap_jobs))) as ex:
        cap_res = list(ex.map(_eval_capacity_matched_one, cap_jobs))

    print("\n  [Part 3] Capacity-Matched K-State Baum-Welch HMM vs Renewal & Phase-Markov (Held-Out NLL):", flush=True)
    for r in cap_res:
        m = r["models"]
        print(
            f"    {r['condition_id']:26s} | lag1={m['lag1_markov']['nll']:.5f} ph2_l2={m['phase2_lag2_markov']['nll']:.5f} "
            f"ren={m['renewal_age']['nll']:.5f} | K2={m['hmm_k2']['nll']:.5f} K4={m['hmm_k4']['nll']:.5f} K8={m['hmm_k8']['nll']:.5f} "
            f"| best={r['best_model']} (HMM-Ren={r['hmm_minus_renewal_nats']*1e4:+.2f}e-4)",
            flush=True,
        )

    payload = {
        "metadata": {
            "script": "experiments/19_conditional_hardware_prediction.py",
            "seed": args.seed,
            "elapsed_sec": float(time.time() - t0),
            "caveat_cross_vendor": (
                "With only three hardware vendors (8 device groups), pooled cross-vendor correlations "
                "mix between-vendor and within-vendor variation; LOPO and LOCFO analyses quantify "
                "out-of-group transfer while keeping generalization claims appropriately limited."
            ),
            "caveat_hmm_vs_renewal": (
                "Lower held-out predictive log-loss of an elapsed-age hazard model relative to "
                "low-state HMMs reflects forecasting parsimony rather than proof that microscopic "
                "hardware faults follow a renewal process."
            ),
        },
        "conditional_prediction": cond_pred,
        "google_dynamic_phase_analysis": dyn_res,
        "capacity_matched_hmm_comparison": cap_res,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {args.out} ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
