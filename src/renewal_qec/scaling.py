"""Finite-size scaling (FSS), error-suppression factor Lambda, and duration fits."""

from __future__ import annotations

from typing import Any

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit


def log_lambda_at_rates(
    ds: np.ndarray, rs: np.ndarray, ns: np.ndarray, weighted: bool = False
) -> float:
    """Log error-suppression factor ``log Lambda`` from ``log p_L(d) = c - (d+1)/2 log Lambda``."""
    xs = (np.asarray(ds, dtype=float) + 1.0) / 2.0
    ns_f = np.asarray(ns, dtype=float)
    r_safe = np.maximum(np.asarray(rs, dtype=float), 0.5 / ns_f)
    ys = np.log(r_safe)
    if not weighted:
        slope = float(np.polyfit(xs, ys, 1)[0])
    else:
        var_y = (1.0 - np.minimum(r_safe, 0.99)) / np.maximum(ns_f * r_safe, 0.5)
        w = 1.0 / np.maximum(var_y, 1e-8)
        xm = np.sum(w * xs) / np.sum(w)
        ym = np.sum(w * ys) / np.sum(w)
        slope = float(np.sum(w * (xs - xm) * (ys - ym)) / np.sum(w * (xs - xm) ** 2))
    return float(-slope)


def interp_crossing(ps: np.ndarray, log_lams: np.ndarray) -> float | None:
    """Return the first linear-interpolated root where ``log Lambda(p)`` crosses from >0 to <=0."""
    for i in range(len(ps) - 1):
        if log_lams[i] >= 0.0 and log_lams[i + 1] <= 0.0 and (log_lams[i] - log_lams[i + 1]) > 0:
            frac = log_lams[i] / (log_lams[i] - log_lams[i + 1])
            return float(ps[i] + frac * (ps[i + 1] - ps[i]))
    return None


def bootstrap_lambda_crossing(
    ps_list: list[float],
    counts: dict[int, dict[float, tuple[int, int]]],
    ds_sub: list[int],
    n_boot: int = 2000,
    seed: int = 42,
    weighted: bool = False,
    max_mean_rate: float = 0.40,
    return_samples: bool = False,
) -> dict[str, Any]:
    """Unsaturated ``Lambda(p) = 1`` crossing with binomial shot-level bootstrap 95% CI."""
    ps = np.array(ps_list, dtype=float)
    ds = np.array(ds_sub, dtype=float)
    k_mat = np.array([[counts[d][p][0] for p in ps_list] for d in ds_sub], dtype=float)
    n_mat = np.array([[counts[d][p][1] for p in ps_list] for d in ds_sub], dtype=float)
    r_mat = k_mat / n_mat

    unsat = r_mat.mean(axis=0) < max_mean_rate
    ps_u, r_u, n_u = ps[unsat], r_mat[:, unsat], n_mat[:, unsat]
    ll_obs = np.array(
        [log_lambda_at_rates(ds, r_u[:, j], n_u[:, j], weighted=weighted) for j in range(len(ps_u))]
    )
    pt = interp_crossing(ps_u, ll_obs)

    rng = np.random.default_rng(seed)
    k_b = rng.binomial(n_u.astype(int), r_u, size=(n_boot, len(ds_sub), len(ps_u)))
    r_b = k_b / n_u[None, :, :]
    boots = []
    for bi in range(n_boot):
        llb = np.array(
            [log_lambda_at_rates(ds, r_b[bi, :, j], n_u[:, j], weighted=weighted) for j in range(len(ps_u))]
        )
        c = interp_crossing(ps_u, llb)
        if c is not None:
            boots.append(c)
    arr = np.array(boots, dtype=float)
    res: dict[str, Any] = {
        "distances": ds_sub,
        "weighted": weighted,
        "p_th": pt,
        "boot_mean": float(arr.mean()) if len(arr) else None,
        "boot_se": float(arr.std(ddof=1)) if len(arr) > 1 else None,
        "ci95_lo": float(np.percentile(arr, 2.5)) if len(arr) else None,
        "ci95_hi": float(np.percentile(arr, 97.5)) if len(arr) else None,
        "n_valid_boot": int(len(arr)),
    }
    if return_samples:
        res["samples"] = arr
    return res


def fit_fss_mle(
    p_vec: np.ndarray,
    d_vec: np.ndarray,
    k_vec: np.ndarray,
    n_vec: np.ndarray,
    p_init: float,
    model: str = "logistic_quad",
) -> dict[str, Any]:
    """Exact binomial-MLE finite-size scaling collapse ``p_L(p, d) = F((p - p_c) d^{1/nu})``."""
    p_vec = np.asarray(p_vec, dtype=float)
    d_vec = np.asarray(d_vec, dtype=float)
    k_vec = np.asarray(k_vec, dtype=float)
    n_vec = np.asarray(n_vec, dtype=float)
    r_obs = k_vec / n_vec
    eps = 1e-12

    def pred(theta: np.ndarray) -> np.ndarray:
        if model == "logistic_quad":
            pc, inv_nu, a0, a1, a2 = theta
            x = (p_vec - pc) * (d_vec ** inv_nu)
            return np.clip(expit(a0 + a1 * x + a2 * x * x), eps, 1.0 - eps)
        if model == "poly_quad":
            pc, inv_nu, a0, a1, a2 = theta
            x = (p_vec - pc) * (d_vec ** inv_nu)
            return np.clip(a0 + a1 * x + a2 * x * x, 1e-6, 1.0 - 1e-6)
        if model == "logistic_quad_irrel":
            pc, inv_nu, a0, a1, a2, c0, omega = theta
            x = (p_vec - pc) * (d_vec ** inv_nu)
            return np.clip(expit(a0 + a1 * x + a2 * x * x + c0 * (d_vec ** (-omega))), eps, 1.0 - eps)
        raise ValueError(f"Unknown FSS model: {model}")

    def nll(theta: np.ndarray) -> float:
        q = pred(theta)
        return -float(np.sum(k_vec * np.log(q) + (n_vec - k_vec) * np.log(1.0 - q)))

    if model == "logistic_quad":
        x0 = np.array([p_init, 0.75, -1.7, 15.0, -5.0])
        bounds = [(p_init - 0.025, p_init + 0.025), (0.15, 2.5), (-4.0, 1.0), (0.1, 200.0), (-500.0, 500.0)]
    elif model == "poly_quad":
        x0 = np.array([p_init, 0.75, 0.14, 1.8, 0.0])
        bounds = [(p_init - 0.025, p_init + 0.025), (0.15, 2.5), (0.01, 0.45), (0.01, 60.0), (-200.0, 200.0)]
    else:
        x0 = np.array([p_init, 0.75, -1.7, 15.0, -5.0, 0.5, 1.5])
        bounds = [
            (p_init - 0.025, p_init + 0.025), (0.15, 2.5), (-4.0, 1.0),
            (0.1, 200.0), (-500.0, 500.0), (-15.0, 15.0), (0.5, 4.0),
        ]

    best = None
    for inv_nu_try in (0.5, 0.75, 1.05):
        xt = x0.copy()
        xt[1] = inv_nu_try
        res = minimize(nll, xt, method="L-BFGS-B", bounds=bounds, options={"maxiter": 600, "ftol": 1e-12})
        if best is None or res.fun < best.fun:
            best = res

    assert best is not None
    th = best.x
    q = pred(th)
    var = n_vec * q * (1.0 - q)
    chi2 = float(np.sum((k_vec - n_vec * q) ** 2 / np.maximum(var, 1e-9)))
    with np.errstate(divide="ignore", invalid="ignore"):
        t1 = np.where(k_vec > 0, k_vec * np.log(r_obs / q), 0.0)
        t2 = np.where(k_vec < n_vec, (n_vec - k_vec) * np.log((1.0 - r_obs) / (1.0 - q)), 0.0)
    dev = float(2.0 * np.sum(t1 + t2))
    dof = int(len(p_vec) - len(th))
    return {
        "model": model,
        "p_c": float(th[0]),
        "inv_nu": float(th[1]),
        "nu": float(1.0 / th[1]),
        "params": [float(v) for v in th],
        "chi2": chi2,
        "deviance": dev,
        "dof": dof,
        "chi2_per_dof": chi2 / max(dof, 1),
        "dev_per_dof": dev / max(dof, 1),
        "n_points": int(len(p_vec)),
        "success": bool(best.success),
    }


def bootstrap_fss(
    ps_list: list[float],
    counts: dict[int, dict[float, tuple[int, int]]],
    ds_sub: list[int],
    p_lo: float,
    p_hi: float,
    p_init: float,
    model: str = "logistic_quad",
    n_boot: int = 500,
    seed: int = 101,
    return_samples: bool = False,
) -> dict[str, Any]:
    """Bootstrap uncertainty intervals for binomial-MLE FSS crossover ``p_c`` and ``nu``."""
    p_win = [p for p in ps_list if p_lo - 1e-9 <= p <= p_hi + 1e-9]
    pv, dv, kv, nv = [], [], [], []
    for d in ds_sub:
        for p in p_win:
            k, n = counts[d][p]
            pv.append(p)
            dv.append(d)
            kv.append(k)
            nv.append(n)
    p_vec, d_vec, k_vec, n_vec = (np.array(x, dtype=float) for x in (pv, dv, kv, nv))
    obs_fit = fit_fss_mle(p_vec, d_vec, k_vec, n_vec, p_init, model=model)

    rng = np.random.default_rng(seed)
    r_vec = k_vec / n_vec
    pcs, nus = [], []
    x_warm = np.array(obs_fit["params"], dtype=float)
    bounds_map = {
        "logistic_quad": [(p_init - 0.025, p_init + 0.025), (0.15, 2.5), (-4.0, 1.0), (0.1, 200.0), (-500.0, 500.0)],
        "poly_quad": [(p_init - 0.025, p_init + 0.025), (0.15, 2.5), (0.01, 0.45), (0.01, 60.0), (-200.0, 200.0)],
    }
    if model in bounds_map and n_boot > 0:
        bnds = bounds_map[model]
        for _ in range(n_boot):
            kb = rng.binomial(n_vec.astype(int), r_vec).astype(float)

            def nll_b(th: np.ndarray) -> float:
                pc, inu, a0, a1, a2 = th
                x = (p_vec - pc) * (d_vec ** inu)
                q = expit(a0 + a1 * x + a2 * x * x) if model == "logistic_quad" else (a0 + a1 * x + a2 * x * x)
                q = np.clip(q, 1e-9, 1.0 - 1e-9)
                return -float(np.sum(kb * np.log(q) + (n_vec - kb) * np.log(1.0 - q)))

            res = minimize(nll_b, x_warm, method="L-BFGS-B", bounds=bnds, options={"maxiter": 250})
            pcs.append(float(res.x[0]))
            nus.append(float(1.0 / res.x[1]))

    out = dict(obs_fit)
    out["p_window"] = [float(p_lo), float(p_hi)]
    out["p_grid_used"] = p_win
    out["distances"] = ds_sub
    if pcs:
        pcs_a, nus_a = np.array(pcs, dtype=float), np.array(nus, dtype=float)
        out["p_c_boot_se"] = float(pcs_a.std(ddof=1))
        out["p_c_ci95"] = [float(np.percentile(pcs_a, 2.5)), float(np.percentile(pcs_a, 97.5))]
        out["nu_boot_se"] = float(nus_a.std(ddof=1))
        out["nu_ci95"] = [float(np.percentile(nus_a, 2.5)), float(np.percentile(nus_a, 97.5))]
        out["n_boot"] = int(len(pcs_a))
        if return_samples:
            out["pc_samples"] = pcs_a
    elif return_samples:
        out["pc_samples"] = np.array([], dtype=float)
    return out


def fit_per_round_error(rounds: np.ndarray, logical_error_rates: np.ndarray) -> dict[str, float]:
    """Fit per-round logical error rate ``eps_L`` via ``log(1 - 2 p_L(T)) = log A + T log(1 - 2 eps_L)``."""
    ts = np.asarray(rounds, dtype=float)
    rs = np.clip(np.asarray(logical_error_rates, dtype=float), 1e-9, 0.4999)
    ys = np.log(1.0 - 2.0 * rs)
    slope, intercept = np.polyfit(ts, ys, 1)
    eps_l = 0.5 * (1.0 - float(np.exp(slope)))
    return {
        "eps_per_round": float(eps_l),
        "eps_per_round_pct": 100.0 * float(eps_l),
        "log_A": float(intercept),
    }
