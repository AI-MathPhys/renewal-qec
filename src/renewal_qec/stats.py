"""Statistical inference helpers for batch contrasts, Bonferroni intervals, and power."""

from typing import Any

import numpy as np
from scipy.stats import beta as beta_dist, nct, t


def power(batches, shots=64, delta=0.01, q=0.15, tau=0.01, comparisons=9):
    """Noncentral Student-t planning power for independent calibration batches."""
    variance = tau * tau + q / (4 * shots)
    critical = float(t.isf(0.05 / (2 * comparisons), batches - 1))
    value = float(nct.sf(critical, batches - 1, delta * np.sqrt(batches / variance)))
    return {
        "batches": batches,
        "shots_per_cell_profile": shots,
        "delta": delta,
        "discordance": q,
        "calibration_sd": tau,
        "batch_sd": float(np.sqrt(variance)),
        "comparisons": comparisons,
        "power": value,
        "approximation": "Normal independent batch contrasts; noncentral Student t.",
    }


def bonferroni_t_interval(values, family):
    """Two-sided Student-t confidence interval with Bonferroni adjustment over `family`."""
    x = np.asarray(values, float)
    mean = float(x.mean())
    half = float(t.ppf(1.0 - 0.025 / family, len(x) - 1) * x.std(ddof=1) / np.sqrt(len(x)))
    return {"mean": mean, "lo": float(mean - half), "hi": float(mean + half)}


def paired_cluster_ci(values, family=8):
    """Cluster-robust paired Student-t confidence interval across calibration batches."""
    x = np.asarray(values, float)
    mean = float(x.mean())
    half = float(t.ppf(1.0 - 0.025 / family, len(x) - 1) * x.std(ddof=1) / np.sqrt(len(x)))
    return {
        "point": mean,
        "lo": float(mean - half),
        "hi": float(mean + half),
        "halfwidth": half,
    }


def paired_signflip_pvalue(values, reps=20000, seed=0):
    """Two-sided paired randomization (sign-flip) p-value across batch differences."""
    x = np.asarray(values, float)
    obs = abs(float(x.mean()))
    if obs == 0.0:
        return 1.0
    rng = np.random.default_rng(seed)
    signs = rng.choice((-1.0, 1.0), size=(reps, len(x)))
    perm_means = np.abs((signs * x[None, :]).mean(axis=1))
    return float((1 + np.sum(perm_means >= obs - 1e-15)) / (reps + 1))


def pair_discordance(errors_a, errors_b):
    """Count records where only method A failed vs. only method B failed."""
    a = np.asarray(errors_a, bool)
    b = np.asarray(errors_b, bool)
    return {"a_only": int((a & ~b).sum()), "b_only": int((~a & b).sum())}


def batch_intervals(gains, comparisons=9):
    """Simultaneous Student-t and distribution-free Hoeffding intervals across batches."""
    x = np.asarray(gains, float)
    if (
        x.ndim != 2
        or x.shape[1] != comparisons
        or x.shape[0] < 2
        or not np.isfinite(x).all()
        or np.any(np.abs(x) > 1.0)
    ):
        raise ValueError("Expected independent bounded batch contrasts by comparison")
    n = len(x)
    mean = x.mean(axis=0)
    sd = x.std(axis=0, ddof=1)
    sd[np.ptp(x, axis=0) == 0] = 0.0
    se = sd / np.sqrt(n)
    radius = t.isf(0.05 / (2 * comparisons), n - 1) * se
    hoeffding = float(np.sqrt(2.0 * np.log(2.0 * comparisons / 0.05) / n))
    rows = []
    for j in range(comparisons):
        lo = float(mean[j] - radius[j]) if se[j] > 0 else -1.0
        hi = float(mean[j] + radius[j]) if se[j] > 0 else 1.0
        rows.append(
            {
                "mean": float(mean[j]),
                "sd": float(sd[j]),
                "se": float(se[j]),
                "interval": [lo, hi],
                "batches": n,
                "df": n - 1,
                "marginal_confidence": 1.0 - 0.05 / comparisons,
                "family_confidence_approximate": 0.95,
                "renewal_superiority": lo > 0,
                "renewal_inferiority": hi < 0,
                "distribution_free_interval": [
                    max(-1.0, float(mean[j] - hoeffding)),
                    min(1.0, float(mean[j] + hoeffding)),
                ],
            }
        )
    return rows


def bootstrap_sensitivity(gains, resamples=19999, seed=290900001):
    """Whole-batch studentized bootstrap sensitivity intervals."""
    x = np.asarray(gains, float)
    n, m = x.shape
    mean = x.mean(axis=0)
    se = x.std(axis=0, ddof=1) / np.sqrt(n)
    se[np.ptp(x, axis=0) == 0] = 0.0
    rng = np.random.default_rng(seed)
    values = []
    degenerate = 0
    for lo in range(0, resamples, 256):
        selected = x[rng.integers(0, n, size=(min(256, resamples - lo), n))]
        s = selected.std(axis=1, ddof=1) / np.sqrt(n)
        num = selected.mean(axis=1) - mean
        z = np.zeros_like(num)
        np.divide(num, s, out=z, where=s > 0)
        z[(s == 0) & (num > 0)] = np.inf
        z[(s == 0) & (num < 0)] = -np.inf
        degenerate += int((s == 0).sum())
        values.append(z)
    z = np.concatenate(values)
    quant = np.quantile(
        z, [0.05 / (2 * m), 1.0 - 0.05 / (2 * m)], axis=0, method="inverted_cdf"
    )
    rows = []
    for j in range(m):
        if se[j] == 0:
            rows.append([-1.0, 1.0])
            continue
        low = mean[j] - quant[1, j] * se[j]
        high = mean[j] - quant[0, j] * se[j]
        rows.append(
            [
                float(max(-1.0, low)) if np.isfinite(low) else -1.0,
                float(min(1.0, high)) if np.isfinite(high) else 1.0,
            ]
        )
    return {
        "intervals": rows,
        "resamples": resamples,
        "seed": seed,
        "degenerate_resample_columns": degenerate,
        "role": "Prespecified approximate sensitivity only; cannot replace the primary Student interval.",
    }


def clopper_pearson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson binomial confidence interval."""
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return (lo, hi)


def exact_mcnemar_z(e_base: np.ndarray, e_cand: np.ndarray) -> dict[str, float | int]:
    """Paired McNemar discordance counts and normal-approximation z-statistic."""
    b = np.asarray(e_base, dtype=bool)
    c = np.asarray(e_cand, dtype=bool)
    rescued = int(np.sum(b & ~c))
    spoiled = int(np.sum(~b & c))
    disc = rescued + spoiled
    z = float((rescued - spoiled) / np.sqrt(disc)) if disc > 0 else 0.0
    delta_pp = 100.0 * float(b.mean() - c.mean())
    return {"rescued": rescued, "spoiled": spoiled, "delta_pp": delta_pp, "mcnemar_z": z}


def stratified_block_bootstrap(
    strata_pairs: list[tuple[np.ndarray, np.ndarray]],
    block_size: int = 500,
    n_boot: int = 10000,
    seed: int = 2026,
) -> dict[str, Any]:
    """Stratified contiguous block-bootstrap paired contrast (in percentage points).

    Each item in ``strata_pairs`` is ``(e_base, e_cand)`` of boolean per-shot
    error arrays from one memory stratum. Positive ``delta_pp`` favors ``e_cand``.
    """
    rng = np.random.default_rng(seed)
    block_diffs = []
    weights = []
    all_b, all_c = [], []
    for eb, ec in strata_pairs:
        b = np.asarray(eb, dtype=np.int8)
        c = np.asarray(ec, dtype=np.int8)
        n_use = (len(b) // block_size) * block_size
        b, c = b[:n_use], c[:n_use]
        all_b.append(b)
        all_c.append(c)
        bd = (b - c).reshape(-1, block_size).mean(axis=1) * 100.0
        block_diffs.append(bd)
        weights.append(float(n_use))

    total_w = sum(weights)
    boots = np.zeros(n_boot, dtype=np.float64)
    for bd, w in zip(block_diffs, weights):
        nb = len(bd)
        idx = rng.integers(0, nb, size=(n_boot, nb))
        boots += (w / total_w) * bd[idx].mean(axis=1)

    cat_b = np.concatenate(all_b)
    cat_c = np.concatenate(all_c)
    mcn = exact_mcnemar_z(cat_b, cat_c)
    lo, hi = float(np.percentile(boots, 2.5)), float(np.percentile(boots, 97.5))
    p_two = float(min(1.0, 2.0 * min(np.mean(boots <= 0.0), np.mean(boots >= 0.0))))
    return {
        "n_shots": int(len(cat_b)),
        "block_size": int(block_size),
        "n_boot": int(n_boot),
        "delta_pp": mcn["delta_pp"],
        "boot_ci95_pp": [lo, hi],
        "boot_p_two": p_two,
        "rescued": mcn["rescued"],
        "spoiled": mcn["spoiled"],
        "mcnemar_z": mcn["mcnemar_z"],
    }

