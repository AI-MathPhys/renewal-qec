#!/usr/bin/env python3
"""Experiment 07: Matched 4-arm renewal-vs-HMM replay audit (5,120 circuits),
expanded 19-condition mismatch replay (48,640 circuits), and 120-batch archived
scaling audit (276,480 circuits).

Uses ``renewal_qec.stats`` (cluster-robust Student-t CIs, Bonferroni family
adjustments, and paired sign-flip permutation p-values) to verify all archived
batch outcomes in ``data/circuit_replay/``, ``data/expanded_replay/``, and
``data/scaling_summary/``.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
ARMS = ("renewal", "hmm", "renewal_off", "hmm_off")
BATCHES_40 = list(range(0, 120, 3))

EXPANDED_CONDITIONS: list[tuple[int, str, str, str]] = [
    (7, "independent", "z", "matched"),
    (7, "independent", "x", "matched"),
    (7, "shared", "z", "matched"),
    (7, "shared", "x", "matched"),
    (7, "independent", "z", "regime"),
    (7, "independent", "x", "regime"),
    (7, "shared", "z", "regime"),
    (7, "shared", "x", "regime"),
    (7, "independent", "z", "row_burst"),
    (7, "independent", "x", "row_burst"),
    (7, "shared", "z", "row_burst"),
    (7, "shared", "x", "row_burst"),
    (11, "independent", "z", "matched"),
    (11, "independent", "x", "matched"),
    (11, "shared", "z", "matched"),
    (11, "shared", "x", "matched"),
    (11, "shared", "x", "regime"),
    (11, "shared", "x", "row_burst"),
    (15, "shared", "x", "matched"),
]


def score_matched_5120(batches_dir: Path) -> dict[str, Any]:
    labels_npz = np.load(batches_dir.parent / "circuit_labels.npz")
    out: dict[str, Any] = {}
    for d in (7, 11):
        files = sorted(batches_dir.glob(f"b*_d{d:02d}.npz"))
        assert len(files) == 40
        truth = labels_npz[f"truth_d{d:02d}"].astype(np.uint8)
        old_ren_pred = labels_npz[f"old_renewal_d{d:02d}"].astype(np.uint8)
        preds = np.stack([np.load(f)["completed"].astype(np.uint8) for f in files], axis=0)
        completed = preds != truth[:, :, None]
        assert int(((old_ren_pred != truth) != completed[:, :, 0]).sum()) == 0
        batch_means = completed.mean(axis=1)
        total_shots = int(completed.shape[0] * completed.shape[1])

        def _contrast(idx_neg: int, idx_pos: int, seed: int) -> dict[str, Any]:
            diff = batch_means[:, idx_neg] - batch_means[:, idx_pos]
            ci = rq.paired_cluster_ci(diff, family=6)
            pval = rq.paired_signflip_pvalue(diff, reps=20000, seed=seed)
            disc = rq.pair_discordance(
                completed[:, :, idx_neg].reshape(-1), completed[:, :, idx_pos].reshape(-1)
            )
            return {
                "point_pp": 100.0 * ci["point"],
                "lo_pp": 100.0 * ci["lo"],
                "hi_pp": 100.0 * ci["hi"],
                "a_only": disc["a_only"],
                "b_only": disc["b_only"],
                "pvalue": pval,
            }

        out[str(d)] = {
            "shots": total_shots,
            "errors": {a: int(completed[:, :, i].sum()) for i, a in enumerate(ARMS)},
            "contrasts": {
                "renewal_temporal_gain": _contrast(2, 0, seed=100 + d),
                "hmm_temporal_gain": _contrast(3, 1, seed=200 + d),
                "renewal_vs_hmm": _contrast(1, 0, seed=300 + d),
            },
        }
    assert out["7"]["errors"] == {"renewal": 241, "hmm": 241, "renewal_off": 299, "hmm_off": 300}
    assert out["11"]["errors"] == {"renewal": 172, "hmm": 170, "renewal_off": 302, "hmm_off": 305}
    return out


def score_expanded_48640(data_dir: Path) -> dict[str, Any]:
    results = {}
    for d, layout, basis, prof in EXPANDED_CONDITIONS:
        key = f"d{d:02d}_{layout}_{basis}_{prof}"
        comp = np.array([np.load(data_dir / key / f"b{b:03d}.npz")["completed_err"].astype(bool) for b in BATCHES_40])
        oldr = np.array([np.load(data_dir / key / f"b{b:03d}.npz")["old_ren_err"].astype(bool) for b in BATCHES_40])
        assert int((oldr != comp[:, :, 0]).sum()) == 0
        diff_mem = comp[:, :, 2].mean(axis=1) - comp[:, :, 0].mean(axis=1)
        diff_hr = comp[:, :, 1].mean(axis=1) - comp[:, :, 0].mean(axis=1)
        ci_mem = rq.bonferroni_t_interval(diff_mem, family=1)
        ci_hr = rq.bonferroni_t_interval(diff_hr, family=1)
        results[key] = {
            "shots": int(comp.shape[0] * comp.shape[1]),
            "renewal_pct": 100.0 * float(comp[:, :, 0].mean()),
            "hmm_pct": 100.0 * float(comp[:, :, 1].mean()),
            "renewal_off_pct": 100.0 * float(comp[:, :, 2].mean()),
            "mem_gain_pp": 100.0 * ci_mem["mean"],
            "hmm_minus_ren_pp": 100.0 * ci_hr["mean"],
            "hmm_minus_ren_ci95": [100.0 * ci_hr["lo"], 100.0 * ci_hr["hi"]],
        }
    return {"total_circuits": 2560 * len(EXPANDED_CONDITIONS), "conditions": results}


def verify_archived_276k(analysis_path: Path) -> dict[str, Any]:
    analysis = json.loads(analysis_path.read_text(encoding="utf-8"))
    total_shots = sum(c["counts"]["n"] for c in analysis["conditions"].values())
    assert total_shots == 276480
    indep_hmm_wins = sum(
        1 for k, c in analysis["cells"].items()
        if ("_independent_z_" in k or "_independent_x_" in k) and (c["hmm_errors"] < c["renewal_errors"])
    )
    shx_ren_wins = sum(
        1 for k, c in analysis["cells"].items()
        if "_shared_x_" in k and (c["renewal_errors"] < c["hmm_errors"])
    )
    assert indep_hmm_wins == 16 and shx_ren_wins == 9
    return {
        "total_circuits": total_shots,
        "independent_hmm_wins": f"{indep_hmm_wins}/18",
        "shared_x_renewal_wins": f"{shx_ren_wins}/9",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summarize-only", action="store_true", help="Verify & print archived replay audits")
    args = parser.parse_args()
    _ = args

    m5120 = score_matched_5120(ROOT / "data" / "circuit_replay" / "batches")
    exp48k = score_expanded_48640(ROOT / "data" / "expanded_replay")
    arch276k = verify_archived_276k(ROOT / "data" / "scaling_summary" / "scaling_analysis.json")

    print("Experiment 07 — Matched Replay & Mismatch Verification PASSED")
    for d in ("7", "11"):
        g = m5120[d]["contrasts"]["renewal_temporal_gain"]
        hr = m5120[d]["contrasts"]["renewal_vs_hmm"]
        print(
            f"  Matched d={d:2s} (2,560 shots): temporal gain={g['point_pp']:+.2f} pp "
            f"[{g['lo_pp']:+.2f}, {g['hi_pp']:+.2f}] | HMM-Renewal={hr['point_pp']:+.2f} pp (p={hr['pvalue']:.3f})"
        )
    print(f"  Expanded 19-condition replay: {exp48k['total_circuits']:,} paired circuits verified (0 renewal mismatches)")
    print(
        f"  Archived 120-batch scaling: {arch276k['total_circuits']:,} circuits verified "
        f"(HMM lower in {arch276k['independent_hmm_wins']} independent; Renewal lower in {arch276k['shared_x_renewal_wins']} shared_x)"
    )


if __name__ == "__main__":
    main()
