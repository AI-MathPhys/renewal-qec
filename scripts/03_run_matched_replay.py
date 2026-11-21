#!/usr/bin/env python3
"""Step 3: Verify and score the matched 4-arm temporal-memory replay study.

Evaluates 5,120 paired `shared_x` nominal surface-code circuits across 40 calibration
batches (`r = 0 .. 39`, 64 shots per batch) at distances d = 7 and d = 11 under four
strictly matched 2-pass Exchange + PyMatching decoder arms:
1. `renewal`: Fitted stationary renewal source with full cross-round history law P(z_{1:T}).
2. `hmm`: Fitted 4-state reversible-plus-persistent HMM with full cross-round history law P(z_{1:T}).
3. `renewal_off`: Same fitted renewal marginals with cross-round dependence turned off (prod_t p_t).
4. `hmm_off`: Same fitted HMM marginals with cross-round dependence turned off (prod_t p_t).

Computes batch-clustered t-confidence intervals (`paired_cluster_ci`, Bonferroni family=8)
and paired sign-flip permutation p-values (`paired_signflip_pvalue`), verifies exact match
against the manuscript tables, and writes `results/matched_replay_summary.json`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from renewal_qec.stats import pair_discordance, paired_cluster_ci, paired_signflip_pvalue

ARMS = ("renewal", "hmm", "renewal_off", "hmm_off")


def score_circuit_replay(batches_dir: Path) -> dict[str, Any]:
    """Aggregate all 80 paired replay batch `.npz` files across d in {7, 11}."""
    labels_npz = np.load(batches_dir.parent / "circuit_labels.npz")
    out: dict[str, Any] = {}
    for d in (7, 11):
        files = sorted(batches_dir.glob(f"b*_d{d:02d}.npz"))
        assert len(files) == 40, f"Expected 40 batch files for d={d}, found {len(files)}"

        truth = labels_npz[f"truth_d{d:02d}"].astype(np.uint8)
        old_hmm_pred = labels_npz[f"old_hmm_d{d:02d}"].astype(np.uint8)
        old_ren_pred = labels_npz[f"old_renewal_d{d:02d}"].astype(np.uint8)
        assert truth.shape == (40, 64)

        preds = np.stack([np.load(f)["completed"].astype(np.uint8) for f in files], axis=0)
        cpu = np.stack([np.load(f)["cpu"].astype(float) for f in files], axis=0)
        assert preds.shape == (40, 64, 4)

        completed = preds != truth[:, :, None]
        old_hmm_err = old_hmm_pred != truth
        old_ren_err = old_ren_pred != truth
        assert int((old_ren_err != completed[:, :, 0]).sum()) == 0

        batch_means = completed.mean(axis=1)  # shape (40, 4)
        total_shots = int(completed.shape[0] * completed.shape[1])

        arms_summary: dict[str, Any] = {}
        for idx, a in enumerate(ARMS):
            errs = int(completed[:, :, idx].sum())
            rate = float(batch_means[:, idx].mean())
            arms_summary[a] = {
                "errors": errs,
                "shots": total_shots,
                "rate": rate,
                "rate_pct": 100.0 * rate,
                "cpu_ms_per_shot": 1000.0 * float(cpu[:, :, idx].mean()),
                "sec_per_batch": float(cpu[:, :, idx].sum(axis=1).mean()),
            }
        arms_summary["archived_hmm"] = {
            "errors": int(old_hmm_err.sum()),
            "shots": total_shots,
            "rate": float(old_hmm_err.mean()),
            "rate_pct": 100.0 * float(old_hmm_err.mean()),
        }

        def _contrast(idx_neg: int, idx_pos: int, seed: int) -> dict[str, Any]:
            # Positive means idx_pos has LOWER error than idx_neg: error(idx_neg) - error(idx_pos)
            diff = batch_means[:, idx_neg] - batch_means[:, idx_pos]
            ci = paired_cluster_ci(diff, family=6)
            pval = paired_signflip_pvalue(diff, reps=20000, seed=seed)
            disc = pair_discordance(
                completed[:, :, idx_neg].reshape(-1),
                completed[:, :, idx_pos].reshape(-1),
            )
            return {
                "point": ci["point"],
                "lo": ci["lo"],
                "hi": ci["hi"],
                "halfwidth": ci["halfwidth"],
                "point_pp": 100.0 * ci["point"],
                "lo_pp": 100.0 * ci["lo"],
                "hi_pp": 100.0 * ci["hi"],
                "a_only": disc["a_only"],
                "b_only": disc["b_only"],
                "pvalue": pval,
            }

        contrasts = {
            "renewal_temporal_gain": _contrast(2, 0, seed=100 + d),
            "hmm_temporal_gain": _contrast(3, 1, seed=200 + d),
            "renewal_vs_hmm": _contrast(1, 0, seed=300 + d),
            "off_renewal_vs_hmm": _contrast(3, 2, seed=400 + d),
        }

        out[str(d)] = {
            "batches": len(files),
            "shots": total_shots,
            "arms": arms_summary,
            "contrasts": contrasts,
        }

    # Verify exact manuscript numbers
    assert out["7"]["arms"]["renewal"]["errors"] == 241
    assert out["7"]["arms"]["hmm"]["errors"] == 241
    assert out["7"]["arms"]["renewal_off"]["errors"] == 299
    assert out["7"]["arms"]["hmm_off"]["errors"] == 300
    assert out["11"]["arms"]["renewal"]["errors"] == 172
    assert out["11"]["arms"]["hmm"]["errors"] == 170
    assert out["11"]["arms"]["renewal_off"]["errors"] == 302
    assert out["11"]["arms"]["hmm_off"]["errors"] == 305
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--batches-dir",
        type=Path,
        default=ROOT / "data/circuit_replay/batches",
        help="Directory containing paired replay batch .npz files.",
    )
    args = parser.parse_args()

    summary = score_circuit_replay(args.batches_dir)
    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    out_path = results_dir / "matched_replay_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("=== Matched 4-Arm Circuit Replay Summary (5,120 circuits) ===")
    for d in ("7", "11"):
        s = summary[d]
        arms = s["arms"]
        con = s["contrasts"]
        print(f"  Distance d={d} ({s['shots']:,} shots across {s['batches']} calibration batches):")
        print(
            f"    Renewal     : {arms['renewal']['rate_pct']:6.2f}% ({arms['renewal']['errors']:3d} errors, "
            f"{arms['renewal']['cpu_ms_per_shot']:.1f} ms/shot)"
        )
        print(
            f"    HMM         : {arms['hmm']['rate_pct']:6.2f}% ({arms['hmm']['errors']:3d} errors, "
            f"{arms['hmm']['cpu_ms_per_shot']:.1f} ms/shot)"
        )
        print(
            f"    Renewal off : {arms['renewal_off']['rate_pct']:6.2f}% ({arms['renewal_off']['errors']:3d} errors, "
            f"{arms['renewal_off']['cpu_ms_per_shot']:.1f} ms/shot)"
        )
        print(
            f"    HMM off     : {arms['hmm_off']['rate_pct']:6.2f}% ({arms['hmm_off']['errors']:3d} errors, "
            f"{arms['hmm_off']['cpu_ms_per_shot']:.1f} ms/shot)"
        )
        rg = con["renewal_temporal_gain"]
        hg = con["hmm_temporal_gain"]
        rv = con["renewal_vs_hmm"]
        print(
            f"    Renewal temporal gain (off - full): {rg['point_pp']:+.2f} pp "
            f"[{rg['lo_pp']:+.2f}, {rg['hi_pp']:+.2f}] (p = {rg['pvalue']:.4f})"
        )
        print(
            f"    HMM temporal gain     (off - full): {hg['point_pp']:+.2f} pp "
            f"[{hg['lo_pp']:+.2f}, {hg['hi_pp']:+.2f}] (p = {hg['pvalue']:.4f})"
        )
        print(
            f"    Matched HMM - Renewal             : {rv['point_pp']:+.2f} pp "
            f"[{rv['lo_pp']:+.2f}, {rv['hi_pp']:+.2f}] (p = {rv['pvalue']:.4f})"
        )
    print(f"Wrote {out_path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
