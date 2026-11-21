#!/usr/bin/env python3
"""Step 4: Verify Google Quantum AI distance-29 repetition-code hardware transfer.

Evaluates out-of-sample detector hazard forecasting and causal edge-reweighted MWPM decoding
from acquisition block `sample_00` (8,192 training shots, 1,000 interior rounds, 28 detectors)
to `sample_01` (8,192 held-out test shots, 229,376,000 detector decisions) of Google Quantum AI's
distance-29 repetition-code Z-basis memory dataset (Zenodo `10.5281/zenodo.13273331`).

Verifies:
- Held-out Bernoulli detector log-loss:
  - Static hazard: 0.196280 nats/detector
  - Lag-1 hazard : 0.179728 nats/detector (captures 99.6% of the elapsed-age gain)
  - Age (gap<=16): 0.179660 nats/detector (paired improvement 0.016620 [0.016447, 0.016793] nats)
- Five-qubit (4-check) spatial restriction MWPM decoding (8,192 shots):
  - Static MWPM: 1,671 / 8,192 errors (20.40%)
  - Age-adjusted MWPM: 1,674 / 8,192 errors (20.43%), rescuing 226 and spoiling 229 shots
    (net paired difference -0.04 [-0.72, +0.65] pp)
- Full distance-29 MWPM decoding (2,048 shots): 0 vs. 0 logical errors.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from renewal_qec.hardware import summarize_hardware_archive


def verify_hardware_blocks(hw_dir: Path) -> None:
    """Verify consistency between the 32 raw evaluation blocks and `hardware_outcomes.npz`."""
    blocks = sorted((hw_dir / "blocks").glob("block_*.npz"))
    assert len(blocks) == 32, f"Expected 32 hardware blocks, found {len(blocks)}"
    outcomes = np.load(hw_dir / "hardware_outcomes.npz")

    d5_pred = np.stack([np.load(b)["d5"] for b in blocks], axis=0)
    d29_pred = np.stack([np.load(b)["d29"] for b in blocks], axis=0)
    assert d5_pred.shape == outcomes["d5"].shape == (32, 256, 2)
    assert d29_pred.shape == outcomes["d29"].shape == (32, 64, 2)
    # Pairwise disagreement between static and age predictions must equal pairwise disagreement of error indicators
    assert np.array_equal(
        d5_pred[:, :, 0] != d5_pred[:, :, 1],
        outcomes["d5"][:, :, 0] != outcomes["d5"][:, :, 1],
    )
    assert np.array_equal(
        d29_pred[:, :, 0] != d29_pred[:, :, 1],
        outcomes["d29"][:, :, 0] != outcomes["d29"][:, :, 1],
    )

    enc = json.loads((hw_dir / "encoding_check.json").read_text(encoding="utf-8"))
    assert enc["verified_shots"] == 32 and enc["detector_bits"] == 897792


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--hardware-dir",
        type=Path,
        default=ROOT / "data/hardware_replay",
        help="Directory containing sealed hardware transfer archives.",
    )
    args = parser.parse_args()

    verify_hardware_blocks(args.hardware_dir)
    summary = summarize_hardware_archive(args.hardware_dir)

    assert abs(summary["static_logloss"] - 0.196280) < 1e-6
    assert abs(summary["lag1_logloss"] - 0.179728) < 1e-6
    assert abs(summary["age_logloss"] - 0.179660) < 1e-6
    assert summary["subcode_d5"]["static_errors"] == 1671
    assert summary["subcode_d5"]["age_errors"] == 1674
    assert summary["subcode_d5"]["rescued"] == 226
    assert summary["subcode_d5"]["spoiled"] == 229
    assert summary["full_d29"]["static_errors"] == 0
    assert summary["full_d29"]["age_errors"] == 0

    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    out_path = results_dir / "hardware_transfer_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    lg = summary["logloss_gain"]
    sub = summary["subcode_d5"]
    print("=== Public Distance-29 Repetition-Code Hardware Transfer Summary ===")
    print(
        f"  Held-out detector decisions: {summary['detector_decisions']:,} "
        f"({summary['test_shots']:,} shots x {summary['interior_rounds']:,} rounds x {summary['detectors']} checks)"
    )
    print(f"  Static detector log-loss : {summary['static_logloss']:.6f} nats/detector")
    print(f"  Lag-1 detector log-loss  : {summary['lag1_logloss']:.6f} nats/detector")
    print(f"  Age (gap<=16) log-loss   : {summary['age_logloss']:.6f} nats/detector")
    print(
        f"  Paired log-loss reduction: {lg['point']:.6f} [{lg['lo']:.6f}, {lg['hi']:.6f}] nats "
        f"({lg['lag1_share']*100:.1f}% captured by lag-1)"
    )
    print(
        f"  5-qubit (4-check) MWPM   : Static={sub['static_rate_pct']:.2f}% ({sub['static_errors']} errors) "
        f"vs. Age={sub['age_rate_pct']:.2f}% ({sub['age_errors']} errors)"
    )
    print(
        f"  Shot-level changes       : {sub['rescued']} rescued, {sub['spoiled']} spoiled "
        f"(net {sub['gain_pp']['point']:+.2f} [{sub['gain_pp']['lo']:+.2f}, {sub['gain_pp']['hi']:+.2f}] pp)"
    )
    print(
        f"  Full d=29 MWPM ({summary['full_d29']['shots']:,} shots): "
        f"Static={summary['full_d29']['static_errors']} errors, Age={summary['full_d29']['age_errors']} errors"
    )
    print(f"Wrote {out_path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
