#!/usr/bin/env python3
"""Step 1: Verify all exact rational-arithmetic theoretical results and generate proof_table.tex.

Verifies:
- Proposition 1: Syndrome-difference moment inversion M = (1 - 2p)^2 and C_k = M(1 - 4p + 4p r_k).
- 3-Round Ambiguity Witness (Figure 1): Laws A ({2,5} with probs 2/3, 1/3) and B ({2,11} with probs 8/9, 1/9)
  have identical 7x7 two-round fault distributions and identical (M, C_1) = (1/9, -1/27), differ at
  C_2 (5/81 vs. 23/243), and induce opposite optimal logical recoveries on y = (00, 00, 00):
  X_1 X_2 X_3 (posterior 29/45) under Law A vs. I (posterior 1024/1755) under Law B.
- Corollary 1: Minimax excess logical risk floor 3809 / 469476 (~0.8113 pp) and 22,112-shot Hoeffding bound.
- Theorem 1 & Table 3: Two-round cubic decision boundary 2 b^3 = a c (a + c), refractory renewal
  excess risk 1/24 (5/12 -> 3/8), and persistent renewal nonzero-syndrome flip (X_1 X_2 -> X_3).
- Proposition 2 & Theorem 2: Exact cancellation of unknown check readout error rates q_L, q_R in
  interior check-change ratios and outward rational interval certification via Band.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from renewal_qec.exact import write_proof_table_tex, verify_all_exact_claims


def main() -> None:
    report = verify_all_exact_claims()

    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    out_json = results_dir / "exact_theory_verification.json"
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    tables_dir = ROOT / "results" / "tables"
    tables_dir.mkdir(parents=True, exist_ok=True)
    proof_tex = tables_dir / "proof_table.tex"
    write_proof_table_tex(proof_tex)

    w = report["three_round_witness"]
    t = report["two_round_theorem"]
    n = report["noisy_measurement_identification"]

    print("=== Exact Rational-Arithmetic Verification Summary ===")
    print(f"  Two-round 7x7 tables equal (Law A == Law B): {w['two_round_tables_equal']}")
    print(f"  Common moments (M, C_1): M = {w['M']}, C_1 = {w['C1']}")
    print(f"  Lag-2 cross-check moment C_2: Law A = {w['C2_A']}, Law B = {w['C2_B']}")
    print(
        f"  All-zero syndrome y=(00,00,00) posterior P(X_1 X_2 X_3 | y, A) = {w['posterior_X123_A']} "
        f"({w['posterior_X123_A_float']:.6f})"
    )
    print(
        f"  All-zero syndrome y=(00,00,00) posterior P(I | y, B)         = {w['posterior_I_B']} "
        f"({w['posterior_I_B_float']:.6f})"
    )
    print(
        f"  Minimax excess logical risk floor: {w['minimax_excess_risk']} "
        f"({w['minimax_excess_risk_pp']:.4f} percentage points)"
    )
    print(f"  Hoeffding sample size (5% two-sided error on C_2): {w['hoeffding_shots_5pct']:,} shots")
    print(
        f"  Refractory 2-round risk (p=1/3, h=(1/4,1/3,2/5)): "
        f"renewal={t['refractory_risk_renewal']} vs. iid={t['refractory_risk_iid']} "
        f"(excess={t['refractory_excess_risk']})"
    )
    print(
        f"  Noisy readout interval certification (q_L=1/20, q_R=1/10, eps=1/1250): "
        f"Law A [{n['band_A_lo']*1e3:.2f}, {n['band_A_hi']*1e3:.2f}]e-3, "
        f"Law B [{n['band_B_lo']*1e3:.2f}, {n['band_B_hi']*1e3:.2f}]e-3"
    )
    print(f"Wrote {out_json.relative_to(ROOT)} and {proof_tex.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
