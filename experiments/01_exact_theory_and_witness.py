#!/usr/bin/env python3
"""Experiment 01: Exact rational verification of Corollary S1 (three-round witness
and minimax excess-risk floor 3809/469476), Theorem S1 (two-round switching),
Propositions S7-S8 (noiseless and noisy-readout identification), Theorem S11
(finite-sample interval bounds), and the complete 8x8 two-round transition matrix.

Reproduces ``results/exact_theory_verification.json`` using ``renewal_qec.exact``.
"""

from __future__ import annotations

import json
from pathlib import Path

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "exact_theory_verification.json"


def main() -> None:
    report = rq.verify_all_exact_claims()
    full_a = rq.two_round_full_8x8_table(rq.LAW_A)
    full_b = rq.two_round_full_8x8_table(rq.LAW_B)
    assert full_a == full_b
    n_nonzero = sum(1 for row in full_a for cell in row if cell > 0)
    assert n_nonzero == 27

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    w = report["three_round_witness"]
    t2 = report["two_round_theorem"]
    print("Experiment 01 — Exact Rational Theory Verification PASSED")
    print(f"  Full 8x8 two-round tables identical: True ({n_nonzero} nonzero entries = 1/27)")
    print(f"  Law A posterior P(X_L | 00,00,00): {w['posterior_X123_A']} ({w['posterior_X123_A_float']:.4%})")
    print(f"  Law B posterior P(I   | 00,00,00): {w['posterior_I_B']} ({w['posterior_I_B_float']:.4%})")
    print(f"  Minimax regret floor: {w['minimax_excess_risk']} ({w['minimax_excess_risk_pp']:.4f} pp)")
    print(f"  Two-round refractory risk gain: {t2['refractory_excess_risk']}")
    print(f"Saved {OUT_JSON}")


if __name__ == "__main__":
    main()
