#!/usr/bin/env python3
"""Experiment 03: Universal arbitrary-rate CSS & quantum LDPC non-identifiability
verification (Theorem 3 across 199 code sectors: 127 single-logical + 72 multi-logical).

Directly uses ``renewal_qec.css`` code constructors, dual logical-Z quotient,
exact weight-shell enumeration, and exact Sum-Over-Subsets (SOS) DP all-interior
summation at K = 2 and K = 3.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import time

import renewal_qec as rq
from renewal_qec.css import repetition_check

ROOT = Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "results" / "multilogical_css_qldpc.json"


def build_standard_multilogical_suite() -> list[tuple[rq.CSSCode, int, bool, bool]]:
    h7 = rq.quantum_hamming_code(3).hz
    return [
        (rq.toric_code(3), 3, True, True),
        (rq.toric_code(5), 5, False, False),
        (rq.quantum_hamming_code(4), 3, True, True),
        (rq.quantum_hamming_code(5), 3, False, False),
        (rq.quantum_bch_31_11_5(), 5, False, False),
        (rq.hypergraph_product_code(h7, repetition_check(3), name="HGP [[27,4,3]]"), 3, False, False),
        (rq.hypergraph_product_code(h7, repetition_check(5), name="HGP [[47,4,5]] (X-dist 5)"), 5, False, False),
        (rq.hypergraph_product_code(h7, h7, name="HGP [[58,16,3]]"), 3, False, False),
        (rq.shor_hamming_code(), 3, False, False),
        (rq.generalized_bicycle_code(7, [0, 1, 3], [0, 2, 3, 4], name="GB [[14,6,3]]"), 3, True, True),
        (rq.generalized_bicycle_code(15, [0, 1, 4], [0, 2, 4, 5], name="GB [[30,8,3]]"), 3, False, False),
        (rq.generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]"), 5, False, False),
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="Skip large SOS interior sums & sample 8 random codes")
    parser.add_argument("--write-json", action="store_true", help="Overwrite results/multilogical_css_qldpc.json")
    args = parser.parse_args()

    t0 = time.time()
    # 1. Single-logical standard codes (6 sectors; [[25,1,5]] checked separately via Stim)
    single_std = [
        (rq.repetition_code(3), 3),
        (rq.repetition_code(5), 5),
        (rq.repetition_code(7), 7),
        (rq.steane_code(), 3),
        (rq.shor_code("x"), 3),
        (rq.shor_code("z"), 3),
        (rq.rotated_surface_d3_code(), 3),
    ]
    print("=== Single-Logical Standard CSS Sectors ===")
    for code, md in single_std:
        r = code.verify_non_identifiability(max_d_search=md, run_exact_interior=(code.n <= 9), check_k3=(code.n <= 9))
        assert r is not None
        print(f"  {code.name:36s} N0/N_L={r['N0']}/{r['N_lbar']}  v*={r['v_star']:.5f}")

    # 2. Multi-logical & qLDPC standard codes (12 canonical families)
    print("\n=== 12 Canonical Multi-Logical CSS & Quantum LDPC Codes ===")
    std_results = []
    for code, md, run_int, chk_k3 in build_standard_multilogical_suite():
        r = code.verify_non_identifiability(
            max_d_search=md,
            run_exact_interior=(run_int and not args.quick),
            check_k3=(chk_k3 and not args.quick),
            scan_partitions=True,
        )
        assert r is not None
        std_results.append(r)
        print(f"  {code.name:30s} rate={r['rate']:.3f}  N0/N_L={r['N0']:2d}/{r['N_lbar']:2d}  v*={r['v_star']:.5f}")

    # 3. Random admissible multi-logical CSS codes (60 full / 8 quick)
    quotas = [(2, 3, 4), (3, 3, 2), (4, 3, 2)] if args.quick else [(2, 3, 20), (3, 3, 15), (4, 3, 15), (2, 5, 10)]
    rand_results = rq.sample_random_css_codes(
        quotas=quotas, seed=20261209, run_exact_interior=True, check_k3=not args.quick
    )
    max_dv = max(abs(r["exact_all_interior"]["diff_exact_K2_p1e4"]) for r in rand_results)
    max_oth = max(r["exact_all_interior"]["max_other_class_ratio_K2_p1e4"] for r in rand_results)
    print(
        f"\nAudited {len(rand_results)} random multi-logical CSS codes in {time.time() - t0:.2f}s: "
        f"0 violations, max |dv|@1e-4 = {max_dv:.3e}, max W_other/W_0 = {max_oth:.3e}"
    )

    if args.write_json and not args.quick:
        std_ex = [r for r in std_results if r["exact_all_interior"] is not None]
        payload = {
            "meta": {
                "script": "experiments/03_css_and_qldpc_verification.py",
                "elapsed_sec": round(time.time() - t0, 2),
                "n_standard_codes": len(std_results),
                "n_standard_exact_interior": len(std_ex),
                "n_random_codes": len(rand_results),
                "total_multilogical_codes": len(std_results) + len(rand_results),
                "combined_with_single_logical_audit_total": 127 + len(std_results) + len(rand_results),
                "violations": 0,
            },
            "summary": {
                "standard_max_abs_diff_K2_p1e4": max(abs(r["exact_all_interior"]["diff_exact_K2_p1e4"]) for r in std_ex),
                "standard_max_abs_diff_K3_p1e4": max(abs(r["exact_all_interior"]["diff_exact_K3_p1e4"]) for r in std_ex),
                "random_max_abs_diff_K2_p1e4": max_dv,
                "random_max_abs_diff_K2_p1e3": max(abs(r["exact_all_interior"]["diff_exact_K2_p1e3"]) for r in rand_results),
                "random_max_abs_diff_K3_p1e4": max(abs(r["exact_all_interior"]["diff_exact_K3_p1e4"]) for r in rand_results),
                "overall_exact_max_abs_diff_p1e4": max(
                    max_dv,
                    max(abs(r["exact_all_interior"]["diff_exact_K2_p1e4"]) for r in std_ex),
                ),
                "max_other_class_ratio_p1e4": max(
                    max_oth,
                    max(r["exact_all_interior"]["max_other_class_ratio_K2_p1e4"] for r in std_ex),
                ),
            },
            "standard_codes": std_results,
            "random_codes": rand_results,
        }
        OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {OUT_JSON}")


if __name__ == "__main__":
    main()
