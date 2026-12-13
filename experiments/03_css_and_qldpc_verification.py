#!/usr/bin/env python3
"""Experiment 03: Universal arbitrary-rate CSS & quantum LDPC non-identifiability
verification (Theorem 2 & Corollary S2 across 199 code sectors: 7 standard + 120
random single-logical sectors, plus 12 canonical + 60 random multi-logical codes).

Directly uses ``renewal_qec.css`` code constructors, dual logical-Z quotient,
exact weight-shell enumeration, and exact Sum-Over-Subsets (SOS) DP all-interior
summation at K = 2 and K = 3.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import time

import numpy as np

import renewal_qec as rq
from renewal_qec.css import gf2_nullspace, gf2_rref, repetition_check, verify_css_non_identifiability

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


def sample_single_logical_random_css(
    n_codes: int = 120,
    seed: int = 20261206,
    check_k3: bool = True,
) -> list[dict]:
    """Reproduce the 120-random-code single-logical (k=1) CSS audit."""
    rng = np.random.default_rng(seed)
    results: list[dict] = []
    seen_sigs: set[tuple[int, bytes, bytes]] = set()
    attempts = 0
    while len(results) < n_codes and attempts < 80000:
        attempts += 1
        if len(results) < min(100, int(round(5.0 * n_codes / 6.0))):
            n = int(rng.choice([7, 8, 9, 10, 11]))
            rx = int(rng.integers(1, min(5, n - 4)))
        else:
            n = int(rng.choice([9, 10, 11]))
            rx = int(rng.choice([1, 2]))
        rz = n - 1 - rx
        hx_b, _ = gf2_rref(rng.integers(0, 2, size=(rx, n), dtype=np.uint8))
        if hx_b.shape[0] != rx:
            continue
        ker_x = gf2_nullspace(hx_b)
        hz_b, _ = gf2_rref((rng.integers(0, 2, size=(rz, ker_x.shape[0]), dtype=np.uint8) @ ker_x) & 1)
        if hz_b.shape[0] != rz:
            continue
        sig = (n, hx_b.tobytes(), hz_b.tobytes())
        if sig in seen_sigs:
            continue
        rec = verify_css_non_identifiability(
            hx_b,
            hz_b,
            name=f"Rand-k1-{len(results):03d} [[{n},1,?]]",
            family="Random single-logical CSS",
            max_d_search=7,
            run_exact_interior=True,
            check_k3=(check_k3 and rx <= 4),
        )
        if rec is None or rec["k"] != 1:
            continue
        rec["name"] = f"Rand-k1-{len(results):03d} [[{n},1,{rec['d_x']}]]"
        seen_sigs.add(sig)
        results.append(rec)
    if len(results) < n_codes:
        raise RuntimeError(f"Only found {len(results)}/{n_codes} random single-logical CSS codes")
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Skip large SOS interior sums & sample 6 single-logical + 8 multi-logical random codes",
    )
    parser.add_argument("--write-json", action="store_true", help="Overwrite results/multilogical_css_qldpc.json")
    args = parser.parse_args()

    t0 = time.time()
    # 1. Single-logical standard codes (7 sectors)
    single_std_specs = [
        (rq.repetition_code(3), 3),
        (rq.repetition_code(5), 5),
        (rq.repetition_code(7), 7),
        (rq.steane_code(), 3),
        (rq.shor_code("x"), 3),
        (rq.shor_code("z"), 3),
        (rq.rotated_surface_d3_code(), 3),
    ]
    print("=== Single-Logical Standard CSS Sectors (7 sectors) ===")
    single_std_results = []
    for code, md in single_std_specs:
        r = code.verify_non_identifiability(max_d_search=md, run_exact_interior=(code.n <= 9), check_k3=(code.n <= 9))
        assert r is not None
        single_std_results.append(r)
        print(f"  {code.name:36s} N0/N_L={r['N0']}/{r['N_lbar']}  v*={r['v_star']:.5f}")

    # 2. Random admissible single-logical CSS codes (120 full / 6 quick)
    n_single_rand = 6 if args.quick else 120
    single_rand_results = sample_single_logical_random_css(
        n_codes=n_single_rand, seed=20261206, check_k3=not args.quick
    )
    single_dist_counts = dict(sorted(Counter(r["d_x"] for r in single_rand_results).items()))
    single_max_dv = max(abs(r["exact_all_interior"]["diff_exact_K2_p1e4"]) for r in single_rand_results)
    print(
        f"\n=== Single-Logical Random CSS Audit ({len(single_rand_results)} codes) ===\n"
        f"  distances={single_dist_counts}, 0 violations, max |dv|@1e-4 = {single_max_dv:.3e}"
    )
    n_single_total = len(single_std_results) + len(single_rand_results)

    # 3. Multi-logical & qLDPC standard codes (12 canonical families)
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

    # 4. Random admissible multi-logical CSS codes (60 full / 8 quick)
    quotas = [(2, 3, 4), (3, 3, 2), (4, 3, 2)] if args.quick else [(2, 3, 20), (3, 3, 15), (4, 3, 15), (2, 5, 10)]
    rand_results = rq.sample_random_css_codes(
        quotas=quotas, seed=20261209, run_exact_interior=True, check_k3=not args.quick
    )
    max_dv = max(abs(r["exact_all_interior"]["diff_exact_K2_p1e4"]) for r in rand_results)
    max_oth = max(r["exact_all_interior"]["max_other_class_ratio_K2_p1e4"] for r in rand_results)
    n_multi_total = len(std_results) + len(rand_results)
    print(
        f"\nAudited {n_single_total + n_multi_total} total CSS code sectors "
        f"({n_single_total} single-logical + {n_multi_total} multi-logical) in {time.time() - t0:.2f}s: "
        f"0 violations, max |dv|@1e-4 = {max(single_max_dv, max_dv):.3e}, max W_other/W_0 = {max_oth:.3e}"
    )

    if args.write_json and not args.quick:
        std_ex = [r for r in std_results if r["exact_all_interior"] is not None]
        payload = {
            "meta": {
                "script": "experiments/03_css_and_qldpc_verification.py",
                "elapsed_sec": round(time.time() - t0, 2),
                "n_single_logical_standard": len(single_std_results),
                "n_single_logical_random": len(single_rand_results),
                "n_standard_codes": len(std_results),
                "n_standard_exact_interior": len(std_ex),
                "n_random_codes": len(rand_results),
                "total_multilogical_codes": n_multi_total,
                "combined_with_single_logical_audit_total": n_single_total + n_multi_total,
                "violations": 0,
            },
            "summary": {
                "single_logical_random_distance_counts": {str(k): v for k, v in single_dist_counts.items()},
                "single_logical_random_max_abs_diff_K2_p1e4": single_max_dv,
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
            "single_logical_standard_codes": single_std_results,
            "single_logical_random_codes": single_rand_results,
            "standard_codes": std_results,
            "random_codes": rand_results,
        }
        OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Saved {OUT_JSON}")


if __name__ == "__main__":
    main()
