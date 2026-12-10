#!/usr/bin/env python3
"""Quickstart showcase of the ``renewal-qec`` Python library.

Demonstrates all five core pillars in ~5 seconds:
  1. Exact three-round ambiguity witness (Laws A & B) & minimax floor.
  2. Arbitrary horizon-K minimax relative risk (Theorem 2).
  3. Arbitrary-rate multi-logical CSS & qLDPC Theorem 3 verification.
  4. Exact Markov-k surrogates for lag-K renewal processes.
  5. Exact MacWilliams FWHT Bayesian logical-coset decoding on [[9, 1, 3]]
     (when optional ``circuit`` extra is installed).
"""

from __future__ import annotations

import renewal_qec as rq


def main() -> None:
    print(f"=== renewal-qec v{rq.__version__} Quickstart ===\n")

    # 1. Exact 3-round ambiguity witness (Laws A vs B)
    post_a = rq.witness_all_zero_posteriors(rq.LAW_A)
    post_b = rq.witness_all_zero_posteriors(rq.LAW_B)
    tab_a = rq.two_round_full_8x8_table(rq.LAW_A)
    tab_b = rq.two_round_full_8x8_table(rq.LAW_B)
    print("1. Three-Round Ambiguity Witness (p = 1/3, r1 = 0):")
    print(f"   Full 8x8 adjacent-round matrices identical: {tab_a == tab_b}")
    print(f"   Law A posterior P(X_L | 00,00,00) = {post_a['p_X123']} ({float(post_a['p_X123']):.4%}) -> X_L")
    print(f"   Law B posterior P(I   | 00,00,00) = {post_b['p_I']} ({float(post_b['p_I']):.4%}) -> I")
    print(f"   Renewal-cone check (0.1, 0, 1.0): {rq.is_renewal_admissible_3round(0.1, 0.0, 1.0)} (strict tau > 0)")

    # 2. Arbitrary finite calibration horizon K (Theorem 2)
    h2 = rq.exact_horizon_k_minimax(K=2, p=1e-3)
    h4 = rq.exact_horizon_k_minimax(K=4, p=1e-3)
    print("\n2. Arbitrary Horizon-K Minimax Relative Excess Risk (p = 1e-3):")
    print(f"   K = 2: exact = {100*h2['minimax_rel_excess']:.2f}% (limit 10/(21K-7) = {100*h2['closed_form_rel_limit']:.2f}%)")
    print(f"   K = 4: exact = {100*h4['minimax_rel_excess']:.2f}% (limit 10/(21K-7) = {100*h4['closed_form_rel_limit']:.2f}%)")

    # 3. Arbitrary-rate multi-logical CSS & qLDPC Theorem 3
    print("\n3. Universal Arbitrary-Rate CSS & Quantum LDPC Theorem 3:")
    codes = [
        rq.toric_code(3),
        rq.quantum_hamming_code(4),
        rq.quantum_hamming_code(5),
        rq.generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]"),
    ]
    for code in codes:
        res = code.verify_non_identifiability(max_d_search=5)
        assert res is not None
        print(
            f"   {code.name:28s} rate={res['rate']:.3f}  "
            f"N0/N_L={res['N0']}/{res['N_lbar']}  v*={res['v_star']:.4f}  "
            f"(other leading classes: {res['n_other_nontrivial_leading']})"
        )

    # 4. Lag-2 renewal EdgeHMM & exact Markov-1 surrogate
    hz = rq.lag_k_renewal_hazards(rate_target=0.03, lag=2, return_prob=0.75)
    full_hmm = rq.EdgeHMM.from_renewal(hz)
    m1_surr = rq.markov_surrogate(full_hmm, order=1)
    print(f"\n4. Lag-2 Renewal Model (p=0.03, r1=0, r2=0.75): states={full_hmm.states}, Markov-1 states={m1_surr.states}")

    # 5. Optional exact MacWilliams FWHT Bayesian decoding on [[9, 1, 3]]
    try:
        from renewal_qec.exact_bayes import (
            exact_coset_weights_fwht,
            exact_truncation_regret,
            make_phenom_circuit,
        )
        from renewal_qec.fast_exchange import stationary_coupled_block

        circ = make_phenom_circuit(distance=3, rounds=4, q_meas=0.002, basis="z")
        blocks = circ.horizontal_blocks(shared=False)
        law_full = {1: stationary_coupled_block(full_hmm, width=1, theta=0.0)}
        law_m1 = {1: rq.markov_surrogate(law_full[1], order=1)}
        w0_f, w1_f, dets = exact_coset_weights_fwht(circ, blocks, law_full)
        w0_1, w1_1, _ = exact_coset_weights_fwht(circ, blocks, law_m1)
        reg = exact_truncation_regret(w0_f, w1_f, w0_1, w1_1)
        print(f"\n5. Exact MacWilliams FWHT Bayesian Decoding ([[9,1,3]], T=4, 2^{len(dets)} syndromes):")
        print(f"   Markov-1 risk = {100*reg['risk_prior']:.3f}%  ->  Full renewal = {100*reg['risk_full']:.3f}%  ({reg['ratio']:.2f}x reduction)")
    except ImportError:
        print("\n5. Install optional circuit extra (`pip install 'renewal-qec[circuit]'`) for exact surface-code FWHT.")


if __name__ == "__main__":
    main()
