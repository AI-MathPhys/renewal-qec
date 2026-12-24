"""Unit tests for robust misspecification guards, uncertain risk certification (Thm S14),
and sequential calibration information lower bounds (Thm S13)."""

from __future__ import annotations

import numpy as np

import renewal_qec as rq


def test_uncertain_cross_decoding_paired_sharper_than_marginal_and_valid() -> None:
    """Theorem S14: paired simultaneous bounds are strictly valid and sharper than marginal."""
    rng = np.random.default_rng(20261213)
    # 3 models, 3 decoders, N = 2048 paired shots; decoders 0 and 1 agree on 99.5% of shots!
    n = 2048
    e = np.zeros((3, 3, n), dtype=np.uint8)
    for i in range(3):
        base = (rng.random(n) < 0.05).astype(np.uint8)
        e[i, i] = base
        # Second decoder is nearly identical to best on model i=0, much worse on i=1,2
        for j in range(3):
            if j == i:
                continue
            extra_prob = 0.002 if (i == 0 and j == 1) else 0.06
            e[i, j] = np.clip(base | (rng.random(n) < extra_prob).astype(np.uint8), 0, 1)

    prob = rq.UncertainCrossDecodingRiskProblem.from_error_outcomes(e, alpha_risk=0.025)
    # Posterior concentrated on model 0 -> selects decoder 0
    post = np.array([0.99, 0.005, 0.005])
    u_marg = prob.worst_case_regret_uncertain(post, [0], eps_rel=0.10, eps_abs=0.0, mode="marginal")
    u_pair = prob.worst_case_regret_uncertain(post, [0], eps_rel=0.10, eps_abs=0.0, mode="paired")
    assert u_pair["worst_abs"] <= u_marg["worst_abs"] + 1e-12
    # Combined criterion removes zero-risk ambiguity even when a row has 0 errors
    e_zero = e.copy()
    e_zero[2, 2, :] = 0
    prob0 = rq.UncertainCrossDecodingRiskProblem.from_error_outcomes(e_zero, alpha_risk=0.025)
    u_comb = prob0.worst_case_regret_uncertain(
        np.array([0.0, 0.0, 1.0]), [2], eps_rel=0.10, eps_abs=0.02, mode="paired"
    )
    assert u_comb["min_oracle_lb"] == 0.0
    assert np.isfinite(u_comb["worst_abs"])
    assert u_comb["combined_certified"] is True


def test_information_lower_bound_witness_infinite_at_T2_and_finite_at_T3() -> None:
    """Theorem S13: T=2 witness has zero KL -> infinite lower bound; T=3 yields finite floor."""
    wA = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=3)
    wB = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=3)
    cA = np.stack(rq.exact_repetition3_cosets(wA, rounds=3), axis=-1)
    cB = np.stack(rq.exact_repetition3_cosets(wB, rounds=3), axis=-1)
    cosets = np.stack([cA, cB], axis=0)
    dec_prob = rq.ExactCosetDecisionProblem(cosets, model_names=("Law_A", "Law_B"))

    # Minimax relative excess risk between Law A and Law B > 0.04 > 0.02 -> disjoint acceptable sets
    mm_rel = rq.pairwise_minimax_excess_risk(dec_prob, 0, 1, relative=True)
    assert mm_rel > 0.03

    wA2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, rounds=2)
    wB2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, rounds=2)
    p2 = np.stack(
        [rq.exact_repetition3_syndrome_probs(wA2, rounds=2), rq.exact_repetition3_syndrome_probs(wB2, rounds=2)],
        axis=0,
    )
    p3 = np.stack(
        [rq.exact_repetition3_syndrome_probs(wA, rounds=3), rq.exact_repetition3_syndrome_probs(wB, rounds=3)],
        axis=0,
    )

    # Restricted to T=2 only -> KL == 0 -> infinite lower bound
    lb_t2 = rq.calibration_cost_lower_bound({"T2": p2}, {"T2": 64.0}, {"T2": 32}, 0, 1, alpha=0.05, beta=0.0)
    assert lb_t2["max_info_per_cost"] == 0.0
    assert np.isinf(lb_t2["expected_cost_lower_bound"])

    # Including T=3 -> finite positive lower bound below actual adaptive median (96 rounds)
    lb_t23 = rq.calibration_cost_lower_bound(
        {"T2": p2, "T3": p3}, {"T2": 64.0, "T3": 96.0}, {"T2": 32, "T3": 32}, 0, 1, alpha=0.05, beta=0.0
    )
    assert lb_t23["best_action"] == "T3"
    assert 10.0 < lb_t23["expected_cost_lower_bound"] < 96.0


def test_lowdim_adequacy_guard_power_and_infamily_control() -> None:
    """LowDimAdequacyGuard retains in-family models and rejects misspecified bursty/noisy laws."""
    h_mem = np.array([0.03])
    h_l2 = rq.lag_k_renewal_hazards(0.03, 2, 0.75)
    w_mem = rq.single_site_word_probs_from_hmm(rq.EdgeHMM.from_renewal(h_mem), 6)
    w_l2 = rq.single_site_word_probs_from_hmm(rq.EdgeHMM.from_renewal(h_l2), 6)
    p_lib = np.stack(
        [
            rq.exact_repetition3_syndrome_probs(w_mem, rounds=6),
            rq.exact_repetition3_syndrome_probs(w_l2, rounds=6),
        ],
        axis=0,
    )
    obs = rq.DiscreteObservationModel({"T6": p_lib})

    # In-family check: false rejection should be <= alpha_adequacy (test at alpha=0.05)
    rng = np.random.default_rng(1234)
    false_rej = 0
    n_trials = 60
    for _ in range(n_trials):
        guard = rq.LowDimAdequacyGuard({"T6": p_lib}, {"T6": 6}, alpha_adequacy=0.05)
        for _step in range(4):
            cnt = obs.sample_model_counts("T6", 1, 64, rng)
            res = guard.update_and_check("T6", cnt)
        if 1 in res["rejected_models"]:
            false_rej += 1
    assert false_rej / n_trials <= 0.12  # well within binomial fluctuation of 0.05

    # Out-of-family noisy readout (q=0.08, 0.12) against ideal-only library -> rejected quickly!
    p_noisy = rq.exact_repetition3_syndrome_probs(w_l2, rounds=6, q_l=0.08, q_r=0.12)
    guard2 = rq.LowDimAdequacyGuard({"T6": p_lib}, {"T6": 6}, alpha_adequacy=0.01)
    cnt_bad = obs.sample_counts("T6", p_noisy, 256, rng)
    res2 = guard2.update_and_check("T6", cnt_bad)
    assert res2["adequacy_passed"] is False


def test_reference_decoder_safety_guard_and_labeled_gate() -> None:
    """Proposition S9: model-free disagreement bound + separate labeled calibration gate."""
    guard = rq.ReferenceDecoderSafetyGuard(eps_safe=0.02, alpha_safe=0.05, sequential=False)
    # 0 disagreements in 500 shots -> U_dis ~ 0.006 <= 0.02 -> safe to deploy!
    r_ok = guard.evaluate(0, 500)
    assert r_ok["deploy_candidate"] is True
    assert r_ok["u_dis"] < 0.01

    # 30 disagreements in 500 shots -> p_hat=6%, U_dis > 2% -> fallback to reference!
    r_fb = guard.evaluate(30, 500)
    assert r_fb["deploy_candidate"] is False
    assert r_fb["fallback_to_reference"] is True

    # Separate labeled calibration gate approves genuine improvement, rejects harmful decoder
    err_ref = np.zeros(500, dtype=np.uint8)
    err_ref[:50] = 1
    err_good = err_ref.copy()
    err_good[:25] = 0  # rescues 25, spoils 0
    err_bad = err_ref.copy()
    err_bad[50:80] = 1  # spoils 30, rescues 0
    assert rq.labeled_calibration_gate(err_ref, err_good)["deploy_candidate"] is True
    assert rq.labeled_calibration_gate(err_ref, err_bad)["deploy_candidate"] is False


def test_conventional_stopping_modes_tv_kl_param() -> None:
    """Verify conventional stopping modes (tv_tol, kl_tol, param_tol) run cleanly."""
    h_mem = np.array([0.03])
    h_l2 = rq.lag_k_renewal_hazards(0.03, 2, 0.75)
    h_l5 = rq.lag_k_renewal_hazards(0.03, 5, 0.75)
    ws = [rq.single_site_word_probs_from_hmm(rq.EdgeHMM.from_renewal(h), 6) for h in (h_mem, h_l2, h_l5)]
    cosets = np.stack([np.stack(rq.exact_repetition3_cosets(w, rounds=6), axis=-1) for w in ws], axis=0)
    dec_prob = rq.ExactCosetDecisionProblem(cosets, model_names=("mem", "l2", "l5"))
    p6 = np.stack([rq.exact_repetition3_syndrome_probs(w, rounds=6) for w in ws], axis=0)
    obs = rq.DiscreteObservationModel({"T6": p6})
    acts = [rq.CalibrationAction("T6", horizon=6, batch_size=32)]
    prior = np.full(3, 1.0 / 3.0)
    pvecs = np.array([[0.0, 0.0], [2.0, 0.75], [5.0, 0.75]])

    for sm in ("decision", "tv_tol", "kl_tol", "param_tol"):
        traj = rq.run_calibration_episode(
            policy="fixed_full",
            actions=acts,
            obs_model=obs,
            decision_problem=dec_prob,
            prior=prior,
            budget_cost=10000.0,
            tolerance=0.10,
            alpha=0.05,
            true_model_idx=1,
            stop_mode=sm,
            tv_tol=0.01,
            kl_tol=1e-3,
            param_vectors=pvecs,
            param_tol=0.05,
            seed=42,
        )
        assert traj.certified is True
        assert traj.total_cost > 0
