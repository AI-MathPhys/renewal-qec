"""Unit tests for renewal_qec.sequential_certification."""

from __future__ import annotations

import numpy as np

import renewal_qec as rq


def _build_witness_setup():
    pa3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 3)
    pb3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 3)
    w0_a, w1_a = rq.exact_repetition3_cosets(pa3, rounds=3)
    w0_b, w1_b = rq.exact_repetition3_cosets(pb3, rounds=3)
    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack([w0_a, w0_b], axis=0),
        np.stack([w1_a, w1_b], axis=0),
        model_names=("Law_A", "Law_B"),
    )
    obs = rq.DiscreteObservationModel({"T3": np.stack([w0_a + w1_a, w0_b + w1_b], axis=0)})
    return dec_prob, obs


def test_empty_confidence_set_cannot_certify():
    """Checklist item 7: empty confidence set MUST NEVER produce a certificate."""
    dec_prob, _ = _build_witness_setup()
    cert = rq.SequentialCertifier(prior=np.array([0.5, 0.5]), alpha=0.05)
    status = cert.check_certificate(
        dec_prob, tolerance=0.10, override_confidence_set=[]
    )
    assert not status.certified
    assert status.reason == "empty_confidence_set"
    assert np.isinf(status.risk_bound)

    # Also test natural empty set via zero likelihood under all candidates
    cert.update(np.array([-np.inf, -np.inf]))
    assert cert.confidence_set().size == 0
    st2 = cert.check_certificate(dec_prob, tolerance=0.50)
    assert not st2.certified
    assert st2.reason == "empty_confidence_set"


def test_anytime_confidence_set_empirical_coverage_under_optional_stopping():
    """Checklist item 6: true candidate stays in C_t at >= 1 - alpha (95%) under adaptive stopping."""
    dec_prob, obs = _build_witness_setup()
    actions = [rq.CalibrationAction("T3", horizon=3, batch_size=16)]
    alpha = 0.05
    n_reps = 400
    covered = 0
    valid_certs = 0
    n_certs = 0
    for rep in range(n_reps):
        true_idx = rep % 2
        traj = rq.run_calibration_episode(
            policy="fixed_full",
            actions=actions,
            obs_model=obs,
            decision_problem=dec_prob,
            prior=np.array([0.5, 0.5]),
            budget_cost=5000.0,
            tolerance=0.05,
            alpha=alpha,
            true_model_idx=true_idx,
            true_model_name=f"Law_{true_idx}",
            seed=10000 + rep,
            record_steps=False,
        )
        if traj.true_in_confidence_set:
            covered += 1
        if traj.certified:
            n_certs += 1
            if traj.certificate_valid_for_truth:
                valid_certs += 1

    coverage = covered / n_reps
    # With alpha=0.05 and n=400, 95% nominal coverage should easily exceed 92.5%
    assert coverage >= 0.925, f"Coverage too low: {coverage:.4f}"
    assert n_certs > 0.9 * n_reps
    assert valid_certs / n_certs >= 0.925


def test_model_adequacy_detects_gross_misspecification():
    """Universal KT adequacy e-process flags gross out-of-family misspecification instead of certifying."""
    dec_prob, obs = _build_witness_setup()
    # Construct a grossly different generating distribution (memoryless p=0.49)
    h_bad = np.array([0.49])
    w_bad = rq.single_site_word_probs_from_hmm(rq.EdgeHMM.from_renewal(h_bad), 3)
    p_bad = rq.exact_repetition3_syndrome_probs(w_bad, rounds=3)

    cert = rq.SequentialCertifier(prior=np.array([0.5, 0.5]), alpha=0.05, adequacy_alpha=0.01)
    rng = np.random.default_rng(42)
    for _ in range(15):
        c = rng.multinomial(64, p_bad)
        dll = obs.batch_log_likelihood("T3", c)
        cert.update(dll, action_key="T3", bin_counts=c)
    st = cert.check_certificate(dec_prob, tolerance=0.20)
    assert not st.adequacy_passed
    assert not st.certified
    assert st.reason == "model_inadequate"
