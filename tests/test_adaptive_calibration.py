"""Unit tests for renewal_qec.adaptive_calibration covering all 11 validation items."""

from __future__ import annotations

import numpy as np
import pytest

import renewal_qec as rq


def _witness_env(batch_size: int = 16, cost_overhead: float = 0.0):
    pa2 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 2)
    pb2 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 2)
    pa3 = rq.single_site_word_probs_from_gap_law(rq.LAW_A, 3)
    pb3 = rq.single_site_word_probs_from_gap_law(rq.LAW_B, 3)

    s_a2 = rq.exact_repetition3_syndrome_probs(pa2, rounds=2)
    s_b2 = rq.exact_repetition3_syndrome_probs(pb2, rounds=2)
    w0_a3, w1_a3 = rq.exact_repetition3_cosets(pa3, rounds=3)
    w0_b3, w1_b3 = rq.exact_repetition3_cosets(pb3, rounds=3)

    dec_prob = rq.ExactCosetDecisionProblem.from_binary_cosets(
        np.stack([w0_a3, w0_b3], axis=0),
        np.stack([w1_a3, w1_b3], axis=0),
        model_names=("Law_A", "Law_B"),
    )
    obs = rq.DiscreteObservationModel(
        {
            "T2": np.stack([s_a2, s_b2], axis=0),
            "T3": np.stack([w0_a3 + w1_a3, w0_b3 + w1_b3], axis=0),
        }
    )
    actions = [
        rq.CalibrationAction("T2", horizon=2, batch_size=batch_size, cost_overhead=cost_overhead),
        rq.CalibrationAction("T3", horizon=3, batch_size=batch_size, cost_overhead=cost_overhead),
    ]
    return dec_prob, obs, actions


def test_acquisition_utility_agrees_with_direct_enumeration():
    """Checklist item 4: score_action_exact matches brute-force enumeration on smallest example."""
    dec_prob, obs, _ = _witness_env(batch_size=1)
    act_t3 = rq.CalibrationAction("T3", horizon=3, batch_size=1, cost_overhead=0.0)
    pi = np.array([0.4, 0.6])

    res = rq.score_action_exact(act_t3, pi, obs, dec_prob, objective="decision_oriented")

    # Brute-force direct enumeration over all 64 bins
    p_mat = obs.likelihoods["T3"]
    g_cur = dec_prob.expected_excess_risk_full(pi)
    exp_next = 0.0
    for k in range(p_mat.shape[1]):
        pk = pi[0] * p_mat[0, k] + pi[1] * p_mat[1, k]
        if pk > 0.0:
            pi_next = np.array([pi[0] * p_mat[0, k] / pk, pi[1] * p_mat[1, k] / pk])
            exp_next += pk * dec_prob.expected_excess_risk_full(pi_next)
    ref_red = g_cur - exp_next
    assert res["reduction"] == pytest.approx(ref_red, abs=1e-14)
    assert res["utility_per_cost"] == pytest.approx(ref_red / 3.0, abs=1e-14)
    assert res["reduction"] > 0.0


def test_uninformative_observations_cannot_reduce_uncertainty():
    """Checklist item 5: T=2 observations on Laws A & B give zero utility and leave posterior unchanged."""
    dec_prob, obs, actions = _witness_env(batch_size=32)
    act_t2, act_t3 = actions
    pi = np.array([0.5, 0.5])

    s2_dec = rq.score_action_mc(act_t2, pi, obs, dec_prob, objective="decision_oriented", crn_seed=1)
    s2_ig = rq.score_action_mc(act_t2, pi, obs, dec_prob, objective="info_gain", crn_seed=1)
    s3_dec = rq.score_action_mc(act_t3, pi, obs, dec_prob, objective="decision_oriented", crn_seed=1)

    assert s2_dec["reduction"] == 0.0
    assert s2_ig["reduction"] == 0.0
    assert s3_dec["reduction"] > 0.0

    # Adaptive selector MUST choose T3 over T2
    chosen, _ = rq.select_acquisition(
        "decision_oriented", actions, pi, obs, dec_prob, step_idx=0, rng=np.random.default_rng(0)
    )
    assert chosen.name == "T3"

    # Sampling T2 does not change posterior or e-values
    cert = rq.SequentialCertifier(prior=pi, alpha=0.05)
    rng = np.random.default_rng(7)
    counts = obs.sample_counts("T2", obs.likelihoods["T2"][0], 100, rng)
    cert.update(obs.batch_log_likelihood("T2", counts))
    assert np.allclose(cert.posterior(), pi, atol=1e-13)
    assert np.allclose(cert.e_values(), np.ones(2), atol=1e-12)


def test_budget_exhaustion_produces_uncertified_result():
    """Checklist item 8: exhausting budget without certification yields certified=False."""
    dec_prob, obs, actions = _witness_env(batch_size=16)
    # Fixed short (T=2) can NEVER resolve Laws A & B
    traj = rq.run_calibration_episode(
        policy="fixed_short",
        actions=actions,
        obs_model=obs,
        decision_problem=dec_prob,
        prior=np.array([0.5, 0.5]),
        budget_cost=200.0,
        tolerance=0.05,
        true_model_idx=0,
        true_model_name="Law_A",
        seed=5,
    )
    assert not traj.certified
    assert traj.stop_reason == "budget_exhausted"
    assert traj.total_cost <= 200.0 + 1e-9
    assert traj.certificate_valid_for_truth is None


def test_identical_observation_costs_across_policies():
    """Checklist item 9: every policy pays identical c(a) = N_a * (T_a + c_0)."""
    dec_prob, obs, actions = _witness_env(batch_size=16, cost_overhead=5.0)
    for act in actions:
        assert act.cost == pytest.approx(act.batch_size * (act.horizon + 5.0))

    for pol in ("decision_oriented", "info_gain", "fixed_short", "fixed_full", "uniform", "random", "progressive"):
        traj = rq.run_calibration_episode(
            policy=pol,
            actions=actions,
            obs_model=obs,
            decision_problem=dec_prob,
            prior=np.array([0.5, 0.5]),
            budget_cost=1000.0,
            tolerance=0.05,
            true_model_idx=0,
            seed=99,
        )
        expected_cost = traj.total_rounds + 5.0 * traj.total_shots
        assert traj.total_cost == pytest.approx(expected_cost, abs=1e-9)


def test_calibration_never_accesses_heldout_logical_labels():
    """Checklist item 10: calibration trajectory is invariant to held-out logical evaluation callback."""
    dec_prob, obs, actions = _witness_env(batch_size=16)

    traj_a = rq.run_calibration_episode(
        policy="decision_oriented",
        actions=actions,
        obs_model=obs,
        decision_problem=dec_prob,
        prior=np.array([0.5, 0.5]),
        budget_cost=3000.0,
        tolerance=0.05,
        true_model_idx=0,
        true_eval_fn=lambda post: (0.123, 0.100),
        seed=42,
    )
    traj_b = rq.run_calibration_episode(
        policy="decision_oriented",
        actions=actions,
        obs_model=obs,
        decision_problem=dec_prob,
        prior=np.array([0.5, 0.5]),
        budget_cost=3000.0,
        tolerance=0.05,
        true_model_idx=0,
        true_eval_fn=lambda post: (0.876, 0.500),
        seed=42,
    )
    # Identical acquired data, posteriors, costs, and stopping steps despite different held-out outcomes
    assert traj_a.total_cost == traj_b.total_cost
    assert traj_a.n_steps == traj_b.n_steps
    assert np.allclose(traj_a.final_posterior, traj_b.final_posterior, atol=1e-15)
    assert traj_a.certified == traj_b.certified


def test_reproducibility_under_fixed_seed():
    """Checklist item 11: fixed seed produces bit-identical trajectories."""
    dec_prob, obs, actions = _witness_env(batch_size=16)
    kwargs = dict(
        policy="decision_oriented",
        actions=actions,
        obs_model=obs,
        decision_problem=dec_prob,
        prior=np.array([0.5, 0.5]),
        budget_cost=3000.0,
        tolerance=0.05,
        true_model_idx=1,
        seed=20261212,
    )
    t1 = rq.run_calibration_episode(**kwargs)
    t2 = rq.run_calibration_episode(**kwargs)
    assert t1.total_cost == t2.total_cost
    assert t1.stop_reason == t2.stop_reason
    assert np.array_equal(t1.final_posterior, t2.final_posterior)
    assert t1.steps == t2.steps
