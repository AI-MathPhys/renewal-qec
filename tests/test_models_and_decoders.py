"""Unit tests for temporal source models, zero-safe cavity products, and causal hardware features."""

from __future__ import annotations

from fractions import Fraction as F
import numpy as np

from renewal_qec.decoders import (
    TemporalOffSource,
    block_extrinsic,
    excluding_products,
    padded_products,
)
from renewal_qec.hardware import evaluate_detector_logloss, features, fit_hardware_hazards
from renewal_qec.models import (
    BlockHMM,
    EdgeHMM,
    build_general,
    burst_hazards,
    encode_general,
    expand_states,
    nonrenewal_witness,
    partition_probabilities,
    projected_renewal,
    rate,
    regime_hmm,
    stationary_age,
)


def test_stationary_renewal_and_edge_hmm() -> None:
    """Verify stationary age distribution, burst hazards, and EdgeHMM posteriors."""
    h = burst_hazards(0.03, first=0.4, second=0.1)
    pi = stationary_age(h)
    assert np.isclose(pi.sum(), 1.0)
    assert np.isclose(pi @ h, 0.03)

    ehmm = EdgeHMM.from_renewal(h)
    assert np.isclose(rate(ehmm), 0.03)
    l0 = np.full((4, 7), 0.5)
    l1 = np.full((4, 7), 0.5)
    post = ehmm.posteriors(l0, l1)
    assert post.shape == (4, 7)
    assert np.allclose(post, 0.03, atol=1e-6)

    # State expansion and round-trip encoding preserve path likelihoods and rate
    expanded = expand_states(ehmm, 4)
    assert np.isclose(rate(expanded), 0.03)
    seqs = np.array([[0, 1, 0, 0, 1, 1, 0], [1, 0, 0, 0, 0, 1, 0]])
    assert np.allclose(ehmm.sequence_likelihood(seqs), expanded.sequence_likelihood(seqs))

    params = encode_general(ehmm)
    rebuilt = build_general(params, ehmm.k)
    assert np.isclose(rate(rebuilt), 0.03, atol=1e-3)
    proj = projected_renewal(rebuilt, 3)
    assert np.isclose(rate(proj), rate(rebuilt), atol=1e-5)


def test_partition_coupling_and_block_hmm() -> None:
    """Verify common-uniform partition coupling preserves single-site marginals across theta."""
    h = np.array([[0.05, 0.25], [0.40, 0.10]])
    for theta in (0.0, 0.35, 0.6, 1.0):
        probs = partition_probabilities(h, (((0, 1),),), theta)
        assert np.allclose(probs.sum(axis=1), 1.0)
        # Marginal of site 0 (masks 1 and 3) and site 1 (masks 2 and 3)
        p0 = probs[:, 1] + probs[:, 3]
        p1 = probs[:, 2] + probs[:, 3]
        assert np.allclose(p0, h[:, 0])
        assert np.allclose(p1, h[:, 1])

    ehmm = EdgeHMM.from_renewal(burst_hazards(0.03))
    coupled = BlockHMM.coupled(ehmm, width=2, theta=0.6)
    margs = coupled.marginals(rounds=5)
    assert margs.shape == (5, 4)
    assert np.allclose(margs[:, 1] + margs[:, 3], 0.03)
    assert np.allclose(margs[:, 2] + margs[:, 3], 0.03)


def test_regime_hmm_nonrenewal_witness_and_temporal_off_source() -> None:
    """Verify non-renewal regime HMM witness and TemporalOffSource marginal preservation."""
    p01, p11 = nonrenewal_witness()
    assert p01 != p11
    assert p01 == F(13905113, 49343200) and p11 > p01

    rhmm = regime_hmm(0.03)
    assert np.isclose(rate(rhmm), 0.03)
    l0 = np.full((2, 7), 0.5)
    l1 = np.full((2, 7), 0.5)
    prior_post = rhmm.posteriors(l0, l1)
    assert np.allclose(prior_post, 0.03, atol=1e-6)

    off = TemporalOffSource(rhmm, rounds=7, p0=0.03)
    assert np.allclose(off.posteriors(l0, l1), prior_post, atol=1e-6)

    # With informative evidence at round 0, full HMM propagates across rounds while off does not
    l0_ev = np.full((1, 7), 0.5)
    l1_ev = np.full((1, 7), 0.5)
    l0_ev[0, 0] = 0.01
    l1_ev[0, 0] = 0.99
    ext_full = block_extrinsic(rhmm, l0_ev, l1_ev, rounds=7, p0=0.03)
    ext_off = block_extrinsic(off, l0_ev, l1_ev, rounds=7, p0=0.03)
    assert np.allclose(ext_off[0, 1:], 1.0, atol=1e-5)
    assert ext_full[0, 1] > 1.05


def test_excluding_and_padded_products_zero_guard() -> None:
    """Verify exact leave-one-out products in the presence of zero, one, and two zeros."""
    factors = np.array(
        [
            [0.5, -0.4, 0.25, 2.0],
            [0.0, 0.5, -0.2, 4.0],
            [0.3, 0.0, 0.0, 0.9],
        ],
        dtype=float,
    )
    excl = excluding_products(factors)
    expected = np.zeros_like(factors)
    for r in range(factors.shape[0]):
        for c in range(factors.shape[1]):
            others = [factors[r, j] for j in range(factors.shape[1]) if j != c]
            expected[r, c] = float(np.prod(others))
    assert np.allclose(excl, expected, atol=1e-12)

    cols = np.array([[0, 1, 2], [1, 2, 0]], dtype=np.int64)
    valid = np.array([[True, True, False], [True, True, True]], dtype=bool)
    vals = np.array([[0.0, 0.5, -0.2], [0.4, -0.5, 0.2]], dtype=float)
    p_excl = padded_products(vals, cols, valid)
    assert p_excl.shape == (2, 2, 3)
    assert np.isclose(p_excl[0, 0, 0], 0.5)
    assert np.isclose(p_excl[0, 0, 1], 0.0)


def test_causal_hardware_age_features() -> None:
    """Verify that `features` is strictly causal (round t depends only on rounds < t)."""
    rng = np.random.default_rng(42)
    y = (rng.random((8, 25, 6)) < 0.15).astype(np.uint8)
    y_int, age, neigh = features(y, max_age=8)
    assert y_int.shape == age.shape == neigh.shape == (8, 24, 6)
    assert np.all(age[:, 0, :] == 0)
    assert np.all(neigh[:, 0, :] == 0)

    t0 = 10
    y_mut = y.copy()
    y_mut[:, t0, :] ^= 1
    _, age_mut, neigh_mut = features(y_mut, max_age=8)
    assert np.array_equal(age[:, : t0 + 1, :], age_mut[:, : t0 + 1, :])
    assert np.array_equal(neigh[:, : t0 + 1, :], neigh_mut[:, : t0 + 1, :])

    fit = fit_hardware_hazards(y, max_age=8)
    scores = evaluate_detector_logloss(y, fit, max_age=8)
    assert scores["static_logloss"].shape == (8,)
    assert scores["age_logloss"].mean() < scores["static_logloss"].mean()
