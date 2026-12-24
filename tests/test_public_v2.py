"""Release API parity and boundary checks."""
from fractions import Fraction as F
from itertools import product
from math import comb
import subprocess
import sys

import numpy as np
import pytest

import renewal_qec as rq


def test_optional_backends():
    subprocess.run([sys.executable, "-B", "-c", """
import sys
for name in ('stim','pymatching','beliefmatching','ldpc'):
    sys.modules[name] = None
import renewal_qec as rq
assert rq.recurrence_cutoff(2, .03) > .1
assert rq.witness_all_zero_posteriors(rq.LAW_A)['p_X123'] > .5
"""], check=True)


def test_probe_game_against_direct_dual():
    p = F(3, 100)
    study = rq.RepetitionStudy(2, p, (p, F(3, 4)))
    # Enumerate raw histories and three individual probes. No orbit compression.
    masses = {}
    for i, v in enumerate(study.recurrence_interval):
        weights = {0: 1-3*p+p*v, 1: p*(1-v), 4: p*(1-v), 5: p*v, 2: p}
        # Probe is the parity of the endpoint change on two independent sites.
        q = sum(weights[x]*weights[y] for x, y in product(weights, repeat=2)
                if ((x ^ y) & 5).bit_count() == 1)
        for a, b, c in product(weights, repeat=3):
            for probes in product((0, 1), repeat=3):
                key = (a ^ b, b ^ c, probes)
                entry = masses.setdefault(key, [[F(), F()], [F(), F()]])
                entry[i][a.bit_count() % 2] += (weights[a]*weights[b]*weights[c]
                                                  * q**sum(probes)*(1-q)**(3-sum(probes)))
    ra, rb = [sum(min(row[j]) for row in masses.values()) for j in (0, 1)]
    gaps = [(abs(a-b)/ra, abs(c-d)/rb) for (a, b), (c, d) in masses.values() if (a-b)*(c-d) < 0]
    value = max(sum(min(t*u, (1-t)*v) for u, v in gaps) for t in {v/(u+v) for u, v in gaps})
    result = study.risks(3, probes=3)
    assert (result.oracle_a, result.oracle_b, result.minimax_relative) == (ra, rb, value)


def test_budget_and_interval():
    study = rq.RepetitionStudy(2, .03, (.03, .75))
    assert study.recurrence_cutoff() == rq.recurrence_cutoff(2, .03)
    assert study.relative_excess([5])[5] == F(3356380239845967695, 21531176166163443424)
    assert study.calibration_budget(5, .1) == 26
    assert study.calibration_budget(5, .1, max_probes=25) is None
    assert study.calibration_budget(5, .2, max_probes=0) == 0
    assert study.calibration_budget(5, .1, max_probes=26) == 26
    assert study.risks(5, probes=25).minimax_relative > F(1, 10) >= study.risks(5, probes=26).minimax_relative
    assert study.recurrence_confidence_interval(100, 100) is None
    for v in (.03, .2, .75):
        q = float(rq.probe_probability(2, .03, v))
        coverage = 0
        for k in range(31):
            ci = study.recurrence_confidence_interval(k, 30)
            if ci and ci[0] <= v <= ci[1]:
                coverage += comb(30, k)*q**k*(1-q)**(30-k)
        assert coverage >= .95
    with pytest.raises(ValueError):
        study.risks(3, probes=-1)
    with pytest.raises(ValueError):
        study.recurrence_confidence_interval(2, 1)


def test_syndrome_conversion():
    y = rq.repetition_detectors([[[1, 0], [1, 1]]], [[1, 1, 0]])
    assert y.tolist() == [[[1, 0], [0, 1], [1, 0]]]
    for x in ([[1, 0]], [[0, 2, 1]], [[1, np.nan, 1]]):
        with pytest.raises(ValueError):
            rq.repetition_detectors([[[1, 0]]], x)


@pytest.mark.circuit
def test_selection_controls():
    pytest.importorskip("pymatching")
    pytest.importorskip("stim")
    rng = np.random.default_rng(42)
    y = rng.binomial(1, .03, (800, 6, 4)).astype(np.uint8)
    y[:, 2:] ^= y[:, :4].copy()
    with pytest.raises(RuntimeError):
        rq.DecisionAwareSelector().predict(y)
    selector = rq.DecisionAwareSelector().fit(y[:500], validation=y[500:700])
    n = len(selector.candidates_)
    assert n > 5
    picked = selector.build_decoder()
    assert len(picked.edges) == round(.2*n)
    assert picked.edges == tuple(selector.candidates_[i] for i in
                                 np.argsort(selector.influence_)[::-1][:round(.2*n)])
    assert len(selector.build_decoder("full").edges) == n
    assert not selector.build_decoder("lag_one").edges
    assert selector.build_decoder("random").edges == selector.build_decoder("random").edges
    assert len(selector.build_decoder("probability").edges) == len(picked.edges)
    assert np.array_equal(picked.predict(y[700:]), selector.predict(y[700:]))
    with pytest.raises(ValueError):
        picked.predict(y[:, :, :-1])
    assert not rq.DecisionAwareSelector(budget=0).fit(y).build_decoder().edges
    assert not rq.DecisionAwareSelector().fit(np.zeros_like(y)).build_decoder().edges


@pytest.mark.circuit
def test_prior_reuse():
    pytest.importorskip("beliefmatching")
    from renewal_qec.fast_exchange import RotatedMemoryCircuit, stationary_coupled_block, FastExchange
    circ = RotatedMemoryCircuit(3, 6, .002, "z")
    law = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(.03, 2, .75))
    blocks = circ.horizontal_blocks(False)
    y, _ = circ.sample(blocks, {1: stationary_coupled_block(law, 1, 0)}, 260, 7)
    model = rq.RenewalDecoder(circ, iterations=8)
    with pytest.raises(RuntimeError):
        model.predict(y)
    with pytest.raises(ValueError):
        model.fit(y[:, :-1])
    model.fit(y[:256])
    for index, arm in enumerate((model, model.with_prior("hmm"))):
        ref = FastExchange(circ, blocks, model._priors[index], iterations=8)
        assert np.array_equal(arm.predict(y[256:]), ref.decode_batch(y[256:]))
    assert model.with_prior("markov", order=0).predict(y[256:]).shape == (4,)
    with pytest.raises(ValueError):
        model.with_prior("markov", order=-1)
