"""Exact finite-circuit comparison for Supplement F (experiment 25).

Use one joint Walsh transform over the detectors and one logical bit. All
intermediate numerators are Python integers. No thresholds for near-ties.
"""
from __future__ import annotations

from fractions import Fraction as F
from math import lcm, sqrt, log, log10

import numpy as np

from .circuit_exact import integer_weights


def compare(spec, p: F, base: F):
    """Evaluate all policies on every record under both stationarily matched laws."""
    k = spec["K"]
    a, da = integer_weights(spec, p, p, base)
    b, db = integer_weights(spec, p, F(3, 4), base)
    markov, _ = integer_weights(spec, p, p/(1-(k-1)*p), base)
    # Put the two priors on a common scale before selecting or mixing laws.
    den = lcm(da, db)
    a *= den // da
    b *= den // db
    la, lb = a[0]+a[1], b[0]+b[1]
    ga, gb = a[1]-a[0], b[1]-b[0]
    # Deterministic ties: A for model selection and logical zero for MAP.
    choose_b = lb > la
    policies = {
        "markov": markov[1] > markov[0],
        "select": np.where(choose_b, gb, ga) > 0,
        "mixture": (ga + gb) > 0,
    }
    out = {}
    for name, joint, selected_wrong in (("A", a, choose_b), ("B", b, ~choose_b)):
        oracle = np.minimum(joint[0], joint[1]).sum()
        assert oracle > 0
        row = {"oracle": float(F(oracle, den)),
               "selection_error": float(F((joint[0]+joint[1])[selected_wrong].sum(), den))}
        for key, policy in policies.items():
            risk = np.where(policy, joint[0], joint[1]).sum()
            assert risk >= oracle
            row[key] = float(F(risk, den))
            row[key+"_excess"] = float(F(risk-oracle, oracle))
        out[name] = row
    return out


def transfer(k: int, p: float, q: float, v1: float, v2: float):
    """Return odd-shift affinities and transfer matrix for two renewal laws."""
    if not (2 <= k <= 7 and 0 < p < 1/(k+1) and 0 <= q < .5
            and 0 < v1 < 1 and 0 < v2 < 1):
        raise ValueError("requires a small horizon and valid probabilities")
    words = np.arange(1 << (k+1))

    def roots(v):
        out = np.zeros(len(words))
        out[0] = 1-(k+1)*p+p*v
        out[1] = out[1 << k] = p*(1-v)
        out[1+(1 << k)] = p*v
        out[2**np.arange(1, k)] = p
        return np.sqrt(out)

    def prefix(g):
        return sum(((g & ((1 << j)-1)).bit_count() % 2) << (j-1)
                   for j in range(1, k+1))

    odd = [g for g in range(len(words)) if g.bit_count() % 2]
    left, right = roots(v1), roots(v2)
    affinities = np.array([left @ right[words ^ g] for g in odd])
    alpha = 2*sqrt(q*(1-q))
    matrix = np.array([[alpha**(prefix(g)^prefix(h)).bit_count() for h in odd]
                       for g in odd]) * affinities
    return affinities, matrix


def readout_bounds():
    """Numerical evaluations of two distinct sufficient criteria (Section F)."""
    k, p, q = 2, .03, .0001
    ha = max(transfer(k, p, 0, p, p)[0])
    hb = max(transfer(k, p, 0, .75, .75)[0])
    _, cross = transfer(k, p, q, p, .75)
    # Positive-vector upper bound on spectral radius. Ordering 1,2,4,7.
    w = np.array([.13, 1, .13, .015])
    upper = max((cross @ w)/w)

    # Fractional moments for the separate noisy Markov proof, in log scale.
    x = .5005
    h, b = 1-k*p, p/4
    y = .75*x + (b/h)*(1-x)
    t = .5*log(x/(1-x))/log(h/p)
    law = np.array([(1-x)*(1-b/h), x*.25, 0, 0, (1-x)*b/h, x*.75, 0, 0])
    surrogate = np.zeros(8)
    surrogate[[0, 1, 2, 4, 5]] = [h*h/(h+p), h*p/(h+p), p, h*p/(h+p), p*p/(h+p)]
    moments = [sum(law[z]*(surrogate[z ^ u]/surrogate[z ^ 1])**t
                   for z in (0, 1, 4, 5)) for u in (0, 3, 5, 6)]
    limit = log10(max(moments)**(-1/k)-1)/t
    return dict(cross_upper=upper, denominator=sqrt(ha*hb),
                moment_max=max(moments), log10_q_odds_limit=limit,
                tilt_exponent=t, x=x, y=y,
                tilt_base=(p/x)**x * (h/(1-x))**(1-x), oracle_base=hb)
