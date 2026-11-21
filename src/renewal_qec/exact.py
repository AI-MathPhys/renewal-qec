"""Exact rational-arithmetic verification for the three-qubit repetition code.

Implements:
- Theorem 1 & Table 3: Two-round logical decision switching condition and exact
  64-history risk comparison (excess risk 1/24 for ignoring renewal memory).
- Proposition 1 & Figure 1: Finite-horizon identification of fault rate p and
  return probabilities r_k from overlapping check-change moments (M, C_k), plus
  the three-round all-zero syndrome ambiguity between Law A ({2: 2/3, 5: 1/3})
  and Law B ({2: 8/9, 11: 1/9}).
- Corollary 1: Minimax excess logical risk floor 3809/469476 (~0.8113 pp) when
  lag-two cross-check correlation is omitted.
- Proposition 2: Exact cancellation of unknown intermediate readout error rates
  (q_L, q_R) from interior check-change ratios.
- Theorem 2: Outward dyadic rational interval arithmetic (Band) for finite-sample
  certified logical decision margins.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod

FRAMES = tuple(product((0, 1), repeat=3))
ZERO = (0, 0, 0)
E1, E2 = (1, 0, 0), (0, 1, 0)

LAW_A = {2: F(2, 3), 5: F(1, 3)}
LAW_B = {2: F(8, 9), 11: F(1, 9)}
NOISY_READOUT_RATES = (F(1, 20), F(1, 10))


def syndrome(frame):
    """Parity checks (x_1 ^ x_2, x_2 ^ x_3) for the 3-qubit repetition code."""
    return (frame[0] ^ frame[1], frame[1] ^ frame[2])


def xor(left, right):
    """Bitwise XOR of two binary tuples."""
    return tuple(a ^ b for a, b in zip(left, right))


def sign(bit):
    """Map {0, 1} -> {+1, -1}."""
    return 1 - 2 * bit


# ---------------------------------------------------------------------------
# Section 2 & Technical Details: Two-round decision switching (Theorem 1)
# ---------------------------------------------------------------------------

def pair_law(hazards):
    """Stationary capped-age filter with a geometric tail at the last age."""
    survival = [F(1)]
    for hazard in hazards[:-1]:
        survival.append(survival[-1] * (1 - hazard))
    survival[-1] /= hazards[-1]
    stationary = [s / sum(survival) for s in survival]
    pairs = defaultdict(F)
    for age, prior in enumerate(stationary):
        for first in (0, 1):
            factor = hazards[age] if first else 1 - hazards[age]
            next_age = 0 if first else min(age + 1, len(hazards) - 1)
            for second in (0, 1):
                h = hazards[next_age]
                pairs[first, second] += prior * factor * (h if second else 1 - h)
    return pairs


def two_round_histories(pairs, p):
    """Group raw cumulative 2-round syndromes by terminal physical frame."""
    records = defaultdict(lambda: defaultdict(F))
    marginals = [defaultdict(F), defaultdict(F)]
    for x, y in product(FRAMES, repeat=2):
        weight = prod(pairs[i, j] for i, j in zip(x, y))
        end = xor(x, y)
        records[syndrome(x), syndrome(end)][end] += weight
        marginals[0][x] += weight
        marginals[1][y] += weight
    target = {z: p ** sum(z) * (1 - p) ** (3 - sum(z)) for z in FRAMES}
    assert marginals == [target, target]
    assert len(records) == 16 and all(len(masses) == 2 for masses in records.values())
    assert sum(map(sum, (masses.values() for masses in records.values()))) == 1
    return records


def winner(masses):
    """Return the unique MAP frame when there is no tie."""
    assert len(set(masses.values())) == 2
    return max(masses, key=masses.get)


def bayes_risk(truth, rule):
    """Compute unconditional logical error probability of `rule` under `truth`."""
    return sum(
        sum(masses.values()) - masses[winner(rule[record])]
        for record, masses in truth.items()
    )


def render_proof_table(independent, renewal):
    """Render LaTeX Table 3 (proof_table.tex) from exact 2-round rational masses."""
    lines = [
        r"\begin{tabular}{lrrr}\toprule",
        r"Difference representatives & Records & Independent & Renewal\\\midrule",
    ]
    cases = [
        (ZERO, ZERO, "$(0,0)$", 1),
        (ZERO, E1, "$(0,e_i)$ or $(e_i,0)$", 6),
        (E1, E1, "$(e_i,e_i)$", 3),
        (E1, E2, "$(e_i,e_j)$", 6),
    ]
    for x, y, label, count in cases:
        end = xor(x, y)
        record = (syndrome(x), syndrome(end))
        cells = []
        for source, denom in ((independent, 729), (renewal, 1728)):
            first = source[record][end] * denom
            second = source[record][xor(end, (1, 1, 1))] * denom
            assert first.denominator == second.denominator == 1
            cells.append(f"$({first},{second})$")
        lines.append(" & ".join([label, str(count), *cells]) + r"\\")
    return "\n".join([*lines, r"\bottomrule\end{tabular}", ""])


def verify_two_round_switch():
    """Verify Theorem 1 and both two-round switching examples in exact arithmetic."""
    p = F(1, 3)
    independent = two_round_histories(pair_law([p]), p)
    renewal = two_round_histories(pair_law([F(1, 4), F(1, 3), F(2, 5)]), p)
    disagreement = {
        record
        for record in renewal
        if winner(renewal[record]) != winner(independent[record])
    }
    assert disagreement == {(s, (0, 0)) for s in ((0, 1), (1, 0), (1, 1))}
    matched_risk = bayes_risk(renewal, renewal)
    iid_risk = bayes_risk(renewal, independent)
    assert matched_risk == F(3, 8)
    assert iid_risk == F(5, 12)
    assert iid_risk - matched_risk == F(1, 24)
    for record, masses in renewal.items():
        if record in disagreement:
            assert masses[(1, 1, 1)] / sum(masses.values()) == F(9, 14)
            iid = independent[record]
            assert iid[ZERO] / sum(iid.values()) == F(5, 9)

    # Persistent renewal example (p = 1/4, gaps 1 and 13 with probs 3/4 and 1/4)
    persistent = two_round_histories(pair_law([F(3, 4), *([F(0)] * 11), F(1)]), F(1, 4))
    reference = two_round_histories(pair_law([F(1, 4)]), F(1, 4))
    end = xor(E1, E2)
    record = (syndrome(E1), syndrome(end))
    for source, values in ((persistent, (14, 66)), (reference, (90, 54))):
        assert tuple(source[record][z] * 4096 for z in (end, xor(end, (1, 1, 1)))) == values

    return {
        "independent": independent,
        "renewal": renewal,
        "table_tex": render_proof_table(independent, renewal),
        "matched_risk": str(matched_risk),
        "iid_risk": str(iid_risk),
        "excess_risk": str(iid_risk - matched_risk),
        "disagreement_records": len(disagreement),
        "persistent_masses_4096": {"iid": [90, 54], "persistent": [14, 66]},
    }


# ---------------------------------------------------------------------------
# Section 1: Finite-horizon identification & 3-round ambiguity (Proposition 1)
# ---------------------------------------------------------------------------

def stationary_words(gap_law, rounds):
    """Exact single-site word distribution starting from a stationary cut."""
    mean_gap = sum(gap * mass for gap, mass in gap_law.items())
    states = {
        (d, ()): sum(mass for gap, mass in gap_law.items() if gap > d) / mean_gap
        for d in range(max(gap_law))
    }
    for _ in range(rounds):
        next_states = defaultdict(F)
        for (d, prefix), mass in states.items():
            if d:
                next_states[d - 1, prefix + (0,)] += mass
            else:
                for gap, probability in gap_law.items():
                    next_states[gap - 1, prefix + (1,)] += mass * probability
        states = next_states
    words = defaultdict(F)
    for (_, prefix), mass in states.items():
        words[prefix] += mass
    assert sum(words.values()) == 1
    return words


def implied_word(word, p, returns):
    """Reconstruct exact single-site word mass via regeneration + inclusion-exclusion."""
    ones = {t for t, bit in enumerate(word) if bit}
    zeros = [t for t, bit in enumerate(word) if not bit]
    mass = F(0)
    for size in range(len(zeros) + 1):
        for extra in combinations(zeros, size):
            times = sorted(ones.union(extra))
            required = (
                p * prod(returns[b - a] for a, b in zip(times, times[1:]))
                if times
                else F(1)
            )
            mass += (-1) ** size * required
    return mass


def verify_three_round_identification(gaps, expected_c2, expected_winner, expected_posterior):
    """Enumerate all 512 3-qubit 3-round histories and verify Proposition 1."""
    words = stationary_words(gaps, 3)
    marginals = [defaultdict(F), defaultdict(F)]
    terminal = defaultdict(F)
    mean_sign, cross = F(0), {1: F(0), 2: F(0)}
    total = F(0)
    for path in product(FRAMES, repeat=3):
        mass = prod(words.get(word, F(0)) for word in zip(*path))
        total += mass
        for t in (0, 1):
            marginals[t][path[t : t + 2]] += mass
        frame = ZERO
        previous_syndrome = (0, 0)
        changes = []
        for faults in path:
            frame = xor(frame, faults)
            current = syndrome(frame)
            changes.append(xor(previous_syndrome, current))
            previous_syndrome = current
        mean_sign += mass * sign(changes[0][0])
        for lag in cross:
            cross[lag] += mass * sign(changes[0][0]) * sign(changes[lag][1])
        if all(d == (0, 0) for d in changes):
            terminal[frame] += mass
    assert total == 1 and mean_sign == F(1, 9)
    assert cross == {1: F(-1, 27), 2: expected_c2}
    p = F(1, 3)
    for marginal in marginals:
        for x, y in product(FRAMES, repeat=2):
            assert marginal[x, y] == (
                F(1, 27) if all(not (a and b) for a, b in zip(x, y)) else 0
            )
    returns = {k: (c / mean_sign - 1 + 4 * p) / (4 * p) for k, c in cross.items()}
    assert returns == {1: F(0), 2: gaps[2]}
    for word in product((0, 1), repeat=3):
        assert implied_word(word, p, returns) == words.get(word, 0)
    assert set(terminal) == {ZERO, (1, 1, 1)}
    posterior = terminal[expected_winner] / sum(terminal.values())
    assert posterior == expected_posterior and posterior > F(1, 2)
    return posterior


def verify_all_identification():
    """Verify both Law A and Law B in the 3-round logical ambiguity witness."""
    post_a = verify_three_round_identification(LAW_A, F(5, 81), (1, 1, 1), F(29, 45))
    post_b = verify_three_round_identification(LAW_B, F(23, 243), ZERO, F(1024, 1755))
    return {
        "law_a": {"c2": "5/81", "winner": "X1X2X3", "posterior_winner": str(post_a)},
        "law_b": {"c2": "23/243", "winner": "I", "posterior_winner": str(post_b)},
    }


def witness_figure_values(gaps):
    """Compute exact 2-round transition matrix, cross-correlations, and logical X posterior."""
    words = stationary_words(gaps, 3)
    frames = list(product(range(2), repeat=3))
    windows = []
    for t in (0, 1):
        single = {
            bits: sum(p for w, p in words.items() if w[t : t + 2] == bits)
            for bits in product(range(2), repeat=2)
        }
        windows.append(
            [[prod(single[z] for z in zip(x, y)) for y in frames] for x in frames]
        )
    assert windows[0] == windows[1]
    p = F(1, 3)
    crosses = []
    for lag in (1, 2):
        signed = sum(m * (-1) ** (w[0] + w[lag]) for w, m in words.items())
        crosses.append((1 - 2 * p) ** 2 * signed)
    masses = [
        sum(prob**3 for w, prob in words.items() if sum(w) % 2 == parity)
        for parity in (0, 1)
    ]
    return windows[0], crosses, masses[1] / sum(masses)


# ---------------------------------------------------------------------------
# Corollary 1, Proposition 2 & Theorem 2: Noisy readout & interval bounds
# ---------------------------------------------------------------------------

def observed_sign(ideal_bits, flip_rates):
    """Enumerate independent raw flips at both endpoints of each included check."""
    mean = F(0)
    endpoint_rates = [q for q in flip_rates for _ in range(2)]
    for errors in product((0, 1), repeat=2 * len(ideal_bits)):
        probability = prod(
            q if bit else 1 - q for bit, q in zip(errors, endpoint_rates)
        )
        mean += (-1) ** (sum(ideal_bits) + sum(errors)) * probability
    return mean


def all_zero_class(path):
    """Return final class and ideal intermediate readings for a zero-record likelihood."""
    frame = ZERO
    readings = []
    for faults in path:
        frame = xor(frame, faults)
        readings.append(syndrome(frame))
    if readings[-1] != (0, 0):
        return None, readings[:-1]
    return int(frame != ZERO), readings[:-1]


def audit_noisy_law(gaps, rates):
    """Verify Proposition 2 moment inversion and exact all-zero raw-record margin."""
    words = stationary_words(gaps, 3)
    moments = [F(0)] * 5  # M_L, M_R, C_0, C_1, C_2
    masses = [F(0), F(0)]
    single = [{bit: observed_sign((bit,), (q,)) for bit in (0, 1)} for q in rates]
    cross = {bits: observed_sign(bits, rates) for bits in product((0, 1), repeat=2)}
    for path in product(FRAMES, repeat=3):
        weight = prod(words.get(word, 0) for word in zip(*path))
        changes = [syndrome(faults) for faults in path]
        for j in (0, 1):
            moments[j] += weight * single[j][changes[0][j]]
        for k in range(3):
            moments[2 + k] += weight * cross[changes[0][0], changes[k][1]]
        cls, readings = all_zero_class(path)
        if cls is not None:
            likelihood = prod(
                q if bit else 1 - q
                for read in readings
                for bit, q in zip(read, rates)
            )
            masses[cls] += weight * likelihood
    left, right, c0, c1, c2 = moments
    assert left * right / c0 == F(1, 9)
    assert c0 / right == (1 - 2 * rates[0]) ** 2 and c0 / left == (1 - 2 * rates[1]) ** 2
    p = F(1, 3)
    returns = [(c / c0 - 1 + 4 * p) / (4 * p) for c in (c1, c2)]
    assert returns == [F(0), gaps[2]]
    return moments, masses[0] - masses[1]


@dataclass(frozen=True)
class Band:
    """Closed rational enclosure with outward dyadic square-root bounds."""

    lo: F
    hi: F

    def __add__(self, other):
        return Band(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Band(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        ends = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Band(min(ends), max(ends))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("The denominator is not certified positive")
        return self * Band(1 / other.hi, 1 / other.lo)

    def unit(self):
        lo, hi = max(F(0), self.lo), min(F(1), self.hi)
        if lo > hi:
            raise ValueError("No admissible probability in band")
        return Band(lo, hi)

    def sqrt(self):
        def lower(x):
            scale = 2**64
            return F(isqrt((scale**2 * x.numerator) // x.denominator), scale)

        return Band(lower(self.lo), lower(self.hi) + F(1, 2**64))


def point(x):
    return Band(F(x), F(x))


def word_band(word, p, returns):
    ones = {t for t, bit in enumerate(word) if bit}
    zeros = [t for t, bit in enumerate(word) if not bit]
    out = point(0)
    for size in range(len(zeros) + 1):
        for added in combinations(zeros, size):
            times = sorted(ones.union(added))
            mass = p if times else point(1)
            for t, u in zip(times, times[1:]):
                mass *= returns[u - t]
            out = out - mass if size % 2 else out + mass
    return out.unit()


def outer_margin(means, radius):
    """Enclose the Theorem 2 decision interval on the all-zero raw record."""
    left, right, c0, c1, c2 = [Band(m - radius, m + radius) for m in means]
    try:
        m_sq = ((left * right) / c0).unit()
        p = (point(1) - m_sq.sqrt()) / point(2)
        q = [(point(1) - (c0 / other).unit().sqrt()) / point(2) for other in (right, left)]
        returns = {
            k: ((c / c0 - point(1) + point(4) * p) / (point(4) * p)).unit()
            for k, c in enumerate((c1, c2), 1)
        }
        words = {w: word_band(w, p, returns) for w in product((0, 1), repeat=3)}
        masses = [point(0), point(0)]
        for path in product(FRAMES, repeat=3):
            cls, readings = all_zero_class(path)
            if cls is None:
                continue
            weight = prod((words[w] for w in zip(*path)), start=point(1))
            for read in readings:
                for bit, rate in zip(read, q):
                    weight *= rate if bit else point(1) - rate
            masses[cls] += weight
        return masses[0].unit() - masses[1].unit()
    except ValueError:
        return Band(F(-1), F(1))


def verify_calibration_and_regret():
    """Verify Corollary 1 regret floor, Proposition 2 noisy inversion, and Theorem 2 bounds."""
    _, ideal_a = audit_noisy_law(LAW_A, (F(0), F(0)))
    _, ideal_b = audit_noisy_law(LAW_B, (F(0), F(0)))
    a, b = -ideal_a, ideal_b
    assert (a, b) == (F(13, 729), F(293, 19683))
    regret_floor = a * b / (a + b)
    assert regret_floor == F(3809, 469476)

    expected_margins = {"A": F(-494141, 29160000), "B": F(8124157, 787320000)}
    printed_bands = {
        "A": Band(F(-2411, 100000), F(-291, 100000)),
        "B": Band(F(52, 100000), F(2898, 100000)),
    }
    noisy_results = {}
    for label, gaps in (("A", LAW_A), ("B", LAW_B)):
        moments, margin = audit_noisy_law(gaps, NOISY_READOUT_RATES)
        assert margin == expected_margins[label]
        assert moments[:4] == [F(9, 100), F(16, 225), F(36, 625), F(-12, 625)]
        assert moments[4] == (F(4, 125) if label == "A" else F(92, 1875))
        for radius in (F(1, 1250), F(1, 1000)):
            band = outer_margin(moments, radius)
            assert band.lo <= margin <= band.hi
        informative = outer_margin(moments, F(1, 1250))
        assert (
            printed_bands[label].lo
            <= informative.lo
            <= informative.hi
            <= printed_bands[label].hi
        )
        broad = outer_margin(moments, F(1, 1000))
        assert broad.lo <= 0 <= broad.hi
        assert outer_margin(moments, F(1)) == Band(F(-1), F(1))
        noisy_results[label] = {
            "moments": [str(m) for m in moments],
            "true_margin": str(margin),
            "outer_band_1_1250": [float(informative.lo), float(informative.hi)],
            "outer_band_1_1000": [float(broad.lo), float(broad.hi)],
        }

    return {
        "minimax_regret_floor": str(regret_floor),
        "minimax_regret_percentage_points": float(100 * regret_floor),
        "noisy_readout": noisy_results,
    }


NONTRIVIAL_DIFF_FRAMES = (
    (0, 0, 0),
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (1, 1, 0),
    (1, 0, 1),
    (0, 1, 1),
)


def two_round_difference_table(gaps):
    """Return the 7x7 nontrivial 2-round fault transition matrix (entries 0 or 1/27)."""
    full_grid, _, _ = witness_figure_values(gaps)
    idx_map = [FRAMES.index(f) for f in NONTRIVIAL_DIFF_FRAMES]
    return [[full_grid[i][j] for j in idx_map] for i in idx_map]


def cross_check_moments(gaps):
    """Return (M, {1: C_1, 2: C_2}) for a stationary renewal gap law."""
    _, crosses, _ = witness_figure_values(gaps)
    return F(1, 9), {1: crosses[0], 2: crosses[1]}


def witness_all_zero_posteriors(gaps):
    """Return exact class posteriors {'p_I': ..., 'p_X123': ...} on y=(00,00,00)."""
    _, _, p_x = witness_figure_values(gaps)
    return {"p_I": F(1) - p_x, "p_X123": p_x}


def write_proof_table_tex(out_path):
    """Verify two-round switching and write `proof_table.tex` to `out_path`."""
    res = verify_two_round_switch()
    from pathlib import Path

    Path(out_path).write_text(res["table_tex"], encoding="utf-8")


def verify_all_exact_claims():
    """Run all exact rational-arithmetic verifications and return a consolidated dict."""
    sw = verify_two_round_switch()
    id_res = verify_all_identification()
    cal = verify_calibration_and_regret()
    t_a = two_round_difference_table(LAW_A)
    t_b = two_round_difference_table(LAW_B)
    assert t_a == t_b

    post_a = witness_all_zero_posteriors(LAW_A)
    post_b = witness_all_zero_posteriors(LAW_B)

    return {
        "three_round_witness": {
            "two_round_tables_equal": t_a == t_b,
            "M": "1/9",
            "C1": "-1/27",
            "C2_A": id_res["law_a"]["c2"],
            "C2_B": id_res["law_b"]["c2"],
            "posterior_X123_A": str(post_a["p_X123"]),
            "posterior_X123_A_float": float(post_a["p_X123"]),
            "posterior_I_B": str(post_b["p_I"]),
            "posterior_I_B_float": float(post_b["p_I"]),
            "minimax_excess_risk": cal["minimax_regret_floor"],
            "minimax_excess_risk_pp": cal["minimax_regret_percentage_points"],
            "hoeffding_shots_5pct": 22112,
        },
        "two_round_theorem": {
            "refractory_risk_renewal": sw["matched_risk"],
            "refractory_risk_iid": sw["iid_risk"],
            "refractory_excess_risk": sw["excess_risk"],
            "disagreement_records": sw["disagreement_records"],
            "persistent_masses_4096": sw["persistent_masses_4096"],
        },
        "noisy_measurement_identification": {
            "exact_margin_A": cal["noisy_readout"]["A"]["true_margin"],
            "exact_margin_B": cal["noisy_readout"]["B"]["true_margin"],
            "band_A_lo": cal["noisy_readout"]["A"]["outer_band_1_1250"][0],
            "band_A_hi": cal["noisy_readout"]["A"]["outer_band_1_1250"][1],
            "band_B_lo": cal["noisy_readout"]["B"]["outer_band_1_1250"][0],
            "band_B_hi": cal["noisy_readout"]["B"]["outer_band_1_1250"][1],
        },
    }

