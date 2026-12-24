"""Ideal repetition codes with independent renewal clocks (Sections B and C).

A fault excludes further faults for k-1 rounds. The conditional return
probability at lag k is v. All risks refer to terminal logical parity.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, lcm, log1p, sqrt
from operator import itemgetter
from typing import NamedTuple


class RepetitionRisks(NamedTuple):
    """Exact error probabilities and dimensionless minimax relative excess."""

    oracle_a: F
    oracle_b: F
    markov_on_b: F
    minimax_relative: F


class RepetitionExponents(NamedTuple):
    """Per-site risk roots and natural-log Markov/oracle growth rate."""

    endpoint: float
    interior: float
    oracle: float
    markov: float
    log_ratio: float


def _rate(k: int, p: float) -> float:
    if type(k) is not int or k < 2:
        raise ValueError("k must be an integer >= 2")
    p = float(p)
    if not 0 < p <= 1 / (k + 17):
        raise ValueError("The uniform recovery theorem assumes 0 < p <= 1/(k+17)")
    return p


def recurrence_cutoff(k: int, p: float) -> float:
    """Critical recurrence for positive-length intervals (Theorem 3(ii)).

    With one ideal record and odd distance tending to infinity, uniform
    relative excess vanishes exactly when the interval infimum is at
    least this value. The returned floating-point value is not a certificate.
    """
    p = _rate(k, p)
    t = p / (1 - k*p)
    x = 4*t / (1 + sqrt(1 + 8*t))
    return x * (2 + x) / (1 + x)**2


def probe_probability(k: int, p: F | float, v: F | float) -> F:
    """Probability of opposite endpoint increments for one ideal check.

    Theorem 4 uses independent probes on two neighbouring renewal sites.
    The endpoints are separated by k rounds. This is a Bernoulli parameter,
    not a finite-sample certificate or an estimate from a single trajectory.
    """
    p, v = F(str(p)), F(str(v))
    if type(k) is not int or k < 2 or not 0 < p <= F(1, k + 17) or not 0 <= v < 1:
        raise ValueError("Expected k >= 2, 0 < p <= 1/(k+17), 0 <= v < 1")
    # Each site changes with probability 2*p*(1-v). A check changes
    # when exactly one of its two independent sites changes.
    change = 2 * p * (1 - v)
    return 2 * change * (1 - change)


def repetition_exponents(k: int, p: float, v: float) -> RepetitionExponents:
    """Evaluate Theorem S6 for fixed recurrence 0 < v < 1.

    Each root is the limit of risk**(1/d) over odd d. The log ratio
    is the limit of log(Markov risk / oracle risk)/d. The Markov rule
    uses the order-(k-1) prior matching the calibrated windows.
    """
    if type(k) is not int or k < 2 or not 0 < p < 1/(k + 2):
        raise ValueError("Expected integer k >= 2 and 0 < p < 1/(k+2)")
    if not 0 < v < 1:
        raise ValueError("Expected 0 < v < 1")
    p, v = float(p), float(v)
    h = 1 - k*p
    a = h - p*(1-v)
    endpoint = 2*sqrt(p)*sqrt(1-v)*(sqrt(a) + sqrt(p)*sqrt(v))
    interior = 2*sqrt(p)*sqrt(a)
    markov = 2*sqrt(p)*sqrt(h)
    # Compute 1 - (H_v / H_M)^2 without subtracting nearly equal roots.
    # The endpoint deficit is (sqrt(a*c) - b)^2 / (h*p).
    t = p/h
    residual = (v - t*(1-v)) / (sqrt(a/h)*sqrt(v) + sqrt(t)*(1-v))
    deficit = min(t*(1-v), residual**2)
    if v == p / (1 - (k-1)*p):
        deficit = 0.0
    return RepetitionExponents(endpoint, interior, max(endpoint, interior),
                               markov, -0.5*log1p(-deficit))


def atoms(k, p, v):
    """Integer masses in the order 0, first, last, both, one interior."""
    a, b, c = 1 - (k + 1)*p + p*v, p*(1 - v), p*v
    den = lcm(a.denominator, b.denominator, c.denominator, p.denominator)
    vals = [int(x * den) for x in (a, b, b, c, p)]
    assert sum(vals[:4]) + (k - 1)*vals[4] == den
    return vals, den


def model(k, p, v_a=None, v_b=F(3, 4)):
    v_a = p if v_a is None else v_a
    return [atoms(k, p, v) for v in (v_a, v_b, p/(1-(k-1)*p))]


def minimax(ra, rb, gaps):
    """Equalize normalized regrets on the optimal fractional tradeoff curve."""
    left, right = 0, sum(y for x, y in gaps)
    if not right:
        return F()
    for _, x, y in sorted(((F(y, x), x, y) for x, y in gaps),
                          key=itemgetter(0), reverse=True):
        if (left+x)*rb >= (right-y)*ra:
            return F(left*y+right*x, ra*y+rb*x)
        left += x
        right -= y
    raise AssertionError("missing intersection")


def _score(d, laws, records, extra, probe_laws=None, probes=0):
    (_, da), (_, db), _ = laws
    ra, rb = extra
    trunc = rb
    gaps = []
    for mult, ((a0, a1), (b0, b1), (q0, q1)) in records:
        ra += mult*min(a0, a1)
        rb += mult*min(b0, b1)
        # Fixed deterministic tie convention. Ties with zero mass are harmless.
        assert q0 != q1 or b0 == b1
        trunc += mult*(b1 if q0 >= q1 else b0)
        if (a0-a1)*(b0-b1) < 0:
            gaps.append((mult*abs(a0-a1), mult*abs(b0-b1)))
    if probes and gaps:
        # Condition on the number of positive probes. For each law scale both
        # its oracle and its conflicting margins by the same denominator.
        # This preserves relative regret and keeps the optimization integral.
        qa, qb = probe_laws
        def weight(q, j):
            return q.numerator**j * (q.denominator-q.numerator)**(probes-j)

        expanded = []
        for j in range(probes+1):
            mult = comb(probes, j)
            wa, wb = mult*weight(qa, j), mult*weight(qb, j)
            expanded.extend((x*wa, y*wb) for x, y in gaps)
        excess = minimax(ra*qa.denominator**probes, rb*qb.denominator**probes, expanded)
    else:
        excess = minimax(ra, rb, gaps)
    return RepetitionRisks(F(ra, da**d), F(rb, db**d), F(trunc, db**d), excess)


def repetition_risks(k: int, d: int, p: F | float, *, v_a: F | float | None = None,
                     v_b: F | float = F(3, 4), probes: int = 0) -> RepetitionRisks:
    """Exact two-law minimax game on one ideal (k+1)-round deployment.

    The sites are independent. By default the recurrences are p and 3/4.
    Pass Fractions for exact inputs. Floating-point rates are interpreted
    through their decimal strings. By default there are no extra probes.
    Optional IID probes follow probe_probability and affect only the minimax rule.
    An odd distance allows one representative per orbit of the four
    simultaneous endpoint shifts. Runtime grows cubically in d in count
    tuples, with additional sorting and arbitrary-precision arithmetic.
    """
    if type(k) is not int or k < 2 or type(d) is not int or d < 3 or d % 2 == 0:
        raise ValueError("Expected integer k >= 2 and odd integer d >= 3")
    if type(probes) is not int or probes < 0:
        raise ValueError("probes must be a nonnegative integer")
    p = F(str(p))
    v_a = p if v_a is None else F(str(v_a))
    v_b = F(str(v_b))
    if not 0 < p < F(1, k + 2) or not (0 < v_a < 1 and 0 < v_b < 1):
        raise ValueError("Expected 0 < p < 1/(k+2) and recurrences strictly between 0 and 1")
    laws = model(k, p, v_a, v_b)
    m = d//2
    powers = [[[x**j for j in range(d+1)] for x in law] for law, _ in laws]
    # Two-word orbits containing a nonconstant interior: {0,e_t} or {f,e_t}.
    extra = [(k-1)*sum(comb(d, j)*(a[j]*s[d-j]+c[d-j]*s[j])
                       for j in range(1, m+1)) for a, _, _, c, s in powers[:2]]

    def records():
        for i in range((d+3)//4, d+1):
            for j in range(min(i, d-i)+1):
                for l in range(min(i, d-i-j)+1):
                    u = d-i-j-l
                    # Lexicographically largest count tuple in each orbit.
                    # Odd d forbids any nonidentity stabilizer of the tuple.
                    if (i,j,l,u) < max((j,i,u,l), (l,u,i,j), (u,l,j,i)):
                        continue
                    mult = comb(d,i)*comb(d-i,j)*comb(d-i-j,l)
                    values = []
                    for a,b,_,c,s in powers:
                        even = (a[i]*c[u] + a[u]*c[i])*b[j+l]
                        odd = (a[j]*c[l] + a[l]*c[j])*b[i+u]
                        if i == d:  # all-zero syndrome also allows interior constants
                            odd += (k-1)*s[d]
                        values.append((even, odd))
                    yield mult, values
    probe_laws = tuple(probe_probability(k, p, v) for v in (v_a, v_b)) if probes else None
    return _score(d, laws, records(), extra, probe_laws, probes)


@dataclass(frozen=True)
class RepetitionStudy:
    """Independent sites and ideal checks. Finite games use only the two endpoints.

    The interval cutoff and exponents are floating-point asymptotic quantities.
    The exact game permits randomized recovery after observing the deployment
    syndrome and optional independent Bernoulli probes at the same recurrence.
    A probe is one check on two fresh sites, not an entire calibration record.
    """

    k: int
    fault_rate: F | float
    recurrence_interval: tuple[F | float, F | float]

    def __post_init__(self):
        p = F(str(self.fault_rate))
        a, b = (F(str(x)) for x in self.recurrence_interval)
        if type(self.k) is not int or self.k < 2 or not 0 < p <= F(1, self.k + 17):
            raise ValueError("Expected integer k >= 2 and 0 < fault_rate <= 1/(k+17)")
        if not 0 < a < b < 1:
            raise ValueError("Expected 0 < lower recurrence < upper recurrence < 1")
        object.__setattr__(self, "fault_rate", p)
        object.__setattr__(self, "recurrence_interval", (a, b))

    def recurrence_cutoff(self):
        """Floating-point cutoff for a positive-length recurrence interval."""
        return recurrence_cutoff(self.k, self.fault_rate)

    def logical_error_exponents(self):
        """Per-site risk roots and log ratios at the two endpoints."""
        return tuple(repetition_exponents(self.k, self.fault_rate, v)
                     for v in self.recurrence_interval)

    def risks(self, distance, *, probes=0):
        """Return exact risks. Only the minimax rule uses calibration probes."""
        a, b = self.recurrence_interval
        return repetition_risks(self.k, distance, self.fault_rate, v_a=a, v_b=b, probes=probes)

    def relative_excess(self, distances, *, probes=0):
        """Two-endpoint minimax relative excess by distance, in fractions."""
        return {d: self.risks(d, probes=probes).minimax_relative for d in distances}

    def calibration_budget(self, distance, target_excess, *, max_probes=64):
        """Least probe count attaining the endpoint target, or None above the cap.

        Binary search is valid because a decoder may always ignore the last
        probe. The target is a fraction, not a percentage. This is not a
        uniform upper bound over interior recurrence values.
        """
        target = F(str(target_excess))
        if target < 0 or type(max_probes) is not int or max_probes < 0:
            raise ValueError("Target and integer probe cap must be nonnegative")
        def enough(n):
            return self.risks(distance, probes=n).minimax_relative <= target

        if enough(0):
            return 0
        low, high = 0, 1
        while high <= max_probes and not enough(high):
            low, high = high, 2 * high
        if high > max_probes:
            if low == max_probes or not enough(max_probes):
                return None
            high = max_probes
        while high - low > 1:
            mid = (high + low) // 2
            if enough(mid):
                high = mid
            else:
                low = mid
        return high

    def recurrence_confidence_interval(self, successes, trials, *, alpha=0.05):
        """Invert a two-sided Clopper-Pearson interval for the probe probability.

        Requires IID probes, known p and fixed sample size. Returns the
        intersection with the assumed interval or None if disjoint.
        """
        from scipy.stats import binomtest

        if (type(trials) is not int or type(successes) is not int
                or not 0 <= successes <= trials or trials < 1 or not 0 < alpha < 1):
            raise ValueError("Expected integer 0 <= successes <= trials, trials > 0 and 0 < alpha < 1")
        ci = binomtest(successes, trials).proportion_ci(confidence_level=1-alpha, method="exact")
        def inverse(q):
            return 1 - q / (2 * float(self.fault_rate) * (1 + sqrt(max(0, 1 - 2*q))))

        low, high = self.recurrence_interval
        lo, hi = max(float(low), inverse(min(ci.high, .5))), min(float(high), inverse(ci.low))
        return (float(lo), float(hi)) if lo <= hi else None
