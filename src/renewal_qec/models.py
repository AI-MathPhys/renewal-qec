"""Stochastic renewal processes, coupled block HMMs, and structural mismatch laws.

Implements:
- Stationary renewal age distributions and common-uniform partition couplings
  that preserve every site's exact marginal waiting-time law across all theta in [0, 1].
- EdgeHMM and coupled BlockHMM representations for singleton and paired sources.
- Exact state-splitting and general-HMM parameterization for syndrome-only calibration.
- Structural mismatch models: persistent two-state non-renewal regime and
  row-wide correlated burst mixtures.
"""

from dataclasses import dataclass
from fractions import Fraction as F
import numpy as np
from scipy.sparse import csr_matrix
from scipy.special import expit, logit, softmax


def bits(values, n):
    """Little-endian binary expansion of integers into length-n bit rows."""
    return ((np.asarray(values)[..., None] >> np.arange(n)) & 1).astype(np.uint8)


def stationary_age(h):
    """Exact stationary age distribution for capped hazards with geometric tail."""
    h = np.asarray(h, float)
    if h.ndim != 1 or not len(h) or np.any((h < 0) | (h > 1)) or h[-1] <= 0:
        raise ValueError("Hazards must lie in [0,1] with a positive geometric tail")
    p = np.cumprod(np.r_[1.0, 1.0 - h[:-1]])
    p[-1] /= h[-1]
    return p / p.sum()


def stationary_distribution(matrix):
    """Stationary distribution of a finite ergodic Markov transition matrix."""
    k = len(matrix)
    system = matrix.T - np.eye(k)
    system[-1] = 1.0
    rhs = np.zeros(k)
    rhs[-1] = 1.0
    answer = np.linalg.solve(system, rhs)
    answer = np.maximum(answer, 0.0)
    return answer / answer.sum()


def burst_hazards(rate_target, first=0.4, second=0.1):
    """Three-age renewal hazard vector with specified first two hazards and mean rate."""
    tail = (1.0 - first) * (1.0 - second) / (1.0 / rate_target - 1.0 - (1.0 - first))
    h = np.array([first, second, tail], dtype=float)
    if not 0.0 < tail <= 1.0:
        raise ValueError("Rate incompatible with specified first two hazards")
    return h


def validate_partitions(partitions, n):
    if not partitions:
        raise ValueError("At least one partition is required")
    for partition in partitions:
        flat = [i for block in partition for i in block]
        if any(not block for block in partition) or sorted(flat) != list(range(n)):
            raise ValueError("Each partition must cover every site exactly once")


def partition_probabilities(hazards, partitions, theta):
    """Common-uniform block coupling preserving exact single-site renewal hazards."""
    h = np.atleast_2d(np.asarray(hazards, float))
    n = h.shape[1]
    validate_partitions(partitions, n)
    if not 0.0 <= theta <= 1.0 or np.any((h < 0.0) | (h > 1.0)):
        raise ValueError("Invalid coupling strength or hazards")
    z = bits(np.arange(2**n), n).astype(bool)
    result = np.zeros((len(h), len(z)))
    for partition in partitions:
        p = np.ones_like(result)
        for block in partition:
            hb = h[:, None, list(block)]
            zb = z[None, :, list(block)]
            independent = np.prod(np.where(zb, hb, 1.0 - hb), axis=-1)
            upper = np.min(np.where(zb, hb, 1.0), axis=-1)
            lower = np.max(np.where(zb, 0.0, hb), axis=-1)
            common = np.maximum(upper - lower, 0.0)
            p *= (1.0 - theta) * independent + theta * common
        result += p / len(partitions)
    return result


@dataclass
class EdgeHMM:
    """Edge-emitting Hidden Markov Model with transition tensor [symbol, old_state, new_state]."""

    transitions: np.ndarray
    initial: np.ndarray

    def __post_init__(self):
        self.transitions = np.asarray(self.transitions, float)
        self.initial = np.asarray(self.initial, float)
        self.k = len(self.initial)
        if self.transitions.shape != (2, self.k, self.k):
            raise ValueError("Expected two square emission-transition matrices")
        if np.any(self.transitions < 0) or np.any(self.initial < 0):
            raise ValueError("Negative HMM probabilities")
        if not np.allclose(self.transitions.sum(axis=(0, 2)), 1.0) or not np.isclose(
            self.initial.sum(), 1.0
        ):
            raise ValueError("HMM must be normalized")

    @property
    def states(self) -> int:
        return int(self.k)

    @classmethod
    def from_renewal(cls, hazards):
        """Construct the exact age-tracking EdgeHMM for a capped renewal hazard vector."""
        h = np.asarray(hazards, float)
        t = np.zeros((2, len(h), len(h)))
        for a in range(len(h)):
            t[1, a, 0] = h[a]
            t[0, a, min(a + 1, len(h) - 1)] = 1.0 - h[a]
        return cls(t, stationary_age(h))

    def sequence_likelihood(self, sequences):
        """Log-likelihood of binary emission sequences under this EdgeHMM."""
        seq = np.asarray(sequences, int)
        alpha = np.broadcast_to(self.initial, (len(seq), self.k)).copy()
        ll = np.zeros(len(seq))
        for step in seq.T:
            alpha = np.einsum("bi,bij->bj", alpha, self.transitions[step])
            scale = alpha.sum(axis=1)
            ll += np.log(scale)
            alpha /= scale[:, None]
        return ll

    def posteriors(self, l0, l1):
        """Forward-backward per-round event posteriors P(Z_t = 1 | l0, l1) for batch [B, T]."""
        l0 = np.asarray(l0, float)
        l1 = np.asarray(l1, float)
        batch, rounds = l0.shape
        t0, t1 = self.transitions[0], self.transitions[1]
        alpha = np.zeros((batch, rounds + 1, self.k), dtype=float)
        alpha[:, 0, :] = self.initial[None, :]
        for t in range(rounds):
            step = (
                l0[:, t, None] * (alpha[:, t, :] @ t0)
                + l1[:, t, None] * (alpha[:, t, :] @ t1)
            )
            norm = np.maximum(step.sum(axis=1, keepdims=True), 1e-300)
            alpha[:, t + 1, :] = step / norm

        beta = np.ones((batch, rounds + 1, self.k), dtype=float)
        for t in range(rounds - 1, -1, -1):
            step = (
                l0[:, t, None] * (beta[:, t + 1, :] @ t0.T)
                + l1[:, t, None] * (beta[:, t + 1, :] @ t1.T)
            )
            norm = np.maximum(step.sum(axis=1, keepdims=True), 1e-300)
            beta[:, t, :] = step / norm

        out = np.zeros((batch, rounds), dtype=float)
        for t in range(rounds):
            w0 = l0[:, t] * np.einsum("bi,ij,bj->b", alpha[:, t, :], t0, beta[:, t + 1, :])
            w1 = l1[:, t] * np.einsum("bi,ij,bj->b", alpha[:, t, :], t1, beta[:, t + 1, :])
            out[:, t] = w1 / np.maximum(w0 + w1, 1e-300)
        return out


def rate(local):
    """Stationary per-round event probability of an EdgeHMM."""
    return float(local.initial @ local.transitions[1].sum(axis=1))


def local_from_record(record):
    """Reconstruct an EdgeHMM from a serialized fit record dictionary."""
    return EdgeHMM(record["transitions"], record["initial"])


def regime_hmm(rate_target=0.03):
    """Two-state Markov-modulated Bernoulli source (persistent hidden state across events)."""
    hazards = np.array([0.005, 0.4])
    high_fraction = (rate_target - hazards[0]) / (hazards[1] - hazards[0])
    down = 0.1
    up = down * high_fraction / (1.0 - high_fraction)
    p = np.array([[1.0 - up, up], [down, 1.0 - down]])
    d = np.stack([(1.0 - hazards[:, None]) * p, hazards[:, None] * p])
    return EdgeHMM(d, stationary_distribution(p))


def nonrenewal_witness():
    """Exact rational next-event probabilities following histories 01 and 11 under regime_hmm."""
    p = [[F(147, 148), F(1, 148)], [F(1, 10), F(9, 10)]]
    h = [F(1, 200), F(2, 5)]

    def next_event(history):
        a = [F(74, 79), F(5, 79)]
        for z in history:
            a = [
                sum(a[i] * (h[i] if z else 1 - h[i]) * p[i][j] for i in range(2))
                for j in range(2)
            ]
            total = sum(a)
            a = [v / total for v in a]
        return sum(a[i] * h[i] for i in range(2))

    return next_event((0, 1)), next_event((1, 1))


@dataclass
class BlockHMM:
    """Factor HMM over a singleton (width=1) or coupled pair (width=2) of sites."""

    matrices: np.ndarray  # [binary symbol mask, old hidden state, next state]
    initial: np.ndarray
    width: int

    def __post_init__(self):
        self.states = len(self.initial)
        self.symbols = (np.arange(2**self.width)[:, None] >> np.arange(self.width)) & 1
        self.sparse = [csr_matrix(m) for m in self.matrices]

    @classmethod
    def coupled(cls, local, width=1, theta=0.0):
        """Construct a singleton or common-uniform coupled pair factor from `local`."""
        if width == 1:
            return cls(local.transitions.copy(), local.initial.copy(), 1)
        if width != 2 or not 0.0 <= theta <= 1.0:
            raise ValueError("Implemented scalable factors have width one or two")
        k = local.k
        hidden = np.column_stack([np.arange(k * k) % k, np.arange(k * k) // k])
        hazard = local.transitions[1].sum(axis=1)
        emission = partition_probabilities(hazard[hidden], (((0, 1),),), theta)
        conditional = np.zeros_like(local.transitions)
        for z in (0, 1):
            denominator = local.transitions[z].sum(axis=1)
            np.divide(
                local.transitions[z],
                denominator[:, None],
                out=conditional[z],
                where=denominator[:, None] > 0,
            )
        matrices = []
        for mask in range(4):
            kernel = emission[:, mask, None].copy() * np.ones((1, k * k))
            for site in (0, 1):
                symbol = (mask >> site) & 1
                kernel *= conditional[symbol][
                    hidden[:, site, None], hidden[None, :, site]
                ]
            matrices.append(kernel)
        return cls(np.array(matrices), local.initial[hidden].prod(axis=1), 2)

    def right(self, values, z):
        if self.states <= 8 or len(values) <= 32:
            return values @ self.matrices[z]
        return (self.sparse[z].T @ values.T).T

    def left(self, values, z):
        if self.states <= 8 or len(values) <= 32:
            return values @ self.matrices[z].T
        return (self.sparse[z] @ values.T).T

    def characteristic(self, patterns):
        """Exact E[(-1)^sum(pattern * symbols)] for each binary pattern [batch, time, width]."""
        patterns = np.asarray(patterns, np.uint8)
        alpha = np.broadcast_to(self.initial, (len(patterns), self.states)).copy()
        for t in range(patterns.shape[1]):
            signs = 1 - 2 * ((patterns[:, t].astype(int) @ self.symbols.T) % 2)
            alpha = sum(
                self.right(alpha, z) * signs[:, z, None]
                for z in range(len(self.symbols))
            )
        return alpha.sum(axis=1)

    def marginals(self, rounds):
        """Unconditional per-round symbol distributions [rounds, 2**width]."""
        state = self.initial.copy()
        result = []
        for _ in range(rounds):
            result.append([np.sum(state @ m) for m in self.matrices])
            state = state @ self.matrices.sum(axis=0)
        return np.asarray(result)

    def joint_distribution(self, length):
        """Exact stationary joint probability tensor of shape ``(2**width,) * length``."""
        m = len(self.matrices)
        # Recursively propagate row vectors alpha[prefix_idx, hidden_state]
        alpha = self.initial[None, :].copy()
        for _ in range(length):
            alpha = np.stack([alpha @ self.matrices[z] for z in range(m)], axis=1)
            alpha = alpha.reshape(-1, self.states)
        probs = alpha.sum(axis=1).reshape((m,) * length)
        probs = np.maximum(probs, 0.0)
        return probs / probs.sum()


def markov_surrogate(block_law: BlockHMM | EdgeHMM, order: int) -> BlockHMM:
    """Construct the exact stationary ``order``-th order Markov surrogate of ``block_law``.

    Accepts either a ``BlockHMM`` or a single-site ``EdgeHMM`` (automatically
    wrapped as a width-1 ``BlockHMM``). Preserves the exact ``(order + 1)``-round
    joint symbol distribution while removing conditional dependence beyond ``order``.
    """
    if isinstance(block_law, EdgeHMM):
        block_law = BlockHMM(block_law.transitions.copy(), block_law.initial.copy(), width=1)
    if order < 0:
        raise ValueError("Markov order must be non-negative")
    m = len(block_law.matrices)
    if order == 0:
        p1 = block_law.joint_distribution(1)
        mats = p1[:, None, None].copy()
        return BlockHMM(mats, np.array([1.0]), block_law.width)

    joint = block_law.joint_distribution(order + 1)  # shape (m,) * (order + 1)
    n_states = m**order
    flat_joint = joint.reshape(n_states, m)
    init = flat_joint.sum(axis=1)
    init = np.maximum(init, 0.0)
    init /= init.sum()

    mats = np.zeros((m, n_states, n_states), dtype=float)
    mod = m ** (order - 1)
    for s in range(n_states):
        denom = init[s]
        if denom <= 0.0:
            # Unreachable state: place valid self-loop/uniform transition to stay normalized
            mats[0, s, 0] = 1.0
            continue
        suffix = s % mod
        for z in range(m):
            nxt = suffix * m + z
            mats[z, s, nxt] = flat_joint[s, z] / denom
    # Keep only reachable states (dramatically shrinks state space when dead time forbids words!)
    keep = init > 1e-15
    if not np.all(keep):
        idx = np.where(keep)[0]
        mats = mats[:, idx][:, :, idx]
        init = init[idx]
        init /= init.sum()
    return BlockHMM(mats, init, block_law.width)


def lag_k_renewal_hazards(rate_target: float, lag: int, return_prob: float) -> np.ndarray:
    """Stationary dead-time-(lag-1) renewal hazard vector with r_1=...=r_{lag-1}=0, r_lag=return_prob.

    Returns hazard array ``h`` of length ``lag + 1`` with ``h[0:lag-1] = 0``, ``h[lag-1] = return_prob``,
    and geometric tail ``h[lag]`` chosen so that the stationary fault rate equals ``rate_target``.
    """
    if lag < 1 or not (0.0 <= return_prob < 1.0):
        raise ValueError("Require lag >= 1 and 0 <= return_prob < 1")
    # Mean waiting time: E[W] = sum_{a=0}^{lag-1} S(a) + S(lag) / h_tail = lag + (1 - return_prob) / h_tail
    denom = 1.0 / rate_target - float(lag)
    if denom <= 0.0:
        raise ValueError(f"rate_target={rate_target} exceeds maximum 1/{lag}")
    tail = (1.0 - return_prob) / denom
    if not (0.0 < tail <= 1.0):
        raise ValueError(f"Invalid tail hazard {tail} for rate={rate_target}, lag={lag}, v={return_prob}")
    h = np.zeros(lag + 1, dtype=float)
    h[lag - 1] = return_prob
    h[lag] = tail
    return h


def expand_states(local, states):
    """Split states of `local` without changing any emitted path probability."""
    if states < local.k:
        raise ValueError("State splitting cannot reduce dimension")
    mapping = np.arange(states) % local.k
    multiplicity = np.bincount(mapping, minlength=local.k)
    matrices = (
        local.transitions[:, mapping[:, None], mapping[None, :]]
        / multiplicity[mapping][None, None, :]
    )
    initial = local.initial[mapping] / multiplicity[mapping]
    return EdgeHMM(matrices, initial)


def build_general(parameters, states):
    """Build a general k-state EdgeHMM from unconstrained real parameters."""
    k = states
    h = expit(parameters[:k])
    r = np.asarray(parameters[k : k + 2 * k * (k - 1)]).reshape(2, k, k - 1)
    conditional = softmax(np.concatenate([np.zeros((2, k, 1)), r], axis=2), axis=2)
    matrices = conditional * np.stack([1.0 - h, h])[:, :, None]
    return EdgeHMM(matrices, stationary_distribution(matrices.sum(axis=0)))


def encode_general(local, smoothing=1e-4):
    """Invert `build_general` onto bounded [-12, 12] logits/log-odds."""
    h = local.transitions[1].sum(axis=1)
    conditional = local.transitions / np.maximum(
        local.transitions.sum(axis=2, keepdims=True), 1e-300
    )
    conditional = (conditional + smoothing) / (1.0 + local.k * smoothing)
    odds = np.log(conditional[:, :, 1:] / conditional[:, :, :1]).ravel()
    return np.clip(
        np.r_[logit(np.clip(h, expit(-12), expit(12))), odds], -12.0, 12.0
    )


def projected_renewal(local, states):
    """Keep leading fitted hazards and choose a geometric tail preserving the mean rate."""
    prefix = local.transitions[1].sum(axis=1)[: states - 1]
    survival = np.cumprod(np.r_[1.0, 1.0 - prefix])
    tail = survival[-1] / (1.0 / rate(local) - survival[:-1].sum())
    return EdgeHMM.from_renewal(np.r_[prefix, np.clip(tail, expit(-12), expit(12))])
