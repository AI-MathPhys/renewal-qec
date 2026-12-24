"""Syndrome-only calibration and matched two-pass decoding on rotated memories."""
from __future__ import annotations

import numpy as np

from .models import markov_surrogate
from .selection import _bits


class RenewalDecoder:
    """Fit a renewal prior and decode with two-pass FastExchange.

    circuit and calibration_circuit are fast_exchange.RotatedMemoryCircuit
    instances. memory_order is the maximum fitted renewal lag. Both priors
    use memory_order + 1 hidden states per site. The fit also estimates a
    general HMM, so use with_prior() to compare without recalibrating.
    """

    prior = "renewal"

    def __init__(self, circuit, *, memory_order=2, shared=False, iterations=20,
                 seed=0, inference="fast_exchange"):
        if type(memory_order) is not int or memory_order < 1:
            raise ValueError("memory_order must be a positive integer")
        if type(iterations) is not int or iterations < 1 or inference != "fast_exchange":
            raise ValueError("Use fast_exchange and a positive integer iteration count")
        if not isinstance(shared, bool):
            raise ValueError("shared must be a boolean")
        self.circuit, self.memory_order = circuit, memory_order
        self.shared, self.iterations, self.seed = shared, iterations, seed

    def fit(self, calibration_detectors, *, calibration_circuit=None):
        """Fit both priors to binary (shots, detectors) data. No logical labels."""
        try:
            from .fast_exchange import fit_syndrome_only_renewal_and_hmm
        except ImportError as exc:
            raise ImportError("Install 'renewal-qec[circuit]' to fit a circuit decoder") from exc

        cal = self.circuit if calibration_circuit is None else calibration_circuit
        y = _bits(calibration_detectors, 2)
        if y.shape[1] != cal.num_detectors or len(y) < 2:
            raise ValueError("Need at least two shots matching the calibration circuit")
        if cal.rounds < self.memory_order + 3:
            raise ValueError("Need at least memory_order + 3 calibration rounds for interior lags")
        ren, hmm, diag = fit_syndrome_only_renewal_and_hmm(
            cal, cal.horizontal_blocks(self.shared), y, self.memory_order, self.shared, self.seed)
        if (diag["max_observed_lag"] < self.memory_order
                or not max(diag["ren_loss"], diag["hmm_loss"]) < 1e6):
            raise ValueError("Insufficient lag information or invalid fitted prior")
        self._configure(ren, hmm, diag)
        return self

    def _configure(self, ren, hmm, diag):
        from .fast_exchange import FastExchange

        blocks = self.circuit.horizontal_blocks(self.shared)
        laws = hmm if self.prior == "hmm" else ren
        if self.prior == "markov":
            if any(w * self.order > 10 for w in laws):
                raise ValueError("Dense Markov surrogate exceeds 1024 states per block")
            laws = {w: markov_surrogate(law, self.order) for w, law in laws.items()}
        if any(len(block) not in laws for block in blocks):
            raise ValueError("Missing calibration block width for deployment geometry")
        self._backend = FastExchange(self.circuit, blocks, laws, iterations=self.iterations,
                                     always_pass2=True)
        self._priors = ren, hmm
        self.diagnostics_ = dict(diag)

    def with_prior(self, prior, *, order=None):
        """Reuse this fit, graph geometry and inference settings with another prior."""
        if not hasattr(self, "_priors"):
            raise RuntimeError("Fit the decoder first")
        options = dict(memory_order=self.memory_order, shared=self.shared,
                       iterations=self.iterations, seed=self.seed)
        if prior == "markov":
            other = TruncatedDecoder(self.circuit, order=order, **options)
        elif prior in ("renewal", "hmm") and order is None:
            cls = HMMDecoder if prior == "hmm" else RenewalDecoder
            other = cls(self.circuit, **options)
        else:
            raise ValueError("Use renewal, hmm, or markov with an explicit order")
        other._configure(*self._priors, self.diagnostics_)
        return other

    def predict(self, detectors):
        """Predict one binary logical flip per row. This is approximate inference."""
        if not hasattr(self, "_backend"):
            raise RuntimeError("Fit the decoder first")
        y = _bits(detectors, 2)
        if y.shape[1] != self.circuit.num_detectors:
            raise ValueError("Detector count differs from the deployment circuit")
        return self._backend.decode_batch(y)


class HMMDecoder(RenewalDecoder):
    """General edge-emitting HMM fitted to the same parity moments."""

    prior = "hmm"


class TruncatedDecoder(RenewalDecoder):
    """Order-k stationary Markov surrogate of the fitted renewal block law."""

    prior = "markov"

    def __init__(self, circuit, *, order, **options):
        if type(order) is not int or order < 0:
            raise ValueError("Specify a nonnegative integer Markov order")
        super().__init__(circuit, **options)
        self.order = order
