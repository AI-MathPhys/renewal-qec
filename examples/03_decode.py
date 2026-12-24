"""Compare fitted priors on the same calibration records and held-out circuits."""
import numpy as np
import renewal_qec as rq
from renewal_qec.fast_exchange import RotatedMemoryCircuit, stationary_coupled_block

circuit = RotatedMemoryCircuit(distance=3, rounds=6, p_base=0.002, basis="z")
law = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, 2, 0.75))
blocks = circuit.horizontal_blocks(False)
laws = {1: stationary_coupled_block(law, 1, 0.0)}
train, _ = circuit.sample(blocks, laws, n_shots=1024, seed=7)
test, truth = circuit.sample(blocks, laws, n_shots=64, seed=8)

decoder = rq.RenewalDecoder(circuit, memory_order=2, seed=9).fit(train)
models = [decoder, decoder.with_prior("hmm"), decoder.with_prior("markov", order=1)]
for model in models:
    predicted = model.predict(test)
    assert predicted.shape == truth.shape
    print(model.prior, "errors among 64 shots:", np.count_nonzero(predicted != truth))
