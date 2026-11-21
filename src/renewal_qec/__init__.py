"""Renewal Quantum Error Correction (renewal_qec).

Clean, self-contained implementation for reproducing all theoretical and empirical
results in "When renewal memory changes the logical correction" (Pelissier, 2026).
"""

from .exact import (
    Band,
    audit_noisy_law,
    implied_word,
    outer_margin,
    pair_law,
    render_proof_table,
    stationary_words,
    two_round_histories,
    verify_all_identification,
    verify_calibration_and_regret,
    verify_two_round_switch,
    witness_figure_values,
)
from .models import (
    BlockHMM,
    EdgeHMM,
    bits,
    build_general,
    burst_hazards,
    encode_general,
    expand_states,
    local_from_record,
    nonrenewal_witness,
    partition_probabilities,
    projected_renewal,
    rate,
    regime_hmm,
    stationary_age,
    stationary_distribution,
)
from .stats import (
    batch_intervals,
    bonferroni_t_interval,
    bootstrap_sensitivity,
    pair_discordance,
    power,
)

__all__ = [
    "Band",
    "BlockHMM",
    "EdgeHMM",
    "audit_noisy_law",
    "batch_intervals",
    "bits",
    "bonferroni_t_interval",
    "bootstrap_sensitivity",
    "build_general",
    "burst_hazards",
    "encode_general",
    "expand_states",
    "implied_word",
    "local_from_record",
    "nonrenewal_witness",
    "outer_margin",
    "pair_discordance",
    "pair_law",
    "partition_probabilities",
    "power",
    "projected_renewal",
    "rate",
    "regime_hmm",
    "render_proof_table",
    "stationary_age",
    "stationary_distribution",
    "stationary_words",
    "two_round_histories",
    "verify_all_identification",
    "verify_calibration_and_regret",
    "verify_two_round_switch",
    "witness_figure_values",
]
