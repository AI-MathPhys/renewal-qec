"""Renewal Quantum Error Correction (``renewal-qec``).

Modular Python library accompanying:
"Temporal fault memory and the limits of local noise calibration in quantum error correction"
(Aurélien Pélissier, 2026).

Core pure-NumPy/SciPy modules (always available):
  - ``renewal_qec.exact``: exact rational verification of analytical results (Theorem 1, Corollary S1, Propositions S1-S2, Theorems S1-S2).
  - ``renewal_qec.css``: arbitrary-rate CSS & quantum LDPC code verification (Theorem 2, Corollary S2).
  - ``renewal_qec.models``: stationary renewal laws, EdgeHMM, BlockHMM, exact Markov-k surrogates.
  - ``renewal_qec.calibration``: syndrome-only overlap estimation, variable-horizon repetition likelihoods & 64-bin MLE.
  - ``renewal_qec.decision_risk``: posterior-optimal recovery, exact Bayes regret, risk matrices & worst-case bounds.
  - ``renewal_qec.sequential_certification``: anytime-valid likelihood-ratio e-processes & confidence sequences.
  - ``renewal_qec.adaptive_calibration``: decision-oriented adaptive acquisition & baseline policies.
  - ``renewal_qec.scaling``: binomial-MLE finite-size scaling (FSS), paired bootstrap & suppression factors.
  - ``renewal_qec.stats``: stratified block bootstrap, cluster Student-t, Clopper-Pearson, McNemar.
  - ``renewal_qec.hardware``: causal elapsed-age hazards, Spitz edge inversion, sequential rate tracking.
  - ``renewal_qec.zenodo``: Zenodo archival dataset bundler and safe SHA-256 verifier.

Optional circuit-decoding modules (``pip install "renewal-qec[circuit]"``):
  - ``renewal_qec.exact_bayes``: exact MacWilliams FWHT Bayesian logical-coset solver.
  - ``renewal_qec.fast_exchange``: vectorized two-pass BP + PyMatching temporal decoder.
  - ``renewal_qec.circuit`` & ``renewal_qec.decoders``: Stim circuit builders & matched replay arms.
"""

from __future__ import annotations

__version__ = "1.0.3"

from .adaptive_calibration import (
    CalibrationAction,
    DiscreteObservationModel,
    EpisodeTrajectory,
    posterior_entropy,
    run_calibration_episode,
    score_action_exact,
    score_action_mc,
    select_acquisition,
)
from .calibration import (
    all_zero_logical_margin,
    exact_64bin_probs,
    exact_repetition3_cosets,
    exact_repetition3_syndrome_probs,
    fisher_information_64bin,
    fit_64bin_mle,
    single_site_word_probs_from_gap_law,
    single_site_word_probs_from_hmm,
)
from .decision_risk import (
    CrossDecodingRiskProblem,
    ExactCosetDecisionProblem,
)
from .sequential_certification import (
    CertificateStatus,
    SequentialCertifier,
    krichevsky_trofimov_log_prob,
)
from .css import (
    CSSCode,
    generalized_bicycle_code,
    hypergraph_product_code,
    quantum_bch_31_11_5,
    quantum_hamming_code,
    repetition_code,
    rotated_surface_d3_code,
    sample_random_css_codes,
    shor_code,
    shor_hamming_code,
    steane_code,
    toric_code,
    verify_css_non_identifiability,
)
from .exact import (
    LAW_A,
    LAW_B,
    Band,
    audit_noisy_law,
    cross_check_moments,
    exact_horizon_k_minimax,
    general_d_weight_w_threshold,
    horizon_k_bursty_threshold,
    implied_word,
    is_renewal_admissible_3round,
    outer_margin,
    pair_law,
    render_proof_table,
    stationary_words,
    two_round_difference_table,
    two_round_full_8x8_table,
    two_round_histories,
    verify_all_exact_claims,
    verify_all_identification,
    verify_calibration_and_regret,
    verify_k_round_indistinguishability,
    verify_two_round_switch,
    witness_all_zero_posteriors,
    witness_figure_values,
)
from .hardware import (
    causal_tls_multipliers,
    evaluate_detector_logloss,
    features,
    fit_hardware_hazards,
    spitz_lag_edge_prob,
    summarize_hardware_archive,
)
from .models import (
    BlockHMM,
    EdgeHMM,
    bits,
    build_general,
    burst_hazards,
    encode_general,
    expand_states,
    lag_k_renewal_hazards,
    local_from_record,
    markov_surrogate,
    nonrenewal_witness,
    partition_probabilities,
    projected_renewal,
    rate,
    regime_hmm,
    stationary_age,
    stationary_distribution,
)
from .scaling import (
    bootstrap_fss,
    bootstrap_lambda_crossing,
    fit_fss_mle,
    fit_per_round_error,
    interp_crossing,
    log_lambda_at_rates,
    paired_bootstrap_fss,
    paired_bootstrap_lambda_crossing,
    pairwise_crossing_bootstrap,
)
from .stats import (
    batch_intervals,
    bonferroni_t_interval,
    bootstrap_sensitivity,
    clopper_pearson_ci,
    exact_mcnemar_z,
    pair_discordance,
    paired_cluster_ci,
    paired_signflip_pvalue,
    power,
    stratified_block_bootstrap,
)
from .zenodo import (
    build_zenodo_archive,
    download_zenodo_archive,
    safe_extract_zenodo_archive,
    upload_zenodo_archive,
    verify_sha256sums,
)

__all__ = [
    "__version__",
    "LAW_A",
    "LAW_B",
    "Band",
    "BlockHMM",
    "CSSCode",
    "CalibrationAction",
    "CertificateStatus",
    "CrossDecodingRiskProblem",
    "DiscreteObservationModel",
    "EdgeHMM",
    "EpisodeTrajectory",
    "ExactCosetDecisionProblem",
    "SequentialCertifier",
    "all_zero_logical_margin",
    "audit_noisy_law",
    "batch_intervals",
    "bits",
    "bonferroni_t_interval",
    "bootstrap_fss",
    "bootstrap_lambda_crossing",
    "bootstrap_sensitivity",
    "build_general",
    "build_zenodo_archive",
    "burst_hazards",
    "causal_tls_multipliers",
    "clopper_pearson_ci",
    "cross_check_moments",
    "download_zenodo_archive",
    "encode_general",
    "evaluate_detector_logloss",
    "exact_64bin_probs",
    "exact_horizon_k_minimax",
    "exact_mcnemar_z",
    "exact_repetition3_cosets",
    "exact_repetition3_syndrome_probs",
    "expand_states",
    "features",
    "fisher_information_64bin",
    "fit_64bin_mle",
    "fit_fss_mle",
    "fit_hardware_hazards",
    "fit_per_round_error",
    "general_d_weight_w_threshold",
    "generalized_bicycle_code",
    "horizon_k_bursty_threshold",
    "hypergraph_product_code",
    "implied_word",
    "interp_crossing",
    "is_renewal_admissible_3round",
    "krichevsky_trofimov_log_prob",
    "lag_k_renewal_hazards",
    "local_from_record",
    "log_lambda_at_rates",
    "markov_surrogate",
    "nonrenewal_witness",
    "outer_margin",
    "pair_discordance",
    "pair_law",
    "paired_bootstrap_fss",
    "paired_bootstrap_lambda_crossing",
    "paired_cluster_ci",
    "paired_signflip_pvalue",
    "pairwise_crossing_bootstrap",
    "partition_probabilities",
    "posterior_entropy",
    "power",
    "projected_renewal",
    "quantum_bch_31_11_5",
    "quantum_hamming_code",
    "rate",
    "regime_hmm",
    "render_proof_table",
    "repetition_code",
    "rotated_surface_d3_code",
    "run_calibration_episode",
    "safe_extract_zenodo_archive",
    "sample_random_css_codes",
    "score_action_exact",
    "score_action_mc",
    "select_acquisition",
    "shor_code",
    "shor_hamming_code",
    "single_site_word_probs_from_gap_law",
    "single_site_word_probs_from_hmm",
    "spitz_lag_edge_prob",
    "stationary_age",
    "stationary_distribution",
    "stationary_words",
    "steane_code",
    "stratified_block_bootstrap",
    "summarize_hardware_archive",
    "toric_code",
    "two_round_difference_table",
    "two_round_full_8x8_table",
    "two_round_histories",
    "upload_zenodo_archive",
    "verify_all_exact_claims",
    "verify_all_identification",
    "verify_calibration_and_regret",
    "verify_css_non_identifiability",
    "verify_k_round_indistinguishability",
    "verify_sha256sums",
    "verify_two_round_switch",
    "witness_all_zero_posteriors",
    "witness_figure_values",
]
