"""Unit and integration tests for the ``renewal_qec`` Python library API."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import numpy as np
import pytest

import renewal_qec as rq
from renewal_qec.cli import main as cli_main


def test_exact_rational_claims_and_8x8_table() -> None:
    report = rq.verify_all_exact_claims()
    w = report["three_round_witness"]
    assert w["posterior_X123_A"] == "29/45"
    assert w["posterior_I_B"] == "1024/1755"
    assert w["minimax_excess_risk"] == "3809/469476"

    t_a = rq.two_round_full_8x8_table(rq.LAW_A)
    t_b = rq.two_round_full_8x8_table(rq.LAW_B)
    assert t_a == t_b
    assert len(t_a) == 8 and all(len(row) == 8 for row in t_a)
    assert sum(cell for row in t_a for cell in row) == Fraction(1, 1)
    assert sum(1 for row in t_a for cell in row if cell > 0) == 27


def test_renewal_admissibility_boundary_conditions() -> None:
    # Zero-tail boundary (r1=0, r2=1, p=0.1) has nonnegative 3-round words but NO stationary renewal law
    assert rq.is_renewal_admissible_3round(0.1, 0.0, 1.0) == (True, False)
    assert rq.is_renewal_admissible_3round(1.0 / 3.0, 0.0, 2.0 / 3.0) == (True, True)
    assert rq.is_renewal_admissible_3round(1.0 / 3.0, 0.0, 8.0 / 9.0) == (True, True)
    assert rq.is_renewal_admissible_3round(0.1, 0.0, 0.99) == (True, True)
    assert rq.is_renewal_admissible_3round(0.55, 0.0, 0.5) == (False, False)


def test_general_d_weight_w_and_horizon_k_minimax() -> None:
    u_ratio = rq.general_d_weight_w_threshold(0.01, 15, 7) / 0.01
    assert 0.57 < u_ratio < 0.59

    for K in (2, 3, 4, 5):
        ind_diff = rq.verify_k_round_indistinguishability(K, p=1e-3, v_a=1e-3, v_b=0.75)
        assert ind_diff < 1e-15
        res = rq.exact_horizon_k_minimax(K, p=1e-3, v_a=1e-3, v_b=0.75)
        assert abs(res["minimax_rel_excess"] - 10.0 / (21 * K - 7)) < 0.002


def test_css_and_qldpc_library_theorem2() -> None:
    # Single-logical codes
    rep3 = rq.repetition_code(3).verify_non_identifiability(max_d_search=3, run_exact_interior=True, check_k3=True)
    assert rep3 is not None and abs(rep3["v_star"] - 1.0 / 3.0) < 1e-12
    assert abs(rep3["exact_all_interior"]["diff_exact_K2_p1e4"]) < 1e-4

    surf9 = rq.rotated_surface_d3_code().verify_non_identifiability(
        max_d_search=3, run_exact_interior=True, scan_partitions=True
    )
    assert surf9 is not None and abs(surf9["v_star"] - 0.2) < 1e-12
    assert abs(surf9["exact_all_interior"]["diff_exact_K2_p1e4"]) < 1e-4

    # Multi-logical & quantum LDPC codes
    toric = rq.toric_code(3)
    rt = toric.verify_non_identifiability(max_d_search=3, run_exact_interior=True, check_k3=True)
    assert rt is not None and rt["k"] == 2 and rt["n_other_nontrivial_leading"] == 0
    assert abs(rt["v_star"] - 1.0 / 3.0) < 1e-12
    assert abs(rt["exact_all_interior"]["diff_exact_K2_p1e4"]) < 1e-4
    assert rt["exact_all_interior"]["max_other_class_ratio_K2_p1e4"] < 5e-4

    gb42 = rq.generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]")
    rg = gb42.verify_non_identifiability(max_d_search=5, run_exact_interior=False)
    assert rg is not None and rg["k"] == 6 and rg["d_x"] == 5 and abs(rg["v_star"] - 0.5) < 1e-12

    sh = rq.shor_hamming_code().verify_non_identifiability(max_d_search=3, run_exact_interior=False)
    assert sh is not None and sh["N0"] == 9 and sh["N_lbar"] == 18

    h31 = rq.quantum_hamming_code(5).verify_non_identifiability(max_d_search=3, run_exact_interior=False)
    assert h31 is not None and h31["k"] == 21 and abs(h31["v_star"] - 1.0 / 3.0) < 1e-12

    rand_res = rq.sample_random_css_codes(quotas=[(2, 3, 2), (3, 3, 2)], seed=42, run_exact_interior=True, check_k3=False)
    assert len(rand_res) == 4
    assert all(r["n_other_nontrivial_leading"] == 0 for r in rand_res)


def test_models_hazards_and_markov_surrogates() -> None:
    h = rq.lag_k_renewal_hazards(0.03, lag=3, return_prob=0.75)
    assert len(h) == 4 and np.allclose(h[:2], 0.0) and np.isclose(h[2], 0.75)

    edge = rq.EdgeHMM.from_renewal(h)
    assert edge.states == 4
    for order in (0, 1, 2, 3):
        surr = rq.markov_surrogate(edge, order)
        j_true = rq.BlockHMM(edge.transitions, edge.initial, width=1).joint_distribution(order + 1)
        j_surr = surr.joint_distribution(order + 1)
        assert np.max(np.abs(j_true - j_surr)) < 1e-12

    # Order-1 surrogate strictly misses lag-3 correlation
    j4_true = rq.BlockHMM(edge.transitions, edge.initial, width=1).joint_distribution(4)
    j4_m1 = rq.markov_surrogate(edge, 1).joint_distribution(4)
    assert np.max(np.abs(j4_true - j4_m1)) > 1e-3


def test_calibration_64bin_fisher_and_mle() -> None:
    fa = rq.fisher_information_64bin(1.0 / 3.0, 0.0, 2.0 / 3.0, 0.05, 0.10)
    fb = rq.fisher_information_64bin(1.0 / 3.0, 0.0, 8.0 / 9.0, 0.05, 0.10)
    assert int(np.ceil(fa["N_5pct_error"])) == 195
    assert int(np.ceil(fb["N_5pct_error"])) == 395
    assert fa["G_y"] < 0.0 and fb["G_y"] > 0.0

    # Noiseless expected multinomial counts recover exact true sign via fit_64bin_mle
    pa = rq.exact_64bin_probs(1.0 / 3.0, 0.0, 2.0 / 3.0, 0.05, 0.10)
    pb = rq.exact_64bin_probs(1.0 / 3.0, 0.0, 8.0 / 9.0, 0.05, 0.10)
    assert abs(float(pa.sum()) - 1.0) < 1e-14
    fit_a = rq.fit_64bin_mle(10000.0 * pa, constrained=True)
    fit_b = rq.fit_64bin_mle(10000.0 * pb, constrained=True)
    assert fit_a["G_y"] < -0.01 and fit_b["G_y"] > 0.005


def test_scaling_stats_and_hardware_helpers() -> None:
    # Synthetic exponential decay Lambda = 2.0 across d = 5, 7, 9, 11
    ds = np.array([5, 7, 9, 11], dtype=float)
    rs = 0.4 * (2.0 ** (-(ds + 1.0) / 2.0))
    lam = np.exp(rq.log_lambda_at_rates(ds, rs, np.full(4, 10000.0)))
    assert abs(lam - 2.0) < 1e-10

    # Per-round decay fit
    ts = np.array([3, 5, 7, 11, 15], dtype=float)
    eps_true = 0.015
    p_l = 0.5 * (1.0 - 0.95 * (1.0 - 2.0 * eps_true) ** ts)
    fit_d = rq.fit_per_round_error(ts, p_l)
    assert abs(fit_d["eps_per_round"] - eps_true) < 1e-10

    # Clopper-Pearson & stratified block bootstrap
    lo, hi = rq.clopper_pearson_ci(0, 600)
    assert lo == 0.0 and 0.005 < hi < 0.007

    rng = np.random.default_rng(7)
    e_base = (rng.random(4000) < 0.15).astype(bool)
    e_cand = (rng.random(4000) < 0.10).astype(bool)
    bb = rq.stratified_block_bootstrap([(e_base, e_cand)], block_size=200, n_boot=500, seed=1)
    assert bb["boot_ci95_pp"][0] > 2.0 and bb["boot_p_two"] < 0.01

    # Spitz inversion & causal TLS multipliers
    p_edge = rq.spitz_lag_edge_prob(0.10, 0.10, 0.02)
    assert 0.0 < p_edge < 0.1
    mult = rq.causal_tls_multipliers(np.array([0.12, 0.05]), np.array([0.10, 0.10]), ac1_train=np.array([0.5, 0.0]))
    assert np.allclose(mult, [1.1, 1.0])


def test_zenodo_archive_and_cli(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    import zipfile

    # Synthetic miniature repo for archive build + SHA-256 verification + safe extraction
    fake_repo = tmp_path / "repo"
    (fake_repo / "results").mkdir(parents=True)
    (fake_repo / "data" / "sub").mkdir(parents=True)
    (fake_repo / "data" / "raw_external").mkdir(parents=True)
    (fake_repo / "lean" / ".lake").mkdir(parents=True)
    (fake_repo / "manuscript").mkdir(parents=True)
    (fake_repo / "results" / "ibm_transfer").mkdir()
    (fake_repo / "results" / "ibm_transfer/jobs.csv").write_text("jobs\n53\n", encoding="utf-8")
    (fake_repo / "results" / "sample.json").write_text('{"ok": true}\n', encoding="utf-8")
    (fake_repo / "results" / "distances.csv").write_text("d,p\n3,0.03\n", encoding="utf-8")
    (fake_repo / "data" / "sub" / "batch.txt").write_text("payload\n", encoding="utf-8")
    (fake_repo / "data" / "raw_external" / "huge.b8").write_text("MUST_NOT_PACK\n", encoding="utf-8")
    (fake_repo / "lean" / ".lake" / "cache.olean").write_text("MUST_NOT_PACK\n", encoding="utf-8")
    (fake_repo / "manuscript" / "paper.pdf").write_text("OLD_PDF", encoding="utf-8")
    (fake_repo / ".gitattributes").write_text("*.pdf binary\n", encoding="utf-8")
    (fake_repo / "LICENSE").write_text("MIT\n", encoding="utf-8")
    (fake_repo / "pyproject.toml").write_text('[project]\nname = "demo"\n', encoding="utf-8")
    (fake_repo / "requirements-lock.txt").write_text("numpy==2.0.0\n", encoding="utf-8")

    out_dir = tmp_path / "zenodo_out"
    summary = rq.build_zenodo_archive(fake_repo, out_dir, version="2.0.0")
    assert summary["n_files"] == 9
    assert rq.verify_sha256sums(out_dir)

    # Modify tracked manuscript in fake_repo to simulate a newer repo version
    (fake_repo / "manuscript" / "paper.pdf").write_text("NEWER_FINAL_PDF", encoding="utf-8")
    zip_path = Path(summary["zip_path"])

    # Extracting into repo root with data_only=True isolates under data/zenodo and preserves newer PDF
    ext = rq.safe_extract_zenodo_archive(
        zip_path,
        fake_repo,
        data_only=True,
        import_data_to=tmp_path / "imported_data",
        checksums_file=out_dir / "SHA256SUMS.txt",
    )
    assert (fake_repo / "manuscript" / "paper.pdf").read_text(encoding="utf-8") == "NEWER_FINAL_PDF"
    assert ext["n_extracted"] == 1 and ext["n_skipped_non_data"] == 8
    assert (tmp_path / "imported_data" / "sub" / "batch.txt").read_text(encoding="utf-8") == "payload\n"

    # Full extraction into a clean archival directory succeeds even when pyproject.toml precedes requirements-lock.txt
    full_ext = rq.safe_extract_zenodo_archive(
        zip_path,
        tmp_path / "clean_full_extract",
        data_only=False,
        checksums_file=out_dir / "SHA256SUMS.txt",
    )
    assert full_ext["n_extracted"] == 9
    assert (tmp_path / "clean_full_extract/results/ibm_transfer/jobs.csv").is_file()
    assert (tmp_path / "clean_full_extract/results/distances.csv").read_text() == "d,p\n3,0.03\n"
    assert (tmp_path / "clean_full_extract" / "requirements-lock.txt").read_text(encoding="utf-8") == "numpy==2.0.0\n"

    # Full extraction directly into a repo root is refused
    with pytest.raises(ValueError, match="Refusing to extract full Zenodo archive"):
        rq.safe_extract_zenodo_archive(zip_path, fake_repo, data_only=False)

    # Checksum mismatch is rejected
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        rq.safe_extract_zenodo_archive(zip_path, tmp_path / "isolated", expected_sha256="0" * 64)

    # Path traversal (zip-slip) is rejected
    bad_zip = tmp_path / "evil.zip"
    with zipfile.ZipFile(bad_zip, "w") as zf:
        zf.writestr("../escape.txt", "bad")
    with pytest.raises(ValueError, match="Unsafe ZIP member path"):
        rq.safe_extract_zenodo_archive(bad_zip, tmp_path / "isolated2", data_only=False)

    assert cli_main(["info"]) == 0
    out = capsys.readouterr().out
    assert f"renewal-qec v{rq.__version__}" in out
    assert cli_main(["check-css", "--code", "gb", "--param", "21"]) == 0
    assert '"v_star": 0.5' in capsys.readouterr().out


def test_paired_fss_and_lambda_bootstrap() -> None:
    from scipy.special import expit

    ds = [5, 7, 9]
    ps_m1 = [0.02, 0.03, 0.04, 0.05, 0.06]
    ps_fu = [0.05, 0.06, 0.07, 0.08, 0.09]
    n_shots = 1000
    c_m1: dict[int, dict[float, tuple[int, int]]] = {d: {} for d in ds}
    c_fu: dict[int, dict[float, tuple[int, int]]] = {d: {} for d in ds}
    joint: dict[int, dict[float, tuple[int, int, int, int]]] = {d: {} for d in ds}

    for d in ds:
        for p in ps_m1:
            r1 = float(expit(-1.5 + 18.0 * (p - 0.04) * (d ** 0.75)))
            c_m1[d][p] = (int(round(r1 * n_shots)), n_shots)
        for p in ps_fu:
            rf = float(expit(-1.5 + 18.0 * (p - 0.08) * (d ** 0.75)))
            c_fu[d][p] = (int(round(rf * n_shots)), n_shots)
        for p in (0.05, 0.06):
            k1, _ = c_m1[d][p]
            kf, _ = c_fu[d][p]
            c11 = min(k1, kf)
            c10 = k1 - c11
            c01 = kf - c11
            c00 = n_shots - c11 - c10 - c01
            joint[d][p] = (c00, c10, c01, c11)

    res_fss = rq.paired_bootstrap_fss(
        ps_m1, c_m1, (0.02, 0.06, 0.04),
        ps_fu, c_fu, (0.05, 0.09, 0.08),
        ds, joint_counts=joint, model="logistic_quad", n_boot=30, seed=123,
    )
    assert res_fss["ratio"]["paired_joint_points"] == 6
    assert 1.85 < res_fss["ratio"]["pt"] < 2.15
    assert res_fss["ratio"]["ci95"][0] < res_fss["ratio"]["pt"] < res_fss["ratio"]["ci95"][1]

    res_lam = rq.paired_bootstrap_lambda_crossing(
        ps_m1, c_m1, ps_fu, c_fu, ds, joint_counts=joint, n_boot=100, seed=456
    )
    assert 1.7 < res_lam["ratio_pt"] < 2.3
    assert res_lam["n_valid_paired_boot"] > 80

    pw = rq.pairwise_crossing_bootstrap(ps_m1, c_m1, ds, n_boot=50, seed=71)
    assert len(pw) == 2 and all(0.03 < row["p_cross"] < 0.05 for row in pw)


@pytest.mark.circuit
def test_exact_bayes_fwht_and_fast_exchange() -> None:
    from renewal_qec.exact_bayes import exact_coset_weights_fwht, exact_truncation_regret, make_phenom_circuit
    from renewal_qec.fast_exchange import FastExchange, RotatedMemoryCircuit, stationary_coupled_block

    # Exact MacWilliams FWHT on d=3 [[9,1,3]] lag-2 independent Z, T=4, q=0.002, p=0.03
    circ = make_phenom_circuit(distance=3, rounds=4, q_meas=0.002, basis="z")
    blocks = circ.horizontal_blocks(False)
    local = rq.EdgeHMM.from_renewal(rq.lag_k_renewal_hazards(0.03, lag=2, return_prob=0.75))
    full_law = {1: stationary_coupled_block(local, width=1, theta=0.0)}
    m1_law = {1: rq.markov_surrogate(full_law[1], 1)}

    w0_full, w1_full, dets = exact_coset_weights_fwht(circ, blocks, full_law)
    w0_m1, w1_m1, _ = exact_coset_weights_fwht(circ, blocks, m1_law)
    assert len(dets) == 20  # 4*(T+1) active Z detectors when q_meas > 0
    reg = exact_truncation_regret(w0_full, w1_full, w0_m1, w1_m1)
    assert abs(100.0 * reg["risk_full"] - 0.953) < 0.01
    assert abs(100.0 * reg["risk_prior"] - 2.927) < 0.01
    assert reg["ratio"] > 3.05

    # FastExchange Pass-1 cache equivalence & d=3 parallel-edge ob=0 invariant
    h = rq.lag_k_renewal_hazards(0.03, lag=2, return_prob=0.75)
    loc = rq.EdgeHMM.from_renewal(h)
    lf = {w: stationary_coupled_block(loc, w, theta=0.60) for w in (1, 2)}
    l0 = {w: rq.markov_surrogate(lf[w], 0) for w in (1, 2)}
    l1 = {w: rq.markov_surrogate(lf[w], 1) for w in (1, 2)}

    c5 = RotatedMemoryCircuit(5, 5, 0.002, "x")
    b5 = c5.horizontal_blocks(True)
    det, _ = c5.sample(b5, lf, 16, seed=123)
    d0 = FastExchange(c5, b5, l0, iterations=20, always_pass2=True, msg_damping=0.8)
    d1 = FastExchange(c5, b5, l1, iterations=20, always_pass2=True, msg_damping=0.8)
    df = FastExchange(c5, b5, lf, iterations=20, always_pass2=True, msg_damping=0.8)
    p1 = d0.pass1_batch(det)
    assert np.array_equal(d0.decode_batch(det), d0.decode_batch(det, pass1_cache=p1))
    assert np.array_equal(d1.decode_batch(det), d1.decode_batch(det, pass1_cache=p1))
    assert np.array_equal(df.decode_batch(det), df.decode_batch(det, pass1_cache=p1))


def test_paper_calibration_and_burst_examples() -> None:
    check = rq.burst_comparison(6, 0.001, 0.27)
    assert round(100 * check.markov_relative, 2) == Fraction(3633, 100)
    assert round(100 * check.minimax_relative, 2) == Fraction(94, 100)
    assert check.markov_relative == max(check.markov_a / check.oracle_a,
                                        check.markov_b / check.oracle_b) - 1
    for p in (None, 0, 0.27):
        with pytest.raises(ValueError):
            rq.burst_comparison(3, p, 0.27)

    p = Fraction(3, 100)
    for v in (Fraction(0), Fraction(1, 10), Fraction(3, 4)):
        assert rq.probe_probability(2, p, v) == (1 - (1 - 4*p*(1-v))**2) / 2
    for args in [(1, p, 0), (2, 0.06, 0), (2, p, 1)]:
        with pytest.raises(ValueError):
            rq.probe_probability(*args)
