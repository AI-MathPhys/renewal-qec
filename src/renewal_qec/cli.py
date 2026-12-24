"""Command-line interface for ``renewal-qec``."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from renewal_qec import __version__, recurrence_cutoff, repetition_exponents, repetition_risks
from renewal_qec.css import (
    generalized_bicycle_code,
    hypergraph_product_code,
    quantum_bch_31_11_5,
    quantum_hamming_code,
    repetition_check,
    repetition_code,
    rotated_surface_d3_code,
    shor_code,
    shor_hamming_code,
    steane_code,
    toric_code,
)
from renewal_qec.exact import (
    exact_horizon_k_minimax,
    verify_all_exact_claims,
)
from renewal_qec.zenodo import build_zenodo_archive, download_zenodo_archive, upload_zenodo_archive


def _cmd_repetition(args: argparse.Namespace) -> int:
    try:
        cutoff = recurrence_cutoff(args.k, args.p)
        roots = repetition_exponents(args.k, args.p, args.v)
        risks = repetition_risks(args.k, args.distance, args.p, v_b=args.v)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    print(json.dumps({
        "k": args.k, "p": args.p, "d": args.distance, "v_a": args.p, "v_b": args.v,
        "cutoff": cutoff, "roots_and_log_ratio_on_b": roots._asdict(),
        "finite_risks": {k: float(v) for k, v in risks._asdict().items()},
    }, indent=2))
    return 0


def _cmd_info(_args: argparse.Namespace) -> int:
    print(f"renewal-qec v{__version__}")
    print("Temporal fault memory and the limits of local noise calibration in quantum error correction")
    print("Repository: https://github.com/AI-MathPhys/renewal-qec")
    for mod in ("numpy", "scipy", "stim", "pymatching", "ldpc", "beliefmatching"):
        try:
            m = __import__(mod)
            print(f"  {mod:15s}: {getattr(m, '__version__', 'installed')}")
        except ImportError:
            print(f"  {mod:15s}: not installed (optional circuit extra)")
    return 0


def _cmd_verify_theory(args: argparse.Namespace) -> int:
    exact = verify_all_exact_claims()
    horizons = {
        str(K): exact_horizon_k_minimax(K, args.p) for K in range(2, args.max_k + 1)
    }
    payload = {"exact_rational_claims": exact, "horizon_k_minimax": horizons}
    print(json.dumps(payload, indent=2))
    return 0


def _cmd_check_css(args: argparse.Namespace) -> int:
    fam = args.code.lower()
    if fam == "repetition":
        code = repetition_code(args.param)
        max_d = args.param
    elif fam == "steane":
        code = steane_code()
        max_d = 3
    elif fam == "shor":
        code = shor_code("z" if args.param == 1 else "x")
        max_d = 3
    elif fam == "surface":
        code = rotated_surface_d3_code()
        max_d = 3
    elif fam == "toric":
        code = toric_code(args.param)
        max_d = args.param
    elif fam == "hamming":
        code = quantum_hamming_code(args.param)
        max_d = 3
    elif fam == "bch":
        code = quantum_bch_31_11_5()
        max_d = 5
    elif fam == "hgp":
        h7 = quantum_hamming_code(3).hz
        code = hypergraph_product_code(h7, repetition_check(args.param), name=f"HGP(Ham7,Rep{args.param})")
        max_d = max(3, args.param)
    elif fam == "shor-hamming":
        code = shor_hamming_code()
        max_d = 3
    elif fam == "gb":
        if args.param == 7:
            code = generalized_bicycle_code(7, [0, 1, 3], [0, 2, 3, 4], name="GB [[14,6,3]]")
            max_d = 3
        elif args.param == 15:
            code = generalized_bicycle_code(15, [0, 1, 4], [0, 2, 4, 5], name="GB [[30,8,3]]")
            max_d = 3
        else:
            code = generalized_bicycle_code(21, [0, 2, 6], [0, 2, 3, 4], name="GB [[42,6,5]]")
            max_d = 5
    else:
        raise SystemExit(f"Unknown code family: {args.code}")

    res = code.verify_non_identifiability(
        max_d_search=max_d,
        run_exact_interior=args.exact_interior,
        check_k3=args.exact_interior,
        scan_partitions=True,
    )
    print(json.dumps(res, indent=2))
    return 0


def _cmd_build_zenodo(args: argparse.Namespace) -> int:
    summary = build_zenodo_archive(
        Path(args.repo_root),
        Path(args.out_dir),
        version=__version__,
        tables_dir=Path(args.tables_dir) if args.tables_dir else None,
    )
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_fetch_zenodo(args: argparse.Namespace) -> int:
    out = download_zenodo_archive(
        args.record_id,
        Path(args.dest),
        filename=args.filename,
        data_only=not args.include_all,
        import_data_to=Path(args.import_data_dir) if args.import_data_dir else None,
        expected_sha256=args.expected_sha256,
    )
    print(f"Downloaded, verified, and safely unpacked Zenodo archive at {out}")
    return 0


def _cmd_upload_zenodo(args: argparse.Namespace) -> int:
    import os

    token = args.token or os.environ.get("ZENODO_TOKEN", "")
    res = upload_zenodo_archive(
        Path(args.release_dir),
        token=token,
        sandbox=args.sandbox,
        publish=args.publish,
        deposition_id=args.deposition_id,
        new_version_of=args.new_version_of,
    )
    print(json.dumps(res, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="renewal-qec",
        description="Temporal fault memory and finite-horizon calibration limits in QEC.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_info = sub.add_parser("info", help="Print library version and installed backends")
    p_info.set_defaults(func=_cmd_info)

    p_th = sub.add_parser("verify-theory", help="Verify Theorem 1, Corollary S1, Theorem S1, Propositions S7-S8 & Theorem S12")
    p_th.add_argument("--p", type=float, default=1e-3, help="Fault rate for horizon-K check")
    p_th.add_argument("--max-k", type=int, default=4, help="Maximum calibration horizon K")
    p_th.set_defaults(func=_cmd_verify_theory)

    rep = sub.add_parser("repetition", help="Ideal repetition-code risks and asymptotic factors")
    rep.add_argument("--k", type=int, default=2, help="Calibration horizon")
    rep.add_argument("--p", type=float, default=0.03, help="Fault rate and recurrence under law A")
    rep.add_argument("--v", type=float, default=0.75, help="Recurrence under law B")
    rep.add_argument("--distance", type=int, default=15, help="Odd distance >= 3")
    rep.set_defaults(func=_cmd_repetition)

    p_css = sub.add_parser("check-css", help="Verify Theorem 2 & Corollary S2 on a canonical CSS/qLDPC code")
    p_css.add_argument(
        "--code",
        default="toric",
        choices=["repetition", "steane", "shor", "surface", "toric", "hamming", "bch", "hgp", "shor-hamming", "gb"],
    )
    p_css.add_argument("--param", type=int, default=3, help="Code parameter (d, L, r, etc.)")
    p_css.add_argument("--exact-interior", action="store_true", help="Run exact K=2,3 SOS DP check")
    p_css.set_defaults(func=_cmd_check_css)

    p_zb = sub.add_parser("build-zenodo", help="Build checksummed Zenodo data, code, tables & Lean 4 archive")
    p_zb.add_argument("--repo-root", default=".", help="Repository root containing results/ & data/")
    p_zb.add_argument("--out-dir", default="zenodo_release", help="Output directory for Zenodo files")
    p_zb.add_argument("--tables-dir", default=None, help="Optional directory containing pre-generated supplementary tables")
    p_zb.set_defaults(func=_cmd_build_zenodo)

    p_zf = sub.add_parser("fetch-zenodo", help="Safely download, verify, and unpack a Zenodo data archive")
    p_zf.add_argument("--record-id", required=True, help="Numeric Zenodo record ID")
    p_zf.add_argument("--dest", default="data/zenodo", help="Dedicated archival destination directory (default: data/zenodo)")
    p_zf.add_argument("--filename", default=None, help="Specific filename inside record")
    p_zf.add_argument("--import-data-dir", default=None, help="Optional directory (e.g. data) to import only data/ subdirectories")
    p_zf.add_argument("--expected-sha256", default=None, help="Optional expected SHA-256 hex digest for the archive")
    p_zf.add_argument("--include-all", action="store_true", help="Extract non-data archival files into dest (refuses repo root)")
    p_zf.set_defaults(func=_cmd_fetch_zenodo)

    p_zu = sub.add_parser("upload-zenodo", help="Upload staged Zenodo archive via REST API")
    p_zu.add_argument("--release-dir", default="zenodo_release", help="Directory created by build-zenodo")
    p_zu.add_argument("--token", default="", help="Zenodo API token (defaults to $ZENODO_TOKEN)")
    p_zu.add_argument("--sandbox", action="store_true", help="Target sandbox.zenodo.org")
    p_zu.add_argument("--publish", action="store_true", help="Publish deposition and mint DOI")
    p_zu.add_argument("--deposition-id", type=int, default=None, help="Update an existing draft deposition")
    p_zu.add_argument("--new-version-of", type=int, default=None, help="Create a new version draft from an existing published record ID (e.g. 25070105)")
    p_zu.set_defaults(func=_cmd_upload_zenodo)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
