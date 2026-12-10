#!/usr/bin/env python3
"""Experiment 10: Build ready-to-upload Zenodo release archive with SHA-256 checksums.

Creates ``zenodo_release/`` containing:
  - ``renewal-qec-data-v1.0.0.zip`` (all processed simulation batches, JSON summaries,
    manuscript PDF, vector figures, configs, and citation metadata; excludes raw
    Google Quantum AI Zenodo binaries already archived at 10.5281/zenodo.13273331
    and 10.5281/zenodo.18896801)
  - ``SHA256SUMS.txt``
  - ``ZENODO_README.md``
  - ``zenodo_metadata.json``
"""

from __future__ import annotations

import json
from pathlib import Path

import renewal_qec as rq

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "zenodo_release"


def main() -> None:
    summary = rq.build_zenodo_archive(ROOT, OUT_DIR, version=rq.__version__)
    assert rq.verify_sha256sums(OUT_DIR)
    print("Zenodo release archive built and SHA-256 verified:")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
