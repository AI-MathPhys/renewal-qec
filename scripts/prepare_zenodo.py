#!/usr/bin/env python3
"""Prepare and verify a local new version of Zenodo concept 25070104. Never upload."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from renewal_qec.zenodo import (  # noqa: E402
    build_zenodo_archive, safe_extract_zenodo_archive, verify_sha256sums,
)

PRIOR = "ec30e6cff26b16e6d5ed7547a3e3cf5d88c17f7a47ad2cb9e1394407945fb296"


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(zf: ZipFile, path: str) -> bytes:
    return hashlib.sha256(zf.read(path)).digest()


def verify_bundle(old: Path, new: Path, snapshot: Path, commit: str) -> None:
    with ZipFile(old) as previous, ZipFile(new) as package, ZipFile(snapshot) as source:
        files = set(package.namelist())
        if len(files) != len(package.namelist()) or package.testzip() is not None:
            raise ValueError("Corrupt ZIP or duplicate member")
        originals = {n for n in previous.namelist() if n.startswith("data/") and not n.endswith("/")}
        if len(originals) != 2138 or originals != {n for n in files if n.startswith("data/")}:
            raise ValueError("Processed data inventory changed")
        for name in originals:
            if digest(previous, name) != digest(package, name):
                raise ValueError(f"Changed data file {name}")
        tracked = {n for n in source.namelist() if not n.endswith("/") and n != ".gitignore"}
        for name in tracked:
            if digest(source, name) != digest(package, name):
                raise ValueError(f"Changed source file {name}")
        exports = {f"tables/table_S{i}.{ext}" for i in range(1, 16) for ext in ("tex", "md")}
        exports.add("tables/all_supplementary_tables.md")
        if files != tracked | originals | exports | {"RELEASE.json"}:
            raise ValueError("Unexpected release contents")
        if json.loads(package.read("RELEASE.json"))["code_commit"] != commit:
            raise ValueError("Wrong code revision")
        print(f"Verified {len(tracked)} Git files, {len(originals)} prior data files and {len(exports)} exports.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior-archive", type=Path, required=True, help="Original v1.0.0 ZIP")
    parser.add_argument("--out-dir", type=Path, required=True, help="New or empty local directory")
    args = parser.parse_args()
    output = args.out_dir.resolve()
    if output.exists() and any(output.iterdir()):
        parser.error("Choose a new or empty output directory")
    if git("status", "--porcelain", "--untracked-files=no"):
        parser.error("Commit intended tracked changes first. Only HEAD is packaged.")
    commit = git("rev-parse", "HEAD")
    with TemporaryDirectory(prefix="qec-") as tmp:
        work = Path(tmp)
        src = work / "src"
        snapshot = work / "tracked.zip"
        git("archive", "--format=zip", "-o", str(snapshot), commit)
        with ZipFile(snapshot) as zf:
            zf.extractall(src)  # Only Git's archive of this trusted local commit.
        meta = json.loads((src / ".zenodo.json").read_text(encoding="utf-8"))
        version = meta["version"]
        pin = json.loads((src / "manuscript/paper.json").read_text(encoding="utf-8"))
        for script, *params in (["check_paper.py"], ["make_supplementary_tables.py", "--out-dir", "tables", "--latex"]):
            subprocess.run([sys.executable, "-B", f"scripts/{script}", *params], cwd=src, check=True)
        safe_extract_zenodo_archive(args.prior_archive, work / "previous", data_only=True,
                                    import_data_to=src / "data", expected_sha256=PRIOR)
        provenance = {
            "version": version,
            "code_commit": commit,
            "latex_commit": pin["latex_commit"],
            "concept_doi": "10.5281/zenodo.25070104",
            "data_source_doi": "10.5281/zenodo.25070105",
            "data_source_archive_sha256": PRIOR,
            "data_selection": "Only data/ from v1.0.0. All other files come from the code commit or its exports.",
        }
        (src / "RELEASE.json").write_text(json.dumps(provenance, indent=2) + "\n", encoding="utf-8")
        summary = build_zenodo_archive(src, output, version)
        verify_bundle(args.prior_archive, Path(summary["zip_path"]), snapshot, commit)
        if not verify_sha256sums(output):
            raise ValueError("SHA256SUMS verification failed")
        meta["related_identifiers"].insert(0, {
            "identifier": f"https://github.com/AI-MathPhys/renewal-qec/tree/{commit}",
            "relation": "isSupplementedBy", "resource_type": "software",
        })
        (output / "zenodo_metadata.json").write_text(
            json.dumps({"metadata": meta}, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(json.dumps(summary, indent=2))
        print("Prepared locally. Nothing has been uploaded or published.")


if __name__ == "__main__":
    main()
