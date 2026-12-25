#!/usr/bin/env python3
"""Prepare and verify a local new version of Zenodo concept 25070104. Never upload."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import shutil
import tarfile
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from package_hardware import verify_hardware
from check_circuit_records import check as check_records

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from renewal_qec.zenodo import (  # noqa: E402
    build_zenodo_archive, safe_extract_zenodo_archive, verify_sha256sums, sha256_file,
)

PRIOR = "ec30e6cff26b16e6d5ed7547a3e3cf5d88c17f7a47ad2cb9e1394407945fb296"


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(zf: ZipFile, path: str) -> bytes:
    return hashlib.sha256(zf.read(path)).digest()


def verify_bundle(old: Path, new: Path, snapshot: Path, commit: str, latex: Path) -> None:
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
        exports = {f"tables/table_S{i}.{ext}" for i in range(1, 17) for ext in ("tex", "md")}
        exports.add("tables/all_supplementary_tables.md")
        inputs = {"latex/" + file.relative_to(latex).as_posix(): file
                  for file in latex.rglob("*") if file.is_file()}
        for name, path in inputs.items():
            if package.read(name) != path.read_bytes():
                raise ValueError(f"Changed paper input {name}")
        if files != tracked | originals | exports | set(inputs) | {"RELEASE.json"}:
            raise ValueError("Unexpected release contents")
        if json.loads(package.read("RELEASE.json"))["code_commit"] != commit:
            raise ValueError("Wrong code revision")
        print(f"Verified {len(tracked)} Git files, {len(originals)} prior data files, {len(exports)} exports and {len(inputs)} paper inputs.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dist", type=Path, required=True, help="Tested wheel, sdist and requirements-circuit.txt")
    parser.add_argument("--latex", type=Path, required=True, help="Paper Git checkout with pinned commit")
    parser.add_argument("--replay", type=Path, required=True, help="Archived circuit records ZIP")
    parser.add_argument("--hardware", type=Path, required=True, help="ZIP built by package_hardware.py")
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
        git("-c", "core.autocrlf=false", "archive", "--format=zip", "-o", str(snapshot), commit)
        with ZipFile(snapshot) as zf:
            zf.extractall(src)  # Only Git's archive of this trusted local commit.
        meta = json.loads((src / ".zenodo.json").read_text(encoding="utf-8"))
        version = meta["version"]
        # The dataset and the unchanged PyPI and replay artifacts have separate versions.
        software = "2.0.0"
        ancillary = "2.0.0"
        pin = json.loads((src / "manuscript/paper.json").read_text(encoding="utf-8"))
        latex = src / "latex"
        files = [*pin["source_sha256"], "Makefile",
                 *(row["latex_file"] for row in pin["figures"].values())]
        for name in files:
            file = latex / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(subprocess.check_output(
                ["git", "-C", str(args.latex), "show", pin["latex_commit"] + ":" + name]))
        for script, *params in (
            ["check_paper.py", "--latex", "latex", "--embedded"],
            ["make_supplementary_tables.py", "--out-dir", "tables", "--latex"],
        ):
            subprocess.run([sys.executable, "-B", f"scripts/{script}", *params], cwd=src, check=True)
        safe_extract_zenodo_archive(args.prior_archive, work / "previous", data_only=True,
                                    import_data_to=src / "data", expected_sha256=PRIOR)
        wheel = args.dist / f"renewal_qec-{software}-py3-none-any.whl"
        sdist = args.dist / f"renewal_qec-{software}.tar.gz"
        lock = args.dist / "requirements-circuit.txt"
        artifacts = (wheel, sdist, lock)
        # Only accept the distributions built from the same source as the paper companion.
        with ZipFile(wheel) as binary, tarfile.open(sdist) as source:
            modules = {file.relative_to(src / "src").as_posix(): file for file in
                       (src / "src/renewal_qec").glob("*.py")}
            if {n for n in binary.namelist() if n.endswith(".py")} != set(modules):
                raise ValueError("Wheel module list differs from Git")
            for name, file in modules.items():
                archived = source.extractfile(f"renewal_qec-{software}/src/{name}").read()
                if binary.read(name) != file.read_bytes() or archived != file.read_bytes():
                    raise ValueError(f"Package source mismatch: {name}")
        provenance = {
            "distributions": {item.name: sha256_file(item) for item in artifacts},
            "version": version,
            "software_version": software,
            "code_commit": commit,
            "latex_commit": pin["latex_commit"],
            "concept_doi": "10.5281/zenodo.25070104",
            "data_source_doi": "10.5281/zenodo.25070105",
            "data_source_archive_sha256": PRIOR,
            "data_selection": "Processed batches from v1.0.0, current Git source and exports, pinned TeX inputs.",
            "replay_file": f"renewal-qec-replay-v{ancillary}.zip",
            "replay_sha256": sha256_file(args.replay),
            "hardware_file": f"renewal-qec-hardware-v{ancillary}.zip",
            "hardware_sha256": sha256_file(args.hardware),
        }
        (src / "RELEASE.json").write_text(json.dumps(provenance, indent=2) + "\n", encoding="utf-8")
        summary = build_zenodo_archive(src, output, version)
        main_zip = Path(summary["zip_path"])
        verify_bundle(args.prior_archive, main_zip, snapshot, commit, latex)
        with ZipFile(main_zip, "a") as package:
            for item in artifacts:
                name = "dist/" + item.name
                # Keep ZIP member paths in POSIX form during immediate readback on Windows.
                package.writestr(name, item.read_bytes())
                if digest(package, name).hex() != provenance["distributions"][item.name]:
                    raise ValueError(f"Distribution mismatch: {name}")
            lines = [f"{digest(package, name).hex()}  {name}\n" for name in sorted(package.namelist())]
            package.writestr("CONTENTS_SHA256SUMS.txt", "".join(lines))
        replay = output / provenance["replay_file"]
        shutil.copyfile(args.replay, replay)
        check_records(replay, src / "data")
        if sha256_file(replay) != provenance["replay_sha256"]:
            raise ValueError("Circuit record copy differs")
        hardware = output / provenance["hardware_file"]
        shutil.copyfile(args.hardware, hardware)
        verify_hardware(hardware)
        with ZipFile(main_zip) as main, ZipFile(hardware) as raw:
            for name in set(main.namelist()) & set(raw.namelist()):
                if main.read(name) != raw.read(name):
                    raise ValueError(f"Inconsistent file across archives: {name}")
        if sha256_file(hardware) != provenance["hardware_sha256"]:
            raise ValueError("Hardware copy differs")
        guide = output / "ZENODO_README.md"
        with guide.open("a", encoding="utf-8") as stream:
            stream.write(
                "\n## Building the article and replaying device records\n\n"
                f"The dist/ directory includes the tested PyPI wheel and source distribution for {software}. "
                f"Install the core with `python -m pip install dist/{wheel.name}`. "
                "For the release test environment use the circuit requirements in dist/ and the circuit extra. "
                "See examples/ for four workflows.\n\n"
                "Use a short extraction path on Windows. Extract the main ZIP first. "
                "Run `make -C latex` with pdfLaTeX and BibTeX, then "
                "`python scripts/check_paper.py --latex latex --embedded` after installing the dev extra. "
                "The original typeset PDF is in manuscript/. The main ZIP includes CONTENTS_SHA256SUMS.txt.\n\n"
                f"Extract {hardware.name} alongside the main contents to replay hardware experiments. "
                "See scripts/HARDWARE.md for instructions, data selection and attribution. "
                "The hardware ZIP has its own HARDWARE_SHA256SUMS.txt. "
                "The main and hardware archives share the input manifests and hardware guide. "
                f"Extract {replay.name} into the same root to audit original circuit records. "
                "See replay/README.md and REPLAY_SHA256SUMS.txt for the reproduction commands and inventory.\n"
            )
        targets = [main_zip, hardware, replay, guide]
        summary.update(n_files=len(lines) + 1, checksums={p.name: sha256_file(p) for p in targets},
                       zip_size_mb=round(main_zip.stat().st_size / 2**20, 3))
        (output / "SHA256SUMS.txt").write_text("".join(
            f"{value}  {key}\n" for key, value in summary["checksums"].items()), encoding="utf-8", newline="\n")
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
