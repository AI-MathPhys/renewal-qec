"""Zenodo archival data packaging, SHA-256 verification, and download utilities."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any
import urllib.request
import zipfile


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build_zenodo_archive(
    repo_root: Path,
    out_dir: Path,
    version: str = "1.0.0",
) -> dict[str, Any]:
    """Build ready-to-upload Zenodo release package with SHA-256 checksums and metadata.

    Packages all generated simulation & processed hardware datasets (excluding
    multi-gigabyte raw Google Quantum AI binaries already hosted on Zenodo),
    processed JSON results, manuscript PDF, vector figures, and metadata into:

    - ``renewal-qec-data-v{version}.zip``
    - ``SHA256SUMS.txt``
    - ``ZENODO_README.md``
    - ``zenodo_metadata.json``
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    zip_path = out_dir / f"renewal-qec-data-v{version}.zip"
    included: list[str] = []

    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        def add_file(path: Path, arcname: str) -> None:
            zf.write(path, arcname)
            included.append(arcname)

        # 1. All processed results/*.json & RESULTS_SUMMARY.md
        for p in sorted((repo_root / "results").glob("*")):
            if p.is_file() and p.suffix in (".json", ".md"):
                add_file(p, f"results/{p.name}")

        # 2. All 9 processed simulation & hardware data/ subdirectories (skipping raw/)
        data_root = repo_root / "data"
        if data_root.is_dir():
            for sub in sorted(data_root.iterdir()):
                if not sub.is_dir() or sub.name == "raw":
                    continue
                for p in sorted(sub.rglob("*")):
                    if p.is_file() and p.suffix not in (".b8", ".part"):
                        add_file(p, str(p.relative_to(repo_root)))

        # 3. Vector figures, manuscript PDF, configs, and citation/metadata files
        for folder in ("figures", "manuscript", "configs"):
            fdir = repo_root / folder
            if fdir.is_dir():
                for p in sorted(fdir.rglob("*")):
                    if p.is_file():
                        add_file(p, str(p.relative_to(repo_root)))
        for meta_fn in ("README.md", "LICENSE", "CITATION.cff", ".zenodo.json", "pyproject.toml"):
            mp = repo_root / meta_fn
            if mp.is_file():
                add_file(mp, meta_fn)

    # Copy metadata JSON for direct Zenodo API / web upload
    zmeta_src = repo_root / ".zenodo.json"
    zmeta_dst = out_dir / "zenodo_metadata.json"
    if zmeta_src.is_file():
        zmeta_dst.write_text(zmeta_src.read_text(encoding="utf-8"), encoding="utf-8")

    # Write Zenodo landing README
    readme_txt = (
        f"# Renewal-QEC Paper Dataset & Results Archive (v{version})\n\n"
        "Complete processed simulation archives, exact theory outputs, multi-logical CSS/qLDPC "
        "audits (199 sectors), exact d=3 MacWilliams FWHT Bayesian decoding benchmarks, "
        "d=3..15 scaling and finite-size scaling sweeps (375,808 circuits), controlled "
        "memory-length hierarchy batches (40,960 circuits), matched 19-condition replays "
        "(48,640 circuits), and strictly causal 72-qubit repetition and 105-qubit Willow "
        "hardware evaluation summaries accompanying:\n\n"
        "> **Temporal fault memory and the limits of local noise calibration in quantum error correction**\n"
        "> Aurélien Pélissier (2026)\n\n"
        "## Companion Software & Raw Experimental Data\n"
        "- Code & Python library (`pip install renewal-qec`): https://github.com/AI-SysBio/renewal-qec\n"
        "- Raw Google Quantum AI 2024 Willow & d=29 repetition data (CC-BY-4.0): "
        "https://doi.org/10.5281/zenodo.13273331\n"
        "- Raw Google Quantum AI 2026 RL-control Willow data (CC-BY-4.0): "
        "https://doi.org/10.5281/zenodo.18896801\n\n"
        "## Integrity Verification\n"
        "```bash\n"
        "sha256sum -c SHA256SUMS.txt\n"
        f"unzip renewal-qec-data-v{version}.zip -d renewal-qec-data\n"
        "```\n"
    )
    readme_dst = out_dir / "ZENODO_README.md"
    readme_dst.write_text(readme_txt, encoding="utf-8")

    # Generate SHA256SUMS.txt
    checksums = {}
    lines = []
    for target in (zip_path, zmeta_dst, readme_dst):
        if target.is_file():
            dg = sha256_file(target)
            checksums[target.name] = dg
            lines.append(f"{dg}  {target.name}")
    (out_dir / "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")

    return {
        "zip_path": str(zip_path),
        "n_files": len(included),
        "zip_size_mb": round(zip_path.stat().st_size / (1024.0 * 1024.0), 3),
        "checksums": checksums,
    }


def verify_sha256sums(release_dir: Path) -> bool:
    """Verify every digest listed in ``release_dir / 'SHA256SUMS.txt'``."""
    sums = (release_dir / "SHA256SUMS.txt").read_text(encoding="utf-8").strip().splitlines()
    for line in sums:
        expected, fname = line.split(None, 1)
        actual = sha256_file(release_dir / fname.strip())
        if actual != expected:
            raise ValueError(f"Checksum mismatch for {fname}: expected {expected}, got {actual}")
    return True


def download_zenodo_archive(record_id: str, dest_dir: Path, filename: str | None = None) -> Path:
    """Download and extract a published Zenodo record into ``dest_dir`` via Zenodo REST API."""
    api_url = f"https://zenodo.org/api/records/{record_id}"
    with urllib.request.urlopen(api_url, timeout=30) as resp:
        meta = json.loads(resp.read().decode("utf-8"))
    files = meta.get("files", [])
    if not files:
        raise RuntimeError(f"No files found in Zenodo record {record_id}")
    chosen = None
    if filename:
        for f in files:
            if f.get("key") == filename:
                chosen = f
                break
    else:
        for f in files:
            if str(f.get("key", "")).endswith(".zip"):
                chosen = f
                break
    if chosen is None:
        chosen = files[0]
    url = chosen["links"]["self"]
    dest_dir.mkdir(parents=True, exist_ok=True)
    out_path = dest_dir / chosen["key"]
    urllib.request.urlretrieve(url, out_path)
    if out_path.suffix == ".zip":
        with zipfile.ZipFile(out_path) as zf:
            zf.extractall(dest_dir)
    return out_path
