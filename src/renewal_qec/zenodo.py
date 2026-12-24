"""Zenodo archival data packaging, SHA-256 verification, and safe download utilities."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
from typing import Any
import urllib.request
import zipfile

PROTECTED_REPO_ENTRIES = frozenset({
    "latex",
    "manuscript",
    "figures",
    "results",
    "src",
    "experiments",
    "scripts",
    "tests",
    "lean",
    "README.md",
    "REPRODUCIBILITY.md",
    "LICENSE",
    "CITATION.cff",
    ".zenodo.json",
    ".gitattributes",
    "pyproject.toml",
    "requirements-lock.txt",
})


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _md5_file(path: Path) -> str:
    h = hashlib.md5()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _parse_checksums_file(path: Path) -> dict[str, str]:
    mapping: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        digest, fname = line.split(None, 1)
        mapping[fname.strip().lstrip("*")] = digest.lower()
    return mapping


def _is_repo_root(path: Path) -> bool:
    return (path / "pyproject.toml").is_file() or (path / ".git").exists()


def _validate_zip_member(member_name: str) -> PurePosixPath:
    """Validate that a ZIP member path is strictly relative without traversal."""
    posix = PurePosixPath(member_name)
    if posix.is_absolute() or "\\" in member_name or any(part in ("..", "") for part in posix.parts):
        raise ValueError(f"Unsafe ZIP member path rejected: {member_name!r}")
    return posix


def safe_extract_zenodo_archive(
    zip_path: Path,
    dest_dir: Path,
    *,
    data_only: bool = True,
    import_data_to: Path | None = None,
    expected_sha256: str | None = None,
    checksums_file: Path | None = None,
) -> dict[str, Any]:
    """Verify checksums and safely extract a Zenodo archive without overwriting tracked repo files.

    Parameters
    ----------
    zip_path:
        Local path to the downloaded ``.zip`` archive.
    dest_dir:
        Dedicated archival extraction directory (for example ``data/zenodo``).
        If a repository root (containing ``pyproject.toml`` or ``.git``) is passed,
        extraction is automatically isolated under ``dest_dir / "data" / "zenodo"``
        when ``data_only=True``, or rejected when ``data_only=False``, so an older
        archival snapshot can never overwrite tracked manuscript, figure, result,
        or package files.
    data_only:
        If ``True`` (default), extract only ``data/...`` members from the archive.
    import_data_to:
        Optional path to a local ``data/`` directory into which extracted
        ``data/<subdir>/...`` files are copied after safe extraction.
    expected_sha256:
        Optional expected hex SHA-256 digest for ``zip_path``.
    checksums_file:
        Optional path to a ``SHA256SUMS.txt`` manifest used to verify ``zip_path``.
    """
    zip_path = Path(zip_path)
    dest_dir = Path(dest_dir)
    if not zip_path.is_file():
        raise FileNotFoundError(f"Archive not found: {zip_path}")

    actual_sha256 = sha256_file(zip_path)
    verified_against: list[str] = []
    if expected_sha256 is not None:
        if actual_sha256 != expected_sha256.strip().lower():
            raise ValueError(
                f"SHA-256 mismatch for {zip_path.name}: expected {expected_sha256}, got {actual_sha256}"
            )
        verified_against.append("expected_sha256")

    sums_path = checksums_file or (zip_path.parent / "SHA256SUMS.txt")
    if sums_path.is_file():
        manifest = _parse_checksums_file(sums_path)
        if zip_path.name in manifest:
            if actual_sha256 != manifest[zip_path.name]:
                raise ValueError(
                    f"SHA256SUMS.txt mismatch for {zip_path.name}: "
                    f"expected {manifest[zip_path.name]}, got {actual_sha256}"
                )
            verified_against.append(str(sums_path.name))

    if _is_repo_root(dest_dir):
        if not data_only:
            raise ValueError(
                f"Refusing to extract full Zenodo archive directly into repository root {dest_dir}. "
                "Specify a dedicated archival directory such as 'data/zenodo' to avoid overwriting "
                "tracked manuscript, figure, result, or package files."
            )
        extract_root = dest_dir / "data" / "zenodo"
    else:
        extract_root = dest_dir

    extract_root.mkdir(parents=True, exist_ok=True)
    extract_root_resolved = extract_root.resolve()
    extract_root_was_repo_root = _is_repo_root(extract_root_resolved)

    extracted: list[str] = []
    skipped_protected: list[str] = []

    with zipfile.ZipFile(zip_path, "r") as zf:
        for info in zf.infolist():
            if info.is_dir():
                continue
            rel = _validate_zip_member(info.filename)
            top = rel.parts[0]
            if data_only and top != "data":
                skipped_protected.append(info.filename)
                continue
            if not data_only and extract_root_was_repo_root and top in PROTECTED_REPO_ENTRIES:
                raise ValueError(f"Refusing to overwrite protected repository entry: {info.filename!r}")

            # When extracting data-only into .../data/zenodo, strip redundant leading 'data/'?
            # Preserve exact archive-relative layout inside extract_root so provenance is unambiguous.
            target = (extract_root_resolved / Path(*rel.parts)).resolve()
            try:
                target.relative_to(extract_root_resolved)
            except ValueError as exc:
                raise ValueError(f"ZIP member escapes destination directory: {info.filename!r}") from exc
            target.parent.mkdir(parents=True, exist_ok=True)
            with zf.open(info, "r") as src, target.open("wb") as dst:
                shutil.copyfileobj(src, dst, length=1 << 20)
            extracted.append(info.filename)

    imported: list[str] = []
    if import_data_to is not None:
        import_root = Path(import_data_to).resolve()
        if _is_repo_root(import_root):
            raise ValueError(
                f"import_data_to ({import_root}) points to a repository root; pass '<repo>/data' instead."
            )
        import_root.mkdir(parents=True, exist_ok=True)
        extracted_data = extract_root_resolved / "data"
        if extracted_data.is_dir():
            for src_file in sorted(extracted_data.rglob("*")):
                if not src_file.is_file():
                    continue
                rel_data = src_file.relative_to(extracted_data)
                dst_file = (import_root / rel_data).resolve()
                dst_file.relative_to(import_root)
                dst_file.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src_file, dst_file)
                imported.append(str(rel_data))

    return {
        "zip_path": str(zip_path),
        "extract_dir": str(extract_root_resolved),
        "sha256": actual_sha256,
        "verified_against": verified_against,
        "data_only": data_only,
        "n_extracted": len(extracted),
        "n_skipped_non_data": len(skipped_protected),
        "imported_data_dir": str(Path(import_data_to).resolve()) if import_data_to is not None else None,
        "n_imported": len(imported),
    }


def build_zenodo_archive(
    repo_root: Path,
    out_dir: Path,
    version: str = "2.0.0",
    *,
    tables_dir: Path | None = None,
) -> dict[str, Any]:
    """Build ready-to-upload Zenodo release package with SHA-256 checksums and metadata.

    Packages all processed simulation & hardware datasets (excluding multi-gigabyte
    third-party raw hardware binaries under ``data/raw*`` already hosted on Zenodo),
    all JSON and CSV result files, pre-generated supplementary tables (``tables/``),
    finalized vector figures, compiled manuscript PDF, Lean 4 formalization (excluding
    ``.lake/`` build caches), Python library/experiments/scripts/tests/configs, and
    metadata into:

    - ``renewal-qec-data-v{version}.zip``
    - ``SHA256SUMS.txt``
    - ``ZENODO_README.md``
    - ``zenodo_metadata.json``
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    zip_path = out_dir / f"renewal-qec-data-v{version}.zip"
    included: list[str] = []

    skip_dir_names = {".lake", "__pycache__", ".pytest_cache", ".git", ".venv", ".mypy_cache"}
    skip_suffixes = {".b8", ".part", ".pyc", ".pyo", ".olean", ".ilean"}

    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        def add_file(path: Path, arcname: str) -> None:
            zf.write(path, arcname)
            included.append(arcname)

        def add_tree(root_dir: Path, arc_prefix: str) -> None:
            if not root_dir.is_dir():
                return
            for base, dirs, files in os.walk(root_dir):
                dirs[:] = sorted(d for d in dirs if d not in skip_dir_names and not d.endswith(".egg-info"))
                for name in sorted(files):
                    p = Path(base) / name
                    if p.is_symlink() or p.suffix in skip_suffixes:
                        continue
                    add_file(p, f"{arc_prefix}/" + p.relative_to(root_dir).as_posix())

        # 1. All tracked JSON and CSV results and optional summaries
        results_dir = repo_root / "results"
        if results_dir.is_dir():
            for p in sorted(results_dir.rglob("*")):
                if (p.is_file() and not p.is_symlink()
                        and p.suffix in (".json", ".md", ".csv", ".svg", ".png")):
                    add_file(p, p.relative_to(repo_root).as_posix())

        # 2. All processed simulation & hardware data/ subdirectories (strictly skipping raw*, zenodo)
        data_root = repo_root / "data"
        if data_root.is_dir():
            for sub in sorted(data_root.iterdir()):
                if not sub.is_dir() or sub.name in ("raw", "raw_external", "downloads", "zenodo") or sub.name.startswith("raw_"):
                    continue
                add_tree(sub, f"data/{sub.name}")

        # 3. Pre-generated supplementary tables (explicit tables_dir or repo_root/tables)
        tdir = tables_dir if tables_dir is not None else (repo_root / "tables")
        if tdir.is_dir():
            add_tree(tdir, "tables")

        # 4. Vector figures, manuscript PDF, configs, source code, experiments, scripts, tests, and Lean 4 proofs
        for folder in (".github", "examples", "latex", "figures", "manuscript", "configs", "src", "experiments", "scripts", "tests", "lean"):
            add_tree(repo_root / folder, folder)

        # 5. Top-level documentation, citation, and lockfile metadata
        for meta_fn in (
            "README.md",
            "REPRODUCIBILITY.md",
            "RELEASE.json",
            "LICENSE",
            "CITATION.cff",
            "MANIFEST.in",
            ".zenodo.json",
            ".gitattributes",
            "pyproject.toml",
            "requirements-lock.txt",  # Also support checkouts with a root-level lock.
        ):
            mp = repo_root / meta_fn
            if mp.is_file():
                add_file(mp, meta_fn)

    # Write Zenodo REST API metadata JSON (wrapped in {"metadata": ...})
    zmeta_src = repo_root / ".zenodo.json"
    zmeta_dst = out_dir / "zenodo_metadata.json"
    if zmeta_src.is_file():
        raw_meta = json.loads(zmeta_src.read_text(encoding="utf-8"))
        wrapped = raw_meta if "metadata" in raw_meta else {"metadata": raw_meta}
        zmeta_dst.write_text(json.dumps(wrapped, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Count the payload rather than inheriting the inventory of a prior release.
    def count(folder: str, suffix: str = "") -> int:
        return sum(p.startswith(folder + "/") and p.endswith(suffix) for p in included)

    readme_txt = (
        f"# Renewal-QEC data and reproducibility archive v{version}\n\n"
        "**Temporal memory and the information required for optimal quantum error correction**\n\n"
        "Aurélien Pélissier (2026)\n\n"
        "## Using the archive\n\n"
        "Start with `manuscript/INDEX.md` for page links and `REPRODUCIBILITY.md` for commands. "
        "Run `python scripts/check_paper.py` in the extracted directory. "
        "See `RELEASE.json` for the source commits and prior data digest.\n\n"
        f"- `results/` contains {count('results', '.json')} JSON results and {count('results', '.csv')} CSV files.\n"
        f"- `data/` contains {count('data'):,} processed files. The six raw device archives are linked below.\n"
        f"- `manuscript/` includes the compiled paper and {count('manuscript/tables', '.tex')} original table extracts.\n"
        f"- `tables/` gives {count('tables', '.tex')} supplementary analysis tables in LaTeX and Markdown.\n"
        f"- `figures/` contains {count('figures', '.pdf')} reference PDFs. Replots can differ in typography and layout.\n"
        "- `lean/` includes proof sources and audits. Lean and Mathlib require separate installation. "
        "The proofs cover the mathematics. Experimental results are checked separately.\n"
        "- Python library, experiment scripts, configuration, tests and dependency files are included.\n\n"
        "Data are licensed under CC BY 4.0. Code is licensed under MIT. "
        "Third-party archives retain their own terms.\n\n"
        "## Companion Software & Upstream Raw Hardware Archives\n"
        "- Code & Python library: https://github.com/AI-MathPhys/renewal-qec\n"
        "- Google Quantum AI 2024 Willow & d=29 repetition code: https://doi.org/10.5281/zenodo.13273331\n"
        "- Google Quantum AI 2025 dynamic surface codes: https://doi.org/10.5281/zenodo.14238907\n"
        "- Google Quantum AI 2026 RL-control Willow: https://doi.org/10.5281/zenodo.18896801\n"
        "- Google Quantum AI 2026 paired Willow stability & memory: https://doi.org/10.5281/zenodo.24142014\n"
        "- IBM Quantum Heron repetition codes: https://doi.org/10.5281/zenodo.20768087\n"
        "- Rigetti Ankaa-2 stability circuits & IQ readout: https://doi.org/10.5281/zenodo.15364358\n\n"
        "## Integrity Verification & Safe Extraction\n"
        "```bash\n"
        "sha256sum -c SHA256SUMS.txt\n"
        f"unzip renewal-qec-data-v{version}.zip -d renewal-qec-v{version}\n"
        "```\n"
    )
    readme_dst = out_dir / "ZENODO_README.md"
    readme_dst.write_text(readme_txt, encoding="utf-8")

    # Generate SHA256SUMS.txt covering every uploaded artifact
    checksums = {}
    lines = []
    for target in (zip_path, readme_dst):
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


def download_zenodo_archive(
    record_id: str,
    dest_dir: Path = Path("data/zenodo"),
    filename: str | None = None,
    *,
    data_only: bool = True,
    import_data_to: Path | None = None,
    expected_sha256: str | None = None,
) -> Path:
    """Download, checksum-verify, and safely extract a published Zenodo record.

    Extracts into a dedicated archival directory (never overwriting tracked
    manuscript, figure, result, or package files in a repository checkout).
    """
    dest_dir = Path(dest_dir)
    if _is_repo_root(dest_dir):
        if not data_only:
            raise ValueError(
                f"Refusing to download/extract full Zenodo archive into repository root {dest_dir}. "
                "Pass a dedicated directory such as 'data/zenodo'."
            )
        dest_dir = dest_dir / "data" / "zenodo"

    api_url = f"https://zenodo.org/api/records/{record_id}"
    with urllib.request.urlopen(api_url, timeout=30) as resp:
        meta = json.loads(resp.read().decode("utf-8"))
    files = meta.get("files", [])
    if not files:
        raise RuntimeError(f"No files found in Zenodo record {record_id}")

    chosen = None
    sums_entry = None
    for f in files:
        key = str(f.get("key", ""))
        if key == "SHA256SUMS.txt":
            sums_entry = f
        if filename and key == filename:
            chosen = f
        elif not filename and key.startswith("renewal-qec-data-v") and key.endswith(".zip"):
            chosen = f
        elif not filename and chosen is None and key.endswith(".zip"):
            chosen = f
    if chosen is None and filename:
        raise FileNotFoundError(f"{filename} is missing from Zenodo record {record_id}")
    if chosen is None:
        chosen = files[0]

    dest_dir.mkdir(parents=True, exist_ok=True)
    sums_path: Path | None = None
    if sums_entry is not None:
        sums_path = dest_dir / "SHA256SUMS.txt"
        urllib.request.urlretrieve(sums_entry["links"]["self"], sums_path)

    out_path = dest_dir / chosen["key"]
    urllib.request.urlretrieve(chosen["links"]["self"], out_path)

    # Verify Zenodo API-reported checksum (md5 or sha256) immediately after download
    api_checksum = str(chosen.get("checksum", "")).strip()
    if api_checksum.startswith("md5:"):
        want_md5 = api_checksum.split(":", 1)[1].lower()
        got_md5 = _md5_file(out_path)
        if got_md5 != want_md5:
            raise ValueError(f"Zenodo MD5 mismatch for {out_path.name}: expected {want_md5}, got {got_md5}")
    elif api_checksum.startswith("sha256:"):
        want_sha = api_checksum.split(":", 1)[1].lower()
        got_sha = sha256_file(out_path)
        if got_sha != want_sha:
            raise ValueError(f"Zenodo SHA-256 mismatch for {out_path.name}: expected {want_sha}, got {got_sha}")

    if out_path.suffix == ".zip":
        safe_extract_zenodo_archive(
            out_path,
            dest_dir,
            data_only=data_only,
            import_data_to=import_data_to,
            expected_sha256=expected_sha256,
            checksums_file=sums_path,
        )
    elif expected_sha256 is not None:
        got_sha = sha256_file(out_path)
        if got_sha != expected_sha256.strip().lower():
            raise ValueError(f"SHA-256 mismatch for {out_path.name}: expected {expected_sha256}, got {got_sha}")
    return out_path


def upload_zenodo_archive(
    release_dir: Path,
    token: str,
    sandbox: bool = False,
    publish: bool = False,
    deposition_id: int | None = None,
    new_version_of: int | None = None,
) -> dict[str, Any]:
    """Upload staged files in ``release_dir`` to Zenodo via the bucket PUT REST API.

    Verifies every uploaded file's MD5 digest against Zenodo's response. Pass
    ``new_version_of=<published_record_id>`` (for example ``25070105``) to create a
    new draft version under the existing concept DOI, clearing any carried-over files
    from the prior version before uploading. Set ``publish=True`` only when ready to
    mint the permanent DOI immediately after upload.
    """
    import requests

    if not token:
        raise ValueError("A non-empty Zenodo API token is required.")

    base = "https://sandbox.zenodo.org/api" if sandbox else "https://zenodo.org/api"
    headers = {"Authorization": f"Bearer {token}"}

    meta_path = release_dir / "zenodo_metadata.json"
    meta_payload = json.loads(meta_path.read_text(encoding="utf-8"))
    if "metadata" not in meta_payload:
        meta_payload = {"metadata": meta_payload}

    if new_version_of is not None:
        nv = requests.post(
            f"{base}/deposit/depositions/{int(new_version_of)}/actions/newversion",
            headers=headers,
            timeout=60,
        )
        nv.raise_for_status()
        draft_url_api = nv.json()["links"]["latest_draft"]
        dr = requests.get(draft_url_api, headers=headers, timeout=60)
        dr.raise_for_status()
        dep = dr.json()
        dep_id = int(dep["id"])
        # Remove carried-over files from the previous version before uploading fresh release files
        for old_f in dep.get("files", []):
            fid = old_f.get("id")
            if fid:
                dl = requests.delete(f"{base}/deposit/depositions/{dep_id}/files/{fid}", headers=headers, timeout=60)
                dl.raise_for_status()
        r = requests.put(f"{base}/deposit/depositions/{dep_id}", json=meta_payload, headers=headers, timeout=60)
        r.raise_for_status()
        dep = r.json()
    elif deposition_id is None:
        r = requests.post(f"{base}/deposit/depositions", json=meta_payload, headers=headers, timeout=60)
        r.raise_for_status()
        dep = r.json()
        dep_id = int(dep["id"])
    else:
        dep_id = int(deposition_id)
        r = requests.put(f"{base}/deposit/depositions/{dep_id}", json=meta_payload, headers=headers, timeout=60)
        r.raise_for_status()
        dep = r.json()

    bucket_url = dep["links"]["bucket"]
    existing = {f["filename"]: f.get("checksum", "") for f in dep.get("files", [])}
    upload_files = [
        p
        for p in sorted(release_dir.iterdir())
        if p.is_file() and p.name != "zenodo_metadata.json"
    ]

    uploaded = []
    for fpath in upload_files:
        local_md5 = _md5_file(fpath)
        if existing.get(fpath.name) == local_md5:
            uploaded.append({"file": fpath.name, "status": "cached", "md5": local_md5})
            continue
        with fpath.open("rb") as fp:
            up = requests.put(f"{bucket_url}/{fpath.name}", data=fp, headers=headers, timeout=600)
            up.raise_for_status()
        got_md5 = up.json().get("checksum", "").replace("md5:", "")
        if got_md5 and got_md5 != local_md5:
            raise RuntimeError(f"MD5 mismatch for {fpath.name}: local={local_md5}, remote={got_md5}")
        uploaded.append({"file": fpath.name, "status": "uploaded", "md5": local_md5})

    result: dict[str, Any] = {
        "deposition_id": dep_id,
        "draft_url": dep.get("links", {}).get("html"),
        "prereserved_doi": dep.get("metadata", {}).get("prereserve_doi", {}).get("doi"),
        "files": uploaded,
        "published": False,
    }
    if publish:
        pub = requests.post(f"{base}/deposit/depositions/{dep_id}/actions/publish", headers=headers, timeout=120)
        pub.raise_for_status()
        pj = pub.json()
        result["published"] = True
        result["doi"] = pj.get("doi")
        result["conceptdoi"] = pj.get("conceptdoi")
        result["record_url"] = pj.get("links", {}).get("record_html")
    return result
