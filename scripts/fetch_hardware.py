"""List, download or verify original device inputs. No automatic extraction."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
from tempfile import NamedTemporaryFile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]


def inventory():
    doc = json.loads((ROOT / "configs/hardware_inputs.json").read_text(encoding="utf-8"))
    return {item["key"]: item for item in
            [doc["ibm_index"]] + [f for rec in doc["records"] for f in rec["files"]]}


def verify(path, item):
    if path.stat().st_size != item["size"]:
        raise ValueError(f"Wrong length: {path}")
    algorithm, want = item["checksum"].split(":")
    digest = hashlib.new(algorithm, usedforsecurity=False)
    with path.open("rb") as source:
        for block in iter(lambda: source.read(2**20), b""):
            digest.update(block)
    if digest.hexdigest() != want:
        raise ValueError(f"Checksum mismatch: {path}")


def fetch(directory, item, offline):
    dest = directory / item["key"]
    if dest.exists() or offline:
        verify(dest, item)
        return
    directory.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(directory).free < item["size"]:
        raise OSError(f"Not enough free space for {dest}")
    with NamedTemporaryFile(dir=directory, delete=False) as out:
        tmp = Path(out.name)
    try:
        with urlopen(item["url"], timeout=600) as response, tmp.open("wb") as out:
            shutil.copyfileobj(response, out, 2**20)
        verify(tmp, item)
        tmp.replace(dest)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", help="Exact filenames. Omit to list sizes.")
    parser.add_argument("--dir", type=Path, default=ROOT / "data" / "downloads")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    items = inventory()
    if not args.files:
        for key, item in items.items():
            print(f"{item['size']:>14,} bytes  {key}")
    for key in args.files:
        if key not in items:
            parser.error(f"Unknown filename {key}")
        fetch(args.dir, items[key], args.verify_only)
        print("Verified", key)


if __name__ == "__main__":
    main()
