"""Build or verify the hardware supplement from the pinned device records."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo

from fetch_hardware import ROOT, inventory, verify


def inputs():
    return json.loads((ROOT / "configs/google_members.json").read_text(encoding="utf-8"))


def write_member(package, name, source, length, expected=None, compressed=False):
    digest = hashlib.sha256()
    info = ZipInfo(name)
    if not compressed:
        info.compress_type = ZIP_DEFLATED
    with source, package.open(info, "w") as target:
        for block in iter(lambda: source.read(2**20), b""):
            digest.update(block)
            target.write(block)
    if info.file_size != length or (expected and digest.hexdigest() != expected):
        raise ValueError(f"Hardware input mismatch: {name}")
    return digest.hexdigest()


def build(path, raw, selected=None):
    """Use original ZIPs or an already extracted, SHA-256 checked Google subset."""
    sums = {}
    with ZipFile(path, "x", compression=ZIP_DEFLATED) as package:
        for key, item in inventory().items():
            if key.endswith(".zip"):
                continue
            verify(raw / key, item)
            name = "data/downloads/" + key
            sums[name] = write_member(package, name, (raw / key).open("rb"),
                                      item["size"], compressed=True)
        google = inputs()
        for key in sorted({row["archive"] for row in google.values()}):
            if selected is None:
                verify(raw / key, inventory()[key])
                archive = ZipFile(raw / key)
            try:
                for dest, row in google.items():
                    if row["archive"] != key:
                        continue
                    source = ((selected / dest).open("rb") if selected is not None
                              else archive.open(row["member"]))
                    name = "data/" + dest
                    sums[name] = write_member(package, name, source, row["size"], row["sha256"])
            finally:
                if selected is None:
                    archive.close()
            print(f"Verified inputs from {key}", flush=True)
        for file in ("configs/google_members.json", "configs/hardware_inputs.json", "scripts/HARDWARE.md"):
            content = (ROOT / file).read_bytes().replace(b"\r\n", b"\n")
            package.writestr(file, content)
            sums[file] = hashlib.sha256(content).hexdigest()
        package.writestr("HARDWARE_SHA256SUMS.txt", "".join(
            f"{value}  {name}\n" for name, value in sorted(sums.items())))
    verify_hardware(path)


def verify_hardware(path):
    expected = {"data/" + dest: row["sha256"] for dest, row in inputs().items()}
    expected.update({"data/downloads/" + key: None for key in inventory() if not key.endswith(".zip")})
    with ZipFile(path) as package:
        sums = {name: value for value, name in (line.split("  ", 1) for line in
                package.read("HARDWARE_SHA256SUMS.txt").decode().splitlines())}
        names = package.namelist()
        if (len(names) != len(set(names)) or set(names) != set(sums) | {"HARDWARE_SHA256SUMS.txt"}
                or set(sums) != set(expected) | {"configs/hardware_inputs.json",
                                                 "configs/google_members.json", "scripts/HARDWARE.md"}):
            raise ValueError("Hardware ZIP inventory mismatch")
        snapshots = inventory()
        for name, want in sums.items():
            if not name.startswith("data/"):
                if (ROOT / name).read_bytes().replace(b"\r\n", b"\n") != package.read(name).replace(b"\r\n", b"\n"):
                    raise ValueError(f"Release guide or manifest changed: {name}")
            item = snapshots.get(Path(name).name) if name.startswith("data/downloads/") else None
            if item:
                algorithm, external = item["checksum"].split(":")
                upstream = hashlib.new(algorithm, usedforsecurity=False)
                if package.getinfo(name).file_size != item["size"]:
                    raise ValueError(name)
            digest = hashlib.sha256()
            with package.open(name) as data:
                for block in iter(lambda: data.read(2**20), b""):
                    digest.update(block)
                    if item:
                        upstream.update(block)
            if item and upstream.hexdigest() != external:
                raise ValueError(f"Upstream checksum mismatch: {name}")
            if digest.hexdigest() != want or (expected.get(name) and expected[name] != want):
                raise ValueError(name)
    print(f"Checked {len(expected)} input files in {path.name}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip", type=Path)
    parser.add_argument("--raw", type=Path, default=ROOT / "data/downloads")
    parser.add_argument("--selected", type=Path, help="Existing Google subset with raw/ and raw_external/")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    if args.verify_only:
        verify_hardware(args.zip)
    else:
        build(args.zip, args.raw, args.selected)
