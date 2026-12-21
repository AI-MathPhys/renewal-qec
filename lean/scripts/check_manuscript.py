#!/usr/bin/env python3
"""Check the manuscript inventory and optionally compare the pinned LaTeX files."""

from __future__ import annotations

import hashlib
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SHA256 = {
    "references.bib": "11f323e3ea9d8a7ed05ea6bbb3e730c5b14e466f781c1f0da68cb0e522dd8ea5",
    "main.tex": "b6248739125e1b1c273d006892fc40db8ae6eab35a045f8bc0a0f8bc6c0ebbe9",
    "structure.tex": "8b53d9b145f9ec536208b35c0752a95c97db9c96e058f964c92c0a41dc58d4e7",
}
START = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition)\}")
LABEL = re.compile(r"\\label\{((?:thm|lem|cor|prop|eq):[^}]+)\}")
PREFIX = {"thm", "lem", "cor", "prop"}
DISPLAY = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}"
    r".*?\\end\{\1\}|(?<!\\)\\\[.*?\\\]|\$\$.*?\$\$", re.S
)
DISPLAY_PREFIX = {"main.tex": "M", "structure.tex": "S"}
POSITION = re.compile(r"[MS]\d+$")


def unlabelled(file: str, content: str) -> list[str]:
    """Identify outer displays by source line, skipping labelled ones and TeX row breaks."""
    return [
        DISPLAY_PREFIX[file] + str(content.count("\n", 0, match.start()) + 1)
        for match in DISPLAY.finditer(content) if not LABEL.search(match[0])
    ]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def index() -> tuple[Counter[str], set[str]]:
    proof_file = ROOT / "Audit" / "RenewalQECAxiomAudit.lean"
    audited = set(re.findall(r"^#print axioms RenewalQEC\.(\S+)",
                             proof_file.read_text(encoding="utf-8"), re.M))
    references: set[str] = set()
    labels: Counter[str] = Counter()
    for line in (ROOT / "MANUSCRIPT.md").read_text(encoding="utf-8").splitlines():
        if not line.startswith("| ") or line.startswith(("| Source ", "| ---")):
            continue
        cells = [s.strip() for s in line.strip("|").split("|")]
        require(len(cells) == 4, f"Malformed coverage row {line}")
        anchor, topic, proofs, scope = cells
        require(all(cells), f"Empty entry under {anchor}")
        for key in anchor.split():
            if ":" in key or POSITION.fullmatch(key):
                labels.update([key])
        require(proofs != "-", f"Missing proof entry for {anchor}")
        references.update(proofs.split())
    missing = references - audited
    require(not missing, f"Missing audit entries {sorted(missing)}")
    require(all(v == 1 for v in labels.values()), "A source position or label is listed more than once")
    return labels, references


def compare(folder: Path, labels: Counter[str]) -> None:
    actual: Counter[str] = Counter()
    count = 0
    changed = []
    for file, expected in SHA256.items():
        source = (folder / file).read_text(encoding="utf-8")
        if hashlib.sha256(source.encode()).hexdigest() != expected:
            changed.append(file)
        if file.endswith(".bib"):
            continue
        content = re.sub(r"(?<!\\)%[^\n]*", "", source)
        count += len(START.findall(content))
        actual.update(LABEL.findall(content))
        actual.update(unlabelled(file, content))
    require(actual == labels,
            f"Only in sources {actual - labels}, only in index {labels - actual}")
    require(count == sum(k.split(':')[0] in PREFIX for k in actual),
            "A theorem environment may have lost its label")
    require(not changed, f"Review changed manuscript files {changed} before updating digests")
    print("Pinned LaTeX sources, environments, labels and display positions match.")


def main() -> None:
    if len(sys.argv) > 2:
        raise SystemExit("Usage: check_manuscript.py [latex-directory]")
    labels, proofs = index()
    results = sum(k.split(":")[0] in PREFIX for k in labels)
    equations = sum(k.startswith("eq:") for k in labels)
    positions = sum(bool(POSITION.fullmatch(k)) for k in labels)
    require((results, equations, positions) == (24, 55, 70),
            f"Check counts {results}, {equations}, {positions}")
    print(f"Index contains {results} numbered results, {equations} equation labels, "
          f"{positions} unlabelled displays "
          f"and {len(proofs)} audited proof references.")
    if len(sys.argv) == 2:
        compare(Path(sys.argv[1]), labels)
    else:
        print("Source comparison skipped. Supply the LaTeX directory to check it.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        raise SystemExit(str(exc)) from exc
