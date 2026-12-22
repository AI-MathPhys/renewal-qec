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
    "references.bib": "988370ec94b4bca14079f6c7cbd1faf783b0526dd66e7622b619824dad71bdb9",
    "main.tex": "964cd15b8e27ec60a2351964ad39f4d438157024960280ff39a8287a5823d1c1",
    "structure.tex": "8b53d9b145f9ec536208b35c0752a95c97db9c96e058f964c92c0a41dc58d4e7",
}
START = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition)\}")
LABEL = re.compile(r"\\label\{((?:thm|lem|cor|prop|eq):[^}]+)\}")
PREFIX = {"thm": "theorem", "lem": "lemma", "cor": "corollary", "prop": "proposition"}
DISPLAY = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}"
    r".*?\\end\{\1\}|(?<!\\)\\\[.*?\\\]|\$\$.*?\$\$", re.S
)
DISPLAY_PREFIX = {"main.tex": "M", "structure.tex": "S"}
PAPER_TOPICS = {
    "Finite lists",
    "Interval proof",
    "Finite lists versus their interval",
    "Independent calibration records",
    "Two readout channels",
    "Localized column",
    "Exposed block construction",
    "Continuity and overlap",
    "Positive background signs",
}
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


def index() -> tuple[Counter[str], set[str], dict[str, str]]:
    proof_file = ROOT / "Audit" / "RenewalQECAxiomAudit.lean"
    audited = set(re.findall(r"^#print axioms RenewalQEC\.(\S+)",
                             proof_file.read_text(encoding="utf-8"), re.M))
    references: set[str] = set()
    labels: Counter[str] = Counter()
    numbered: dict[str, str] = {}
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
            if key.split(":")[0] in PREFIX:
                require(key == anchor and proofs != "Paper", f"Expected a proof row for {key}")
                numbered[key] = topic
        require(proofs != "-", f"Missing proof entry for {anchor}")
        if proofs == "Paper":
            require(topic in PAPER_TOPICS and all(POSITION.fullmatch(k) for k in anchor.split()),
                    f"Review written-only row {anchor}")
            require(all(int(k[1:]) >= 2846 for k in anchor.split()), "Only new G displays use Paper")
        else:
            references.update(proofs.split())
    missing = references - audited
    require(not missing, f"Missing audit entries {sorted(missing)}")
    require(all(v == 1 for v in labels.values()), "A source position or label is listed more than once")
    return labels, references, numbered


def compare(folder: Path, labels: Counter[str], numbered: dict[str, str]) -> None:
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
        # The pinned manuscript resets each result counter at the supplement.
        for part, section in enumerate(content.split(r"\setcounter{theorem}{0}")):
            numbers: Counter[str] = Counter()
            for start in START.finditer(section):
                kind = start[1]
                end = section.index(r"\end{" + kind + "}", start.end())
                keys = [k for k in LABEL.findall(section, start.end(), end)
                        if k.split(":")[0] in PREFIX]
                require(len(keys) == 1 and PREFIX[keys[0].split(":")[0]] == kind,
                        f"Check the label inside {kind} in {file}: {keys}")
                numbers[kind] += 1
                name = f"{kind.title()} {'S' if part else ''}{numbers[kind]}"
                require(numbered.get(keys[0]) == name, f"Expected {name} for {keys[0]}")
                count += 1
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
    labels, proofs, numbered = index()
    results = sum(k.split(":")[0] in PREFIX for k in labels)
    equations = sum(k.startswith("eq:") for k in labels)
    positions = sum(bool(POSITION.fullmatch(k)) for k in labels)
    require((results, equations, positions) == (24, 55, 136),
            f"Check counts {results}, {equations}, {positions}")
    print(f"Index contains {results} numbered results, {equations} equation labels, "
          f"{positions} unlabelled displays "
          f"and {len(proofs)} audited proof references.")
    if len(sys.argv) == 2:
        compare(Path(sys.argv[1]), labels, numbered)
    else:
        print("Source comparison skipped. Supply the LaTeX directory to check it.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        raise SystemExit(str(exc)) from exc
