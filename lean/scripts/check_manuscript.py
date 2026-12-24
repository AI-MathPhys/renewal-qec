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
CURRENT_SHA256 = {
    **SHA256,
    "main.tex": "b3dd39d65bea4c234cba2885dbc89d6c7a5d6075d8bc3ebaf83ecc760ccd35fd",
}
EDITIONS = {
    "MANUSCRIPT.md": (SHA256, (24, 55, 136)),
    "CURRENT.md": (CURRENT_SHA256, (37, 71, 130)),
}
START = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition)\}")
LABEL = re.compile(r"\\label\{((?:thm|lem|cor|prop|eq):[^}]+)\}")
PREFIX = {"thm": "theorem", "lem": "lemma", "cor": "corollary", "prop": "proposition"}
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


def index(file: str = "MANUSCRIPT.md") -> tuple[Counter[str], set[str], dict[str, str]]:
    proof_file = ROOT / "Audit" / "RenewalQECAxiomAudit.lean"
    audited = set(re.findall(r"^#print axioms RenewalQEC\.(\S+)",
                             proof_file.read_text(encoding="utf-8"), re.M))
    references: set[str] = set()
    labels: Counter[str] = Counter()
    numbered: dict[str, str] = {}
    for line in (ROOT / file).read_text(encoding="utf-8").splitlines():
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
        require(proofs not in {"-", "Paper"}, f"Missing proof entry for {anchor}")
        if proofs == "Python":
            require(file == "CURRENT.md" and anchor in {"M1387", "M1432", "M1441"},
                    f"Unexpected computational check at {anchor}")
        else:
            references.update(proofs.split())
    missing = references - audited
    require(not missing, f"Missing audit entries {sorted(missing)}")
    require(all(v == 1 for v in labels.values()), "A source position or label is listed more than once")
    return labels, references, numbered


def compare(folder: Path, labels: Counter[str], numbered: dict[str, str],
            hashes: dict[str, str] = SHA256) -> None:
    actual: Counter[str] = Counter()
    count = 0
    changed = []
    for file, expected in hashes.items():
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
    folder = Path(sys.argv[1]) if len(sys.argv) == 2 else None
    if folder is not None:
        main_tex = (folder / "main.tex").read_text(encoding="utf-8")
        digest = hashlib.sha256(main_tex.encode()).hexdigest()
        require(any(digest == hashes["main.tex"] for hashes, _ in EDITIONS.values()),
                f"Unrecognized main.tex ({digest}). Review the source changes first.")
    for file, (hashes, expected) in EDITIONS.items():
        labels, proofs, numbered = index(file)
        results = sum(k.split(":")[0] in PREFIX for k in labels)
        equations = sum(k.startswith("eq:") for k in labels)
        positions = sum(bool(POSITION.fullmatch(k)) for k in labels)
        if file == "CURRENT.md":
            checks = re.findall(r"^\| (M\d+) \| [^|]+ \| Python \|", (ROOT / file).read_text(encoding="utf-8"), re.M)
            require(checks == ["M1387", "M1432", "M1441"], "Check A.8 computational scope")
        require((results, equations, positions) == expected,
                f"Check {file} counts {results}, {equations}, {positions}")
        print(f"{file} contains {results} numbered results, {equations} equation labels, "
              f"{positions} unlabelled displays and {len(proofs)} audited proof references.")
        if folder is not None and digest == hashes["main.tex"]:
            compare(folder, labels, numbered, hashes)
    if folder is None:
        print("Source comparison skipped. Supply the LaTeX directory to check it.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        raise SystemExit(str(exc)) from exc
