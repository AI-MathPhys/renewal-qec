#!/usr/bin/env python3
"""Check the published companion offline, or against a pinned LaTeX checkout.

Use --refresh with a pinned LaTeX tree, a fresh PDF and its main.aux.
This command never edits the LaTeX checkout or the reference PDFs.
"""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from make_supplementary_tables import build_all_tables

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "manuscript"
PDF = DOC / "renewal_qec_manuscript.pdf"
PIN = DOC / "paper.json"
LATEX = "https://github.com/Aurelien-Pelissier/renewal-quantum-error-latex"
sys.path.insert(0, str(ROOT / "lean/scripts"))
from check_axioms import locations  # noqa: E402
from check_manuscript import CURRENT_SHA256  # noqa: E402

NOTES = [
    "Six source DOIs. Raw device files remain at their origin.",
    "Seven named codes checked for rates, weights, counts and thresholds. Print adds a random-code aggregate. The export lists 12 canonical codes.",
    "All four sample-size rows checked. The Hoeffding bound is sufficient, the Fisher values are local.",
    "All 16 code and condition rows, including all 96 policy entries, checked at printed precision.",
    "Checked 11 paired comparisons and three exact-only T=5 rows. The export also gives inference diagnostics.",
    "All 12 printed rows checked at d = 3, 7, 11. Figure 3 includes the intermediate distances.",
    "Twelve rows checked with paired bootstrap intervals. The export adds polynomial fits.",
    "All 12 rows checked, including the unknown-readout cases.",
    "All 19 rows checked, including the fixed-full and decision-oriented medians.",
    "Checked the witness at 2% tolerance, zero-information row and multi-lag bounds at 10%.",
    "All eight rows checked. Median rounds use 32k at d=5 and 8k at d=7.",
    "Checked V0–V3 spurious rates and numeric V2 relative excess. The export adds fallback and gain fields.",
    "Checked both frozen policies, intervals and oracle for nine IBM configurations. The print table adds device aggregates.",
    "All matched rows and the mean checked. The unpaired 26-round row is separate.",
    "Both budgets and configuration means checked using unrounded inputs.",
    "Nine configurations, six job intervals, three pairs of basis gaps and both weightings checked.",
    "Twelve bootstrap contrasts checked for differences, intervals, p-values and z scores. The print table also gives three non-bootstrap rows.",
]


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def sha(path: Path) -> str:
    data = path.read_bytes()
    if path.suffix not in (".pdf", ".png"):
        data = data.replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def floats(source: Path, kind: str) -> list[tuple[str, str]]:
    tex = read(source / "main.tex")
    blocks = re.findall(r"\\begin\{"+kind+r"\*?\}.*?\\end\{"+kind+r"\*?\}", tex, re.S)
    ans = []
    for block in blocks:
        label = re.search(r"\\label\{((?:tab|fig):[^}]+)\}", block)
        if label:
            ans.append((label[1], "\n".join(s.rstrip() for s in block.splitlines()) + "\n"))
    return ans


def figure_inventory(source: Path, labels: dict) -> dict:
    """Group continued floats, retain the TeX paths and publish by printed number."""
    tex = read(source / "main.tex")
    blocks = re.findall(r"\\begin\{figure\*?\}.*?\\end\{figure\*?\}", tex, re.S)
    items = {}
    last = None
    for block in blocks:
        label = re.search(r"\\label\{(fig:[^}]+)\}", block)
        if label:
            last = label[1]
            title = re.search(r"\\caption\{\\textbf\{([^}]+)\}", block)
            require(title is not None and last not in items, f"Review caption for {last}")
            items[last] = {"title": title[1], "uses": 0, "continuations": 0}
        elif r"\ContinuedFloat" in block and last:
            items[last]["continuations"] += 1
        else:
            raise ValueError("Unlabelled figure without a previous part")
        item = items[last]
        for path in re.findall(r"\\includegraphics[^\n]*?\{(figures/[^}]+\.pdf)\}", block):
            require(item.get("latex_file", path) == path, f"Review multi-file figure {last}")
            item["latex_file"] = path
            item["uses"] += 1
            suffix = Path(path).name.split("_", 1)[1]
            item["file"] = "figures/fig" + labels[last]["number"] + "_" + suffix
    return items


def figure_guide(data: dict) -> str:
    out = [
        "# Figures in manuscript order", "",
        "[Zenodo preprint](https://doi.org/10.5281/zenodo.25613977) · [Data and LaTeX source v2.0.0](https://doi.org/10.5281/zenodo.25613849) · "
        "[Manuscript](../manuscript/renewal_qec_manuscript.pdf) · "
        "[Data and experiment links](../manuscript/INDEX.md#figures)", "",
        "These PDFs are the original vector artwork. File numbers follow the printed captions. "
        "The last column gives the source name when it differs. "
        "Use the printed numbers in both plotting commands. The source filenames match the LaTeX checkout.", "",
    ]
    for k, row in data["figures"].items():
        label = data["labels"][k]
        n, p = label["number"], label["page"]
        if n in ("1", "S1"):
            out.extend(["## " + ("Main text" if n == "1" else "Supplementary information"), "",
                        "Figure | Page | Caption | Original TeX filename if different", "---|---|---|---"])
        file = Path(row["file"]).name
        original = Path(row["latex_file"]).name
        source = f"`{original}`" if original != file else "Same"
        pages = ", ".join(f"[{j}](../manuscript/renewal_qec_manuscript.pdf#page={j})"
                          for j in range(p, p+row["continuations"]+1))
        out.append(f"[{n}]({file}) | {pages} | {row['title']} | {source}")
        if n == "6":
            out.append("")
    out.extend(["", "## Preview and recalculation", "",
                "[![Figure 1. Low-rate loss and three-round recovery reversal](fig1_witness.png)](fig1_witness.pdf)", "",
                "The preview is rendered directly from the first PDF. "
                "The [plotting instructions](../REPRODUCIBILITY.md#figures-and-tables) "
                "describe how to replot the data independently in `figures_reproduced/`. "
                "Fonts, spacing and annotations can differ. Use the linked PDFs to reproduce the published appearance."])
    return "\n".join(out) + "\n"


def check_figures(data: dict) -> None:
    labels, items = data["labels"], data["figures"]
    numbers = [str(i) for i in range(1, 7)] + [f"S{i}" for i in range(1, 16)]
    require([labels[k]["number"] for k in items] == numbers, "Expected Figures 1–6 and S1–S15")
    # Both aliases occur in the same caption. Count the artwork only once.
    require(labels["fig:supp_companions"] == labels["fig:memory_hierarchy"],
            "The companion-chain panels must resolve to Figure 3")
    expected = {"figures/fig1_witness.png"}
    for key, item in items.items():
        n = labels[key]["number"]
        file = item["file"]
        require(file.startswith(f"figures/fig{n}_") and file.endswith(".pdf"), f"Misnumbered {file}")
        require(item["uses"] == 1, f"Unexpected placements for {n}")
        expected.add(file)
    actual = {f.relative_to(ROOT).as_posix() for f in (ROOT / "figures").rglob("*")
              if f.suffix.lower() in (".pdf", ".png")}
    require(actual == expected, f"Unexpected or missing reference files: {actual ^ expected}")
    require(expected == {k for k in data["sha256"] if k.startswith("figures/")}, "Artwork hash inventory")
    require('src="figures/fig1_witness.png"' in read(ROOT / "README.md"), "Review README preview")


def check_embedded(data: dict) -> None:
    """Check each embedded graphic against the nested PDF forms of its reference artwork."""
    from pypdf import PdfReader

    def forms(container):
        children = container.get("/Resources", {}).get("/XObject", {})
        for ref in children.values():
            obj = ref.get_object()
            if obj.get("/Subtype") == "/Form":
                yield obj
                yield from forms(obj)

    def stream(obj):
        return hashlib.sha256(obj.get_data().strip()).digest()

    paper = PdfReader(PDF)
    def words(text):
        return re.sub("[^a-z0-9]", "", text.lower().replace("ﬁ", "fi").replace("ﬂ", "fl"))
    cover = words(paper.pages[0].extract_text())
    require(words(data["title"]) in cover, "PDF title mismatch")
    require(words(data["abstract"]) in cover, "PDF abstract mismatch")
    destinations = paper.named_destinations
    for name, label in data["labels"].items():
        page = paper.get_destination_page_number(destinations[label["anchor"]]) + 1
        require(page == label["page"], f"PDF page mismatch for {name}")
    total = 0
    for key, item in data["figures"].items():
        artwork = PdfReader(ROOT / item["file"])
        require(len(artwork.pages) == 1, item["file"])
        page = artwork.pages[0]
        outer = stream(page.get_contents())
        parts = sorted(map(stream, forms(page)))
        start = data["labels"][key]["page"]
        for number in range(start, start + item["uses"]):
            require(any(stream(obj) == outer and sorted(map(stream, forms(obj))) == parts
                        for obj in forms(paper.pages[number-1])),
                    f"{item['file']} does not match page {number}")
            total += 1
    print(f"Verified {total} embedded figure placements against the manuscript.")


def refresh(source: Path, commit: str, aux: Path) -> dict:
    require(bool(re.fullmatch("[a-f0-9]{40}", commit)), "Supply the full LaTeX commit")
    from pypdf import PdfReader

    # TeX installations can break pages differently. Keep compiled numbers
    # from the auxiliary file and resolve the destinations in the actual PDF.
    pdf = PdfReader(PDF)
    dests = pdf.named_destinations
    labels = {}
    for key, number, anchor in re.findall(
            r"^\\newlabel\{((?:thm|prop|lem|cor|eq|fig|tab):[^}]+)\}\{\{(S?\d+)\}"
            r"\{\d+\}\{.*?\}\{([^}]+)\}\{\}\}", read(aux), re.M):
        page = pdf.get_destination_page_number(dests[anchor]) + 1
        require(page > 0 and key not in labels, f"Invalid destination for {key}")
        labels[key] = {"number": number, "page": page, "anchor": anchor}
    paths = figure_inventory(source, labels)
    tables = {}
    (DOC / "tables").mkdir(exist_ok=True)
    for key, block in floats(source, "table"):
        path = DOC / "tables" / ("table_" + labels[key]["number"] + ".tex")
        path.write_text(block, encoding="utf-8", newline="\n")
        tables[key] = path.relative_to(ROOT).as_posix()
    files = [PDF, ROOT / "figures/fig1_witness.png", *(ROOT / s["file"] for s in paths.values()), *(ROOT / s for s in tables.values()),
             *result_files()]
    abstract = manuscript_abstract(source)
    require(abstract in read(ROOT / "README.md"), "Copy the paper abstract to the README")
    sources = {name: sha(source / name) for name in ("main.tex", "structure.tex", "references.bib")}
    return {
        "latex_commit": commit, "title": manuscript_title(source),
        "burst_table": burst_rows(source), "source_sha256": sources, "abstract": abstract,
        "labels": labels, "figures": paths, "tables": tables,
        "sha256": {f.relative_to(ROOT).as_posix(): sha(f) for f in files},
    }


def result_files() -> list[Path]:
    return sorted(p for p in (ROOT / "results").rglob("*") if p.suffix in (".csv", ".json"))


def manuscript_title(source: Path) -> str:
    return re.search(r"\\title\{([^{}]+)\}", read(source / "main.tex"))[1]


def manuscript_abstract(source: Path) -> str:
    tex = read(source / "main.tex")
    body = tex.split(r"\color{DrnBlue}Abstract}}", 1)[1].split(r"\end{minipage}", 1)[0]
    body = body.strip().removeprefix(r"\end{center}")
    body = re.sub(r"\\textbf\{([^{}]+)\}", r"**\1**", body)
    return " ".join(body.replace(r"\%", "%").replace("$", "").split())


def burst_rows(source: Path) -> list[list[str]]:
    """Read the unnumbered A.6.2 table at its printed precision."""
    block = read(source / "main.tex").split("Immediate return $a$ &", 1)[1].split(r"\end{tabular}", 1)[0]
    rows = [row.split("&") for row in block.splitlines() if "&" in row]
    expected = [f"$T={n}$, $" + p + "$" for p in ("p=10^{-3}", r"p\to0") for n in (3, 6)]
    expected += [f"Markov-1, $T={n}$" for n in (3, 6)]
    require([r[0].strip() for r in rows[1:]] == expected, "Review A.6.2 row order")
    return [[v.strip(" $\\") for v in row] for row in [rows[0], *(r[1:] for r in rows[1:])]]


def check_bursts(rows: list[list[str]]) -> None:
    require(len(rows) == 7 and all(len(r) == 6 for r in rows), "A.6.2 table shape")
    values = {}
    for file, column in [("burst_results", "minimax_relative_excess_percent"),
                         ("burst_comparison", "markov1_worst_relative_excess_percent")]:
        for row in csv.DictReader(read(ROOT / "results" / (file + ".csv")).splitlines()):
            key = file, int(row["T"]), row["p"], Decimal(row["a"])
            require(key not in values, f"Duplicate burst result {key}")
            values[key] = Decimal(row[column])
    for i, row in enumerate(rows[1:]):
        file = "burst_comparison" if i >= 4 else "burst_results"
        p = "limit" if i in (2, 3) else "0.001"
        for a, text in zip(rows[0], row, strict=True):
            key = file, (3, 6)[i % 2], p, Decimal(a)
            x, target = values[key], Decimal(text)
            require((x if not target else x.quantize(target)) == target, f"A.6.2 {key}")


def check_source(source: Path, data: dict) -> None:
    require(burst_rows(source) == data["burst_table"], "Burst table differs from main.tex")
    require(manuscript_title(source) == data["title"], "Title differs from main.tex")
    require(manuscript_abstract(source) == data["abstract"], "Abstract differs from main.tex")
    for file, digest in data["source_sha256"].items():
        require(sha(source / file) == digest, f"Source mismatch for {file}")
    if (source / "main.pdf").exists() and sha(source / "main.pdf") != sha(PDF):
        print("Source checkout main.pdf differs. The bundled PDF is built from the pinned TeX.")
    require(figure_inventory(source, data["labels"]) == data["figures"], "LaTeX figure inventory")
    for item in data["figures"].values():
        require(sha(source / item["latex_file"]) == sha(ROOT / item["file"]), item["file"])
    require([key for key, _ in floats(source, "table")] == list(data["tables"]), "LaTeX table inventory")
    for key, block in floats(source, "table"):
        require(read(ROOT / data["tables"][key]) == block, key)


def numbers(s: str) -> list[float | str]:
    """Normalize mathematical markup, signed decimals and thousands separators."""
    s = s.replace("{,}", ",").replace("---", "--")
    s = re.sub(r"(?<=\d),(?=\d{3}\b)", "", s)
    return [n if n == "--" else float(n) for n in re.findall(r"-?\d+(?:\.\d+)?|--", s)]


def compare_numeric(n: str, rows: list[list[str]], lines: list[str]) -> None:
    # Preserve empty multirow cells by splitting on the ampersand, not on spaces.
    printed = [[x.strip() for x in s.split("&")] for s in lines[1:]]
    if n == "S1":
        for line, idx in zip(printed[:7], (0, 2, 3, 4, 7, 8, 9), strict=True):
            row = rows[idx]
            require(numbers(" ".join(line[1:4])) == numbers(" ".join(row[1:4])), f"S1 {row[0]}")
            a, b = numbers(line[4])
            require(round(a / b, 4) == float(row[4]), f"S1 threshold {row[0]}")
    if n == "S4":
        for i, (line, row) in enumerate(zip(printed[:11] + printed[12:], rows, strict=True)):
            expected = numbers(" ".join(line[1:]))
            actual = numbers(" ".join(row[1:7]))
            if i >= 11:  # Exact-only block has different column order and no fast inference.
                actual = [actual[0], float(row[-1]), actual[1], actual[4], actual[2], "--"]
            require(expected == actual, f"S4 {row[0]}")
    if n == "S6":
        rows = [r for r in rows if not r[1].startswith("Poly.")]
    if n == "S14":
        printed = printed[1:]
    if n in ("S6", "S7", "S8", "S9", "S10", "S13", "S14"):
        offset = 1 if n in ("S7", "S13", "S14") else 2
        for i, (line, row) in enumerate(zip(printed, rows, strict=True)):
            expected, actual = (numbers(" ".join(c[offset:])) for c in (line, row))
            require(expected == actual, f"{n} row {i+1}: {expected} vs {actual}")
    if n == "S11":
        for line, row in zip(printed, rows, strict=True):
            require([numbers(s)[0] for s in line[2:6]] == numbers(" ".join(row[1:5])), f"S11 {row[0]}")
            if "ref." not in line[-1]:
                require(numbers(line[-1]) == numbers(row[5]), f"S11 V2 {row[0]}")
    if n == "S12":
        for line, row in zip(printed[:9], rows, strict=True):
            require(numbers(" ".join(line[5:])) == numbers(" ".join(row[2:])), f"S12 {row[0]}")
    if n == "S15":
        require(sum(int(row[2]) for row in rows[:9]) == 53, "IBM job count")
        device = ""
        for i, (line, row) in enumerate(zip(printed, rows, strict=True)):
            if i < 9:
                device = line[0] or device
                require(device == row[0] and line[1:3] == row[1:3], f"S15 configuration {i}")
                require(line[-1].startswith("$(" if device == "Fez" else "$["), f"S15 interval {i}")
                values = line[3:]
            else:
                require(row[0] in line[0], f"S15 weighting {i}")
                values = line[1:]
            require(numbers(" ".join(values)) == numbers(" ".join(row[3:])), f"S15 rates {i}")
    if n == "S16":
        for line, row in zip(printed[2:14], rows, strict=True):
            require(numbers(" ".join(line[3:5] + line[-1:])) == numbers(" ".join(row[2:4] + row[-1:])),
                    f"S16 {row[1]}")
            if "<" in line[5]:
                require(float(row[4]) < 1e-4, f"S16 {row[1]}")
            else:
                p = re.search(r"\d+\.(\d+)", line[5])
                require(p is not None and round(float(row[4]), len(p[1])) == float(p[0]), f"S16 p {row[1]}")


def validate_rows(data: dict) -> None:
    dois = set(re.findall(r"10\.5281/zenodo\.\d+", read(DOC / "tables/table_1.tex")))
    related = json.loads(read(ROOT / ".zenodo.json"))["related_identifiers"]
    require(len(dois) == 6 and dois == {r["identifier"] for r in related if r["relation"] == "isDerivedFrom"},
            "Table 1 hardware archive DOIs")
    exports = build_all_tables(ROOT / "results")
    require(list(exports) == [f"S{i}" for i in range(1, 17)], "Analysis table IDs")
    for key, file in data["tables"].items():
        n = data["labels"][key]["number"]
        if n == "1":
            continue
        _, label, _, rows = exports[n]
        require(label == key, f"Wrong label {label} for {n}")
        lines = [s.strip() for s in read(ROOT / file).splitlines() if " & " in s]
        compare_numeric(n, rows, lines)
        if n == "S3":
            expected = [s.rstrip(" \\").split(" & ") for s in lines if re.match(r"[RZ]\d+ & ", s)]
            require(len(rows) == 16 and expected == rows, "Table S3 differs from the policy risks")
        if n == "S2":
            def ints(s: str) -> list[str]:
                return re.findall(r"\d+", s.replace("{,}", "").replace(",", ""))
            expected = [ints(" ".join(s.split(" & ")[2:])) for s in lines[1:]]
            require([ints(" ".join(r[2:])) for r in rows] == expected,
                    "Table S2 sample sizes differ")
        if n == "S5":
            def values(s: str) -> list[str]:
                return re.findall(r"[+-]?\d+\.\d+|--", s)
            expected = [values(s.split(" & ", 1)[1]) for s in lines[1:]]
            require(len(rows) == 12 and [values(" ".join(r[1:])) for r in rows] == expected,
                    "Table S5 risks or paired intervals differ")


def guide(kind: str, number: str) -> str:
    tag = "| **" + kind + " " + number + "**"
    line = next(s for s in read(ROOT / "REPRODUCIBILITY.md").splitlines() if s.startswith(tag))
    links = []
    for path in re.findall(r"(?:experiments|results|scripts)/(?:[\w.-]+/)*[\w.-]+", line):
        require((ROOT / path).is_file(), path)
        name = Path(path).stem
        if path.startswith("experiments/"):
            name = "Exp. " + name[:2] if name[:2].isdigit() else name
        links.append(f"[{name}](../{path})")
    return " · ".join(links)


def render(data: dict) -> str:
    labels = data["labels"]
    commit = data["latex_commit"]
    out = [
        "# From the paper to the code",
        "",
        "[Zenodo preprint](https://doi.org/10.5281/zenodo.25613977) · [Data and LaTeX source v2.0.0](https://doi.org/10.5281/zenodo.25613849) · "
        f"[Manuscript PDF]({PDF.name}) · [LaTeX revision {commit[:7]}]({LATEX}/tree/{commit}) "
        "· [Replication guide](../REPRODUCIBILITY.md) · [File digests](paper.json)",
        "",
        "Run `python scripts/check_paper.py` in the repository root. With access to the private source, add `--latex PATH` for a "
        "comparison with the pinned source, tables and artwork. The bundled PDF is compiled from that source.",
        "",
        "## Figures",
        "",
        "The [figure guide](../figures/README.md) lists captions and source filenames. The PDFs are the original artwork. Use [main](../scripts/make_main_figures.py) "
        "or [supplementary](../scripts/make_supplementary_figures.py) with `--figures NUMBER` as printed. "
        "Replots go to `figures_reproduced/` and can differ in typography and layout.",
        "",
        "Figure | Page | Artwork | Results and upstream scripts", "---|---|---|---",
    ]

    def page(key: str) -> str:
        p = labels[key]["page"]
        extra = data["figures"].get(key, {}).get("continuations", 0)
        return ", ".join(f"[{j}]({PDF.name}#page={j})" for j in range(p, p+extra+1))

    for key, item in data["figures"].items():
        n, file = labels[key]["number"], item["file"]
        out.append(f"{n} | {page(key)} | [{Path(file).name}](../{file}) | {guide('Fig.', n)}")
    out += [
        "", "## Tables", "",
        "The unnumbered [burst comparison](../results/burst_comparison.csv) in A.6.2 has 36 entries. "
        "All six rows are checked against the [minimax](../results/burst_results.csv) and matched Markov calculations. "
        "Zeros must be exact.", "",
        "The linked TeX blocks preserve the manuscript rows, captions and labels with normalized whitespace. "
        "They use the manuscript preamble. The [analysis script](../scripts/make_supplementary_tables.py) "
        "calculates separate summaries from archived data. Run it with `--tables S2 --out-dir tables --latex` "
        "or omit `--tables S2` to generate all 16. Only the numerical comparisons named below are automated.",
        "", "Table | Page | Results and scripts | Scope", "---|---|---|---",
    ]
    for i, (key, file) in enumerate(data["tables"].items()):
        n = labels[key]["number"]
        require(n == ("1" if not i else f"S{i}"), f"Review order of {key}")
        out.append(f"[{n}](../{file}) | {page(key)} | {guide('Table', n)} | {NOTES[i]}")
    out += [
        "", "## Mathematical results", "",
        "The [proof map](../lean/PROOFS.md) lists statements, hypotheses and scope. "
        "The last column links to one starting declaration per row in the RenewalQEC namespace. A grouped result may require several lemmas. "
        "Section A.6.2 also has [Lean proofs](../lean/RenewalQEC/Burst.lean) and [numerical cross-checks](../tests/test_burst_control.py). "
        "The [verification guide](../lean/README.md) distinguishes proofs from numerical checks.",
        "", "Statement | Page | TeX label | Lean entry under RenewalQEC", "---|---|---|---",
    ]
    index = read(ROOT / "lean/PROOFS.md")
    # Resolve actual declaration locations independent of internal numbering.
    proofs = locations()
    eq_links = {}
    for line in index.splitlines():
        if not line.startswith("| "):
            continue
        keys, _, names, _ = (cell.strip() for cell in line.strip("|").split("|"))
        for key in keys.split():
            if key.startswith("eq:"):
                eq_links[key] = names.split()[0]

    def link(entry: str) -> str:
        path, line = proofs["RenewalQEC." + entry]
        return f"[`{entry}`](../lean/{path.as_posix()}#L{line})"

    rows = re.findall(r"^\| ((?:thm|prop|cor|lem):\S+) \| (Theorem|Proposition|Corollary|Lemma) (S?\d+) \| (\S+)", index, re.M)
    require({r[0] for r in rows} == {k for k in labels if k.split(':')[0] in ('thm','prop','lem','cor')},
            "Lean coverage does not match the compiled results")
    for key, kind, n, entry in rows:
        require(labels[key]["number"] == n, f"Number mismatch for {key}")
        out.append(f"{kind} {n} | {page(key)} | `{key}` | {link(entry)}")
    out += ["", "## Equations", "", "Equation | Page | TeX label | Lean entry under RenewalQEC", "---|---|---|---"]
    for key, item in labels.items():
        if key.startswith("eq:"):
            require(key in eq_links, key)
            out.append(f"{item['number']} | {page(key)} | `{key}` | {link(eq_links[key])}")
    return "\n".join(out) + "\n"


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--latex", type=Path)
    p.add_argument("--aux", type=Path, help="Separate build directory main.aux for --refresh")
    p.add_argument("--refresh", metavar="LATEX_COMMIT")
    p.add_argument("--embedded", action="store_true", help="Compare PDF graphics streams using pypdf")
    args = p.parse_args()
    cmd = [sys.executable, str(ROOT / "lean/scripts/check_manuscript.py")]
    if args.latex:
        cmd.append(str(args.latex))
    subprocess.run(cmd, check=True)
    if args.refresh and not args.latex:
        p.error("--refresh requires --latex pointing to the compiled tree")
    if args.refresh:
        data = refresh(args.latex, args.refresh, args.aux or args.latex / "main.aux")
    else:
        data = json.loads(read(PIN))
    require(data["source_sha256"] == CURRENT_SHA256, "Lean and companion source pins disagree")
    for guide_file in ("REPRODUCIBILITY.md", "lean/PROOFS.md"):
        require(f"{LATEX}/tree/{data['latex_commit']}" in read(ROOT / guide_file),
                f"Wrong LaTeX revision in {guide_file}")
    readme = read(ROOT / "README.md")
    for doi in ("10.5281/zenodo.25613977", "10.5281/zenodo.25613849"):
        require(f"https://doi.org/{doi}" in readme, f"Check README link for {doi}")
    require(readme.splitlines()[0] == "# " + data["title"],
            "README title differs from manuscript")
    require(readme.split("## Abstract\n\n", 1)[-1].split("\n\n", 1)[0] == data["abstract"],
            "README abstract differs from manuscript")
    files = {p.relative_to(ROOT).as_posix() for p in result_files()}
    require(files == {p for p in data["sha256"] if p.startswith("results/")}, "Check result file inventory")
    require(len(data["figures"]) == 21 and len(data["tables"]) == 17, "Float inventory")
    require(sum(k.startswith("eq:") for k in data["labels"]) == 71, "Equation count")
    for path, expected in data["sha256"].items():
        require(sha(ROOT / path) == expected, f"Changed file {path}")
    if args.latex:
        check_source(args.latex, data)
    check_figures(data)
    if args.embedded:
        check_embedded(data)
    validate_rows(data)
    check_bursts(data["burst_table"])
    index = DOC / "INDEX.md"
    content = render(data)
    gallery = ROOT / "figures/README.md"
    if args.refresh:
        gallery.write_text(figure_guide(data), encoding="utf-8", newline="\n")
        PIN.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
        index.write_text(content, encoding="utf-8", newline="\n")
    require(read(gallery) == figure_guide(data), "Review the changed figure guide")
    require(read(index) == content, "Review the changed index")
    print(f"Checked 21 figures, 17 table extracts, {len(files)} result files, the abstract and the Lean index.")
    print("All listed numerical table comparisons passed, including the 36 entries in A.6.2.")


if __name__ == "__main__":
    main()
