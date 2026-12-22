#!/usr/bin/env python3
"""Check the published companion offline, or against a pinned LaTeX checkout.

Use --refresh only with a freshly compiled LaTeX tree and its main.aux.
This command never edits the LaTeX checkout or the reference PDFs.
"""
from __future__ import annotations

import argparse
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
NOTES = [
    "Six source DOIs. Raw device files remain at their origin.",
    "Seven named codes checked for rates, weights, counts and thresholds. Print adds a random-code aggregate. The export lists 12 canonical codes.",
    "All 16 code and condition rows, including all 96 policy entries, checked at printed precision.",
    "All four sample-size rows checked. The Hoeffding bound is sufficient, the Fisher values are local.",
    "Checked 11 paired comparisons and three exact-only T=5 rows. The export also gives inference diagnostics.",
    "All 12 printed rows checked at d = 3, 7, 11. Figure 3 includes the intermediate distances.",
    "Twelve rows checked with paired bootstrap intervals. The export adds polynomial fits.",
    "All 12 rows checked, including the unknown-readout cases.",
    "All 19 rows checked. The d=11 shared lag-two fixed-full cost differs. See below.",
    "Checked the witness at 2% tolerance, zero-information row and multi-lag bounds at 10%.",
    "All eight rows checked. Median rounds use 32k at d=5 and 8k at d=7.",
    "Checked V0–V3 spurious rates and numeric V2 relative excess. The export adds fallback and gain fields.",
    "Checked both frozen policies, intervals and oracle for nine IBM configurations. The print table adds device aggregates.",
    "All matched rows and the mean checked. The unpaired 26-round row is separate.",
    "The printed 10% mean contrast is 0.091 pp. The unrounded inputs give 0.090 pp. See below.",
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
        "# Figures in preprint order", "",
        "[Zenodo preprint](https://doi.org/10.5281/zenodo.25506464) · "
        "[Manuscript](../manuscript/renewal_qec_manuscript.pdf) · "
        "[Data and experiment links](../manuscript/INDEX.md#figures)", "",
        "These PDFs are the original vector artwork. File numbers follow the printed captions. "
        "The last column gives the source name when it differs. "
        "S3 and S4 have continued captions. S11 spans two pages with two crops of one PDF.", "",
    ]
    for k, row in data["figures"].items():
        label = data["labels"][k]
        n, p = label["number"], label["page"]
        if n in ("1", "S1"):
            out.extend(["## " + ("Main text" if n == "1" else "Supplementary information"), "",
                        "Figure | Pages | Caption | Original TeX filename if different", "---|---|---|---"])
        file = Path(row["file"]).name
        original = Path(row["latex_file"]).name
        source = f"`{original}`" if original != file else "Same"
        pages = ", ".join(f"[{j}](../manuscript/renewal_qec_manuscript.pdf#page={j})"
                          for j in range(p, p+row["continuations"]+1))
        out.append(f"[{n}]({file}) | {pages} | {row['title']} | {source}")
        if n == "6":
            out.append("")
    out.extend(["", "## Preview and recalculation", "",
                "[![Figure 1. Three-round recovery reversal](fig1_witness.png)](fig1_witness.pdf)", "",
                "The preview is rendered directly from the first PDF. "
                "The [plotting instructions](../REPRODUCIBILITY.md#3-main-figures) "
                "describe how to replot the data independently in `figures_reproduced/`. "
                "Fonts, spacing and annotations can differ. Use the linked PDFs to reproduce the published appearance."])
    return "\n".join(out) + "\n"


def check_figures(data: dict) -> None:
    labels, items = data["labels"], data["figures"]
    numbers = [str(i) for i in range(1, 7)] + [f"S{i}" for i in range(1, 14)]
    require([labels[k]["number"] for k in items] == numbers, "Expected Figures 1–6 and S1–S13")
    expected = {"figures/fig1_witness.png"}
    for key, item in items.items():
        n = labels[key]["number"]
        file = item["file"]
        require(file.startswith(f"figures/fig{n}_") and file.endswith(".pdf"), f"Misnumbered {file}")
        require(item["uses"] == (2 if n == "S11" else 1), f"Unexpected placements for {n}")
        expected.add(file)
    actual = {f.relative_to(ROOT).as_posix() for f in (ROOT / "figures").rglob("*")
              if f.suffix.lower() in (".pdf", ".png")}
    require(actual == expected, f"Unexpected or missing reference files: {actual ^ expected}")
    require(expected == {k for k in data["sha256"] if k.startswith("figures/")}, "Artwork hash inventory")
    require('src="figures/fig1_witness.png"' in read(ROOT / "README.md"), "Review README preview")


def check_embedded(data: dict) -> None:
    """Check nested PDF forms, including both clipped placements of S11 and the two S13 parts."""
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


def refresh(source: Path, commit: str) -> dict:
    require(bool(re.fullmatch("[a-f0-9]{40}", commit)), "Supply the full LaTeX commit")
    labels = {k: {"number": n, "page": int(p)} for k, n, p in re.findall(
        r"^\\newlabel\{((?:thm|prop|lem|cor|eq|fig|tab):[^}]+)\}\{\{(S?\d+)\}\{(\d+)\}",
        read(source / "main.aux"), re.M)}
    paths = figure_inventory(source, labels)
    tables = {}
    (DOC / "tables").mkdir(exist_ok=True)
    for key, block in floats(source, "table"):
        path = DOC / "tables" / ("table_" + labels[key]["number"] + ".tex")
        path.write_text(block, encoding="utf-8", newline="\n")
        tables[key] = path.relative_to(ROOT).as_posix()
    files = [PDF, ROOT / "figures/fig1_witness.png", *(ROOT / s["file"] for s in paths.values()), *(ROOT / s for s in tables.values()),
             *sorted((ROOT / "results").glob("*.json")), ROOT / "results/truncation_risks.csv"]
    return {"latex_commit": commit, "labels": labels, "figures": paths, "tables": tables,
            "sha256": {f.relative_to(ROOT).as_posix(): sha(f) for f in files}}


def check_source(source: Path, data: dict) -> None:
    require(sha(source / "main.pdf") == sha(PDF), "Different compiled manuscript")
    require(figure_inventory(source, data["labels"]) == data["figures"], "LaTeX figure inventory")
    for item in data["figures"].values():
        require(sha(source / item["latex_file"]) == sha(ROOT / item["file"]), item["file"])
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
            if n == "S8" and row[:2] == ["d=11 FE", "lag2_shared"]:
                require((expected[1], actual[1]) == (960, 640), "Review S8 fixed-full median")
                expected, actual = expected[:1] + expected[2:], actual[:1] + actual[2:]
            if n == "S14" and row[0] == "Configuration mean":
                require((expected[2], actual[2]) == (0.091, 0.090), "Review S14 mean contrast")
                expected, actual = expected[:2] + expected[3:], actual[:2] + actual[3:]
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
        for line, row in zip(printed[2:14], rows, strict=True):
            require(numbers(" ".join(line[3:5] + line[-1:])) == numbers(" ".join(row[2:4] + row[-1:])),
                    f"S15 {row[1]}")
            if "<" in line[5]:
                require(float(row[4]) < 1e-4, f"S15 {row[1]}")
            else:
                p = re.search(r"\d+\.(\d+)", line[5])
                require(p is not None and round(float(row[4]), len(p[1])) == float(p[0]), f"S15 p {row[1]}")


def validate_rows(data: dict) -> None:
    dois = set(re.findall(r"10\.5281/zenodo\.\d+", read(DOC / "tables/table_1.tex")))
    related = json.loads(read(ROOT / ".zenodo.json"))["related_identifiers"]
    require(len(dois) == 6 and dois == {r["identifier"] for r in related if r["relation"] == "isDerivedFrom"},
            "Table 1 hardware archive DOIs")
    exports = build_all_tables(ROOT / "results")
    require(list(exports) == [f"S{i}" for i in range(1, 16)], "Analysis table IDs")
    for key, file in data["tables"].items():
        n = data["labels"][key]["number"]
        if n == "1":
            continue
        _, label, _, rows = exports[n]
        require(label == key, f"Wrong label {label} for {n}")
        lines = [s.strip() for s in read(ROOT / file).splitlines() if " & " in s]
        compare_numeric(n, rows, lines)
        if n == "S2":
            expected = [s.rstrip(" \\").split(" & ") for s in lines if re.match(r"[RZ]\d+ & ", s)]
            require(len(rows) == 16 and expected == rows, "Table S2 differs from the policy risks")
        if n == "S3":
            def ints(s: str) -> list[str]:
                return re.findall(r"\d+", s.replace("{,}", "").replace(",", ""))
            expected = [ints(" ".join(s.split(" & ")[2:])) for s in lines[1:]]
            require([ints(" ".join(r[2:])) for r in rows] == [expected[i] for i in (0, 1, 3, 2)],
                    "Table S3 sample sizes differ")
        if n == "S5":
            def values(s: str) -> list[str]:
                return re.findall(r"[+-]?\d+\.\d+|--", s)
            expected = [values(s.split(" & ", 1)[1]) for s in lines[1:]]
            require(len(rows) == 12 and [values(" ".join(r[1:])) for r in rows] == expected,
                    "Table S5 risks or paired intervals differ")
        if n == "S14":
            require("0.427 & 0.336 & 0.091" in lines[-1] and rows[-1][1:4] == ["0.427", "0.336", "0.090"],
                    "Review the documented S14 rounding difference")


def guide(kind: str, number: str) -> str:
    tag = "| **" + kind + " " + number + "**"
    line = next(s for s in read(ROOT / "REPRODUCIBILITY.md").splitlines() if s.startswith(tag))
    links = []
    for path in re.findall(r"(?:experiments|results)/[\w.-]+", line):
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
        "[Zenodo preprint](https://doi.org/10.5281/zenodo.25506464) · "
        f"[Manuscript PDF]({PDF.name}) · [LaTeX revision {commit[:7]}]({LATEX}/tree/{commit}) "
        "· [Replication guide](../REPRODUCIBILITY.md) · [File digests](paper.json)",
        "",
        "Run `python scripts/check_paper.py` in the repository root. Add `--latex PATH` for a "
        "comparison with the pinned source and its committed PDF. A new local TeX build can have different PDF metadata.",
        "",
        "## Figures",
        "",
        "The [figure guide](../figures/README.md) lists captions and source filenames. The PDFs are the original artwork. Use [main](../scripts/make_main_figures.py) "
        "or [supplementary](../scripts/make_supplementary_figures.py) with `--figures NUMBER` as printed. "
        "Replots go to `figures_reproduced/` and can differ in typography and layout. "
        "Figure 1 recomputes the [rational witness](../src/renewal_qec/exact.py) directly. "
        "Figure 3 uses the distance CSV for a–b, experiment 04 for c–d and experiment 05 for e–h. "
        "S11 uses two crops of one source file on successive pages.",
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
        "The linked TeX blocks preserve the manuscript rows, captions and labels with normalized whitespace. "
        "They use the manuscript preamble. The [analysis script](../scripts/make_supplementary_tables.py) "
        "calculates separate summaries from archived data. Run it with `--tables S2 --out-dir tables --latex` "
        "or omit `--tables S2` to generate all 15. Only the numerical comparisons named below are automated.",
        "", "Table | Page | Results and scripts | Scope", "---|---|---|---",
    ]
    for i, (key, file) in enumerate(data["tables"].items()):
        n = labels[key]["number"]
        require(n == ("1" if not i else f"S{i}"), f"Review order of {key}")
        out.append(f"[{n}](../{file}) | {page(key)} | {guide('Table', n)} | {NOTES[i]}")
    out += [
        "", "### Table S8 fixed-full cost", "",
        "For d=11, lag2_shared, the paper reports 960 rounds in the FF column. "
        "The [experiment 11 archive](../results/adaptive_surface_code.json) gives a median of 640 for "
        "`fixed_full` and 960 for `fixed_full_param_stop`. These are different stopping rules. "
        "The export consistently uses `fixed_full`. The DO median is 640 rounds in both sources. "
        "There is no median cost saving versus FF in this row using the archived results.",
        "", "### Table S14 precision", "",
        "At the 10% budget, subtracting the displayed IBM configuration means gives 0.427 − 0.336 = 0.091 "
        "percentage points. The difference using full precision is 0.09030493586446815 pp, which rounds to 0.090. "
        "The printed note specifies unrounded inputs. The reference table preserves the printed value and "
        "the analysis export uses full precision. The sign and the individual intervals are unaffected.",
        "", "## Mathematical results", "",
        "The [Lean coverage map](../lean/MANUSCRIPT.md) lists all contributing declarations, hypotheses "
        "and limits of each proof. Below, the first declaration is an entry point. The Lean proofs address "
        "the statements specified in that map. The [proof of Theorem 3](../lean/INTERVAL.md) covers both directions "
        "of the interval cutoff and the [uniform rate in G.2](../lean/RenewalQEC/RateTheorem.lean). "
        "The [G.1–G.5 reproduction guide](../experiments/transition/README.md) separates written proofs, "
        "computer-assisted bounds and exact finite checks.",
        "",
        "Use source labels for stable references. The former distance supplement F is now B. "
        "Distance.S9, S5, S10, S11 and S12 correspond respectively to Theorem S5, Proposition S2 "
        "and Theorems S6–S8. Earlier supplements B–E are now C–F. The former Theorems S5–S8 "
        "are now S9–S12 and former Propositions S2–S4 are now S3–S5. Some Lean names and historical "
        "comments retain the earlier numbering.",
        "", "Statement | Page | TeX label | Lean entry under RenewalQEC", "---|---|---|---",
    ]
    index = read(ROOT / "lean/MANUSCRIPT.md")
    rows = re.findall(r"^\| ((?:thm|prop|cor|lem):\S+) \| (Theorem|Proposition|Corollary|Lemma) (S?\d+) \| (\S+)", index, re.M)
    require({r[0] for r in rows} == {k for k in labels if k.split(':')[0] in ('thm','prop','lem','cor')},
            "Lean coverage does not match the compiled results")
    for key, kind, n, entry in rows:
        require(labels[key]["number"] == n, f"Number mismatch for {key}")
        out.append(f"{kind} {n} | {page(key)} | `{key}` | `{entry}`")
    out += ["", "## Equations", "", "Equation | Page | TeX label", "---|---|---"]
    for key, item in labels.items():
        if key.startswith("eq:"):
            require(key in index, key)
            out.append(f"{item['number']} | {page(key)} | `{key}`")
    return "\n".join(out) + "\n"


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--latex", type=Path)
    p.add_argument("--refresh", metavar="LATEX_COMMIT")
    p.add_argument("--embedded", action="store_true", help="Compare PDF graphics streams using pypdf")
    args = p.parse_args()
    cmd = [sys.executable, str(ROOT / "lean/scripts/check_manuscript.py")]
    if args.latex:
        cmd.append(str(args.latex))
    subprocess.run(cmd, check=True)
    if args.refresh and not args.latex:
        p.error("--refresh requires --latex pointing to the compiled tree")
    data = refresh(args.latex, args.refresh) if args.refresh else json.loads(read(PIN))
    require(len(data["figures"]) == 19 and len(data["tables"]) == 16, "Float inventory")
    require(sum(k.startswith("eq:") for k in data["labels"]) == 55, "Equation count")
    for path, expected in data["sha256"].items():
        require(sha(ROOT / path) == expected, f"Changed file {path}")
    if args.latex:
        check_source(args.latex, data)
    check_figures(data)
    if args.embedded:
        check_embedded(data)
    validate_rows(data)
    index = DOC / "INDEX.md"
    content = render(data)
    gallery = ROOT / "figures/README.md"
    if args.refresh:
        gallery.write_text(figure_guide(data), encoding="utf-8", newline="\n")
        PIN.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
        index.write_text(content, encoding="utf-8", newline="\n")
    require(read(gallery) == figure_guide(data), "Review the changed figure guide")
    require(read(index) == content, "Review the changed index")
    print("Checked 19 figures, 16 table extracts, 33 result files and the Lean index.")
    print("Table checks passed with the documented S8 and S14 differences.")


if __name__ == "__main__":
    main()
