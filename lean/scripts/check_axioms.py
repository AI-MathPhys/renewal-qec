#!/usr/bin/env python3
"""Check the axiom dependencies of every public proof in the library."""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
# SHA-256 of the sorted, newline-separated public names. Changing the proof
# inventory requires reviewing the added or removed declarations.
NAMES_SHA256 = "5622ad0c56989634ac3dc2174ab336e215c0931cb894fda4a2b242567255b588"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RESULT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def locations(*, private: bool = False) -> dict[str, tuple[Path, int]]:
    """Locate public or private proofs, including MathlibExt.

    Project convention: public theorem/lemma headers start on their own
    line, possibly after attributes. The Lean run checks all resolved names.
    """
    from check_lean_placeholders import strip_comments_and_strings

    result = {}
    for path in sorted((ROOT / "RenewalQEC").rglob("*.lean")):
        scopes = []
        source = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for number, line in enumerate(source.splitlines(), 1):
            line = line.strip()
            if match := re.fullmatch(r"namespace (\S+)", line):
                scopes.append(match[1])
            elif scopes and line == f"end {scopes[-1]}":
                scopes.pop()
            elif match := re.match(
                r"(?:@\[.*?\]\s*)*" + (r"private\s+" if private else r"(?:(?:protected|public|nonrec)\s+)*")
                + r"(?:theorem|lemma)\s+(\S+)",
                line,
            ):
                name = ".".join([*scopes, match[1]])
                if private:
                    module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
                    name = f"_private.{module}.0.{name}"
                if name in result:
                    raise ValueError(f"Duplicate proof {name} in {path} and {result[name]}")
                result[name] = (path.relative_to(ROOT), number)
        if scopes:
            raise ValueError(f"Unclosed namespace in {path}: {scopes}")
    return result


def declarations() -> list[str]:
    names = sorted(locations())
    digest = hashlib.sha256("\n".join(names).encode()).hexdigest()
    if digest != NAMES_SHA256:
        raise ValueError(f"Review changed proof inventory ({len(names)} names, SHA-256 {digest})")
    return names


def check(output: str, expected: list[str]) -> int:
    found = set()
    # Lean may wrap the list after a comma for long declaration names.
    output = re.sub(r",\s*\n\s*", ", ", output)
    for line in output.splitlines():
        if not line.strip():
            continue
        match = RESULT.fullmatch(line.strip())
        if not match:
            raise ValueError(f"Unexpected Lean output: {line}")
        name, deps = match.groups()
        if name in found:
            raise ValueError(f"Duplicate result for {name}")
        found.add(name)
        unexpected = {s.strip() for s in (deps or "").split(",") if s.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"{name} depends on {sorted(unexpected)}")
    if found != set(expected):
        raise ValueError(f"Lean output differs from proof inventory: {sorted(found ^ set(expected))}")
    return len(found)


def main() -> int:
    names = declarations()
    source = "import RenewalQEC\n" + "".join(f"#print axioms {name}\n" for name in names)
    # A temporary module also works with Lake launchers that do not forward stdin.
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "CheckAxioms.lean"
        file.write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(file)], cwd=ROOT, encoding="utf-8",
            stdout=subprocess.PIPE, check=False,
        )
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        return result.returncode
    try:
        count = check(result.stdout, names)
    except ValueError as exc:
        print(exc, file=sys.stderr)
        return 1
    print(f"Axiom check passed ({count} declarations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
