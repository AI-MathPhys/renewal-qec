#!/usr/bin/env python3
"""Run the pinned Lean audit and check every reported dependency."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT = Path("Audit/RenewalQECAxiomAudit.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RESULT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def check(output: str) -> int:
    expected = re.findall(
        r"^#print axioms (\S+)", (ROOT / AUDIT).read_text(encoding="utf-8"), re.M
    )
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("Empty audit or duplicate audit entry")
    sources = (ROOT / "RenewalQEC").glob("*.lean")
    for source in sources:
        if not source.stem.startswith(("Distance", "Sequential", "Methods")):
            continue
        # These proofs use nested namespaces. Track
        # named scopes so a theorem in a different namespace cannot cover it.
        scopes: list[str] = []
        for line in source.read_text(encoding="utf-8").splitlines():
            if match := re.fullmatch(r"namespace (\S+)", line):
                scopes.append(match[1])
            elif scopes and line == f"end {scopes[-1]}":
                scopes.pop()
            elif match := re.match(r"theorem (\S+)", line):
                name = ".".join([*scopes, match[1]])
                if name not in expected:
                    raise ValueError(f"Missing audit entry for {source.name} / {name}")
    found = set()
    for line in output.splitlines():
        if not line.strip():
            continue
        match = RESULT.fullmatch(line.strip())
        if not match:
            raise ValueError(f"Unexpected audit output: {line}")
        name, deps = match.groups()
        if name in found:
            raise ValueError(f"Duplicate result for {name}")
        found.add(name)
        unexpected = {s.strip() for s in (deps or "").split(",") if s.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"{name} depends on {sorted(unexpected)}")
    if found != set(expected):
        raise ValueError(f"Audit results differ from ledger: {sorted(found ^ set(expected))}")
    return len(found)


def main() -> int:
    result = subprocess.run(
        ["lake", "env", "lean", str(AUDIT)], cwd=ROOT, encoding="utf-8",
        stdout=subprocess.PIPE, check=False,
    )
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        return result.returncode
    try:
        count = check(result.stdout)
    except ValueError as exc:
        print(exc, file=sys.stderr)
        return 1
    print(f"Axiom check passed ({count} declarations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
