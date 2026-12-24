#!/usr/bin/env python3
"""Run the structural Lean screen on named public and private statements."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_axioms import ROOT, locations


def main() -> None:
    public = locations()
    private = locations(private=True)
    print(f"Checking {len(public)} public and {len(private)} private statements.", flush=True)
    with TemporaryDirectory() as folder:
        names = Path(folder) / "names.txt"
        names.write_text("\n".join(sorted(public.keys() | private.keys())), encoding="utf-8")
        subprocess.run(
            ["lake", "env", "lean", "scripts/StatementChecks.lean"],
            cwd=ROOT, check=True, env={**os.environ, "QEC_STATEMENTS": str(names)},
        )


if __name__ == "__main__":
    main()
