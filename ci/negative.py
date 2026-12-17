#!/usr/bin/env python3
"""Check that each deliberately invalid certificate or bound is independently refused."""
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
import re

formal = Path(__file__).resolve().parents[1] / "formal"
test = (formal/"Audit.lean").read_text()
a, b = test.split("example ")[1:]
cases = [
    ("next-order", "import Extra\nexample " + a.replace("192", "193")),
    ("beyond-fourteen", "import Extra\nexample " + b.replace("14", "15")),
    ("repeat-block", """import Extra
open Sauer.Fourteen
example : valid [63, 63] = true := by decide
"""),
    ("collision-at-five", """import Extra
open Sauer.Fourteen
example : valid [63, 126] = true := by decide
"""),
]
with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    for name, src in cases:
        file.write_text(src)
        p = sp.run(["lake", "env", "lean", str(file.relative_to(formal))],
                   cwd=formal, text=True, capture_output=True)
        detail = p.stdout + p.stderr
        if not (p.returncode != 0 and "error" in detail and "decide" in detail
                and re.search("false|isFalse", detail, re.I)):
            raise RuntimeError(f"Unexpected result for {name}:\n{detail}")
        print(f"Rejected {name} as expected.", flush=True)
