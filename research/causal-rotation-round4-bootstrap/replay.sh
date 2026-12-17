#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B - <<'PY'
import os, subprocess as sp, tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as d:
    if sp.check_output(["python3", "-B", "check.py"]) != Path("EXACT.json").read_bytes():
        raise SystemExit("CPU output mismatch")
    for name in ["Bootstrap"]:
        cmd = ["lean", "--trust=0", "-DwarningAsError=true", "-o",
               str(Path(d)/(name+".olean")), name+".lean"]
        if sp.check_output(cmd) != Path("LEAN.txt").read_bytes():
            raise SystemExit("Lean log mismatch")
        sp.run(["leanchecker", name], check=True,
               env=dict(os.environ, LEAN_PATH=d+":"+os.environ["LEAN_PATH"]))
print("Bootstrap replay passed.")
PY
