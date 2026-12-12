#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B - <<'PY'
from pathlib import Path
import os,subprocess,tempfile
assert __debug__
def run(*args, **kw):
    return subprocess.check_output(args,stderr=subprocess.STDOUT,**kw)
def equal(name, data):
    if Path(name).read_bytes() != data:
        raise ValueError("Mismatch: "+name)
with tempfile.TemporaryDirectory() as d:
    exact=run("python3","-B","tracks.py")
    equal("EXACT.json",exact)
    fresh=Path(d,"EXACT.json")
    fresh.write_bytes(exact)
    equal("ORACLE.json",run("python3","-B","oracle.py",str(fresh)))
    print("Independent exact solvers and certificates matched.")
    lean=check=b""
    for name in ["Annuli","Tracks","Signed"]:
        lean+=run("lean","--trust=0","-DwarningAsError=true",
                  "-o",str(Path(d,name+".olean")),name+".lean")
        check+=run("leanchecker",name,cwd=d,
                   env={**os.environ,"LEAN_PATH":d+os.pathsep+os.environ["LEAN_PATH"]})
        check+=(name+": leanchecker returned 0\n").encode()
    assert b"sorryAx" not in lean and lean.count(b"RoundFour.")==40
    equal("LEAN.txt",lean)
    equal("CHECKER.txt",check)
    print("40 axiom reports matched; three leanchecker replays passed.")
PY
