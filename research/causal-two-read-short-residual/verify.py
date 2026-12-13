"""Replay the finite certificates and the two new Lean modules offline."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REC = ROOT / "records"
NAMES = {"ShortSign": 17, "ShortBox": 13}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LOCK = "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"

def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def invoke(args, cwd, env=None):
    job = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if job.returncode:
        sys.stderr.buffer.write(job.stdout)
        raise SystemExit(job.returncode)
    return job.stdout

def inventory():
    files = {}
    for row in (ROOT / "SHA256SUMS").read_text().splitlines():
        h, sep, name = row.partition("  ")
        require(sep and name and name not in files and re.fullmatch("[0-9a-f]{64}", h), "manifest")
        files[name] = h
    paths = list(ROOT.rglob("*"))
    require(not any(p.is_symlink() for p in paths), "symlink")
    got = {p.relative_to(ROOT).as_posix() for p in paths if p.is_file()}
    require(got == set(files) | {"SHA256SUMS"}, "file set")
    for name, h in files.items():
        require(digest(ROOT / name) == h, name)
    print("inventory OK", len(files), digest(ROOT / "SHA256SUMS"), flush=True)

def source_check():
    for name, count in NAMES.items():
        src = (ROOT / (name + ".lean")).read_text()
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide)\b", src), name)
        thms = re.findall(r"^theorem (\w+)", src, re.M)
        require(len(thms) == len(set(thms)) == count, name + " theorem count")
        printed = re.findall(r"^#print axioms " + name + r"\.(\w+)$", src, re.M)
        require(thms == printed, name + " axiom requests")
        lines = (REC / (name + ".axioms.txt")).read_text().splitlines()
        require(len(lines) == count, name + " receipts")
        for thm, line in zip(printed, lines):
            prefix = "'" + name + "." + thm + "' depends on axioms: ["
            require(line.startswith(prefix) and line.endswith("]"), line)
            require(set(line[len(prefix):-1].split(", ")) <= ALLOWED, line)
        require((REC / (name + ".checker.txt")).read_bytes() == ("replaying " + name + "\n").encode(), name)

def cpu():
    raw = invoke([sys.executable, "-I", "-B", "exact.py"], ROOT)
    require(raw == (REC / "exact.json").read_bytes(), "rational replay")
    obj = json.loads(raw)
    numbers = [obj[k] for k in ("distinct_submatrices", "certificate_count", "equations", "omitted_rows")]
    require(numbers == [8771, 55, 526, 24], "case counts")
    print("CPU OK: 8771 forward minors + 3 order checks each, 55 boxes, 526 rows, 24 exclusions", flush=True)

def check_lean():
    require("M2_TOOLS" in os.environ, "M2_TOOLS not set")
    tools = Path(os.environ["M2_TOOLS"]).resolve()
    ml = tools / "mathlib4"
    require(digest(ml / "lake-manifest.json") == LOCK, "mathlib manifest")
    for line in (REC / "imports.sha256").read_text().splitlines():
        h, path = line.split("  ", 1)
        require(digest(ml / path) == h, path)
    bindir = tools / "lean-4.36.0-linux/bin"
    deps = [str(x) for x in sorted(ml.glob(".lake/packages/*/.lake/build/lib/lean"))]
    deps += [str(ml / ".lake/build/lib/lean")]
    with tempfile.TemporaryDirectory(prefix="short-prefix-") as td:
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   PATH=str(bindir) + os.pathsep + os.environ["PATH"])
        version = invoke([bindir / "lean", "--version"], td, env)
        require(b"version 4.36.0," in version and b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Lean version")
        print(version.decode().strip(), flush=True)
        for name, count in NAMES.items():
            env["LEAN_PATH"] = os.pathsep.join([td] + (deps if name == "ShortBox" else []))
            src = name + ".lean"
            shutil.copyfile(ROOT / src, Path(td) / src)
            report = invoke([bindir / "lean", "-j1", "-t0", "-DwarningAsError=true", "-o", name+".olean", src], td, env)
            checker = invoke([bindir / "leanchecker", "-v", name], td, env)
            for suffix, data in [(".axioms.txt", report), (".checker.txt", checker)]:
                path = REC / (name + suffix)
                require(path.read_bytes() == data, name + suffix)
            print(name, count, "fresh declarations, checker OK", flush=True)

if __name__ == "__main__":
    require(sys.version_info >= (3, 10), "Python 3.10+")
    require(sys.argv[1:] in ([], ["--cpu"]), "python3 -B verify.py [--cpu]")
    inventory()
    source_check()
    cpu()
    if len(sys.argv) == 1:
        check_lean()
