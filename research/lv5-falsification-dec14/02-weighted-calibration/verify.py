"""Replay the single source in a clean directory. No Mathlib or network."""
from pathlib import Path
from hashlib import sha256
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOCK = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}


def main():
    src = ROOT / "Calibration.lean"
    data = src.read_text(encoding="utf8")
    for name, expected in LOCK.items():
        path = shutil.which(name)
        if not path or sha256(Path(path).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Use Linux Lean 4.36.0 release binaries, not shims: {name}")
        print("sha256", name, expected)
    print("sha256", src.name, sha256(src.read_bytes()).hexdigest())
    names = []
    for line in data.splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        if line.startswith("theorem "):
            names.append(ns + "." + line.split()[1])
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", data):
        raise RuntimeError("Check unsafe declarations")
    print("named_theorems", len(names))
    with tempfile.TemporaryDirectory() as cwd:
        env = {"PATH": os.environ["PATH"], "LEAN_PATH": ".", "LC_ALL": "C.UTF-8"}
        def run(*cmd):
            proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
            print("$", *cmd, "exit", proc.returncode)
            if proc.returncode:
                raise RuntimeError((proc.stdout + proc.stderr)[:2000])
            return proc.stdout.strip()
        print(run("lean", "--version"))
        Path(cwd, src.name).write_bytes(src.read_bytes())
        options = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]
        run(*options, "-o", "Calibration.olean", "Calibration.lean")
        Path(cwd, "Audit.lean").write_text("import Calibration\n" +
            "".join("#print axioms " + n + "\n" for n in names), encoding="utf8")
        report = run(*options, "Audit.lean")
        rows = report.splitlines()
        if len(rows) != len(names):
            raise RuntimeError("incomplete axiom report")
        for n, row in zip(names, rows):
            if not row.startswith("'" + n + "' "):
                raise RuntimeError(row)
            if not row.endswith("does not depend on any axioms"):
                deps = re.fullmatch(r"'.*' depends on axioms: \[([^]]+)\]", row)
                if not deps or not set(deps[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}:
                    raise RuntimeError(row)
        print(report)
        for which in ([], ["--fresh"]):
            run("leanchecker", *which, "-v", "Calibration")
    print("PASS: source compiled at trust=0, axioms, normal and fresh module replay")


if __name__ == "__main__":
    main()
