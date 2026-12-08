#!/usr/bin/env python3
"""Compile local proofs from source, audit their printed axioms, replay, and enumerate."""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Decision", "Paths", "Instance", "ZeroMinimal", "Pivotal",
    "Four", "Noise", "Coding", "NoisyExample",
)
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env, label):
    print("$ " + label, flush=True)
    result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def audit(source, output):
    namespaces, names, requested = [], [], []
    for line in source.splitlines():
        if m := re.match(r"^namespace ([\w.]+)$", line):
            namespaces.append(m.group(1))
        elif re.fullmatch(r"end [\w.]+", line):
            namespaces.pop()
        elif m := re.match(r"^theorem ([\w.]+)", line):
            names.append(".".join([*namespaces, m.group(1)]))
        elif m := re.match(r"^#print axioms ([\w.]+)$", line):
            requested.append(".".join([*namespaces, m.group(1)]))
    if sorted(names) != sorted(requested):
        raise RuntimeError(f"Theorem/print mismatch: {names}, {requested}")
    entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                         output, re.MULTILINE)
    if len(entries) != len(requested):
        raise RuntimeError("Incomplete axioms output")
    for expected, (qualified_name, axioms) in zip(requested, entries):
        actual = set(axioms.split(", ")) if axioms else set()
        if qualified_name != expected or actual - TRUSTED:
            raise RuntimeError(f"Unexpected audit line for {expected}: {qualified_name}, {actual}")
    return len(names)


def main():
    if set(MODULES) != {p.stem for p in ROOT.glob("*.lean")}:
        raise RuntimeError("Every proof module must be built and audited.")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    env = os.environ.copy()
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]
    version = run(["lean", "--version"], env, "lean --version")
    if "version 4.36.0," not in version:
        raise RuntimeError("This proof bundle pins Lean 4.36.0")
    with tempfile.TemporaryDirectory() as build:
        env["LEAN_PATH"] = build
        print("BUILD is a fresh temporary directory. LEAN_PATH=$BUILD.")
        count = 0
        for mod in MODULES:
            source = mod + ".lean"
            args = ["lean", "--trust=0", "-DwarningAsError=true", "-o", f"{build}/{mod}.olean", source]
            log = run(args, env, f"lean --trust=0 -DwarningAsError=true -o $BUILD/{mod}.olean {source}")
            count += audit((ROOT / source).read_text(encoding="utf-8"), log)
        for mod in MODULES:
            run(["leanchecker", "-v", mod], env, "leanchecker -v " + mod)
    print(f"Kernel compilation, replay, and axiom audit passed for {count} named theorems.")
    run([sys.executable, "-B", "verify.py", "--check", "verification.json"], env,
        "python3 -B verify.py --check verification.json")


if __name__ == "__main__":
    main()
