"""Build from source with pinned Lean, then independently enumerate truth panels."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ("Sharp", "Solver", "PivotColumns", "Audit", "Sampling", "TruthDesign", "Estimate")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env=None):
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, check=False)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def audit(module, output):
    source = (ROOT / f"{module}.lean").read_text(encoding="utf-8")
    theorem_names = re.findall(r"^theorem\s+(\w+)", source, re.MULTILINE)
    printed = re.findall(r"^#print axioms (\w+)$", source, re.MULTILINE)
    if Counter(theorem_names) != Counter(printed):
        raise ValueError(f"Incomplete #print axioms directives in {module}")
    seen = []
    for line in output.splitlines():
        match = re.fullmatch(r"'[\w.]+\.(\w+)' (?:does not depend on any axioms"
                             r"|depends on axioms: \[([^\]]+)\])", line)
        if not match:
            raise ValueError(f"Unexpected Lean output in {module}: {line}")
        axioms = set(match[2].split(", ")) if match[2] else set()
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axiom in {line}")
        seen.append(match[1])
    if seen != printed:
        raise ValueError(f"Axiom output in {module} does not cover the declared theorems")


def check_log(name, content, record):
    path = ROOT / name
    if record:
        path.write_text(content, encoding="utf-8")
    elif path.read_text(encoding="utf-8") != content:
        raise ValueError(f"Output differs from {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable (4.19.0)")
    parser.add_argument("--record", action="store_true", help="regenerate the two saved logs")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Lean executable not found: {args.lean}")
    version = run([lean, "--version"]).strip()
    if not version.startswith("Lean (version 4.19.0,"):
        parser.error(f"Expected Lean 4.19.0, got {version}")
    print(version, flush=True)
    sections = []
    with TemporaryDirectory(prefix="m8-lean-build-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for module in MODULES:
            flags = ["-DwarningAsError=true", "-o", f"{build}/{module}.olean", f"{module}.lean"]
            output = run([lean, *flags], env=env)
            audit(module, output)
            header = f'$ lean -DwarningAsError=true -o "$build/{module}.olean" {module}.lean\n'
            sections.append(header + output)
    check_log("LEAN_CHECK.txt", "\n".join(sections), args.record)
    checks = run([sys.executable, "-I", "-B", "verify.py"])
    check_log("CHECKS.txt", checks, args.record)
    print(f"{len(MODULES)} Lean modules passed; all theorem axiom reports checked.")
    print(checks, end="")


if __name__ == "__main__":
    main()
