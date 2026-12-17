"""Rebuild the routing file with the standard library and audit every public theorem."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
SOURCE = "SharedRouting.lean"
PREFIX = "EMFloatFormer.Stage9A."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(executable, *args):
    proc = subprocess.run(
        [executable, *args], cwd=HERE, capture_output=True, encoding="utf-8",
        errors="replace", timeout=240, check=False,
    )
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)
    return (proc.stdout + proc.stderr).strip()


def audit(executable):
    code = (HERE / SOURCE).read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code):
        raise ValueError("Proof source contains a prohibited declaration or tactic")
    names = set(re.findall(r"^theorem (\w+)", code, re.M))
    printed = re.findall(r"^#print axioms (\w+)", code, re.M)
    if names != set(printed) or len(printed) != len(names) or not names:
        raise ValueError("Public theorem and requested audit inventories differ")
    build_arguments = ["-j1", "-DwarningAsError=true", SOURCE]
    raw = run(executable, *build_arguments)
    reports = {}
    for name, terms in re.findall(
        r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", raw, re.S
    ):
        reports[name] = sorted(term.strip() for term in terms.split(",") if term.strip())
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms", raw):
        reports[name] = []
    if set(reports) != {PREFIX + name for name in names}:
        raise ValueError(f"Incomplete kernel axiom inventory:\n{raw}")
    if any(set(terms) - ALLOWED for terms in reports.values()):
        raise ValueError(f"Unexpected axiom:\n{raw}")
    version = re.search(r"Lean \(version ([^, )]+)", run(executable, "--version"))
    if not version:
        raise ValueError("Unable to parse Lean version")
    return {
        "lean_version": version.group(1),
        "build_arguments": build_arguments,
        "public_theorems": dict(sorted(reports.items())),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    output = json.dumps(audit(args.lean), indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_bytes(output.encode("utf-8"))
    else:
        print(output, end="")
