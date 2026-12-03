"""Build from source with pinned Lean, then independently enumerate truth panels."""
import argparse
from collections import Counter
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ("Sharp", "Solver", "PivotColumns", "Audit", "Sampling", "TruthDesign", "Estimate",
           "GeneralKAudit", "AdaptiveAudit", "MonotoneLifetime", "PatchedSampling")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
WINDOWS_BIN = Path(r"C:\lean4\elan\toolchains\leanprover--lean4---v4.36.0\bin")
MATHLAB = Path(r"C:\lean4\math_lab\.lake")
PACKAGES = ("aesop", "batteries", "importGraph", "LeanSearchClient", "mathlib",
            "plausible", "proofwidgets", "Qq")


def run(command, env=None):
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8", check=False)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise subprocess.CalledProcessError(result.returncode, command)
    return result.stdout


def audit(module, output):
    source = (ROOT / f"{module}.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|native_decide|implemented_by|sorryAx|axiom)\b", source):
        raise ValueError(f"Disallowed proof construct in {module}")
    theorem_names = re.findall(r"^theorem\s+(\w+)", source, re.MULTILINE)
    printed = [name.split(".")[-1] for name in
               re.findall(r"^#print axioms ([\w.]+)$", source, re.MULTILINE)]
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


@contextmanager
def owned_build(path):
    path = path.resolve()
    path.mkdir(parents=True, exist_ok=False)
    try:
        yield path
    finally:
        # Only the directory exclusively created by this invocation is removed.
        shutil.rmtree(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=str(WINDOWS_BIN / "lean.exe")
                        if WINDOWS_BIN.is_dir() else "lean", help="Lean 4.36.0 executable")
    parser.add_argument("--leanchecker", help="defaults to the sibling of the Lean executable")
    parser.add_argument("--build-dir", type=Path,
                        default=Path(r"C:\lean4\tmp\m8_olean") if os.name == "nt" else None,
                        help="isolated empty directory, removed after verification")
    parser.add_argument("--record", action="store_true", help="regenerate the two saved logs")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Lean executable not found: {args.lean}")
    version = run([lean, "--version"]).strip()
    if not version.startswith("Lean (version 4.36.0,"):
        parser.error(f"Expected Lean 4.36.0, got {version}")
    checker = args.leanchecker or str(Path(lean).with_name("leanchecker" + Path(lean).suffix))
    if shutil.which(checker) is None:
        parser.error(f"Lean checker executable not found: {checker}")
    libraries = os.environ.get("LEAN_PATH", "")
    if not libraries and MATHLAB.is_dir():
        roots = (MATHLAB, *(MATHLAB / "packages" / p / ".lake" for p in PACKAGES))
        libraries = os.pathsep.join(str(root / "build" / "lib" / "lean") for root in roots)
    print(version, flush=True)
    sections = [version + "\n"]
    if set(MODULES) != {p.stem for p in ROOT.glob("*.lean")}:
        raise ValueError("The build list must cover every Lean source")
    if args.build_dir is not None and args.build_dir.exists():
        parser.error(f"Choose an unused build directory: {args.build_dir}")
    scratch = (TemporaryDirectory(prefix="m8-lean-build-") if args.build_dir is None
               else owned_build(args.build_dir))
    with scratch as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (str(build), libraries))),
                   LEAN_NUM_THREADS="2")
        failed = set()
        for module in MODULES:
            source = (ROOT / f"{module}.lean").read_text(encoding="utf-8")
            imports = set(re.findall(r"^import\s+([\w.]+)", source, re.MULTILINE))
            if imports & failed:
                print(f"Skipping {module} after a failed import", flush=True)
                failed.add(module)
                continue
            print(f"Checking {module}", flush=True)
            flags = ["-j", "2", "-DwarningAsError=true", "-o", f"{build}/{module}.olean",
                     f"{module}.lean"]
            try:
                output = run([lean, *flags], env=env)
                audit(module, output)
                replay = run([checker, "-v", module], env=env)
                if replay.strip() != f"replaying {module}":
                    raise ValueError(f"Unexpected replay output: {replay!r}")
            except (subprocess.CalledProcessError, ValueError) as error:
                print(error, file=sys.stderr, flush=True)
                failed.add(module)
                continue
            header = f'$ lean -j 2 -DwarningAsError=true -o "$build/{module}.olean" {module}.lean\n'
            sections.append(header + output + f"$ leanchecker -v {module}\n" + replay)
    checks = run([sys.executable, "-B", "-I", "verify.py"])
    print(checks, end="")
    if failed:
        raise SystemExit("Verification failed in " + ", ".join(sorted(failed)))
    check_log("LEAN_CHECK.txt", "\n".join(sections), args.record)
    check_log("CHECKS.txt", checks, args.record)
    print(f"{len(MODULES)} Lean modules compiled and replayed. All public theorem reports checked.")


if __name__ == "__main__":
    main()
