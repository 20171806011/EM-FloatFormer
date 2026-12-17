#!/usr/bin/env python3
"""Build M9 in isolation, inspect kernel dependencies, replay and check the examples."""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|native_decide|implemented_by|axiom)\b")


def sources():
    """Order every local source by its actual local imports."""
    pending = {}
    files = {p.stem: p for p in sorted(ROOT.glob("*.lean"))}
    for name, path in files.items():
        src = path.read_text(encoding="utf-8")
        if src.startswith("\ufeff") or FORBIDDEN.search(src):
            raise ValueError(f"Forbidden proof token or BOM in {path.name}")
        imports = re.findall(r"^(?:public\s+)?import\s+([\w.]+)", src, re.M)
        pending[name] = set(imports) & files.keys()
    done = []
    while pending:
        ready = sorted(name for name, deps in pending.items() if deps.issubset(done))
        if not ready:
            raise ValueError(f"Cyclic module imports: {pending}")
        done.extend(ready)
        for name in ready:
            del pending[name]
    return done


def audit(path, output):
    scopes, public, requested = [], set(), []
    for line in path.read_text(encoding="utf-8").splitlines():
        if m := re.fullmatch(r"namespace\s+([\w.]+)", line):
            scopes.append(m[1])
        elif m := re.fullmatch(r"(?:(?:public|noncomputable)\s+)*section(?:\s+([\w.]+))?", line):
            scopes.append("")
        elif re.fullmatch(r"end(?:\s+[\w.]+)?", line):
            scopes.pop()
        elif m := re.match(r"^(?:protected\s+)?(?:theorem|lemma)\s+([\w.]+)", line):
            public.add(".".join(filter(None, [*scopes, m[1]])))
        elif m := re.fullmatch(r"#print axioms\s+([\w.]+)", line):
            requested.append(".".join(filter(None, [*scopes, m[1]])))
    entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: "
                         r"\[([^\]]*)\])$", output, re.M)
    if len(entries) != len(requested):
        raise ValueError(f"{path.name}: expected {len(requested)} audits, got {len(entries)}")
    for expected, (name, axioms) in zip(requested, entries):
        used = set(axioms.split(", ")) if axioms else set()
        if not (expected == name or name.endswith("." + expected)) or used - TRUSTED:
            raise ValueError(f"{path.name}: unexpected kernel dependencies: {name}, {used}")
    audited = {name for name, _ in entries}
    if not public.issubset(audited):
        raise ValueError(f"{path.name}: missing audits for {sorted(public-audited)}")
    return len(public)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="replace LEAN_CHECK.txt on success")
    args = parser.parse_args()
    env = os.environ.copy()
    bindir = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    messages = []

    def log(message):
        print(message, flush=True)
        messages.append(message)

    def run(args, display):
        log("$ " + display)
        result = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8")
        output = result.stdout.rstrip()
        if output:
            log(output)
        result.check_returncode()
        return output

    lean, checker = bindir / "lean", bindir / "leanchecker"
    version = run([lean, "--version"], "lean --version")
    if "version 4.36.0," not in version:
        raise RuntimeError("M9 requires Lean 4.36.0.")
    revision = run(["git", "-C", Path.home() / "mathlib_v436", "rev-parse", "HEAD"],
                   "git -C ~/mathlib_v436 rev-parse HEAD")
    if revision != MATHLIB_COMMIT:
        raise ValueError("The Mathlib checkout differs from the pinned v4.36.0 revision.")
    modules = sources()
    with tempfile.TemporaryDirectory(prefix="m9_olean_") as temp:
        build = Path(temp)
        env["LEAN_PATH"] = str(build) + os.pathsep + env["MATHLIB_LP"]
        log("LEAN_PATH=$BUILD:$MATHLIB_LP (precompiled dependencies)")
        audited = {}
        failures = []
        for mod in modules:
            args_lean = ["-j1", "-DwarningAsError=true", "-o",
                         str(build / (mod + ".olean")), mod + ".lean"]
            try:
                output = run([lean, *args_lean],
                             f"lean -j1 -DwarningAsError=true -o $BUILD/{mod}.olean {mod}.lean")
                audited[mod] = audit(ROOT / (mod + ".lean"), output)
            except (subprocess.CalledProcessError, ValueError) as failure:
                failures.append(mod)
                log(f"{mod}: {failure}")
        if failures:
            raise RuntimeError(f"Compilation or axiom audit failed: {', '.join(failures)}")
        for mod in modules:
            run([checker, "-v", mod], "leanchecker -v " + mod)
    log(f"Compiled and replayed {len(modules)} modules; audited {sum(audited.values())} public theorems/lemmas.")
    run([sys.executable, "-B", "verify.py", "--check", "verification.json"],
        "python -B verify.py --check verification.json")
    results_path = ROOT / "verification.json"
    results = json.loads(results_path.read_text(encoding="utf-8"))
    formal = dict(lean="4.36.0", mathlib="v4.36.0", mathlib_commit=revision, warning_as_error=True,
                  replayed_modules=modules, audited_public_declarations=audited,
                  permitted_axioms=sorted(TRUSTED))
    if args.record:
        run_url = f"{env['GITHUB_SERVER_URL']}/{env['GITHUB_REPOSITORY']}/actions/runs/{env['GITHUB_RUN_ID']}"
        log(f"GitHub Actions: {run_url} (attempt {env['GITHUB_RUN_ATTEMPT']}, ubuntu-24.04)")
        log(f"Verified checkout: {env['GITHUB_SHA']}")
        results["cloud_run"] = dict(url=run_url, attempt=int(env["GITHUB_RUN_ATTEMPT"]),
                                    commit=env["GITHUB_SHA"], runner="ubuntu-24.04")
        results["formal_verification"] = formal
        results_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n",
                                encoding="utf-8", newline="\n")
        (ROOT / "LEAN_CHECK.txt").write_text("\n".join(messages) + "\n", encoding="utf-8",
                                             newline="\n")
    elif results.get("formal_verification") != formal:
        raise ValueError("The archived module replay or theorem counts differ from this run.")


if __name__ == "__main__":
    main()
