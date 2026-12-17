"""Cloud entry point for the Lean kernel and the two independent finite checks."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|implemented_by|sorryAx|axiom)\b")


def execute(args, directory, env):
    print("$", " ".join(args), flush=True)
    run = subprocess.run(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    print(run.stdout, end="", flush=True)
    if run.returncode:
        raise RuntimeError(f"{args[0]} exited {run.returncode}")
    return run.stdout


def sources():
    return {path.stem: path.read_text(encoding="utf-8")
            for path in sorted(SOURCE.glob("*.lean"))}


def imports(body):
    return re.findall(r"^(?:public )?(?:meta )?import\s+([\w.]+)", body, re.M)


def kernel_log(directory, modules, sparse_checks):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), os.environ["MATHLIB_LP"]]))
    version = execute(["lean", "--version"], SOURCE, env).strip()
    if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise RuntimeError(f"Wrong toolchain: {version}")
    lines = [
        f"Actions run: {os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}/attempts/{os.environ['GITHUB_RUN_ATTEMPT']}",
        f"Verified commit: {os.environ['GITHUB_SHA']}",
        f"Mathlib commit: {os.environ['MATHLIB_SHA']}",
        "python3 -B verify.py reproduced results.json",
        "python3 -B verify_degrees.py reproduced degree_results.json",
        "$ python3 -B verify_sparse.py",
        json.dumps(sparse_checks, sort_keys=True),
        "$ lean --version", version,
    ]
    deps = {name: [mod for mod in imports(body) if mod in modules]
            for name, body in modules.items()}
    failed = set()
    for name in TopologicalSorter(deps).static_order():
        if failed.intersection(deps[name]):
            print(f"Skipping {name} because a dependency failed", flush=True)
            failed.add(name)
            continue
        body = modules[name]
        public = re.findall(r"^(?:public )?(?:theorem|lemma) (\w+)", body, re.M)
        audited = re.findall(r"^#print axioms (\w+)$", body, re.M)
        if forbidden := FORBIDDEN.search(body):
            raise ValueError(f"{name} contains forbidden token {forbidden.group()}")
        if not public or sorted(public) != sorted(audited):
            raise ValueError(f"Incomplete axiom audit in {name}")
        try:
            command = ["lean", "-DwarningAsError=true", "-o", str(directory / f"{name}.olean"), f"{name}.lean"]
            out = execute(command, SOURCE, env).strip()
            printed = []
            for line in out.splitlines():
                regular = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
                independent = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
                if regular and set(regular[2].split(", ")) <= ALLOWED:
                    printed.append(regular[1].rsplit(".", 1)[-1])
                elif independent:
                    printed.append(independent[1].rsplit(".", 1)[-1])
                else:
                    raise ValueError(f"Unexpected compiler output: {line}")
            if sorted(printed) != sorted(public):
                raise ValueError(f"Missing axiom output in {name}")
            lines += [f"$ lean -DwarningAsError=true -o <build>/{name}.olean {name}.lean", out]
            replay = execute(["leanchecker", "--verbose", name], SOURCE, env).strip()
            if f"replaying {name}" not in replay.splitlines():
                raise ValueError(f"Missing replay evidence for {name}")
            lines += [f"$ leanchecker --verbose {name}", replay]
        except (ValueError, RuntimeError) as err:
            print(f"::error::{name}: {err}", flush=True)
            failed.add(name)
    if failed:
        raise RuntimeError("Unverified modules: " + ", ".join(sorted(failed)))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-imports", action="store_true")
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    modules = sources()
    if args.mathlib_imports:
        print("\n".join(sorted({imp for body in modules.values() for imp in imports(body)
                                if imp.startswith("Mathlib.")})))
        return
    if os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("RUNNER_OS") != "Linux":
        parser.error("Verification runs in the ubuntu-24.04 GitHub Actions job")
    for script, archive in [("verify.py", "results.json"), ("verify_degrees.py", "degree_results.json")]:
        out = execute([sys.executable, "-B", script], ROOT, os.environ)
        if json.loads(out) != json.loads((ROOT / archive).read_text(encoding="utf-8")):
            raise ValueError(f"Result mismatch in {script}")
        print(f"{script} reproduced {archive}", flush=True)
    sparse_checks = json.loads(execute([sys.executable, "-B", "verify_sparse.py"], ROOT, os.environ))
    with tempfile.TemporaryDirectory(prefix="m3_olean-", dir=os.environ["RUNNER_TEMP"]) as build:
        transcript = kernel_log(Path(build), modules, sparse_checks)
    path = ROOT / "LEAN_CHECK.txt"
    if args.record:
        path.write_text(transcript, encoding="utf-8")
    elif path.read_text(encoding="utf-8").splitlines()[2:] != transcript.splitlines()[2:]:
        raise RuntimeError("Kernel output differs from LEAN_CHECK.txt")


if __name__ == "__main__":
    main()
