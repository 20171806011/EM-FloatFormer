"""Build local Lean modules, inspect their axioms and replay them with leanchecker."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(command, env):
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode:
        print(result.stdout, flush=True)
        raise RuntimeError(f"{command[0]} exited with {result.returncode}")
    return result.stdout


def audit(module, source, output):
    declarations = re.findall(r"^(?:private |protected )?(?:theorem|lemma) ([\w']+)",
                              source, re.M)
    requested = re.findall(r"^#print axioms (?:[\w']+\.)*([\w']+)\s*$", source, re.M)
    if sorted(declarations) != sorted(requested):
        raise SystemExit(f"{module} has unmatched declarations and #print axioms commands")
    reported = []
    for line in re.sub(r",\s*\n\s*", ", ", output).splitlines():
        match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[(.*?)\])", line)
        if not match:
            raise SystemExit(f"{module}: unexpected output: {line}")
        reported.append(match[1].rsplit(".", 1)[-1])
        axioms = set(match[2].split(", ")) if match[2] else set()
        if axioms - ALLOWED:
            raise SystemExit(f"{module}: unexpected axioms {axioms - ALLOWED}")
    if sorted(reported) != sorted(requested):
        raise SystemExit(f"{module}: incomplete axiom output")
    return len(reported)


def source_order():
    sources = {p.stem: p.read_text(encoding="utf-8") for p in sorted(ROOT.glob("*.lean"))}
    dependencies = {m: set(re.findall(r"^(?:public )?import (\w+)\s*$", src, re.M)) & sources.keys()
                    for m, src in sources.items()}
    ordered = []
    while len(ordered) < len(sources):
        ready = [m for m in sources if m not in ordered and dependencies[m] <= set(ordered)]
        if not ready:
            raise SystemExit("Cyclic local imports")
        ordered.extend(ready)
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="refresh tracked evidence after success")
    parser.add_argument("--objects", required=True, type=Path)
    args = parser.parse_args()
    if os.environ.get("GITHUB_ACTIONS") != "true" or sys.platform != "linux":
        parser.error("run this audit in the M5 GitHub Actions workflow on Ubuntu")
    modules = source_order()
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    if sorted(config["lean_lib"][0]["roots"]) != sorted(modules):
        raise SystemExit("Lake roots and discovered local Lean sources differ")
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(pkg for pkg in lock["packages"] if pkg["name"] == "mathlib")
    if mathlib["rev"] != os.environ["MATHLIB_SHA"] or mathlib["inputRev"] != "v4.36.0":
        raise SystemExit("Mathlib checkout and project pin differ")
    objects = args.objects.resolve()
    objects.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    lean, checker = "lean", "leanchecker"
    env["LEAN_PATH"] = str(objects) + os.pathsep + env["MATHLIB_LP"]
    version = run([lean, "--version"], env).strip()
    if "version 4.36.0," not in version:
        raise SystemExit(f"Incorrect Lean version: {version}")
    build = [env["GITHUB_SERVER_URL"] + "/" + env["GITHUB_REPOSITORY"] + "/actions/runs/" +
             env["GITHUB_RUN_ID"], "Commit " + env["GITHUB_SHA"], version,
             "Mathlib " + env["MATHLIB_SHA"], "lean -DwarningAsError=true -o <object> <module>.lean",
             "leanchecker -v <module>"]
    kernel = []
    total = 0
    failures = []
    for module in modules:
        print(f"Building {module}", flush=True)
        source = (ROOT / f"{module}.lean").read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide|implemented_by|sorryAx|axiom)\b", source):
            raise SystemExit(f"{module}: forbidden proof construct")
        try:
            out = run([lean, "-DwarningAsError=true", "-o", str(objects / f"{module}.olean"),
                       f"{module}.lean"], env)
            count = audit(module, source, out)
            replay = run([checker, "-v", module], env)
            if replay.strip() != f"replaying {module}":
                raise RuntimeError(f"unexpected kernel replay output: {replay}")
        except (RuntimeError, SystemExit) as e:
            print(f"{module}: {e}", flush=True)
            failures.append(module)
            continue
        total += count
        kernel.extend((f"=== {module}.lean ===", out.rstrip()))
        print(f"Replayed {module} ({count} axiom reports)", flush=True)
        build.extend((f"=== {module}.lean ({count} axiom reports) ===", replay.rstrip()))
    checks = run([sys.executable, "-B", "check.py"], env)
    data = json.loads(checks)
    if failures:
        raise SystemExit(f"Failed modules: {', '.join(failures)}")
    evidence = ROOT / "evidence"
    if not args.record and data != json.loads((evidence / "checks.json").read_text(encoding="utf-8")):
        raise SystemExit("Independent checks differ from evidence/checks.json")
    build.append(f"Verified {len(modules)} modules and {total} axiom reports. Python checks passed.")
    if args.record:
        for name, content in (("build.txt", "\n".join(build) + "\n"),
                              ("kernel.txt", "\n".join(kernel) + "\n"), ("checks.json", checks)):
            (evidence / name).write_bytes(content.encode("utf-8"))
    print(build[-1])


if __name__ == "__main__":
    main()
