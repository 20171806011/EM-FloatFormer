"""Compile in dependency order, replay each module, and audit the resulting evidence."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|admit|native_decide|implemented_by|sorryAx|axiom|unsafe)\b")
IMPORT = re.compile(r"^(?:public )?import +([\w.]+)", re.M)


def run(args, env, log):
    print("$", *args, flush=True)
    p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(p.stdout, end="", flush=True)
    log.extend(["$ " + " ".join(map(str, args)) + "\n", p.stdout])
    return p


def code_only(source):
    # Lean supports nested block comments; preserve newlines for import discovery.
    depth = 0
    out = []
    for token in re.split(r"(/-|-/|\n|--[^\n]*)", source):
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif token == "\n" or (not depth and not token.startswith("--")):
            out.append(token)
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out)


def verify(record):
    sources = {f.stem: code_only(f.read_text(encoding="utf-8"))
               for f in sorted(ROOT.glob("*.lean"))}
    deps = {m: set(IMPORT.findall(src)).intersection(sources) for m, src in sources.items()}
    env = os.environ.copy()
    log, failed = [], set()
    with TemporaryDirectory(prefix="m6_olean_") as build:
        env["LEAN_PATH"] = os.pathsep.join([build, env["MATHLIB_LP"]])
        version = run(["lean", "--version"], env, log)
        if version.returncode or not version.stdout.startswith("Lean (version 4.36.0,"):
            raise RuntimeError("Expected Lean 4.36.0")
        for m in TopologicalSorter(deps).static_order():
            if BAD.search(sources[m]) or deps[m] & failed:
                print(f"Rejected {m} (source audit or failed dependency)", flush=True)
                failed.add(m)
                continue
            compile_result = run(["lean", "-j", "2", "-DwarningAsError=true", "-o",
                                  str(Path(build) / (m + ".olean")), m + ".lean"], env, log)
            output = compile_result.stdout
            audited = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
            if (compile_result.returncode or "warning:" in output or not re.search(r"depends on axioms|does not depend on any axioms", output)
                    or any(set(re.findall(r"[\w.]+", group)) - ALLOWED for group in audited)):
                failed.add(m)
                continue
            replay = run(["leanchecker", "-v", m], env, log)
            if replay.returncode or f"replaying {m}" not in replay.stdout:
                failed.add(m)
    rendered = "".join(log).replace(build, "<build>")
    if failed:
        (EVIDENCE / "build-diagnostics.txt").write_text(rendered, encoding="utf-8")
        raise RuntimeError(f"Failed modules: {sorted(failed)}")
    enum = []
    for script in sorted(ROOT.glob("check_*.py")):
        if run([sys.executable, "-B", script.name], env, enum).returncode:
            raise RuntimeError(f"Failed finite checks in {script.name}")
    rendered += f"\nPASS. Strict source builds and kernel replays: {len(sources)} modules.\n"
    print(rendered.splitlines()[-1])
    if record:
        for name, data in [("lean-axioms", rendered), ("exhaustive", "".join(enum))]:
            (EVIDENCE / (name + ".txt")).write_text(data, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    verify(parser.parse_args().record)

