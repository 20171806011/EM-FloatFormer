"""Read-only replay of the blind-test package. Private working files live under a temporary path."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOP = "CoinAll"


def check(ok, what):
    if not ok:
        raise RuntimeError(what)


def status(line):
    print(line, file=sys.stderr, flush=True)


def run(cmd, *, cwd=ROOT, env=None):
    r = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = r.stdout.decode("utf-8")
    check(r.returncode == 0, f"{cmd!r} failed with exit {r.returncode}\n{out}")
    return out


def digest_manifest():
    entries = {}
    for row in (ROOT / "SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ", 1)
        path = ROOT / name
        check(path.is_file() and path.resolve().is_relative_to(ROOT), f"missing or outside package: {name}")
        check(hashlib.sha256(path.read_bytes()).hexdigest() == sha, f"hash mismatch: {name}")
        check(name not in entries, f"duplicate: {name}")
        entries[name] = sha
    expected = {str(p.relative_to(ROOT)) for p in ROOT.rglob("*") if p.is_file()
                and p.name != "SHA256SUMS" and "__pycache__" not in p.parts}
    check(set(entries) == expected, f"manifest coverage mismatch: {expected.symmetric_difference(entries)}")
    status(f"SHA256SUMS matched {len(entries)} files")


def freeze():
    expected = "1a99338ccc354edaec7eda0174ee0e977ed13b62bf2c49b61860a85a45bd4d40"
    actual = hashlib.sha256((ROOT / "PREDICTION.md").read_bytes()).hexdigest()
    check(actual == expected, "the frozen prediction changed")
    check((ROOT / "records/freeze.sha256").read_text() == expected + "  PREDICTION.md\n",
          "the prediction checksum changed")


def lean_sources():
    modules = {}
    seen = set()

    def visit(mod):
        if mod in modules:
            return
        check(mod not in seen, f"import cycle at {mod}")
        seen.add(mod)
        src = (ROOT / (mod + ".lean")).read_text()
        for dep in re.findall(r"^import (Coin\w+)$", src, re.M):
            visit(dep)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src),
              f"forbidden escape in {mod}")
        names = re.findall(r"^theorem (\w+)", src, re.M)
        prints = re.findall(r"^#print axioms Needle\.(\w+)$", src, re.M)
        check(names == prints, f"axiom coverage mismatch in {mod}")
        modules[mod] = names

    visit(TOP)
    check(set(modules) == {p.stem for p in ROOT.glob("*.lean")}, "orphan Lean files")
    names = [name for group in modules.values() for name in group]
    check(len(set(names)) == len(names), "duplicate theorem names")
    return modules


def verify_axioms(mod, names, output):
    lines = output.splitlines()
    check(len(lines) == len(names), f"unexpected Lean output in {mod}\n{output}")
    for name, line in zip(names, lines):
        lead = f"'Needle.{name}' "
        check(line.startswith(lead), line)
        report = line[len(lead):]
        if report == "does not depend on any axioms":
            continue
        hit = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", report)
        check(hit and set(hit[1].split(", ")) <= AXIOMS, line)


def lean():
    modules = lean_sources()
    log = []
    version = run(["lean", "--version"])
    check("version 4.36.0," in version, f"wrong Lean version: {version}")
    log.append(version)
    with tempfile.TemporaryDirectory(prefix="coin-replay-") as tmp:
        work = Path(tmp)
        env = dict(os.environ)
        deps = [str(Path(d).resolve()) for d in env.get("LEAN_PATH", "").split(os.pathsep) if d]
        env["LEAN_PATH"] = os.pathsep.join([str(work), *deps])

        def checked(*cmd):
            line = "+ " + " ".join(cmd)
            status(line)
            out = run(cmd, cwd=work, env=env)
            log.extend([line + "\n", out, "exit 0\n"])
            return out

        for mod, names in modules.items():
            src = mod + ".lean"
            shutil.copyfile(ROOT / src, work / src)
            out = checked("lean", "-j2", "--trust=0", "-DwarningAsError=true",
                          "-o", mod + ".olean", src)
            check((work / (mod + ".olean")).is_file(), f"no output for {mod}")
            verify_axioms(mod, names, out)
            reply = checked("leanchecker", "-v", mod)
            check(f"replaying {mod}" in reply, "replay not confirmed")
        reply = checked("leanchecker", "--fresh", "-v", TOP)
        check(f"replaying {TOP} with --fresh" in reply, "fresh replay not confirmed")
    total = sum(map(len, modules.values()))
    log.append(f"Checked {total} named theorems in {len(modules)} modules, including the aggregate.\n")
    status(log[-1].strip())
    return "".join(log)


def compare(name, out):
    check((ROOT / "records" / name).read_bytes() == out.encode(), f"record mismatch: {name}")
    status(f"records/{name} reproduced byte for byte")


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--cpu", action="store_true", help="check hashes and rational experiments")
    group.add_argument("--lean", action="store_true", help="check hashes, trust-zero builds and replay")
    group.add_argument("--emit-lean", action="store_true", help="write fresh raw compilation log to stdout")
    opt = parser.parse_args()
    freeze()
    if opt.emit_lean:
        sys.stdout.write(lean())
        return
    digest_manifest()
    if not opt.lean:
        for script, record in (("constructions.py", "constructions.json"),
                               ("oracle.py", "oracle.json"),
                               ("symmetry.py", "symmetry.json"),
                               ("learning.py", "learning.json"),
                               ("audit.py", "audit.txt")):
            compare(record, run([sys.executable, "-B", script]))
        compare("trace.txt", run([sys.executable, "-B", "trace.py", "5",
                                  "11101", "11110", "11010", "11100"]))
        compare("blocks.txt", run([sys.executable, "-B", "trace.py", "21",
                                   "000001111111100000000"]))
    if not opt.cpu:
        compare("lean.txt", lean())
    status("Verification passed.")


if __name__ == "__main__":
    main()
