"""Read-only replay of the certificate bundle. Private working files live under a temporary path."""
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
TOP = "CarryAll"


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


def lean_sources():
    modules = {}
    seen = set()

    def visit(mod):
        if mod in modules:
            return
        check(mod not in seen, f"import cycle at {mod}")
        seen.add(mod)
        src = (ROOT / (mod + ".lean")).read_text()
        for dep in re.findall(r"^import (Carry\w+)$", src, re.M):
            visit(dep)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src),
              f"forbidden escape in {mod}")
        names = re.findall(r"^theorem (\w+)", src, re.M)
        prints = re.findall(r"^#print axioms Carry\.(\w+)$", src, re.M)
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
        lead = f"'Carry.{name}' "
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
    with tempfile.TemporaryDirectory(prefix="carry-replay-") as tmp:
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


def audits():
    # Independent checks read the archived JSON. Recompute those files
    # byte for byte before entering this function in a full run.
    programs = ("spotcheck.py", "crosscheck.py", "audit_frontier.py",
                "audit_suffix.py", "audit_margin.py", "audit_market.py", "audit_probes.py")
    return "".join(run([sys.executable, "-B", name]) for name in programs)


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--cpu", action="store_true", help="check hashes and rational tests only")
    group.add_argument("--lean", action="store_true", help="check hashes and Lean only")
    group.add_argument("--emit-lean", action="store_true",
                       help="compile and replay, printing a new log without comparing archived files")
    group.add_argument("--emit-cpu", action="store_true",
                       help="run the exact tests, printing a new record without comparing archived files")
    group.add_argument("--emit-frontier", action="store_true",
                       help="print the ordered frontier checks without comparison")
    group.add_argument("--emit-suffix", action="store_true",
                       help="print the finite- and integer-suffix checks without comparison")
    group.add_argument("--emit-margin", action="store_true",
                       help="print the contextual tolerance checks without comparison")
    group.add_argument("--emit-market", action="store_true",
                       help="print the physical matching and sensitivity checks without comparison")
    group.add_argument("--emit-probes", action="store_true",
                       help="print the source-independent probe checks without comparison")
    group.add_argument("--emit-audits", action="store_true",
                       help="run only the independent checks against the existing records")
    opt = parser.parse_args()
    check(__debug__, "Use ordinary Python without -O")
    if opt.emit_lean:
        sys.stdout.write(lean())
        return
    if opt.emit_cpu:
        sys.stdout.write(run([sys.executable, "-B", "check.py"]))
        return
    if opt.emit_frontier:
        sys.stdout.write(run([sys.executable, "-B", "check_frontier.py"]))
        return
    if opt.emit_suffix:
        sys.stdout.write(run([sys.executable, "-B", "check_suffix.py"]))
        return
    if opt.emit_margin:
        sys.stdout.write(run([sys.executable, "-B", "check_margin.py"]))
        return
    if opt.emit_market:
        sys.stdout.write(run([sys.executable, "-B", "check_market.py"]))
        return
    if opt.emit_probes:
        sys.stdout.write(run([sys.executable, "-B", "check_probes.py"]))
        return
    if opt.emit_audits:
        sys.stdout.write(audits())
        return
    digest_manifest()
    if not opt.lean:
        compare("exact.json", run([sys.executable, "-B", "check.py"]))
        compare("frontier.json", run([sys.executable, "-B", "check_frontier.py"]))
        compare("suffix.json", run([sys.executable, "-B", "check_suffix.py"]))
        compare("margin.json", run([sys.executable, "-B", "check_margin.py"]))
        compare("market.json", run([sys.executable, "-B", "check_market.py"]))
        compare("probes.json", run([sys.executable, "-B", "check_probes.py"]))
        output = audits()
        status(output.strip())
        compare("audits.txt", output)
    if not opt.cpu:
        compare("lean.txt", lean())
    status("Verification passed.")


if __name__ == "__main__":
    main()
