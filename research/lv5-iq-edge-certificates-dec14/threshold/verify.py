"""Clean Lean 4.36 Linux replay; all files generated in a temporary directory."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
binaries = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}


def check():
    for exe, expected in binaries.items():
        file = shutil.which(exe)
        if not file or hashlib.sha256(Path(file).read_bytes()).hexdigest() != expected:
            raise RuntimeError("Put the actual Linux Lean 4.36.0 binaries on PATH: " + exe)
        print(exe, expected)
    code = (root / "Count.lean").read_bytes()
    if re.search(rb"\b(unsafe|sorry|axiom|admit|native_decide)\b", code):
        raise RuntimeError("unexpected declaration")
    names = ["Count." + m.decode() for m in re.findall(rb"^theorem (\w+)", code, re.M)]
    print("Count.lean", hashlib.sha256(code).hexdigest())
    print("theorems", len(names))
    with tempfile.TemporaryDirectory() as path:
        def run(*command):
            result = subprocess.run(command, cwd=path,
                                    env={"PATH": os.environ["PATH"], "LEAN_PATH": ".",
                                         "LC_ALL": "C.UTF-8"},
                                    capture_output=True, text=True)
            print(*command, "exit", result.returncode)
            if result.returncode != 0:
                raise RuntimeError((result.stdout + result.stderr)[:4096])
            return result.stdout.strip()
        print(run("lean", "--version"))
        opts = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]
        Path(path, "Count.lean").write_bytes(code)
        run(*opts, "-o", "Count.olean", "Count.lean")
        Path(path, "Check.lean").write_text("import Count\n" + "".join(
            "#print axioms " + name + "\n" for name in names), encoding="utf8")
        report = run(*opts, "Check.lean")
        if len(report.splitlines()) != len(names):
            raise RuntimeError("missing axiom report")
        for name, row in zip(names, report.splitlines()):
            if not row.startswith("'" + name + "' "):
                raise RuntimeError(row)
            if row.endswith("does not depend on any axioms"):
                continue
            deps = re.fullmatch(r"'.*' depends on axioms: \[([^]]+)\]", row)
            if not deps or not set(deps[1].split(", ")) <= {
                    "Classical.choice", "propext", "Quot.sound"}:
                raise RuntimeError(row)
        print(report)
        run("leanchecker", "-v", "Count")
        run("leanchecker", "--fresh", "-v", "Count")
    print("PASS")


if __name__ == "__main__":
    check()
