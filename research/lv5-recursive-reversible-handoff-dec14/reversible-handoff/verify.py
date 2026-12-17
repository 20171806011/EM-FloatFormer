"""Build the formal core in isolation with pinned Linux Lean 4.36.0 binaries."""
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}
NAMES = 48


def main():
    for exe, want in EXPECTED.items():
        found = shutil.which(exe)
        if found is None or sha256(Path(found).read_bytes()).hexdigest() != want:
            raise RuntimeError(f"Need pinned Lean 4.36.0 (Linux x86_64): {exe}")
        print(exe, want)
    src = (ROOT / "Handoff.lean").read_bytes()
    names = ["Handoff." + name for name in re.findall(r"^theorem (\w+)", src.decode(), re.M)]
    if len(names) != NAMES or re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b", src):
        raise RuntimeError("Unexpected declarations")
    print("Handoff.lean", sha256(src).hexdigest())
    print("Named theorems", len(names))
    with tempfile.TemporaryDirectory() as work:
        def run(*cmd):
            env = {"PATH": os.environ["PATH"], "LEAN_PATH": ".", "LC_ALL": "C.UTF-8",
                   "LEAN_NUM_THREADS": "2"}
            p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
            print(*cmd, "exit", p.returncode, flush=True)
            if p.returncode != 0:
                raise RuntimeError((p.stdout + p.stderr)[:4000])
            return p.stdout.strip()

        print(run("lean", "--version"))
        root = Path(work)
        (root / "Handoff.lean").write_bytes(src)
        flags = ("lean", "-j2", "--trust=0", "-DwarningAsError=true")
        run(*flags, "-o", "Handoff.olean", "Handoff.lean")
        (root / "Audit.lean").write_text("import Handoff\n" + "".join(
            "#print axioms " + name + "\n" for name in names), encoding="utf-8")
        rows = run(*flags, "Audit.lean").splitlines()
        if len(rows) != len(names):
            raise RuntimeError("Missing axiom report")
        for name, row in zip(names, rows):
            print(row)
            if row == f"'{name}' does not depend on any axioms":
                continue
            hit = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^]]+)\]", row)
            if not hit or set(hit[1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError("Unexpected axiom report")
        run("leanchecker", "-v", "Handoff")
        run("leanchecker", "--fresh", "-v", "Handoff")
    print("PASS")


if __name__ == "__main__":
    main()
