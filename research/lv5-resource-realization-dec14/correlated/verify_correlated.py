"""Offline replay. Run with stock Lean 4.36.0 Linux x86_64 on PATH."""
import hashlib
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODS = {"Portfolio":8,"Spectrum":19,"Regular":7,"Padded":16,"Flag":8}
PREFIX = {"Portfolio":"Correlated","Padded":"Correlated","Spectrum":"Correlated.Spectrum","Regular":"Correlated.Regular","Flag":"Correlated.Flag"}
EXPECTED = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def main():
    if not __debug__:
        raise RuntimeError("requires enabled assertions")
    for name, pinned in EXPECTED.items():
        actual = digest(Path(shutil.which(name)).read_bytes())
        assert actual == pinned, (name, actual)
        print(name, actual)
    with tempfile.TemporaryDirectory() as wd:
        def run(*args):
            p = subprocess.run(args, capture_output=True, cwd=wd, text=True,
                               env={"PATH": os.environ["PATH"], "LC_ALL":"C.UTF-8",
                                    "LEAN_PATH":".", "LEAN_NUM_THREADS":"1"})
            print(" ".join(args), "exit", p.returncode, flush=True)
            if p.returncode or p.stderr:
                raise RuntimeError(p.stdout + p.stderr)
            return p.stdout.strip()
        print(run("lean", "--version"))
        lean = ["lean", "-j1", "--trust=0", "-DwarningAsError=true"]
        bodies, names = [], []
        for m, count in MODS.items():
            s = (ROOT / (m + ".lean")).read_text(encoding="utf8")
            print(m, digest(s.encode()))
            assert not re.search(r"\b(sorry|admit|unsafe|axiom|implemented_by|native_decide)\b", s)
            first, body = s.split("\n", 1)
            assert first in ("import Std", "import Portfolio", "import Spectrum")
            assert not re.search(r"^import ", body, re.M)
            bodies.append(body)
            ns = re.findall(r"^theorem (\w+)", s, re.M)
            assert len(ns) == count
            names.extend(PREFIX[m] + "." + n for n in ns)
            (Path(wd)/(m+".lean")).write_text(s, encoding="utf8")
            assert not run(*lean, "-o", m+".olean", m+".lean")
            run("leanchecker", "-v", m)
        assert len(names) == len(set(names))
        print("named theorems", len(names))
        script = ["import " + m for m in MODS] + ["#print axioms " + n for n in names]
        (Path(wd)/"Audit.lean").write_text("\n".join(script)+"\n", encoding="utf8")
        rows = run(*lean, "Audit.lean").splitlines()
        assert len(rows) == len(names)
        for row, name in zip(rows, names):
            print(row)
            if row == f"'{name}' does not depend on any axioms":
                continue
            m = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", row)
            assert m and set(m[1].split(", ")) <= {"Classical.choice","Quot.sound","propext"}
        union = "import Std\n" + "\n".join(bodies)
        print("Combined", digest(union.encode()))
        (Path(wd)/"Combined.lean").write_text(union, encoding="utf8")
        assert not run(*lean, "-o", "Combined.olean", "Combined.lean")
        run("leanchecker", "-v", "Combined")
        run("leanchecker", "--fresh", "-v", "Combined")
    print("PASS")


if __name__ == "__main__":
    main()
