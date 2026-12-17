"""Rebuild plain Lean modules; audit all named theorems and both checkers."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TOOLS = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}
MODULES = {"Compact": 8, "Energy": 42, "Shift": 10, "Phase": 8, "Stop": 8}



def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for name, digest in TOOLS.items():
        path = shutil.which(name)
        if not path or sha256(Path(path).read_bytes()).hexdigest() != digest:
            raise RuntimeError("Put Lean 4.36.0 Linux x86_64 bin first on PATH")
        print(name, digest)
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        env = dict(PATH=os.environ["PATH"], LEAN_PATH=".", LEAN_NUM_THREADS="2", LC_ALL="C.UTF-8")

        def call(*args):
            r = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True)
            print(*args, "exit", r.returncode, flush=True)
            if r.returncode != 0:
                raise RuntimeError((r.stdout + r.stderr)[:5000])
            return r.stdout.strip()

        print(call("lean", "--version"))
        opts = ("lean", "-j2", "--trust=0", "-DwarningAsError=true")
        names = []
        last = "Std"
        for mod, count in MODULES.items():
            src = (HERE / (mod + ".lean")).read_bytes()
            print(mod, count, sha256(src).hexdigest())
            text = src.decode("utf-8")
            assert re.findall(r"^import (\S+)$", text, re.M) == [last]
            assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text)
            thms = re.findall(r"^theorem (\w+)", text, re.M)
            assert len(thms) == count
            names.extend("AutonomousHorizon." + th for th in thms)
            (work / (mod + ".lean")).write_bytes(src)
            assert not call(*opts, "-o", mod + ".olean", mod + ".lean")
            last = mod
        print(len(names), "named theorems")
        assert len(set(names)) == len(names)
        (work / "Audit.lean").write_text(
            "import " + last + "\n" + "".join("#print axioms " + th + "\n" for th in names), encoding="utf-8")
        reports = call(*opts, "Audit.lean").splitlines()
        assert len(reports) == len(names)
        for report, th in zip(reports, names):
            print(report)
            if report == "'" + th + "' does not depend on any axioms":
                continue
            matches = re.fullmatch("'" + re.escape(th) + r"' depends on axioms: \[([^\]]+)\]", report)
            assert matches and set(matches.group(1).split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}
        for mod in MODULES:
            assert call("leanchecker", "-v", mod) == "replaying " + mod
        # Lean 4.36 --fresh replays transitive imports into an empty environment.
        # The verified linear import chain therefore covers all five bodies.
        assert call("leanchecker", "--fresh", "-v", last) == "replaying " + last + " with --fresh"
    print("PASS")


if __name__ == "__main__":
    main()
