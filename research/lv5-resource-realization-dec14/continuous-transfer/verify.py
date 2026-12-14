"""Independent offline replay. Stock x86-64 Lean 4.36.0 bin first on PATH."""
from hashlib import sha256
import os
from pathlib import Path
import re
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PIN = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
}
MODULES = {"Cut":15,"Gate":18,"Frontier":16,"Sorted":13,"Margins":15,"Witness":8}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if not __debug__:
        raise ValueError("verification requires assertions")
    for name, digest in PIN.items():
        p = which(name)
        if not p or sha256(Path(p).read_bytes()).hexdigest() != digest:
            raise ValueError(f"expected a pinned Lean binary for {name}")
        print(name, digest)
    with TemporaryDirectory() as tmp:
        def execute(*args):
            r = run(args, cwd=tmp, env={"PATH": os.environ["PATH"], "LC_ALL": "C.UTF-8",
                                         "LEAN_NUM_THREADS": "2", "LEAN_PATH": "."},
                    capture_output=True, text=True)
            print(" ".join(args), "exit", r.returncode, flush=True)
            if r.returncode:
                raise RuntimeError(r.stdout + r.stderr)
            return r.stdout.strip()
        print(execute("lean", "--version"))
        lean = ("lean", "--trust=0", "-j2", "-DwarningAsError=true")
        names = []
        prev = "Init"
        for mod, count in MODULES.items():
            path = mod + ".lean"
            data = (ROOT / path).read_bytes()
            src = data.decode()
            assert src.splitlines()[0] == "import " + prev
            assert len(re.findall(r"^import ", src, re.M)) == 1
            prev = mod
            assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src)
            decls = re.findall(r"^theorem (\w+)", src, re.M)
            assert len(decls) == count
            names.extend("CausalGate." + d for d in decls)
            (Path(tmp) / path).write_bytes(data)
            print(path, sha256(data).hexdigest())
            assert not execute(*lean, "-o", mod + ".olean", path)
        assert len(names) == len(set(names))
        print("named theorems", len(names))
        (Path(tmp) / "Audit.lean").write_text("import " + prev + "\n" +
            "".join("#print axioms " + name + "\n" for name in names), encoding="utf8")
        log = execute(*lean, "Audit.lean").splitlines()
        assert len(log) == len(names)
        for name, line in zip(names, log):
            print(line)
            if line == f"'{name}' does not depend on any axioms":
                continue
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", line)
            assert match and set(match[1].split(", ")) <= ALLOWED
        for mod in MODULES:
            execute("leanchecker", "-v", mod)
        # The top module imports the entire chain. No per-module fresh claim.
        execute("leanchecker", "--fresh", "-v", prev)
    print("PASS")


if __name__ == "__main__":
    main()
