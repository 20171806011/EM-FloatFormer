"""Read-only release replay. Write new artifacts only into a temporary directory."""
import collections
import os
from pathlib import Path
import re
import subprocess
import tempfile

MODULES = ["Quantizer", "Boundary", "TwinMoments", "Posterior", "Geometry",
           "Collision", "Spacer", "Assembly", "Incidence", "Amplify", "Switch", "Exposure", "FiniteSeed",
           "Plant", "Orbit", "First"]
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, **kwargs):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} failed ({p.returncode})\n" + p.stdout.decode())
    return p.stdout


def match(name, data):
    if Path(name).read_bytes() != data:
        raise AssertionError(f"replay differed from {name}")


def produce(output=None):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if not all(os.path.isabs(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)):
        raise RuntimeError("Use absolute LEAN_PATH entries.")
    version = run(["lean", "--version"])
    if VERSION.encode() not in version or b"4.36.0" not in version:
        raise RuntimeError(version.decode())
    print(version.decode().strip(), flush=True)
    def check(name, data):
        if output is None:
            match(name, data)
        else:
            (output / name).write_bytes(data)

    for py, record in [("fixture.py", "EXAMPLES.json"), ("checks.py", "DIAGNOSTICS.json")]:
        check(record, run(["python3", "-B", py]))
        print(f"{py} passed", flush=True)
    lean, checker = b"", b""
    names = []
    with tempfile.TemporaryDirectory(prefix="rotation-seed-") as d:
        env = os.environ.copy()
        env["LEAN_PATH"] = d + os.pathsep + env["LEAN_PATH"]
        for mod in MODULES:
            src = Path(mod+".lean").read_text()
            expected = re.findall(r"^#print axioms (RandomClock\.\w+\.\w+)$", src, re.M)
            declared = re.findall(r"^theorem (\w+)", src, re.M)
            if declared != [x.rsplit(".",1)[-1] for x in expected]:
                raise AssertionError(f"incomplete declaration audit for {mod}")
            if re.search(r"\b(sorry|admit|native_decide|sorryAx|implemented_by|unsafe)\b|^\s*axiom\s", src, re.M):
                raise AssertionError(f"unexpected proof shortcut for {mod}")
            new = run(["lean", "--trust=0", "-DwarningAsError=true",
                       "-o", str(Path(d,mod+".olean")), mod+".lean"], env=env)
            actual = []
            for line in new.decode().splitlines():
                m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
                if not m:
                    raise AssertionError(line)
                actual.append(m[1])
                if m[2] and not set(m[2].split(", ")) <= ALLOWED:
                    raise AssertionError(line)
            if actual != expected:
                raise AssertionError(f"axiom transcript list differs for {mod}")
            names += actual
            lean += new
            out = run(["leanchecker", mod], cwd=d, env=env)
            checker += out + f"leanchecker {mod} returned 0 ({len(actual)} reports)\n".encode()
            print(f"{mod} checked {len(actual)} declarations", flush=True)
    counts = collections.Counter(names)
    if len(names) != 257 or any(v != 1 for v in counts.values()):
        raise AssertionError("declaration total or uniqueness mismatch")
    check("LEAN.txt", lean)
    check("CHECKER.txt", version + checker)
    print("257 axiom reports and sixteen kernel replays passed.", flush=True)


if __name__ == "__main__":
    produce()
