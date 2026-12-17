"""Build every proof, replay the kernel, audit axioms, and rerun the finite checks."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
# TripleRead supplies the previously checked finite nearest-center routine.
SOURCES = {p.stem: p for p in sorted((ROOT / "lean").glob("*.lean"))}
SOURCES["TripleRead"] = ROOT.parent / "dec02_m3_math" / "lean" / "TripleRead.lean"


def build_order():
    deps = {}
    for name, path in SOURCES.items():
        imports = re.findall(r"^import (\w+)$", path.read_text(), re.M)
        unknown = set(imports) - SOURCES.keys() - {"Std"}
        if unknown:
            raise ValueError(f"Unexpected import in {name}: {unknown}")
        deps[name] = [key for key in imports if key in SOURCES]
    return TopologicalSorter(deps).static_order()


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def execute(args, directory, env):
    run = subprocess.run(args, cwd=directory, env=env, capture_output=True, text=True)
    output = run.stdout + run.stderr
    if run.returncode:
        raise RuntimeError(f"{args[0]} exited {run.returncode}\n{output}")
    return output


def kernel_log(directory):
    env = dict(os.environ, LEAN_PATH=str(directory))
    env.setdefault("ELAN_TOOLCHAIN", (ROOT / "lean-toolchain").read_text().strip())
    version = execute(["lean", "--version"], directory, env).strip()
    if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise RuntimeError(f"Use Lean 4.36.0. Found {version}")
    lines = ["$ lean --version", version]
    for name in build_order():
        source = name + ".lean"
        path = SOURCES[name]
        body = path.read_text()
        public = re.findall(r"^theorem (\w+)", body, re.M)
        audited = re.findall(r"^#print axioms (\w+)$", body, re.M)
        if sorted(public) != sorted(audited) or not public:
            raise ValueError(f"Incomplete axiom audit for {name}")
        shutil.copy(path, directory / source)
        command = ["lean", "-DwarningAsError=true", "-o", name + ".olean", source]
        out = execute(command, directory, env).strip()
        printed = []
        for line in out.splitlines():
            regular = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            independent = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if regular:
                if not set(regular[2].split(", ")) <= ALLOWED:
                    raise ValueError(line)
                printed.append(regular[1].rsplit(".", 1)[-1])
            elif independent:
                printed.append(independent[1].rsplit(".", 1)[-1])
            else:
                raise ValueError(f"Unexpected kernel output: {line}")
        if sorted(printed) != sorted(public):
            raise ValueError(f"Missing kernel output for {name}")
        lines.extend(["$ " + " ".join(command), out])
        command = ["leanchecker", "--verbose", name]
        lines.extend(["$ " + " ".join(command), execute(command, directory, env).strip()])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write the checked transcript")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        transcript = kernel_log(Path(temporary))
    path = ROOT / "LEAN_CHECK.txt"
    if args.record:
        path.write_text(transcript)
    # Architecture varies across official release builds. The commit was checked above.
    elif path.read_text().splitlines()[2:] != transcript.splitlines()[2:]:
        raise RuntimeError("Kernel output differs from LEAN_CHECK.txt")
    print(transcript, end="")
    checks = [
        (["verify_codec.py"], "codec.json"),
        (["verify_boundaries.py"], "boundaries.json"),
        (["verify_density_increment.py"], "density.json"),
        (["verify_cubic.py"], "cubic.json"),
    ]
    for scripts, archive in checks:
        output = execute([sys.executable, "-B", *scripts], ROOT, os.environ)
        if json.loads(output) != json.loads((ROOT / archive).read_text()):
            raise ValueError(f"Result mismatch in {scripts}")
        print(f"{' '.join(scripts)} reproduced {archive}")


if __name__ == "__main__":
    main()
