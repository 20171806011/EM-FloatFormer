"""Run the standalone Lean 4.36.0 replay in a clean temporary directory."""
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
NAMES = ["Operational", "Budget", "Memory", "Regret", "SignedCube", "Witness", "Interval", "Smooth"]
PINNED = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"
}


def run():
    for program, known in PINNED.items():
        binary = shutil.which(program)
        if not binary or sha256(Path(binary).read_bytes()).hexdigest() != known:
            raise RuntimeError(f"Need official Linux Lean 4.36.0 {program} on PATH")
        print(program, known)
    with tempfile.TemporaryDirectory() as root:
        wd = Path(root)
        def call(*args):
            env = {"PATH":os.environ["PATH"], "LC_ALL":"C.UTF-8", "LEAN_PATH":".", "LEAN_NUM_THREADS":"2"}
            data = subprocess.run(args, cwd=wd, env=env, text=True, capture_output=True)
            print(*args, "exit", data.returncode, flush=True)
            if data.returncode != 0:
                raise RuntimeError((data.stdout+data.stderr)[:5000])
            return data.stdout.strip()
        print(call("lean","--version"))
        opts = ("lean","-j2","--trust=0","-DwarningAsError=true")
        items = []
        for module in NAMES:
            source = (BASE / (module+".lean")).read_bytes()
            if re.search(rb"\b(axiom|sorry|admit|native_decide|unsafe)\b", source):
                raise RuntimeError("unpermitted addition to "+module)
            names = re.findall(r"^theorem (\w+)", source.decode(), re.M)
            if not names:
                raise RuntimeError("empty module "+module)
            items.extend(["RobustSwitch."+name for name in names])
            print(module+".lean",sha256(source).hexdigest(),len(names))
            (wd/(module+".lean")).write_bytes(source)
            call(*opts, "-o",module+".olean",module+".lean")
        if len(set(items)) != len(items):
            raise RuntimeError("duplicate theorem")
        print("named theorems",len(items))
        (wd/"Audit.lean").write_text("".join("import "+m+"\n" for m in NAMES)+
            "".join("#print axioms "+t+"\n" for t in items), encoding="utf8")
        rows = call(*opts,"Audit.lean").splitlines()
        if len(rows) != len(items):
            raise RuntimeError("incomplete axiom report")
        for s,entry in zip(items,rows):
            print(entry)
            if entry == "'"+s+"' does not depend on any axioms":
                continue
            m=re.fullmatch("'"+re.escape(s)+r"' depends on axioms: \[([^]]+)\]",entry)
            if not m or not set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                raise RuntimeError("unexpected axiom set")
        for mode in ([],["--fresh"]):
            for module in NAMES:
                call("leanchecker",*mode,"-v",module)
        print("PASS")

if __name__ == "__main__":
    run()
