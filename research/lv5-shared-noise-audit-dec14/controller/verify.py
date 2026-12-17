"""Replay Lean in a clean directory. No downloads or Mathlib."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from hashlib import sha256

ROOT = Path(__file__).resolve().parent
BINS = {
    "lean": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "leanchecker": "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"
}


def check():
    for name, digest in BINS.items():
        found = shutil.which(name)
        if not found or sha256(Path(found).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Place official Linux Lean 4.36.0 bin first on PATH ({name})")
        print(name, digest)
    modules = {"SharedNoise": 61, "TreeAudit": 60, "Partial": 26}
    names = []
    srcs = {}
    for module, n in modules.items():
        src = (ROOT/(module+".lean")).read_bytes()
        srcs[module] = src
        print(module+".lean",sha256(src).hexdigest())
        found = ["SharedNoise."+s for s in re.findall(r"^theorem (\w+)",src.decode(),re.M)]
        if len(found) != n or re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b",src):
            raise RuntimeError("unexpected declarations")
        names.extend(found)
    if len(set(names)) != len(names):
        raise RuntimeError("nonunique theorem name")
    print("named theorems",len(names))
    with tempfile.TemporaryDirectory() as w:
        def run(*args):
            env={"PATH":os.environ["PATH"],"LEAN_PATH":".","LC_ALL":"C.UTF-8","LEAN_NUM_THREADS":"2"}
            out=subprocess.run(args,cwd=w,text=True,capture_output=True,env=env)
            print(*args,"exit",out.returncode,flush=True)
            if out.returncode:
                raise RuntimeError((out.stdout+out.stderr)[:4000])
            return out.stdout.strip()
        tmp=Path(w)
        print(run("lean","--version"))
        opts=("lean","-j2","--trust=0","-DwarningAsError=true")
        for module,src in srcs.items():
            (tmp/(module+".lean")).write_bytes(src)
            run(*opts,"-o",module+".olean",module+".lean")
        (tmp/"Report.lean").write_text("import Partial\n"+"".join(
            "#print axioms "+s+"\n" for s in names),encoding="utf8")
        rows=run(*opts,"Report.lean").splitlines()
        if len(rows)!=len(names):
            raise RuntimeError("incomplete axiom check")
        for s,line in zip(names,rows):
            print(line)
            if line == "'"+s+"' does not depend on any axioms":
                continue
            m=re.fullmatch("'"+re.escape(s)+r"' depends on axioms: \[([^]]+)\]",line)
            if not m or not set(m[1].split(", "))<= {"propext","Quot.sound","Classical.choice"}:
                raise RuntimeError("unexpected axiom report")
        for module in modules:
            run("leanchecker","-v",module)
        for module in modules:
            run("leanchecker","--fresh","-v",module)
    print("PASS")


if __name__=="__main__":
    check()
