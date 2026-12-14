"""Compile the isolated module, audit all its named theorems and recheck imports."""
import hashlib, os, re, shutil, subprocess, tempfile
from pathlib import Path

def require(v, reason):
    if not v:
        raise ValueError(reason)

def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()

lib = Path(os.environ["MATHLIB_ROOT"]).resolve(strict=True)
for name, digest in [
    ("lean","db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"),
    ("leanchecker","2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"),
]:
    require(sha(shutil.which(name)) == digest, "Wrong binary: " + name)
for name, digest in [
    ("lean-toolchain","582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"),
    ("lakefile.lean","222c2981acc174ebead9bb83ce4b4dcb5f1f7089e4e67d2837c7266ff364ecd0"),
    ("lake-manifest.json","11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"),
]:
    require(sha(lib/name) == digest, "Mismatching Mathlib: " + name)
packages = "LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets".split()
deps = [lib/".lake/packages"/p/".lake/build/lib/lean" for p in packages]+[lib/".lake/build/lib/lean"]
source = Path(__file__).resolve().with_name("Voltage.lean")
body = source.read_text()
require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|extern)\b", body), "Unexpected construct")
names = ["Voltage."+s for s in re.findall(r"^theorem (\w+)", body, re.M)]
require(len(names) == len(set(names)) > 0, "Missing or duplicate theorem")
print("source SHA-256", sha(source))
with tempfile.TemporaryDirectory(prefix="voltage-audit-") as td:
    cwd = Path(td)
    target = cwd/source.name
    target.write_text(body + "\n" + "".join("#print axioms "+n+"\n" for n in names))
    print("audited SHA-256", sha(target))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [cwd]+deps)), LEAN_NUM_THREADS="2")
    def call(*args):
        print("+", *args, flush=True)
        p = subprocess.run(args, env=env, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout.rstrip()
        if out:
            print(out)
        print("exit", p.returncode, flush=True)
        p.check_returncode()
        return out
    call("lean","--version")
    lines = call("lean","-j2","--trust=0","-DwarningAsError=true","-o","Voltage.olean","Voltage.lean").splitlines()
    used = set()
    for name, row in zip(names,lines,strict=True):
        tail = row.removeprefix("'"+name+"' ")
        require(tail != row, "Wrong name")
        if tail == "does not depend on any axioms":
            continue
        m = re.fullmatch(r"depends on axioms: \[([^\]]+)\]",tail)
        require(m,"Unexpected axiom statement")
        used.update(m[1].split(", "))
    require(used <= {"propext","Classical.choice","Quot.sound"}, "Unexpected axiom")
    call("leanchecker","-v","Voltage")
    call("leanchecker","--fresh","-v","Voltage")
    print("PASS:", len(names), "theorems;", ", ".join(sorted(used)))
