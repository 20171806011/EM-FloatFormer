"""Read-only verification. Python >=3.10. Fresh project build in a temporary directory."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REC = HERE / "records"


def need(test, why):
    if not test:
        raise SystemExit("FAIL: "+str(why))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def inventory():
    files = {}
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        sha, sep, fn = line.partition("  ")
        need(fn and sep and fn not in files and re.fullmatch("[0-9a-f]{64}",sha),line)
        files[fn] = sha
    content = list(HERE.rglob("*"))
    need(not any(f.is_symlink() for f in content),"links")
    need({str(f.relative_to(HERE)) for f in content if f.is_file()} ==
         set(files)|{"SHA256SUMS"},"inventory mismatch")
    for fn, sha in files.items():
        need(digest(HERE/fn) == sha,fn)
    print("Sealed",len(files),"files; SHA256SUMS",digest(HERE/"SHA256SUMS"),flush=True)


def cpu():
    body = (HERE/"Selector.lean").read_text()
    need(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b",body),
         "source guard")
    names = re.findall(r"^theorem (\w+)",body,re.M)
    need(len(set(names)) == len(names) == 22,"theorems")
    queries = re.findall(r"^#print axioms Selector\.(\w+)$",body,re.M)
    need(queries == names[:1]+["pivotPerm"]+names[1:],"queries")
    logs = (REC/"axioms.txt").read_text().splitlines()
    for name, text in zip(queries,logs,strict=True):
        if text == f"'Selector.{name}' does not depend on any axioms":
            continue
        s = re.fullmatch(r"'Selector\.(\w+)' depends on axioms: \[(.+)\]",text)
        need(s and s[1] == name and
             set(s[2].split(", ")) <= {"Classical.choice","Quot.sound","propext"},text)
    need((REC/"checker.txt").read_bytes() == b"replaying Selector\n","checker record")
    data = run([sys.executable,"-I","-B","exact.py"],HERE)
    need(data == (REC/"exact.json").read_bytes(),"integer cross-check")
    print("CPU OK: physical toy; 651 flats; 262144 cuts; fixed 25, two orders 24;"
          " 22 theorem + 1 definition axiom logs",flush=True)


def fresh():
    root = os.environ.get("M2_TOOLS")
    need(root,"see VERIFY.md for M2_TOOLS")
    tools = Path(root).resolve()
    libs = tools/"mathlib4"
    need(digest(libs/"lake-manifest.json")==
         "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5","mathlib lock")
    for line in (REC/"imports.sha256").read_text().splitlines():
        sha, _, name = line.partition("  ")
        need(digest(libs/name)==sha,name)
    bindir = tools/"lean-4.36.0-linux"/"bin"
    with tempfile.TemporaryDirectory(prefix="selector-fresh-") as wd:
        deps = [wd] + [str(x) for x in sorted(libs.glob(".lake/packages/*/.lake/build/lib/lean"))]
        deps.append(str(libs/".lake/build/lib/lean"))
        env = {**os.environ,"LEAN_NUM_THREADS":"1","LEAN_PATH":os.pathsep.join(deps),
               "PATH":str(bindir)+os.pathsep+os.environ["PATH"]}
        shutil.copyfile(HERE/"Selector.lean",Path(wd)/"Selector.lean")
        version = run([bindir/"lean","--version"],wd,env)
        need(b"version 4.36.0," in version and b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,
             "Lean version")
        print(version.decode().strip(),flush=True)
        log = run([bindir/"lean","-j1","-t0","-DwarningAsError=true","-o","Selector.olean",
                   "Selector.lean"],wd,env)
        need(log==(REC/"axioms.txt").read_bytes(),"axioms")
        replay = run([bindir/"leanchecker","-v","Selector"],wd,env)
        need(replay==(REC/"checker.txt").read_bytes(),"replay")
    print("Lean OK: fresh Selector -t0 and leanchecker replay, imports reused")


if __name__ == "__main__":
    need(sys.version_info >= (3,10),"Python version")
    need(sys.argv[1:] in ([],["--cpu"]),"python3 -B verify.py [--cpu]")
    inventory()
    cpu()
    if len(sys.argv) == 1:
        fresh()
