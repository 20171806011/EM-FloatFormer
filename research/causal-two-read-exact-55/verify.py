"""Offline checks. --cpu uses no parent, no Lean, no external Python package.
--fragments and --grouped additionally build and replay in an isolated scratch directory.
"""
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MIRROR = Path(os.getenv("MIRROR_DIR", HERE.parent/"causal-two-read-mirror-axes")).resolve()
BASE = Path(os.getenv("TWO_BASE", HERE.parent/"causal-two-read-feedback")).resolve()
MIRROR_SHA = "0403e47b53deca15773d03c1384443f47ad0f3db0c19707d217a5b402076c8b6"
BASE_SHA = "32d861cdd8531b82e756011965fabc0d4538711ce0e17c45247913a2e95b9b01"
MATHLIB_SHA = "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"
LEAN = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
NAMESPACE = "Feedback.Mirror.FiftyFive."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(root, expected=None):
    path = root/"SHA256SUMS"
    assert not path.is_symlink() and (expected is None or sha(path)==expected), path
    records = {}
    for line in path.read_text().splitlines():
        digest, name = line.split("  ")
        assert re.fullmatch(r"[0-9a-f]{64}", digest)
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
        assert name not in records
        records[name] = digest
    return records


def check_file(root, records, name):
    path = root/name
    assert not path.is_symlink() and sha(path)==records[name], name
    return path


def local():
    records = manifest(HERE)
    files = {str(p.relative_to(HERE)) for p in HERE.rglob("*") if p.is_file()
             and p!=HERE/"SHA256SUMS" and not set(p.parts) & {".git", "__pycache__"}}
    assert files == set(records)
    for name in files:
        check_file(HERE, records, name)
    src = (HERE/"Mirror55.lean").read_text()
    assert re.findall(r"^import (.*)$", src, re.M)==["MirrorAxes"]
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|extern)\b", src)
    names = [NAMESPACE+x for x in re.findall(r"^theorem (\w+)", src, re.M)]
    assert len(names)==len(set(names))==25
    assert names == re.findall(r"^#print axioms (.*)$", src, re.M)
    lines = (HERE/"records/axioms.txt").read_text().splitlines()
    assert len(lines)==len(names)
    for n, line in zip(names, lines):
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        assert match and match[1]==n and set(match[2].split(", "))<=ALLOWED
    assert (HERE/"records/checker.txt").read_bytes()==b"replaying Mirror55\n"
    for filename, args in [("exact.json", []), ("cells.csv", ["--cells"]), ("mesh.csv", ["--mesh"])]:
        actual = subprocess.check_output([sys.executable, "-I", "-B", "exact.py", *args], cwd=HERE)
        assert actual==(HERE/"records"/filename).read_bytes(), filename
    print(f"PASS {len(files)} local fingerprints, rational certificate, both CSVs, 25 archived axiom reports",
          flush=True)


def imports(mode):
    mr = manifest(MIRROR, MIRROR_SHA)
    for name in ("MirrorAxes.lean","ImportAxes.lean","parent.txt","records/axioms.txt","records/checker.txt"):
        check_file(MIRROR, mr, name)
    assert (MIRROR/"ImportAxes.lean").read_text()=="import TwoTypicalRates\n"
    parent = manifest(BASE, BASE_SHA)
    ordered = {}
    if mode=="--fragments":
        cache = Path(os.environ["FRAGMENT_CACHE"]).resolve()
        tab = check_file(BASE, parent, "records/sources.tsv")
        with tab.open() as file:
            rows = {r["section"]:r for r in csv.DictReader(file, delimiter="\t")}
        def visit(mod):
            if mod.startswith("Mathlib.") or mod in ordered:
                return
            row = rows[mod]
            for dep in row["imports"].split():
                visit(dep)
            src = cache/"unmerged"/(mod+".lean")
            assert sha(src)==row["original_sha256"] and (cache/(mod+".olean")).is_file(), mod
            ordered[mod] = src
        visit("TypicalRates")
        assert len(ordered)==724
        print("PASS 724 original source hashes; using prebuilt dependencies, NOT fresh parent replay", flush=True)
        return {}, cache
    def visit_group(mod):
        if mod.startswith("Mathlib.") or mod in ordered:
            return
        assert re.fullmatch(r"Two\w+", mod)
        src = check_file(BASE, parent, mod+".lean")
        for dep in re.findall(r"^import (\S+)$", src.read_text(), re.M):
            visit_group(dep)
        ordered[mod] = src
    visit_group("TwoTypicalRates")
    assert len(ordered)==109
    assert [p.name for p in ordered.values()]==(MIRROR/"parent.txt").read_text().splitlines()
    return ordered, None


def replay(mode):
    grouped, cache = imports(mode)
    tools = Path(os.getenv("M2_TOOLS", HERE.parent/"m2-tools")).resolve()
    ml = Path(os.getenv("MATHLIB_ROOT", tools/"mathlib4")).resolve()
    assert sha(ml/"lake-manifest.json")==MATHLIB_SHA
    binaries = tools/"lean-4.36.0-linux/bin"
    env = os.environ.copy()
    if binaries.is_dir():
        env["PATH"] = str(binaries)+os.pathsep+env["PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="mirror55-") as tmpname:
        tmp = Path(tmpname)
        libraries = [tmp, *sorted(ml.glob(".lake/packages/*/.lake/build/lib/lean")), ml/".lake/build/lib/lean"]
        if cache is not None:
            libraries.append(cache)
        env["LEAN_PATH"] = os.pathsep.join(map(str,libraries))

        def run(*args):
            print("+", *args, flush=True)
            proc = subprocess.run(args, cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(proc.stdout.decode())
            return proc.stdout

        def build(mod):
            return run("lean","-j1","-t0","-DwarningAsError=true","-o",mod+".olean",mod+".lean")

        assert run("lean","--version").decode().strip()==LEAN
        if cache is not None:
            (tmp/"ImportAxes.lean").write_text("import TypicalRates\n")
        else:
            for mod, path in grouped.items():
                shutil.copyfile(path, tmp/path.name)
                build(mod)
            shutil.copyfile(MIRROR/"ImportAxes.lean", tmp/"ImportAxes.lean")
        assert build("ImportAxes")==b""
        for folder, mod in ((MIRROR,"MirrorAxes"), (HERE,"Mirror55")):
            shutil.copyfile(folder/(mod+".lean"), tmp/(mod+".lean"))
            assert build(mod)==(folder/"records/axioms.txt").read_bytes()
            assert run("leanchecker","-v",mod)==(folder/"records/checker.txt").read_bytes()
    print("PASS MirrorAxes and Mirror55 -t0 plus kernel replay, exact record matches", flush=True)


if __name__=="__main__":
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError("Use Python >=3.10 with assertions.")
    if sys.argv[1:] not in (["--cpu"], ["--fragments"], ["--grouped"]):
        raise SystemExit("Use verify.py --cpu | --fragments | --grouped")
    local()
    if sys.argv[1]!="--cpu":
        replay(sys.argv[1])
