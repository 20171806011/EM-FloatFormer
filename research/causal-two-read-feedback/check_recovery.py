"""Reconstruct all original Lean source bytes, grouped bodies and rehearsal boundaries."""
from collections import OrderedDict
from hashlib import sha256
from pathlib import Path
import csv
import re
import sys

BASE = Path(__file__).resolve().parent
RECORDS = BASE / "records"
MODULE = re.compile(r"^import (\S+)$", re.M)
THEOREM = re.compile(r"^theorem (\w+)", re.M)
HEADER = "\nopen scoped InnerProductSpace Topology\nopen Real Filter\nnoncomputable section\nnamespace Feedback\n"

def text(path):
    return (BASE / path).read_bytes().decode("utf-8")

def digest(s):
    return sha256(s.encode("utf-8")).hexdigest()

def table(path):
    with (BASE / path).open("rt", encoding="utf-8", newline="") as src:
        return list(csv.DictReader(src, delimiter="\t"))

def imports(modules):
    return "".join("import "+m+"\n" for m in modules)

def footer(names):
    return "\nend Feedback\n\n"+"".join("#print axioms Feedback."+name+"\n" for name in names)

def verify():
    refs = table("records/sources.tsv")
    sections = table("sections.tsv")
    paths = MODULE.findall(text("Replay.lean"))
    assert len(refs) == len(sections) == 783
    assert len(set(paths)) == len(paths) == 115
    assert {p.stem for p in BASE.glob("*.lean")} == set(paths) | {"Replay"}
    assert imports(paths) == text("Replay.lean")
    bodies = OrderedDict()
    owner = {}
    theorem_rows = ["theorem\tfile\tline\tsection"]
    statements = []
    for ref, row in zip(refs, sections, strict=True):
        sec = ref["section"]
        assert sec == row["section"] and sec not in owner
        src = row["file"]
        mod = src.removesuffix(".lean")
        assert mod in paths and mod+".lean" == src
        deps, chunks, names = bodies.setdefault(mod, ([], [], []))
        for dep in ref["imports"].split():
            dst = dep if dep.startswith("Mathlib.") else owner[dep]
            if dst != mod and dst not in deps:
                deps.append(dst)
        owner[sec] = mod
        first, last = int(row["first"]), int(row["last"])
        block = "\n".join(text(src).splitlines()[first-1:last])
        own = THEOREM.findall(block)
        raw = imports(ref["imports"].split()) + HEADER + "\n" + block + "\n" + footer(own)
        assert digest(raw) == ref["original_sha256"], sec
        chunks.append("\nsection "+sec+"\n\n"+block+"\n\nend "+sec+"\n")
        names.extend(own)
        statements.extend(own)
        for hit in THEOREM.finditer(block):
            line = first + block[:hit.start()].count("\n")
            theorem_rows.append("\t".join((hit[1], src, str(line), sec)))
    assert list(bodies) == paths
    assert len(set(statements)) == len(statements) == 3773
    assert "\n".join(theorem_rows)+"\n" == text("theorems.tsv")
    for mod, (deps, chunks, names) in bodies.items():
        grouped = imports(deps) + HEADER + "".join(chunks) + footer(names)
        assert grouped == text(mod+".lean"), mod
    for item in text("records/original.sha256").splitlines():
        value, src = item.split("  ",1)
        assert value == sha256((BASE/src).read_bytes()).hexdigest(), src
    print("PASS reversible source map: 783 sections / 115 groups / 3773 named theorems")
    if not (RECORDS/"lean.txt").stat().st_size:
        raise RuntimeError("Kernel transcript not sealed")
    transcript = text("records/lean.txt")
    assert re.findall(r"^'Feedback\.(\w+)' ", transcript, re.M) == statements
    assert transcript.endswith("PASS 115 proof modules, 3773 named theorems, full fresh replay\n")
    banner = "+ lean -j2 --trust=0 -DwarningAsError=true -o "
    tail = banner+"Replay.olean Replay.lean\n"
    footer_text = tail+transcript.split(tail)[1].split("PASS ")[0]
    for ref in table("records/prefixes.tsv"):
        m,n,t = map(int,(ref["groups"],ref["sections"],ref["theorems"]))
        assert digest(imports(paths[:m]))==ref["import_sha256"]
        assert digest("".join(text("sections.tsv").splitlines(keepends=True)[:n+1]))==ref["sections_sha256"]
        head = transcript.split(banner + paths[m] + ".olean ")[0]
        mapped = head + footer_text + f"PASS {m} proof modules, {t} named theorems, full fresh replay\n"
        assert digest(mapped) == ref["transcript_sha256"], ref["checkpoint"]
        print(f"PASS {ref['checkpoint']}: {m} groups / {n} sections / {t} theorems; source and transcript prefixes")

if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("Assertions must be enabled")
    verify()
