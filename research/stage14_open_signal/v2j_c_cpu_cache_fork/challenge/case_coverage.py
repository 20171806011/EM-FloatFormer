"""Counterexample 2: leave names and success labels, remove actual comparison values."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_archive import witness, need

verify, cpu, diag = witness()
before = verify(cpu, diag)
states = rows = 0
for p in cpu["measurements"]["profiles"]:
    for branch in p["ebq"]["paths"].values():
        for r in branch["recomputed"]:
            t = r["states"]["tensors"]
            need(len(t) == 8 and all(type(v) is dict for v in t.values()))
            states += len(t)
            r["states"]["tensors"] = dict.fromkeys(t)  # JSON null at all eight names
for dtype in ("bf16","fp32_upcast"):
    c = diag[dtype]["trials"]["same_split_clone_vs_fresh_unshared"]
    need(c["first_unequal"] is None and all(v["equal_bytes"] and v["rel_l2"] == v["max_abs"] == 0
                                          for v in c["rows"].values()))
    rows += len(c["rows"])
    c["rows"].clear()
need(states == 128 and rows == 102 and verify(cpu, diag) == before)
print("Vulnerable standalone summary reproduced: 128 null state metrics, 102 no-share rows absent; unchanged result.")

