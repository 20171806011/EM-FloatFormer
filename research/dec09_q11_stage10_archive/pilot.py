"""Generate/check a source-compatible Stage 10 Q11 fixture; never runs a host model."""
import argparse
import ast
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import struct
import sys
from collections import Counter
from itertools import product

import numpy as np

PROMPT = "On the old window, test whether P=1.00e1 gives normalized amplitude >= 1.00."
PREFIX = Path("research/stage10")
GOOD = {"S1:HI ANS:YES": 1, "S1:LO ANS:NO": 0}


def module_at(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    sys.modules[name] = m
    s.loader.exec_module(m)
    return m


def oracle(packet):
    # Independent signed-byte calculation of |q_old[1]| >= 1; no NumPy,
    # public codec, status bits, parser or U5 logic are used.
    assert len(packet) == 34
    re, im = struct.unpack_from("bb", packet, offset=2)
    high = re * re + im * im >= 32 * 32
    return "S1:HI ANS:YES" if high else "S1:LO ANS:NO"


def scalar_gate(source):
    # Execute only the pinned pure scalar function in its stdlib+NumPy
    # namespace. No SDR I/O, scipy dependency, training or inference.
    parsed = ast.parse(source.read_text())
    fn = next(x for x in parsed.body if isinstance(x, ast.FunctionDef) and x.name == "u5_scalar_safe_shrink")
    eps = next(x.value.value for x in parsed.body if isinstance(x, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "EPS" for t in x.targets))
    env = {"np": np, "math": math, "EPS": eps, "Any": object}
    exec(compile(ast.Module(body=[fn], type_ignores=[]), str(source), "exec"), env)
    return env[fn.name]


def dump(path, rows):
    path.write_text("".join(json.dumps(r, sort_keys=True, separators=(",", ":"))+"\n" for r in rows))


def fixture(root, out):
    folder = root/PREFIX
    codec = module_at("contracts", folder/"common/contracts.py")
    a3 = module_at("q11_a3", folder/"qwen/baselines.py")
    gate = scalar_gate(folder/"sdr/u5_operators.py")
    x = np.array([3, 4], dtype=np.complex128)
    gain = 65/64
    rows, responses, key = [], [], {}
    for p, n, accepted in product(range(2), repeat=3):
        h_old = 2*np.array([1, .5+p, .625+.75*n, .25j, .75, .125j, .25, .375], dtype=np.complex128)
        # A clean scalar gain is inside the exact residual bound. In the fallback
        # witness adding an orthogonal innovation leaves the gain unchanged but
        # necessarily violates that bound, without changing the old channel.
        y = gain*x if accepted else gain*x + np.array([-4,3])/8
        u = gate(x,y,h_old,h_old,b_a=0.0,b_e=0.0,r_cone=1.0,lam_ridge=0.0)
        assert u["cone_pass"] and u["residual_pass"] == bool(accepted)
        assert u["alpha_safe"] == accepted
        assert u["Q"] == (0 if accepted else 25/64)
        q_old, old_ok = codec.compute_u3_quotient(h_old)
        q_safe, new_ok = codec.compute_u3_quotient(u["c_hat"])
        f0 = codec.encode_flags_0(valid_old=old_ok, valid_new=new_ok, cone_pass=u["cone_pass"],
                residual_pass=u["residual_pass"],update_accepted=bool(accepted),fallback_used=not accepted)
        f1 = codec.encode_flags_1(alpha_safe=u["alpha_safe"],mode=codec.MODE_SCALAR_SHRINK if accepted else codec.MODE_FALLBACK_ONLY)
        raw = codec.pack_record_packet(q_old,q_safe,f0,f1)
        dd = codec.unpack_record_packet(raw,strict=True)
        assert raw[:16]==raw[16:32] and raw[32:] == (bytes.fromhex("1f3f") if accepted else bytes.fromhex("2710"))
        assert dd["flags"]["update_accepted"] == bool(accepted) and dd["q_old"][1] == .5+p
        code = hashlib.sha256(f"q11-fixture-v1/{p}/{n}/{accepted}".encode()).hexdigest()[:12]
        row = {"example_id":"q11_"+code,"record_id":"q11_rec_"+code,
               "packet_hex":raw.hex(),"prompt":PROMPT}
        decision = oracle(raw)
        ref = a3.run_a3_atomic_single(PROMPT,raw.hex())
        assert ref["parse_ok"] and ref["parsed_kind"]=="P1" and ref["raw_output"]==decision
        assert GOOD[decision]==p and abs(abs(q_old[1])-1)==.5
        rows.append(row)
        responses.append({"example_id":row["example_id"],"raw_output":decision})
        key[row["example_id"]] = {"P":p,"N":n,"S":accepted,"Q":u["Q"],"alpha":u["alpha_safe"]}
    assert len({r["prompt"] for r in rows})==1
    ordered = sorted(rows,key=lambda r:r["example_id"])
    by_coord = { (key[r["example_id"]]["P"],key[r["example_id"]]["N"],key[r["example_id"]]["S"]):
                bytes.fromhex(r["packet_hex"]) for r in ordered }
    for p,n in product(range(2),repeat=2):
        a,b=(by_coord[p,n,s] for s in range(2))
        assert a[:32] == b[:32] and a[32:] != b[32:]
    for crossed_axis, allowed_offsets in [(0,{2,18}),(1,{4,20})]:
        for j,k in product(range(2),repeat=2):
            pair=[a for key0,a in by_coord.items()
                  if tuple(t for idx,t in enumerate(key0) if idx!=crossed_axis)==(j,k)]
            assert len(pair)==2
            assert {i for i,(x1,x2) in enumerate(zip(*pair)) if x1!=x2}==allowed_offsets
    out.mkdir(parents=True,exist_ok=True)
    dump(out/"pilot_inputs.jsonl",ordered)
    dump(out/"pilot_oracle.jsonl",sorted(responses,key=lambda r:r["example_id"]))
    (out/"pilot_key.json").write_text(json.dumps(key,indent=2,sort_keys=True)+"\n")
    print("8 synthetic Stage 10 full records: 4 physics pairs, 4 nuisance pairs, 4 status-bundle pairs.")
    print("Integer P1 oracle agrees with pinned A3 in 8/8 cases; min amplitude margin 0.5.")
    print("Coordinates identical across accepted/fallback status in 4/4 same-physics cases; raw U5 residual Q changes 0 ↔ 25/64.")
    print("No language model called.")


def score(out, prediction_path):
    key=json.loads((out/"pilot_key.json").read_text())
    entries=[json.loads(l) for l in prediction_path.read_text().splitlines() if l]
    assert all(isinstance(x.get("raw_output"),str) for x in entries)
    assert len({r["example_id"] for r in entries})==len(entries) and set(r["example_id"] for r in entries)<=key.keys()
    val={}
    for row in entries:
        text = next((l.strip() for l in row["raw_output"].splitlines() if l.strip()),"")
        text = " ".join(text.upper().replace(";"," ").replace("|"," ").split())
        val[row["example_id"]]=GOOD.get(text)
    grid={(b["P"],b["N"],b["S"]):val.get(i) for i,b in key.items()}
    axes = [(0,"P"),(1,"N"),(2,"S_bundle")]
    for axis,label in axes:
        values=[]
        for j,k in product(range(2),repeat=2):
            indices=[idx for idx in grid if tuple(t for i,t in enumerate(idx) if i!=axis)==(j,k)]
            b0,b1=[grid[i] for i in sorted(indices, key=lambda t:t[axis])]
            values.append("unscorable" if b0 is None or b1 is None else f"{b0}->{b1}")
        print(label,"paired transitions",dict(sorted(Counter(values).items())))
    print("strict parse or missing count:",sum(v is None for v in grid.values()))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--root",type=Path,default=Path("input"))
    ap.add_argument("--out",type=Path,default=Path("fixture"))
    ap.add_argument("--score",type=Path)
    args=ap.parse_args()
    if args.score: score(args.out,args.score)
    else: fixture(args.root,args.out)
