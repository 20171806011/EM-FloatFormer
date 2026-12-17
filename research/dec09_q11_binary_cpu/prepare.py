#!/usr/bin/env python3
"""Seal one binary-output follow-up before any model requests."""
import hashlib,json,sys
from pathlib import Path
from datetime import datetime,timezone
HERE=Path(__file__).resolve().parent

def sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for c in iter(lambda:f.read(2**20),b""):h.update(c)
    return h.hexdigest()

def dump(p,xs):
    Path(p).write_text("".join(json.dumps(r,separators=(",",":"),sort_keys=True,ensure_ascii=True)+"\n" for r in xs))

def main():
    lk=json.loads((HERE/"old_lock.json").read_text())
    assert sha(HERE/"old_inputs.jsonl")==lk["files"]["inputs.jsonl"]
    assert sha(HERE/"old_truth.jsonl")==lk["files"]["truth.jsonl"]
    assert sha(HERE/"old_lock.json")=="036bf03fcbdc6fab129a84b76a885a97fdd4be70a33d2e43a1b36b3555bb8868"
    rows=[json.loads(l) for l in (HERE/"old_inputs.jsonl").read_text().splitlines()]
    truth=[json.loads(l) for l in (HERE/"old_truth.jsonl").read_text().splitlines()]
    original="Use precisely one output line: S1:HI ANS:YES when the check is true, or S1:LO ANS:NO when the check is false. No explanation."
    replace="Reply with exactly one uppercase word: HI when the check is true, or LO when the check is false. No other text."
    items=[]
    for r in rows:
        if r["arm"] not in ("intact","format"): continue
        assert r["messages"][0]["content"].count(original)==1
        r["messages"][0]["content"]=r["messages"][0]["content"].replace(original,replace)
        if r["arm"]=="format":
            a="Emit the required fields for that outcome."
            assert r["messages"][1]["content"].count(a)==1
            r["messages"][1]["content"]=r["messages"][1]["content"].replace(a,"Reply with the single word for that outcome.")
        items.append(r)
    assert len(items)==10 and sum(r["arm"]=="intact" for r in items)==8
    dump(HERE/"inputs.jsonl",items)
    dump(HERE/"truth.jsonl",[r for r in truth if r["arm"] in ("intact","format")])
    verify_pair={r["case_id"]:r["messages"][1] for r in rows if r["arm"]=="intact"}
    previous={r["case_id"]:r["messages"][1] for l in (HERE/"old_inputs.jsonl").read_text().splitlines() if (r:=json.loads(l))["arm"]=="intact"}
    assert verify_pair==previous
    locked=dict(locked_utc=datetime.now(timezone.utc).isoformat(),schema="q11-binary-cpu-lock-v1",
                previous_lock_sha256=sha(HERE/"old_lock.json"),**{n:lk[n] for n in ("model","llama_cpp","runtime","api","server_args")},
                files={n:sha(HERE/n) for n in ("prepare.py","run.py","audit.py","protocol.md","old_inputs.jsonl","old_truth.jsonl","old_lock.json","inputs.jsonl","truth.jsonl")})
    with (HERE/"lock.json").open("x") as f:f.write(json.dumps(locked,indent=2,sort_keys=True)+"\n")
    print("Single binary arm sealed; all 8 intact user messages and answers byte-identical to the prior experiment.")
if __name__=="__main__":main()
