#!/usr/bin/env python3
"""Build and seal the typed fixture before any host calls."""
import argparse,hashlib,json,struct
from pathlib import Path
from datetime import datetime,timezone

HERE=Path(__file__).resolve().parent
SYS=("You answer one Stage 10 P1 check. Interpret q_old and q_safe as the two diagonal "
     "operators in the basis e0 through e7. A one-basis probe uses the magnitude of "
     "the matching diagonal coefficient in the window asked for. Do not use status "
     "to choose the window when the question explicitly names old or safe. "
     "Use precisely one output line: S1:HI ANS:YES when the check is true, "
     "or S1:LO ANS:NO when the check is false. No explanation.")

def sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for c in iter(lambda:f.read(2**20),b""):h.update(c)
    return h.hexdigest()

def dump(p,xs):
    Path(p).write_text("".join(json.dumps(r,separators=(",",":"),sort_keys=True,ensure_ascii=True)+"\n" for r in xs))

def lines(data,offset):
    si=struct.unpack_from("16b",data,offset)
    return " ".join(f"e{k}={si[2*k]/32:.6f}{si[2*k+1]/32:+.6f}i" for k in range(8))

def content(data,prompt,missing):
    old,safe=("MISSING","MISSING") if missing else (lines(data,0),lines(data,16))
    f0,f1=data[32:]
    desc="accepted scalar shrink" if f0&16 else "fallback"
    return (f"q_old: {old}\nq_safe: {safe}\n"
            f"Status: {desc}; flags_0=0x{f0:02x}; flags_1=0x{f1:02x}; "
            f"alpha level={f1&15}/15; mode={f1>>4}.\nQuestion: {prompt}")

def main(model,runtime):
    raw=[json.loads(l) for l in (HERE/"source_packets.jsonl").read_text().splitlines()]
    key=json.loads((HERE/"source_key.json").read_text())
    items=[]; truths=[]
    for case in raw:
        src=case['example_id']
        row=key[src]
        data=bytes.fromhex(case["packet_hex"])
        assert len(data)==34 and len(key)==8
        a,b=struct.unpack_from("bb",data,2)
        expected=int(a*a+b*b>=1024)
        assert expected==row["P"]
        for arm in ("intact","status_only"):
            name=arm+"-"+src
            items.append({"case_id":name,"arm":arm,"messages":[{"role":"system","content":SYS},
                          {"role":"user","content":content(data,case["prompt"],arm=="status_only")}]})
            truths.append(dict(case_id=name,arm=arm,expected=expected,**{k:row[k] for k in ("P","N","S")}))
    for label,y in [("HI",1),("LO",0)]:
        name="format-"+label
        items.append({"case_id":name,"arm":"format","messages":[{"role":"system","content":SYS},
            {"role":"user","content":"Format check only, no physical calculation. The outcome has already been provided as "+label+". Emit the required fields for that outcome."}]})
        truths.append({"case_id":name,"arm":"format","expected":y})
    items.sort(key=lambda it: hashlib.sha256(it["case_id"].encode()).digest())
    assert len({tuple(m["content"] for m in it["messages"]) for it in items if it["arm"]=="intact"})==8
    assert len({tuple(m["content"] for m in it["messages"]) for it in items if it["arm"]=="status_only"})==2
    dump(HERE/"inputs.jsonl",items);dump(HERE/"truth.jsonl",truths)
    assert (runtime/"llama-server").is_file()
    model_digest=sha(model)
    assert model_digest=="74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db"
    assert sha(runtime/"llama-server")=="51b81cb3721298c1bf00c5c809d6b28790e1c7467595ff2ddf3c22b2706f2118"
    lt=dict(locked_utc=datetime.now(timezone.utc).isoformat(),schema="q11-typed-cpu-lock-v1",
      model=dict(name="Qwen2.5-0.5B-Instruct Q4_K_M",origin_revision="9217f5db79a29953eb74d5343926648285ec7e67",bytes=model.stat().st_size,sha256=model_digest),
      llama_cpp="b6113, a0552c8b, CPU",runtime={f.name:sha(f) for f in sorted(runtime.iterdir()) if f.name=="llama-server" or f.name.endswith(".so")},
      files={n:sha(HERE/n) for n in ("prepare.py","run.py","audit.py","protocol.md","source_packets.jsonl","source_key.json","inputs.jsonl","truth.jsonl")},
      api={"temperature":0,"max_tokens":24,"seed":19011,"stream":False,"cache_prompt":False},
      server_args=["-c","1024","-t","4","-tb","4","-np","1","-ngl","0","--host","127.0.0.1","--no-warmup"])
    with (HERE/"lock.json").open("x") as f: f.write(json.dumps(lt,indent=2,sort_keys=True)+"\n")
    print("Locked protocol + model + 8 intact + 8 status-only + 2 format prompts.")
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--model",type=Path,required=True)
    p.add_argument("--runtime",type=Path,required=True)
    a=p.parse_args();main(a.model,a.runtime)
