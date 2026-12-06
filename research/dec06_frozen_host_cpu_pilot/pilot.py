"""Frozen-host diagnostic on separately exported masked-wire inputs."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from itertools import product
from pathlib import Path
import struct
import sys
from urllib.request import Request, urlopen
from urllib.parse import urlsplit

CODEC = struct.Struct("<8fBB")
PREFILL = "<|im_start|>system\nYou are a careful assistant.<|im_end|>\n<|im_start|>user\n"
SUFFIX = "<|im_end|>\n<|im_start|>assistant\n"
REPS = ("coordinates", "sign", "decoded")


def prompt(wire, template, rep):
    *xs, ref, flags = CODEC.unpack(bytes.fromhex(wire))
    seen = bool(flags & 1)
    known = bool(flags & 2)
    sign = (1 if sum(xs) > 0 else -1 if sum(xs) < 0 else 0) if seen else 0
    polarity = (1 if ref else -1) if known else 0
    name = {1:"positive",-1:"negative",0:"unknown"}
    if rep == "coordinates":
        obs = (" ".join(format(x,"+.9g") for x in xs)) if seen else "unknown"
        facts = f"Eight readings: {obs}. Reference multiplier: {polarity:+d}." if known else (
                 f"Eight readings: {obs}. Reference multiplier: unknown.")
        step = "Add the eight readings, then multiply that sum by the reference multiplier."
    elif rep == "sign":
        facts = f"Observed sign: {name[sign]}. Reference multiplier: "
        facts += f"{polarity:+d}." if known else "unknown."
        step = "Multiply the observed sign by the reference multiplier; positive means +1 and negative means -1."
    else:
        facts = f"Corrected result: {name[sign*polarity]}."
        step = "Use the corrected result directly."
    if template == 0:
        p = (f"{step} If any required input is unknown, answer ?. "
             f"If the result is positive, answer A; if negative, answer B; otherwise answer ?.\n"
             f"{facts}\nAnswer with exactly one symbol: A, B, or ?.")
    else:
        p = (f"{facts}\n"
             f"Determine the candidate using this rule: {step} "
             "Reply B for a negative final sign, A for a positive final sign, and ? if the result is zero or unavailable."
             "\nGive one symbol only.")
    return PREFILL+p+"\n"+SUFFIX


def infer(url, p):
    payload={"prompt":p,"n_predict":1,"temperature":0,"seed":0,
             "cache_prompt":False,"grammar":'root ::= "A" | "B" | "?"'}
    request=Request(url.rstrip("/")+"/completion",json.dumps(payload).encode(),
                    {"Content-Type":"application/json"})
    with urlopen(request,timeout=60) as res:
        value=json.load(res)
    out=value["content"]
    if out not in ("A","B","?"):
        raise ValueError(value)
    return out


def oracle(wire):
    *x, ref, flag = CODEC.unpack(bytes.fromhex(wire))
    if flag!=3 or not sum(x):
        return "?"
    return "A" if (sum(x) > 0)==bool(ref) else "B"


def run(folder, port):
    if urlsplit(port).hostname not in ("127.0.0.1","localhost","::1"):
        raise ValueError("Use only a local llama.cpp server.")
    def load(name):
        return {x["id"]:x for line in (folder/name).read_text().splitlines() if (x:=json.loads(line))}
    a,b=load("inputs.jsonl"),load("sealed_labels.jsonl")
    assert a.keys()==b.keys()
    groups = sorted({r["group"] for r in b.values()},
                    key=lambda x:sha256(f"emff-host-pilot-v1:{x}".encode()).digest())[:12]
    keys=[key for key, y in b.items() if y["group"] in groups]
    assert len(keys)==288
    wires={k:a[k]["record_hex"] for k in keys}
    tasks={(k,t,r):prompt(wires[k],t,r) for k,t,r in product(keys,(0,1),REPS)}
    prompts=sorted(set(tasks.values()),key=lambda p:sha256(p.encode()).digest())
    with ThreadPoolExecutor(max_workers=4) as pool:
        responses=dict(zip(prompts,pool.map(lambda p:infer(port,p),prompts)))
    totals=defaultdict(Counter)
    groups_agg=defaultdict(dict)
    for k,t,r in tasks:
        lbl=b[k]
        score="A" if lbl["oracle_first"] else "B"
        phys="A" if lbl["physical_first"] else "B"
        name=f"{r}/{lbl['arm']}"
        o=responses[tasks[k,t,r]]
        z=totals[(t,name)]
        z.update({"count":1,"oracle_correct":int(o==score),"physical_correct":int(o==phys),
                  "strict_wire_correct":int(o==oracle(wires[k])),o:1})
        if t==1:
            other=responses[tasks[k,0,r]]
            q=groups_agg[name].setdefault(lbl["group"], [0,0])
            q[0]+=int(o==other); q[1]+=1
    return dict(groups=groups, unique_prompts=len(prompts), rows_per_setting=len(keys),
                metrics={str(t):{name:dict(z) for (u,name),z in sorted(totals.items()) if u==t} for t in (0,1)},
                phrasing_agreement={name:{str(g):z for g,z in sorted(xx.items())}
                                    for name,xx in sorted(groups_agg.items())})


if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1]),sys.argv[2]),sort_keys=True,indent=2))
