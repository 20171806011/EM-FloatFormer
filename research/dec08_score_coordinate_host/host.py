"""Probe a frozen host using balanced physical scores from public recorded WAVs."""
from collections import defaultdict
from decimal import Decimal
import hashlib
import json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys
import urllib.request

VARIANTS=("db","millidb","shifted_db","erased")
INPUT_SHA="466932fbe4cddbd973c19feb02cb5c955ecfd585cec3f9f0a6bf8fb15b1e4e01"
SYSTEM="Compare recorded signal scores. The larger signed number is the higher score. Answer only A or B."

def cases(path):
    raw=Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==INPUT_SHA
    rows=json.loads(raw,parse_float=Decimal)
    out=[]
    for r in rows:
        m=r["strongest"]
        for j,b in enumerate(m["sham_db"]):
            a=m["optical_db"]
            if a==b:
                continue
            out.append((r["event"],j,a,b))
    return out

def prompt(k,a,b):
    if k=="erased":
        A=B="not supplied"
    elif k=="millidb":
        A,B=f"{int(a*1000)} mdB",f"{int(b*1000)} mdB"
    else:
        offset=40 if k=="shifted_db" else 0
        A,B=(f"{n-offset:.3f} dB" for n in (a,b))
    user=f"A: {A}\nB: {B}\nWhich has the higher recorded score?"
    return f"<|im_start|>system\n{SYSTEM}<|im_end|>\n<|im_start|>user\n{user}<|im_end|>\n<|im_start|>assistant\n"

def run(endpoint,path,subset=False):
    rows=cases(path)
    if subset:
        rows=[r for i,r in enumerate(rows) if i in (0,17,31,53)]
    jobs=[(e,j,k,rot,a,b) for e,j,x,y in rows for k in VARIANTS
          for rot,(a,b) in enumerate(((x,y),(y,x)))]
    def request(job):
        e,j,k,s,a,b=job
        q={"prompt":prompt(k,a,b),"n_predict":1,"n_probs":40,"temperature":-1.0,
           "cache_prompt":False,"stream":False,"seed":9023}
        h=urllib.request.Request(endpoint+"/completion",data=json.dumps(q).encode(),
                                  headers={"Content-Type":"application/json"})
        with urllib.request.urlopen(h,timeout=120) as f:
            r=json.load(f)
        z={x["token"]:x["logprob"] for x in r["completion_probabilities"][0]["top_logprobs"]}
        return dict(event=e,pair=j,format=k,swap=s,truth_A=a>b,greedy=r["content"],
                    a=round(z["A"],7) if "A" in z else None,b=round(z["B"],7) if "B" in z else None)
    with ThreadPoolExecutor(max_workers=2) as p:
        return list(p.map(request,jobs))

def stat(rows):
    result={}
    halfcredit=lambda x: int(x>0)+.5*int(x==0)
    for k in VARIANTS:
        rr=[z for z in rows if z["format"]==k]
        groups=defaultdict(list)
        for z in rr:
            if z["a"] is not None and z["b"] is not None:
                groups[(z["event"],z["pair"])].append(z)
        correct=0; neutral=0; by=defaultdict(list); sum_margin=0.
        complete=0
        for key, group in groups.items():
            if len(group)!=2: continue
            x,y=sorted(group,key=lambda z:z["swap"])
            assert x["truth_A"]!=y["truth_A"]
            d=((x["a"]-x["b"])-(y["a"]-y["b"]))*(1 if x["truth_A"] else -1)/2
            hit=halfcredit(d)
            complete+=1
            correct+=hit
            neutral+=int(d==0)
            by[key[0]].append(hit)
            sum_margin+=d
        result[k]=dict(rows=len(rr),label_token_greedy_correct=sum(
            z["greedy"]==("A" if z["truth_A"] else "B") for z in rr),
            greedy_other=sum(z["greedy"] not in ("A","B") for z in rr),
            single_logodds_correct=sum(halfcredit((z["a"]-z["b"])*(1 if z["truth_A"] else -1))
                                   for z in rr if z["a"] is not None and z["b"] is not None),
            both_tokens_present=sum(z["a"] is not None and z["b"] is not None for z in rr),
            complete_pairs=complete,paired_correct=correct,paired_ties=neutral,
            paired_true_signed_margin_mean=round(sum_margin/complete,6),
            paired_correct_by_event={k:[sum(v),len(v)] for k,v in by.items()})
    return result

if __name__=="__main__":
    if sys.argv[1]=="score":
        rr=json.loads(Path(sys.argv[2]).read_text())
    else:
        rr=run(sys.argv[1],sys.argv[2],len(sys.argv)>4 and sys.argv[4]=='subset')
        Path(sys.argv[3]).write_text(json.dumps(rr,separators=(",",":"))+"\n")
    print(json.dumps(stat(rr),indent=2,sort_keys=True))
