"""First-token effects on a fixed 2x2 reference intervention."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from math import fsum, isfinite
from pathlib import Path
from statistics import mean,median
import sys
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dec06_frozen_host_cpu_pilot"))
from pilot import prompt, REPS


def post(url, path, obj):
    req=Request(url.rstrip("/")+path,json.dumps(obj).encode(),
                {"Content-Type":"application/json"})
    with urlopen(req,timeout=60) as r:
        return json.load(r)


def tokens(url,x):
    return post(url,"/tokenize",{"content":x,"add_special":False,
                                "parse_special":True})["tokens"]


def odds(url,p,top=512):
    prefix=tokens(url,p)
    aa,bb=tokens(url,p+"A"),tokens(url,p+"B")
    assert aa[:-1]==bb[:-1]==prefix and aa[-1]!=bb[-1], "label tokens must append without retokenization"
    ids={"A":aa[-1],"B":bb[-1]}
    data=post(url,"/completion",{"prompt":p,"n_predict":1,"temperature":-1,
              "n_probs":top,"post_sampling_probs":False,"cache_prompt":False,"seed":0})
    out=data["completion_probabilities"][0]["top_logprobs"]
    found={r["id"]:r for r in out}
    expected={k:found[i] for k,i in ids.items()}  # no imputation when absent
    for k,r in expected.items():
        assert r["token"]==k and r["bytes"]==list(k.encode()) and isfinite(r["logprob"])
    la,lb=(expected[k]["logprob"] for k in ("A","B"))
    return la,lb,ids


def run(d,url):
    if urlsplit(url).hostname not in ("127.0.0.1","localhost","::1"):
        raise ValueError("local server only")
    def load(n):
        return {r["id"]:r for l in (d/n).read_text().splitlines() if (r:=json.loads(l))}
    x,y=load("inputs.jsonl"),load("sealed_labels.jsonl")
    assert x.keys()==y.keys()
    groups=sorted({r["group"] for r in y.values()},
                   key=lambda g:sha256(f"emff-host-pilot-v1:{g}".encode()).digest())[:12]
    cells=defaultdict(list)
    prompts=set()
    for k,t,r in product(y,(0,1),REPS):
        yy=y[k]
        if yy["group"] not in groups:
            continue
        p=prompt(x[k]["record_hex"],t,r)
        label=1 if yy["oracle_first"] else -1
        cells[(t,r,yy["arm"],yy["group"])].append((p,label))
        prompts.add(p)
    prompts=sorted(prompts,key=lambda p:sha256(p.encode()).digest())
    results={p:odds(url,p) for p in prompts}  # one slot, sequential requests
    for p in prompts[:4]:
        assert odds(url,p,2048)==results[p]
    all_ids={tuple(sorted(v[2].items())) for v in results.values()}
    assert len(all_ids)==1
    contrasts=defaultdict(dict)
    preferences=defaultdict(list)
    for (t,r,a,g),rows in sorted(cells.items()):
        assert len(rows)==4 and sum(s for _,s in rows)==0
        L=lambda p:results[p][0]-results[p][1]
        c=fsum(s*L(p) for p,s in rows)/4
        if a in {"reference_only","coordinates_only","all_erased"}:
            for p in {p for p,_ in rows}:
                assert sum(s for q,s in rows if p==q)==0
            assert c==0
        contrasts[(t,r,a)][g]=round(c,9)
        preferences[(t,r,a)].append(mean(L(p) for p,_ in rows))
    report={}
    for key,gg in contrasts.items():
        vs=list(gg.values())
        report["/".join(map(str,key))]=dict(
            by_group=gg, mean=round(mean(vs),9), median=round(median(vs),9),
            positive=sum(v>0 for v in vs),negative=sum(v<0 for v in vs),
            zero=sum(v==0 for v in vs),mean_a_minus_b=round(mean(preferences[key]),9))
    return dict(token_ids=dict(next(iter(all_ids))),unique_prompts=len(prompts),
                matched_top512_top2048=4,metrics=report)


if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1]),sys.argv[2]),sort_keys=True,indent=2))
