"""Exact grouped abstention audit on the archived two-record selector."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction
import hashlib,json,pathlib
from itertools import combinations
from urllib.request import urlopen

SHA="ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17"
URL=("https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"
     "34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/fixtures.json")
METRICS=("edited_full","current_both_full","edited_label","edited_tile")

def render(x,k):
    assert type(x) is int and 0<=x<64
    return f"{'AB'[x&1]}@{32*k+(x>>1):02}"

def movement(a,b):
    """Detector-only function; no truth, parent or recording inputs."""
    return int(a[0]!=b[0]) + int(a[2:]!=b[2:])

def bundles(f):
    assert not f["missing"]
    ins={d["id"]:d for d in f["inputs"]}
    assert len(ins)==4
    rows={}
    for s in f["states"]:
        p,w=s["id"],s["world"]
        assert (p,w) not in rows and p in ins and w in ("00","01","10","11")
        codes=tuple(s["codes"])
        rr=[render(v,i) for i,v in enumerate(codes)]
        fmt=int.from_bytes(bytes.fromhex(s["packed_hex"]),"little")
        assert len(rr)==2 and rr==s["read"] and fmt>>12==0 and (fmt&63,fmt>>6)==codes
        gt=[render(2*ins[p]["locations"][k][int(v)]+int(v),k) for k,v in enumerate(w)]
        assert s["truth"]==gt
        rows[p,w]=(rr,gt)
    ks=set(); groups=defaultdict(list)
    for e in f["edges"]:
        p,a,b,k=e["id"],e["old"],e["new"],e["key"]
        assert (p,a,b,k) not in ks and k in (0,1)
        ks.add((p,a,b,k))
        before,_=rows[p,a]; after,truth=rows[p,b]
        assert e["patch"]==after[k] and after[1-k]==before[1-k]
        quality=movement(before[k],after[k])
        edited=after[k];target=truth[k]
        obs=(quality,(int(edited==target),int(after==truth),int(edited[0]==target[0]),int(edited[2:]==target[2:])),(a,b))
        groups[p,k,*sorted((a,b))].append(obs)
    got=defaultdict(list)
    for (p,k,a,b),v in sorted(groups.items()):
        assert len(v)==2 and set(x[2] for x in v)=={(a,b),(b,a)} and len({x[0] for x in v})==1
        got[p].append({"edited_key":k,"world_pair":[a,b],"movement":v[0][0],
                       "correct":{m:sum(xx[1][j] for xx in v) for j,m in enumerate(METRICS)}})
    assert len(ks)==32 and len(got)==4 and all(len(v)==4 for v in got.values())
    return dict(got)

def rational(f):
    return {"exact":str(f),"value":float(f)}

def level(gs,t):
    return [z for z in gs if z["movement"]>=t]

def stat(z):
    return {"directions":2*len(z),"correct":{m:sum(v["correct"][m] for v in z) for m in METRICS}}

def fit(groups,held):
    train=[z for parent,items in groups.items() if parent!=held for z in items]
    ranks=[]; table={}
    for t in range(3):
        xs=level(train,t); score=stat(xs)
        n=score["directions"]
        utility=2*score["correct"]["edited_full"]-n
        eligible=n>=len(train) # directed train denominator = 2*len(train)
        if eligible:ranks.append((utility,n,-t))
        table[str(t)]={"eligible":eligible,"train_directions_retained":n,"train_utility":utility}
    return -max(ranks)[2],table

def summarize(groups,thresholds):
    fold={}; total=Counter(); correct=Counter(); reject=Counter()
    baseline={m:Fraction(0) for m in METRICS}
    reference={m:Counter({0:1}) for m in METRICS}
    for p,gs in groups.items():
        t=thresholds[p]
        keep=level(gs,t); drop=[z for z in gs if z["movement"]<t]
        x=stat(keep); y=stat(drop)
        row={"threshold":t,"accepted":x,"abstained":y,"same_coverage_random":{}}
        total["accepted"]+=x["directions"];total["abstained"]+=y["directions"]
        correct.update(x["correct"]);reject.update(y["correct"])
        for m in METRICS:
            vals=Counter(sum(z["correct"][m] for z in combo) for combo in combinations(gs,len(keep)))
            exp=Fraction(sum(v*k for v,k in vals.items()),vals.total())
            baseline[m]+=exp
            now=Counter()
            for a,ca in reference[m].items():
                for b,cb in vals.items():now[a+b]+=ca*cb
            reference[m]=now
            row["same_coverage_random"][m]=rational(exp)
        fold[p]=row
    return {"folds":fold,"directions":dict(total),"accepted_correct":dict(correct),
            "abstained_would_be_correct":dict(reject),
            "same_coverage_random_correct":{m:rational(x) for m,x in baseline.items()},
            "same_coverage_random_distribution":{m:dict(sorted(v.items())) for m,v in reference.items()},
            "accepted_accuracy":{m:rational(Fraction(correct[m],total["accepted"])) if total["accepted"] else None for m in METRICS}}

def main(f):
    B=bundles(f); cv={}; training={}
    for p in B:
        cv[p],training[p]=fit(B,p)
    schemes={"always":{p:0 for p in B},"any_move":{p:1 for p in B},"both_move":{p:2 for p in B},"hold_parent_cv":cv}
    return {"source_sha256":SHA,"source_url":URL,"parents":B,
            "training_selection":training,"results":{k:summarize(B,r) for k,r in schemes.items()}}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--input",type=pathlib.Path,default=pathlib.Path(__file__).parent/"upstream/fixtures.json")
    p.add_argument("--download",action="store_true")
    a=p.parse_args()
    if not a.input.exists() and a.download:
        with urlopen(URL,timeout=30) as res:buf=res.read(30000)
        assert hashlib.sha256(buf).hexdigest()==SHA
        a.input.parent.mkdir(exist_ok=True,parents=True)
        a.input.write_bytes(buf)
    else:buf=a.input.read_bytes()
    assert hashlib.sha256(buf).hexdigest()==SHA
    print(json.dumps(main(json.loads(buf)),indent=2,sort_keys=True))
