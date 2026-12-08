"""Rescore support for the signed-vs-magnitude interpretation."""
from collections import defaultdict
import json
from pathlib import Path
import sys
from host import cases, VARIANTS
from audit import verify

def run(data,artifact):
    rows=verify(data,artifact)
    z=[r["a"]-r["b"] for r in rows if r["format"]=="erased"
       and r["a"] is not None and r["b"] is not None]
    assert len(z)==sum(r["format"]=="erased" for r in rows) and len(set(z))==1
    bias=z[0]
    truth={(e,j):(a,b) for e,j,a,b in cases(data)}
    by=defaultdict(lambda:defaultdict(int))
    scores={}
    def eq(x, expected): return 0.5 if x==0 else float((x>0)==expected)
    for k in VARIANTS:
        rr=[r for r in rows if r["format"]==k]
        out=scores[k]=dict(always_A=sum(r["greedy"]=="A" for r in rr),
                           erased_centered_correct=sum(eq(r["a"]-r["b"]-bias,r["truth_A"]) for r in rr))
        if k!="shifted_db": continue
        pp={(r["event"],r["pair"],r["swap"]):r["a"]-r["b"] for r in rr}
        for key,(a,b) in truth.items():
            a-=40; b-=40; sign="both_negative" if max(a,b)<0 else ("both_positive" if min(a,b)>0 else "cross_or_zero")
            d=pp[*key,0]-pp[*key,1]
            cell=by[sign]; cell["n"]+=1; cell["signed_correct"]+=eq(d,a>b)
            cell["magnitude_correct"]+=eq(d,abs(a)>abs(b))
    return dict(erased_bias=bias,by_format=scores,shifted_by_sign=by)

if __name__=="__main__":
    print(json.dumps(run(*sys.argv[1:]),sort_keys=True,indent=2))
