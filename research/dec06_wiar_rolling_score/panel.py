"""Exact cyclic panel scoring for the established WiAR replay."""
import argparse
from itertools import product
import json
from pathlib import Path
import statistics
import sys
import time
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dec06_wiar_shaped_update"))
from shaped import COLS, LAGS, KEEP, ANCHOR, examples, projections, train

ORDER=COLS[:,0]
W=np.array([0,1,7], dtype=np.uint8)

def sorted_match(a,b):
    return (np.sort(a[:,COLS],axis=-1)==np.sort(b[:,COLS],axis=-1)).all(axis=-1)

def cyclic_code(a):
    first=W[a[:,ORDER]]
    ext=np.concatenate([first,first[:,:5]],axis=1)
    s=np.cumsum(ext,axis=1,dtype=np.uint8)
    out=s[:,5:].copy()
    out[:,1:]-=s[:,:-6]
    return out

def coded_match(a,b):
    return cyclic_code(a)==cyclic_code(b)

def grades(x,t):
    return (x[:,:,None]>=t[:,None,:]).sum(-1)

def load(paths):
    raw={}; counters={}
    for g,f in zip("ABCDEF",paths):
        raw[g],counters[g]=examples(g,f)
    old,past,y=(np.concatenate([raw[g][i] for g in "BDEF"]) for i in (1,2,3))
    batch=[]
    for ix,l in enumerate(LAGS):
        model=train(old,past,y[:,ix])
        for g in "AC":
            meta,h,p,truth,t=raw[g]
            target=truth[:,ix]
            yy=target[:,KEEP]
            for tag,hyp in projections(meta,h,p,target[:,ANCHOR],model).items():
                batch.append((str(l),g,tag,yy,hyp,t,grades(yy,t),grades(hyp,t)))
    return batch,counters

def verify(batch,counters,reference):
    assert np.array_equal(COLS,np.array([np.roll(ORDER,-i)[:6] for i in range(29)]))
    exhaust={}
    for v in product(range(3),repeat=6):
        code=sum(int(W[x]) for x in v)
        expected=tuple(sorted(v))
        old=exhaust.setdefault(code,expected)
        assert old==expected
    out={}
    n=0
    for l,g,tag,y,p,t,ya,pa in batch:
        assert ((ya>=0)&(ya<=2)&(pa>=0)&(pa<=2)).all()
        s,c=sorted_match(ya,pa),coded_match(ya,pa)
        assert np.array_equal(s,c)
        n+=c.size
        assert int(c.sum())==reference["results"][l][g][tag]["panels_correct"]
        assert int((ya==pa).sum())==reference["results"][l][g][tag]["bins_correct"]
        out.setdefault(l,{}).setdefault(g,{})[tag]=int(c.sum())
    assert counters==reference["counts"]
    return dict(all_panel_flags_match=n, cases=len(batch), exhaustive_grade_sequences=3**6,
                distinct_panel_multisets=len(exhaust), panel_correct=out)

def timing(batch,rounds=16):
    def go(fn,scoped):
        n=0
        for _,_,_,y,p,t,ya,pa in batch:
            if scoped=="grades_and_panel_flags":
                ya,pa=grades(y,t),grades(p,t)
            n+=int(fn(ya,pa).sum())
        return n
    out={}
    for scope in ("panel_flags","grades_and_panel_flags"):
        both={"sorted":[],"coded":[]}
        fns=dict(sorted=sorted_match,coded=coded_match)
        assert go(sorted_match,scope)==go(coded_match,scope) # warmup
        for i in range(rounds):
            totals=[]
            for key in (("sorted","coded") if i%2==0 else ("coded","sorted")):
                w0=time.perf_counter_ns(); c0=time.process_time_ns()
                totals.append(go(fns[key],scope))
                c=time.process_time_ns()-c0; w=time.perf_counter_ns()-w0
                both[key].append(dict(cpu_ns=c,wall_ns=w))
            assert totals[0]==totals[1]
        out[scope]=dict(runs=both,
            wall_median_speedup=statistics.median(t["wall_ns"] for t in both["sorted"])/
                                statistics.median(t["wall_ns"] for t in both["coded"]),
            cpu_median_speedup=statistics.median(t["cpu_ns"] for t in both["sorted"])/
                               statistics.median(t["cpu_ns"] for t in both["coded"]))
    return out

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--timing",action="store_true")
    p.add_argument("archives",nargs=6)
    a=p.parse_args()
    batch,cnt=load(a.archives)
    ref=Path(__file__).resolve().parent.parent/"dec06_wiar_shaped_update"/"results.json"
    v=verify(batch,cnt,json.loads(ref.read_text()))
    print(json.dumps(timing(batch) if a.timing else v,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
