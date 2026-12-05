"""Exact binary64 shared scalar gain ceiling for held-out WiAR-B replay."""
import hashlib
import itertools
import json
import re
import sys
from collections import Counter
from pathlib import Path
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "dec05_wiar_transfer"))
from transfer import cls, LAGS, KEEP, PANELS, ANCHOR, records
from rarread import members

DIGEST="d1cf536d7695bb6f20442575c8a83d51a998d89b3e24046d19ca17086415106f"
END=np.uint64(0x7ff0000000000000)

def thresholds(m,t):
    """First nonnegative finite binary64 gain whose rounded product is >= t.
    END is an exclusive sentinel; no multiplication evaluates it."""
    lo=np.zeros((len(m),len(t)),dtype=np.uint64)
    hi=np.full_like(lo,END)
    with np.errstate(over="ignore",under="ignore"):
        while np.any(lo<hi):
            mid=lo+(hi-lo)//np.uint64(2)
            gain=np.minimum(mid,END-np.uint64(1)).view(np.float64)
            qualified=m[:,None]*gain>=t[None,:]
            lo,hi=np.where((lo<hi)&~qualified,mid+np.uint64(1),lo),np.where((lo<hi)&qualified,mid,hi)
    return np.column_stack([np.zeros(len(m),dtype=np.uint64),lo,np.full(len(m),END,dtype=np.uint64)])

def overlap(lo,hi):
    edges=Counter()
    for a,b in zip(lo,hi):
        if a<b:
            edges[int(a)]+=1
            edges[int(b)]-=1
    live=best=arg=0
    for k,delta in sorted(edges.items()):
        live+=delta
        if live>best:
            best,arg=live,k
    assert live==0
    return best,arg

def present(m,t,truth):
    return (np.sort(cls(m,t)[PANELS],axis=1)==truth).all(axis=1)

def verify_toy():
    # Every candidate in a finite domain checked by direct prediction.
    ct=0
    t=np.array([0.5,2.])
    for m1,m2 in itertools.product((0.,.5,1.,2.),repeat=2):
        m=np.array([m1,m2])
        for tj in (t,np.array([1.,1.]),np.array([0.,1.])):
            edges=thresholds(m,tj)
            for target in itertools.product(range(3),repeat=2):
                a=edges[np.arange(2),target].max()
                b=edges[np.arange(2),np.array(target)+1].min()
                for g in (0.,.25,.5,1.,2.,4.,np.nextafter(1.,0.),np.nextafter(1.,2.)):
                    k=np.float64(g).view(np.uint64)
                    assert bool(a<=k<b)==bool(np.all(cls(m*g,tj)==target))
                    ct+=1
    for ints in itertools.product(((0,0),(0,1),(1,2),(0,2),(2,3)),repeat=4):
        lo,hi=np.array(ints).T
        best,k=overlap(lo,hi)
        assert best==max(int(((lo<=x)&(x<hi)).sum()) for x in range(4))
        assert best==int(((lo<=k)&(k<hi)).sum())
        ct+=1
    return ct

def run(path):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==DIGEST
    rows={}; exclusions=[]; seen=set()
    counts={l:Counter() for l in LAGS}; witnesses={}
    dropped_zero=0
    for name,raw in members(path):
        a,j=map(int,re.search(r"a(\d+)_(\d+)",Path(name).name).groups())
        if a not in range(12,17):
            continue
        assert (a,j) not in seen
        seen.add((a,j))
        try:
            # Exclusion is based on frame format only.
            frames=list(records(raw))
        except AssertionError:
            exclusions.append([a,j,"frame format"])
            continue
        if len(frames)<49 or not all(nt==1 for _,nt,_ in frames):
            exclusions.append([a,j,"mode or length"])
            continue
        rows[a,j]=np.abs(np.stack([v for _,_,v in frames]))
    assert seen=={(a,j) for a in range(12,17) for j in range(1,31)}
    for (activity,trial),amp in sorted(rows.items()):
        for ref in range(32,len(amp)-16,32):
            old=amp[ref]
            if old[ANCHOR]==0:
                dropped_zero+=1
                continue
            t=np.quantile(old[KEEP],[1/3,2/3],method="linear")
            old_rank=np.take_along_axis(PANELS,np.argsort(old[PANELS],axis=1),axis=1)
            edges=thresholds(old,t)
            for lag in LAGS:
                future=amp[ref+lag]
                truth=np.sort(cls(future,t)[PANELS],axis=1)
                obs=future[ANCHOR]/old[ANCHOR]
                base=present(old,t,truth)
                update=present(old*obs,t,truth)
                low=edges[old_rank,truth].max(axis=1)
                high=edges[old_rank,truth+1].min(axis=1)
                assert np.array_equal(base,(low<=np.float64(1).view(np.uint64))&(np.float64(1).view(np.uint64)<high))
                assert np.array_equal(update,(low<=obs.view(np.uint64))&(obs.view(np.uint64)<high))
                oracle,bits=overlap(low,high)
                win=np.uint64(bits).view(np.float64)
                with np.errstate(over="ignore"):
                    assert present(old*win,t,truth).sum()==oracle
                b,u=int(base.sum()),int(update.sum())
                individual=int((low<high).sum())
                assert max(b,u)<=oracle<=individual
                counts[lag].update(opportunities=1,panels=len(base),old=b,observed=u,
                    hindsight_switch=max(b,u),shared_oracle=oracle,individual_oracle=individual,
                    actual_read_improves=int(u>b),actual_read_harms=int(u<b),
                    actual_read_ties=int(u==b),operator_irrecoverable=len(base)-individual,
                    oracle_no_gain_over_old=int(oracle==b))
                if lag not in witnesses and individual>oracle>=max(b,u)+3:
                    witnesses[lag]=dict(activity=activity,trial=trial,reference=ref,
                        thresholds=t.tolist(),actual_gain=float(obs),best_shared_gain=float(win),
                        old_correct=b,observed_correct=u,shared_correct=oracle,
                        individually_reachable=individual)
    return dict(sha256=DIGEST,trials_used=len(rows),format_exclusions=sorted(exclusions),
        excluded_zero_anchors=dropped_zero,by_lag=counts,witness=witnesses,
        numerical_test_cases=verify_toy())
if __name__=="__main__":
    assert len(sys.argv)==2
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True,allow_nan=False))
