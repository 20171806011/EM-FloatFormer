"""Exact independent oracle. It knows the observation images and answer intervals only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
I=range(3)
worlds=list(product(I,repeat=2))

def solve(values, obs, eps, sigma):
    # values[point][query] is a closed interval. obs[point][sensor] is
    # (nominal closed center range, axis queried directly if any).
    modes=('none','cross','pre','post','fixedA','fixedB')
    lists={m:[] for m in modes}
    def same_output(members, q, a):
        if a is None:
            pieces=[values[i][q] for i in members]
            return max(b for _,b in pieces)-min(l for l,_ in pieces)<=2*eps
        thresholds=set()
        for i in members:
            (lo,hi),direct=obs[i][a]
            thresholds.update((lo-sigma,lo+sigma,hi-sigma,hi+sigma))
            if direct==q:
                x,y=values[i][q]
                thresholds.update((x-sigma,x+sigma,y-sigma,y+sigma))
        points=sorted(thresholds)
        points += [(x+y)/2 for x,y in zip(points,points[1:])]
        for r in points:
            pieces=[]
            for i in members:
                (lo,hi),direct=obs[i][a]
                if not lo-sigma<=r<=hi+sigma: continue
                x,y=values[i][q]
                if direct==q:
                    x,y=max(x,r-sigma),min(y,r+sigma)
                if x<=y: pieces.append((x,y))
            if pieces and max(b for _,b in pieces)-min(l for l,_ in pieces)>2*eps:
                return False
        return True
    valid=range(1,1<<len(values))
    for mask in valid:
        ids=[i for i in range(len(values)) if (mask>>i)&1]
        yes=[[same_output(ids,q,a) for a in (0,1)] for q in (0,1)]
        flags=(all(same_output(ids,q,None) for q in (0,1)),
               yes[0][0] and yes[1][1], any(yes[0][a] and yes[1][a] for a in (0,1)),
               all(any(row) for row in yes), yes[0][0] and yes[1][0], yes[0][1] and yes[1][1])
        for m,allowed in zip(modes,flags):
            if allowed: lists[m].append(mask)
    def optimum(options):
        @lru_cache(None)
        def go(rest):
            if not rest: return ()
            pivot=rest&-rest
            return min(((x,)+go(rest^x) for x in options if x&pivot and x&rest==x),key=lambda v:(len(v),v))
        return go((1<<len(values))-1)
    out={}
    for m,options in lists.items():
        part=optimum(options)
        out[m]=dict(states=len(part),valid_subsets=len(options),witness=[[
            worlds[i] for i in range(len(values)) if mask&(1<<i)] for mask in part])
    return out

def grid_bands(centers=False):
    w=F(0) if centers else F(1,16)
    offset=F(1,32) if centers else F(0)
    values=[tuple((F(k,2)+offset,F(k,2)+offset+w) for k in (i,j)) for i,j in worlds]
    # The cross menu uses sensor A for question 1, sensor B for question 2.
    obs=[((a[1],1),(a[0],0)) for a in values]
    return values,obs

def holdout():
    z=[(F(5*i+13*j,52),F(12*i,52)) for i,j in worlds]
    values=[((x,x),(y,y)) for x,y in z]
    obs=[(((x-y,x-y),None),((y,y),None)) for x,y in z]
    return solve(values,obs,F(1,13),F(6,52))

def summary(outputs):
    return {k:v['states'] for k,v in outputs.items()}

check=[("just_below_first",F(7,32)-F(1,1024)),("first_closed_boundary",F(7,32)),
       ("provided",F(1,4)),("just_below_second",F(15,32)-F(1,1024)),
       ("second_closed_boundary",F(15,32)),("above_second",F(1,2))]
bands={k:solve(*grid_bands(),F(1,16),sigma) for k,sigma in check}
centers=solve(*grid_bands(centers=True),F(1,16),F(1,4))
new=holdout()
pre={"none":9,"cross":3,"pre":3,"post":3,"fixedA":3,"fixedB":6}
print(json.dumps(dict(subsets_per_case=511,
    bands_summary={k:summary(v) for k,v in bands.items()},
    given_calibration=bands["provided"],centers_summary=summary(centers),
    holdout_prediction=pre,holdout_matches=summary(new)==pre,holdout=new),indent=2))
