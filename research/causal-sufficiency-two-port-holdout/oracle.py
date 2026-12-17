"""Exact search; test the semantics of receipts, not Latin or domination criteria."""
from fractions import Fraction as Q
from itertools import product
import json
centers = [Q(1,32),Q(17,32),Q(33,32)]
eps = Q(1,16)
worlds = tuple(product(range(3),repeat=2))
def possible(load_x, load_y, read):
    bins = {}
    for x,y in worlds:
        mem = load_y[load_x[x]][y]
        for key in (0,1):
            value = centers[(x,y)[key]]
            obs = (x,y)[1-key] if read else None
            group = (mem,key,obs)
            low,high = bins.get(group,(value-eps,value+eps))
            lo,hi = max(low,value-eps),min(high,value+eps)
            if lo>hi: return None
            bins[group]=(lo,hi)
    return len(bins)
def search(k,flip,read):
    states = tuple(range(k))
    reach = lambda x,y: (x^y).bit_count() <= 1 if flip else True
    starts = tuple(y for y in states if reach(0,y))
    n=success=0
    best=None
    for old in product(starts,repeat=3):
        active=sorted(set(old))
        domain=[tuple(j for j in states if reach(i,j)) for i in active]
        for vs in product(*(tuple(product(s,repeat=3)) for s in domain)):
            move=dict(zip(active,vs))
            n+=1
            if possible(old,move,read) is None: continue
            success+=1
            result=(max(len(active),len(set().union(*map(set,vs)))),old,vs)
            if best is None or result<best: best=result
    return dict(k=k,flip=flip,read=read,programs=n,success=success,best=best)
rows=[search(k,False,True) for k in (1,2,3)] + [search(4,True,read) for read in (True,False)]
assert [r['best'] and r['best'][0] for r in rows]==[None,None,3,4,None]
# Static oracle for no read, all arbitrary pairs conflict under one of the two questions.
assert all(any(abs(centers[u[i]]-centers[v[i]])>2*eps for i in (0,1))
           for u in worlds for v in worlds if u!=v)
print(json.dumps(rows, indent=2))
