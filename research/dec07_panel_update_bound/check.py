"""Exact, exhaustive small tables; no random numerical test."""
import itertools
import json
from fractions import Fraction as F

STATES=((0,0),(1,0),(0,1),(1,1))

def parties(w):
    return w[1]+w[3],w[2]+w[3]

def choice(w):
    mode=tuple(int(2*p>sum(w)) for p in parties(w))
    return STATES.index(mode)

def scores(w,v):
    return tuple(sum(a for a,y in zip(w,STATES) if y[i]==STATES[v][i]) for i in range(2))

def effect(a,b):
    p=tuple(x+y for x,y in zip(a,b))
    old, av, bv=map(choice,(p,a,b))
    joint_loss=p[old]-a[av]-b[bv]
    after=tuple(x+y for x,y in zip(scores(a,av),scores(b,bv)))
    before=scores(p,old)
    gains=tuple(x-y for x,y in zip(after,before))
    switch_mass=(sum(a) if av!=old else 0)+(sum(b) if bv!=old else 0)
    return joint_loss,gains,switch_mass

def rows(n):
    for a in range(n+1):
        for b in range(n+1-a):
            for c in range(n+1-a-b):
                yield a,b,c,n-a-b-c

def run():
    count=both=0
    high=F(0)
    for n in range(1,13):
        rr=list(rows(n))
        for a,b in itertools.product(rr,repeat=2):
            d,g,w=effect(a,b)
            assert 2*d<=w and min(g)>=0
            count+=1
            if min(g)>0:
                high=max(high,F(d,2*n))
                both+=1
    example={}
    for m in (5,10,100,10000):
        a=(m-1,3,0,m-2); b=(m-1,0,3,m-2)
        d,g,w=effect(a,b)
        assert (d,g,w)==(2*m-8,(2,2),4*m)
        example[m]=dict(panel_drop=str(F(d,w)),each_bit_gain=str(F(g[0],w)))
    return dict(tables=count,strict_gain_tables=both,max_strict_example_drop_at_small_sizes=str(high),example=example)

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
