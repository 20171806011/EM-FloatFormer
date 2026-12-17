from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
import json

def dot(a,b): return (a&b).bit_count()&1
def polydim(B,q): return sum(comb(B,j) for j in range(min(B,q)+1))
def lower(d,b,q,eps):
    z=(1-2*eps)**2 * 2**(d-b)
    return next(B for B in range(1,2**(d-b)+2) if polydim(B,q)>=z)
def plan(m,q):
    k=min(q,max(1,m))
    return [m//k+int(j<m%k) for j in range(k)]
checks=0
for d in range(1,7):
    for b,q in product(range(d+1),range(1,d+2)):
        m=d-b
        for x,u in product(range(2),range(1<<d)):
            for pref in range(1<<b):
                center=x^dot(u,pref)
                raw=u>>b
                if q>=m+1:
                    cells=[center]+[(raw>>i)&1 for i in range(m)]
                    addr=lambda a:[0]+[1+i for i in range(m) if (a>>i)&1]
                else:
                    cells=[]; desc=[]; offset=0
                    for i,k in enumerate(plan(m,q)):
                        desc.append((len(cells),offset,(1<<k)-1))
                        cells += [dot(v,(raw>>offset)&((1<<k)-1))^(center if i==0 else 0) for v in range(1<<k)]
                        offset+=k
                    addr=lambda a:[start+((a>>off)&mask) for start,off,mask in desc]
                for a in range(1<<m):
                    calls=addr(a)
                    assert len(calls)<=q
                    assert sum(cells[j] for j in calls)%2==x^dot(u,(a<<b)|pref)
                    checks+=1
# Every two-cell deterministic encoder of the 8 (X,U) raw words.
# A one-read MAP decoder picks the best of either coordinate; two reads see both.
best=[0,0]
for labels in product(range(4),repeat=8):
    v=[]
    for a in range(4):
        accum=[0]*4
        for u_and_x,z in enumerate(labels):
            accum[z]+=(-1)**((u_and_x>>2)^dot(u_and_x,a))
        one=max(abs(accum[0]+accum[1])+abs(accum[2]+accum[3]),
                abs(accum[0]+accum[2])+abs(accum[1]+accum[3]))
        v.append((one,sum(map(abs,accum))))
    for j in range(2):
        assert sum(t[j]**2 for t in v)<=64*polydim(2,j+1)
        best[j]=max(best[j],sum(t[j] for t in v))
assert all(v<32 for v in best)
examples=[]
for b,q in [(0,2),(0,3),(2,2)]:
    m=8-b
    examples.append(dict(b=b,q=q,error_cap='1/8',lower=lower(8,b,q,F(1,8)),
                         split_upper=sum(1<<k for k in plan(m,q))))
assert [(r['lower'],r['split_upper']) for r in examples]==[(17,32),(10,20),(8,16)]
noise=[]
for w in (0,2):
    p=F(1,8)
    got=sum((p**sum(v)*(1-p)**(len(v)-sum(v)) for v in product(range(2),repeat=w+1) if sum(v)%2),F())
    assert got==(1-(1-2*p)**(w+1))/2
    noise.append(str(got))
print(json.dumps(dict(examples=examples,queries=checks,nonlinear_encoders=4**8,
   small_optimal_pooled_errors=[str((1-F(x,32))/2) for x in best],source_noise_errors=noise),indent=2))
