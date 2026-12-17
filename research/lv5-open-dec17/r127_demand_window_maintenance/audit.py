from fractions import Fraction as F
from functools import cache
from math import comb
from itertools import product
import json

def c(n,k): return comb(n,k) if 0<=k<=n else 0
def pmf(n,k,p): return c(n,k)*p**k*(1-p)**(n-k)
def closed(m,v,d,S,B,p):
    N=m-v
    s=min(S,N)
    out=F(0)
    for x in range(s+1):
        rest=N-s-min(N-s,max(B-x,0))
        for y in range(rest+1):
            u=max(x-B,0)+y
            out+=pmf(s,x,p)*pmf(rest,y,p)*F(c(m-u,d),c(m,d))
    return out
@cache
def optimum(p,d,g,bad,u,S,B):
    m=g+bad+u
    opts=[sum(pmf(u,y,p)*F(c(g+u-y,d),c(m,d)) for y in range(u+1))]
    if S and u:
        opts.append(p*optimum(p,d,g,bad+1,u-1,S-1,B)+(1-p)*optimum(p,d,g+1,bad,u-1,S-1,B))
    if B and bad:
        opts.append(optimum(p,d,g+1,bad-1,u,S,B-1))
    if B and u:
        opts.append(optimum(p,d,g+1,bad,u-1,S,B-1))
    return max(opts)

out={}
for p in (F(1,4),F(1,2),F(2,3)):
    cases=0
    for m in range(1,7):
        for v,d,S,B in product(range(m+1),range(1,m+1),range(m+1),range(m+1)):
            f=closed(m,v,d,S,B,p)
            assert f==optimum(p,d,v,0,m-v,S,B)
            if d==1:
                assert 1-f>=p*max(m-v-S-B,0)/m
            if d==m and S>=m-v:
                assert f==sum(pmf(m-v,k,p) for k in range(min(m-v,B)+1))
            if v<m:
                assert closed(m,v+1,d,S,B,p)>=f
            cases+=1
    out[str(p)]=cases
groups={}
for durable_0 in range(3):
    probs=[closed(4,v,1,1,1,F(1,2)) for v in (durable_0,2-durable_0)]
    groups[durable_0]=str(min(probs))
assert groups=={0:'11/16',1:'13/16',2:'11/16'}
nohint=closed(8,2,1,1,1,F(1,2))
earlyplacement=closed(4,2,1,1,1,F(1,2))
assert nohint==F(23,32) and earlyplacement==F(15,16)
print(json.dumps({'interleaved_optimum_checks':out,'worst_group_by_durable_split':groups,
                  'no_hint':str(nohint),'hint_before_durable_placement':str(earlyplacement),
                  'exact_early_target':1},indent=2))
