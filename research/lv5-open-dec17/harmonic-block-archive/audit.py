from fractions import Fraction as F
from collections import defaultdict
from math import log,log2,gcd
import json

def h(x):
    if x in (0,1):return 0.
    return -x*log(x)-(1-x)*log(1-x)
def arrangement(ds,ps):
    edges=sorted({F(i,d*p) for d,p in zip(ds,ps) for i in range(d*p+1)})
    law=defaultdict(F)
    parts=[]
    for a,b in zip(edges,edges[1:]):
        v=(a+b)/2
        z=tuple(int(((d*v)%1)*p) for d,p in zip(ds,ps))
        law[z]+=b-a
    assert sum(law.values())==1
    prev={():F(1)};total=0
    for j,p in enumerate(ps):
        onward=defaultdict(F)
        for z,a in law.items():onward[z[:j+1]]+=a
        actual=sum(sum(abs(onward.get((*z,x),F(0))-v/p) for x in range(p))
                           for z,v in prev.items())/2
        bound=F(1+sum(d*P for d,P in zip(ds[:j],ps[:j])),ds[j])
        if j==0: assert actual==0
        assert actual<=bound
        corr=sum(float(a)*log(float(a*p/prev[z[:-1]])) for z,a in onward.items())
        assert corr<=h(float(actual))+float(actual)*log(p-1)+1e-12
        parts.append(dict(j=j,conditional_TV=str(actual),boundary_bound=str(bound),
                          conditional_entropy_loss=corr))
        total+=corr;prev=onward
    exact=sum(float(a)*log(float(a*__import__('math').prod(ps))) for a in law.values())
    assert abs(total-exact)<1e-11
    return dict(starts=ds,sector_counts=ps,atoms=len(law),parts=parts,total_correlation=exact)

rows=[arrangement([1,8,64],[8,8,8]),arrangement([1,17,127],[4,5,6]),
      arrangement([1,31,997],[8,8,8])]
assert all(x['conditional_TV']=='0' for x in rows[0]['parts'])
assert any(x['conditional_TV']!='0' for x in rows[1]['parts'])

chains=[]
for q,K,H in [(17,5,16),(11,8,10),(31,7,28)]:
    S=sorted(l*q**j for j in range(K) for l in range(1,H+1))
    assert len(S)==K*H
    d=[]
    for i,s in enumerate(S):
        d.append(1+max((v for r,v in zip(S[:i],d) if s%r==0),default=0))
    true=max(d);pred=K+H.bit_length()-1
    assert true==pred
    chains.append(dict(q=q,K=K,H=H,menu=len(S),longest_divisible=true))
print(json.dumps(dict(exact_interval_fixtures=rows,longest_divisible_chains=chains),indent=2))
