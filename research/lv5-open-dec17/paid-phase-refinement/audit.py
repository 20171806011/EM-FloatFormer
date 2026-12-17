from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
from math import pi,sin,ceil,log2
import json

def length(S,a,b):
    return sum(max(F(0),min(b,u)-max(a,l)) for l,u in S)
def quantiles(S,J):
    total=sum(u-l for l,u in S)
    out=[F(0)]
    for j in range(1,J):
        p=total*j/J
        for l,u in S:
            if p<=u-l:
                out.append(l+p);break
            p-=u-l
    return out+[F(1)]
S=[(F(0),F(1,7)),(F(2,7),F(3,7)),(F(5,7),F(1))]
total=length(S,0,1);J=13;L=4;P=71
Q=quantiles(S,J)
assert all(length(S,a,b)==total/J for a,b in zip(Q,Q[1:]))
maxbad=0; partitions=0
for cuts in combinations((F(i,16) for i in range(1,16)),L-1):
    bad=sum(any(l<t<u for t in cuts) for l,u in zip(Q,Q[1:]))
    maxbad=max(bad,maxbad)
    assert F(bad,J)<=F(L-1,J)
    partitions+=1
W=[(a,b) for a,b in zip(Q,Q[1:])]
modal=[]
for a,b in W:
    d=[length(S,max(a,F(i,P)),min(b,F(i+1,P))) for i in range(P)]
    assert sum(d)==total/J
    i=max(range(P),key=lambda i:d[i])
    modal.append((i,d[i]/total))
bins={i for i,w in modal}
union=sum(length(S,F(i,P),F(i+1,P)) for i in bins)/total
capt=sum(w for i,w in modal)
assert union>=capt and len(bins)<=J

rows=[]
for H in [8,32,128,512,2048]:
    A=ceil(log2(2*H))
    for label,L0 in [("adaptive",1<<A),("fixed",A+1)]:
        nf=ceil(2*H/L0); full=L0*nf
        utility=min((sin(pi*k/full)/(pi*k/full))**2 for k in range(1,H+1))
        assert utility>=4/pi**2-1e-14
        rows.append(dict(H=H,A=A,menu=label,coarse=L0,subcells=nf,
                   stored_bits_per_block=ceil(log2(nf)),utility_min=utility))
print(json.dumps(dict(exact_posterior_quantiles=J,mode_partition_checks=partitions,
          max_straddling=maxbad,modal_union_mass=str(union),modal_capture=str(capt),
          prior_union_bound=str(F(J,P)),construction_examples=rows),indent=2))
