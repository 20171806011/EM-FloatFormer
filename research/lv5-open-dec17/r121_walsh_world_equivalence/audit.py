from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import comb
import json
def ip(u,v):return (u&v).bit_count()%2
def verify(n,enc):
    cells=defaultdict(list)
    for a,u in product(range(2),range(1<<n)):cells[enc(a,u)].append((a,u))
    acting=testing=F(0)
    for cell in cells.values():
        for v in range(1<<n):
            s=sum((-1)**(a^ip(u,v)) for a,u in cell)
            acting+=F(abs(s),1<<(2*n+1))
            testing+=F(s*s,len(cell)*(1<<(2*n+1)))
    return acting,testing
n=2
switch=[(a,u) for a,u in product(range(2),range(1<<n))]
best=(F(0),F(0))
for mask in range(1<<(len(switch)-1)):
    act,test=verify(n,lambda a,u:mask>>(4*a+u)&1)
    best=(max(best[0],act),max(best[1],test))
assert best==(F(1,2),F(1,4))
rows=[]
for n,k in ((2,1),(4,1),(5,2),(6,3)):
    r=n+1-k
    def quad(u):
        return sum(((u>>j)&1)*((u>>(j+1))&1) for j in range(0,r,2))%2
    bent=verify(n,lambda a,u:(u>>r,a^quad(u)))
    linear=verify(n,lambda a,u:(u>>r,a))
    assert bent==(F(1,2**(r//2)),F(1,2**r))
    assert linear==(F(1,2**r),F(1,2**r))
    rows.append([n,k,str(bent[0]),str(linear[0]),str(bent[1])])
# Truth masking exact on both individual sides.
for n in range(1,5):
    for fixed in product(range(2),range(1<<n)):
        left=sum(fixed[0]^b^ip(fixed[1],v) for b,v in product(range(2),range(1<<n)))
        right=sum(a^fixed[0]^ip(u,fixed[1]) for a,u in product(range(2),range(1<<n)))
        assert left==right==1<<n
print(json.dumps(dict(exhaustive_one_bit_encoders=128,bent_and_linear_bias_rows=rows,
                      postchallenge_hit_n12_q6=str(F(1,2)+F(sum(comb(12,i) for i in range(7)),2**13))),indent=2,sort_keys=True))
