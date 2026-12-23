from fractions import Fraction as F
from itertools import product
import json
def hit(p,rows,n):
    w=[F(1)]+[F(0)]*len(rows)
    for _ in range(n):
        v=[F(0)]*len(rows)+[w[-1]]
        for i,(u,t) in enumerate(rows):
            a=(1-p)*u+p*t
            v[i]+=w[i]*(1-a)
            v[i+1]+=w[i]*a
        w=v
    return w[-1]
p=F(1,32);q=4*p
grid=list(product(map(F,[0,'1/2',1]),repeat=2))
checks=0
for m in (1,2,3):
    for rows in product(grid,repeat=m):
        for n in (0,1,7):
            assert 4**m*hit(p,rows,n)>=hit(q,rows,n)
            checks+=1
# Fixed N beats classical stationary two-state mean-error floor:
# take p=1/10000, q=1/100; absorb on first positive by N=300.
a=hit(F(1,10000),[(0,1)],300)
b=1-hit(F(1,100),[(0,1)],300)
# Stationary floor =1/(1+sqrt(101)), exceeds 1/12.
assert (a+b)/2<F(1,12)
print(json.dumps(dict(exact_checks=checks,terminal_FP=float(a),terminal_FN=float(b),
    stationary_floor="1/(1+sqrt(101))"),sort_keys=True,indent=2))
