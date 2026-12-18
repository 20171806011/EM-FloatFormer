from fractions import Fraction as F
from itertools import product
import json
eta=F(1,40); q=F(1,10); pi=F(17,50); p=[F(99,1000),F(101,1000)]
def r(p):return (pi-2*p*p)/(2*(1-2*p))
def tbl(p):
    z=(q-(1-eta)*p)/eta
    Q={(t,v):(p if t else 1-p)*((1-eta)*int(t==v)+eta*(z if v else 1-z))
       for t,v in product(range(2),repeat=2)}
    assert sum(Q.values())==1 and sum(Q[t,1] for t in range(2))==q
    assert sum(Q[1,v] for v in range(2))==p
    assert 0<=(pi-2*p*(1-p))/(1-2*p)**2<=F(1,2)
    return z,Q
T=[tbl(x) for x in p]
assert [x[0] for x in T]==[F(139,1000),F(61,1000)]
d=F(1,5000); e=F(1,5)
assert r(p[0])<=e-d and r(p[1])>=e+d
var=[]
for p0,(_,v) in zip(p,T):
    ne=sum(y for (a,b),y in v.items() if a!=b)
    assert ne<eta
    var.append(dict(mean=str(p0-q),matched=str(ne-(p0-q)**2),unmatched=str(p0*(1-p0)+q*(1-q))))
C=[]
for b,pr in enumerate([1-q,q]):
    for i,j in [(0,1),(1,0)]:
        A,B=T[i][1],T[j][1]
        C.append(sum((A[t,b]-B[t,b])**2/(B[t,b]*pr) for t in range(2)))
scale=(p[1]-p[0])**2/eta
assert max(C)<2000*scale
print(json.dumps(dict(same_pair=str(pi),same_report=str(q),risks=list(map(str,map(r,p))),
    matched_vs_independent=var,conditional_chi_square_exact=list(map(str,C)),
    largest_conditional_chi_divided_by_scale=float(max(C)/scale)),indent=2))
