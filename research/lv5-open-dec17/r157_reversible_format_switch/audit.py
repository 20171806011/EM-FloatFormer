from fractions import Fraction as F
import json
s,l,C=2,10,5
v=[]
for j in range(l+1):
    f=lambda q: j+C if j<q else q
    v.append((f(s)-s,f(l)-C))
v=[p for p in set(v) if not any(q!=p and all(a<=b for a,b in zip(q,p)) for q in v)]
assert set(v)=={(3,0),(0,2)}
A,B,e=F(3),F(2),F(1,4)
p=B/(A*e+B*(1-e))
assert A*e*p==B*(1-(1-e)*p)==F(2,3)
for i in range(101):
    for j in range(101):
        x,y=F(i,100),F(j,100)
        assert max(A*((1-e)*x+e*y),B*(1-e*x-(1-e)*y))>=F(2,3)
base=A*B/(A+B)
assert base==F(6,5) and base-F(2,3)==F(8,15)
print(json.dumps(dict(pareto=sorted(v),no_preview=str(base),preview='2/3',price_threshold='8/15',grid_checks=10201),indent=2))
