from fractions import Fraction
from itertools import product
import json,math
def fusion(x,e):
    return min((1-x)*(1-e),x*e)+min((1-x)*e,x*(1-e))
for a,b in product(range(9),repeat=2):
    x,e=Fraction(a,16),Fraction(b,16)
    assert fusion(x,e)==min(x,e)
def entropy(x): return -x*math.log2(x)-(1-x)*math.log2(1-x)
def rate(x):return 1-entropy(x)
p,R=.2,.25
def zero(fn,l,h):
    for _ in range(70):
        z=(l+h)/2
        if fn(z)<0:l=z
        else:h=z
    return (l+h)/2
u=zero(lambda z:R-rate(z),0,.5)
x=zero(lambda z:z+rate(z)/math.log2((1-z)/z)-p,0,p)
best=p+R*(x-p)/rate(x)
assert u>p and best<.15 and abs(best-.1471892674)<1e-9
options=[(0,lambda j:False),(1,lambda j:j!=0),(1,lambda j:j!=1),(2,lambda j:True)]
timing=[min(sum(Fraction(1,2)*int(not readable(j)) for j,_ in product(range(2),repeat=2))/4
            for cost,readable in options if cost<=A) for A in range(3)]
assert timing==[Fraction(1,2),Fraction(1,4),0]
print(json.dumps(dict(concentrated=round(best,9),literal=.15,timing=[str(a) for a in timing],uniform=.2),sort_keys=True))
