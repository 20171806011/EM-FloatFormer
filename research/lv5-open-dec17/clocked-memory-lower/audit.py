from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import json

def prob(xs,p):
    h=sum(xs)
    return p**h*(1-p)**(len(xs)-h)

def masking(D):
    for sign in [-1,1]:
        p=F(1,2)+sign*2*D; u=F(1,4)+sign*D
        got=defaultdict(F)
        for x,y in product(product((0,1),repeat=3),repeat=2):
            z=tuple(a*b for a,b in zip(x,y))
            got[z]+=prob(x,p)/8
        assert len(got)==8 and all(w==prob(k,u) for k,w in got.items())
    return 128

def two(D):
    pm=F(1,4)-D; pp=F(1,4)+D
    rules=list(product((0,1),repeat=4))
    X={(F(0),F(0))}; checks=0
    def step(x,p,r):
        a,b,c,d=r
        return (1-x)*((1-p)*a+p*b)+x*((1-p)*c+p*d)
    for _ in range(4):
        checks+=len(rules)*len(X)
        X={(step(a,pp,r),step(b,pm,r)) for a,b in X for r in rules}
    top=max(abs(a-b) for a,b in X)
    assert top<=pp/pm-1
    return checks,str(top)

def tribes(D):
    pm=F(1,4)-D; pp=F(1,4)+D
    j=1
    while (pp/pm)**j<16: j+=1
    den=pp.denominator**j; num=pp.numerator**j
    K=(2*den+num-1)//num
    # Certified bounds; avoid exact powers at K exponential in 1/D.
    assert K*pp**j>=2 and K*pm**j<=F(3,16)
    return dict(j=j,K=K,n=j*K)

checks=0; widths=[]; runs=[]
for D in [F(1,8),F(1,16),F(1,32)]:
    checks+=masking(D)
    c,m=two(D);widths.append(dict(delta=str(D),rule_checks=c,max_gap_depth4=m))
    if D>=F(1,16):runs.append(tribes(D))
print(json.dumps(dict(masked_product_checks=checks,two_state=widths,tribes=runs),indent=2))
