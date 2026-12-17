from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import comb
import json
rho=F(2,3); s=F(1,2); delta=F(1,8); w=rho*s

def root(d):
    law={(0,None,None,None,None):1-rho}
    for c,o in product(range(2),repeat=2):
        for b in range(2): law[1,c,o,b,b]=rho*(1-s)/8
        for good in range(2):
            vals=[(i^c)^(1-good) for i in range(2)]
            if o: vals=vals[::-1]
            law[1,c,o,*vals]=rho*s*(F(1,2)+(d if good else -d))/4
    assert sum(law.values())==1
    return law

def marginal(law):
    out=defaultdict(F)
    for (elig,c,o,a,b),p in law.items():out[elig,o,a,b]+=p
    return dict(out)

def contrast(law,c):
    def signed(o,a,b):
        return ((a-b) if o else (b-a)) * ((-1)**c)
    return sum(p*signed(o,a,b) for (e,j,o,a,b),p in law.items() if e and j==c)/(rho/2)

def binom(n,k,p):
    return F(comb(n,k))*p**k*(1-p)**(n-k)
def suff(B,d):
    return {(n,k):binom(B,n,w)*binom(n,k,F(1,2)+d)
            for n in range(B+1) for k in range(n+1)}

def np_curve(P,Q,alpha):
    done=F(0); power=F(0)
    for k in sorted((k for k in P if k[0]),key=lambda k:Q[k]/P[k],reverse=True):
        a=min(P[k],alpha-done);done+=a
        power+=a*Q[k]/P[k]
        if done==alpha:break
    return done,power

P=root(F(0));Q=root(delta)
assert marginal(P)==marginal(Q)
assert [contrast(P,c) for c in range(2)]==[0,0]
assert [contrast(Q,c) for c in range(2)]==[2*s*delta]*2
for k in P:
    if k[0] and k[-1]!=k[-2]:
        _,c,o,a,b=k
        assert Q[k]/P[k]==1+2*delta*(((a-b) if o else (b-a))*(-1)**c)
    else: assert Q[k]==P[k]
tv=sum(abs(P[k]-Q[k]) for k in P)/2
assert tv==w*delta
for R in [1,2,50]:
    U={k:R*(k,) for k in P}
    a={U[k]:p for k,p in P.items()};b={U[k]:p for k,p in Q.items()}
    assert sum(abs(a[k]-b[k]) for k in a)/2==tv
out=[]
for B in [1,3,6,12]:
    a,b=suff(B,0),suff(B,delta)
    assert sum(a.values())==sum(b.values())==1
    assert a[0,0]==b[0,0]==(1-w)**B
    for (n,k),v in a.items():
        assert b[n,k]/v==(1+2*delta)**k*(1-2*delta)**(n-k)
    size,power=np_curve(a,b,F(1,20))
    assert size==F(1,20)
    out.append(dict(B=B,no_coverage=str(a[0,0]),size=str(size),power=str(power)))
print(json.dumps(dict(single_root_tv=str(tv),root_atoms=len(P),unoriented_atoms=len(marginal(P)),
    replay_row_counts=[1,2,50],roc=out),indent=2))
