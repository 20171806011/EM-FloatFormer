from fractions import Fraction as F
from itertools import product
from math import log2
import json

p=F(1,8)

def median(S):
    left=F(1,2)
    for a,b,d in S:
        v=(b-a)*d
        if left<=v:return a+left/d
        left-=v
    raise AssertionError("not normalized")
def update(S,t,y):
    U=[]
    for a,b,d in S:
        for l,u,c in [(a,min(b,t),1),(max(a,t),b,0)]:
            if l<u:U.append((l,u,d*2*((1-p) if y==c else p)))
    assert sum((b-a)*d for a,b,d in U)==1
    return U
def density(S,x):
    return next(d for a,b,d in S if a<=x<b)
A=6
targets=[F(17,93),F(71,103),F(533,1009)]
mass=[F(0)]*len(targets);feedback=0;maxcells=0;short=0
for ys in product(range(2),repeat=A):
    S=[(F(0),F(1),F(1))]
    fac=[F(1)]*len(targets)
    for y in ys:
        t=median(S)
        S=update(S,t,y)
        maxcells=max(maxcells,len(S))
        for i,x in enumerate(targets):
            assert x!=t
            fac[i]*=2*((1-p) if y==(x<t) else p)
            assert density(S,x)==fac[i]
            feedback+=1
    for i,f in enumerate(fac):mass[i]+=f/(1<<A)
    for l,r,d in S:
        if d>=2:
            assert r-l<=F(1,2)
            short+=1
assert mass==[1]*len(targets) and maxcells<=A+1

J=47; A0=4
threshold_lr=(2*p)*(2*(1-p))**(A0-1)
qbad=pbad=tail=allp=F(0)
cuts=[F(i,J) for i in range(J+1)]
for bits in product(range(2),repeat=A0):
    a,b=F(0),F(1); path=[]
    for y in bits:
        t=(a+b)/2;path.append(t)
        if y:b=t
        else:a=t
    C=sorted(set(cuts+path))
    for l,r in zip(C,C[1:]):
        x=(l+r)/2
        j=int(J*x);bad=any(F(j,J)<t<F(j+1,J) for t in path)
        d=F(1)
        for y,t in zip(bits,path): d*=2*((1-p) if y==(x<t) else p)
        q=(r-l)/(1<<A0)
        allp+=q*d
        if d>threshold_lr:tail+=q*d
        if bad:
            qbad+=q;pbad+=q*d
assert allp==1 and qbad<=F(A0,J) and tail==(1-p)**A0
assert pbad<=threshold_lr*qbad+tail
pp=float(p)
C=1+pp*log2(pp)+(1-pp)*log2(1-pp)
print(json.dumps(dict(p=str(p),C_bsc=C,posterior_feedback_checks=feedback,
        maximum_posterior_intervals=maxcells,short_high_density_intervals=short,
        finite_transfer=dict(Q_bad=str(qbad),P_bad=str(pbad),
            true_high_likelihood_tail=str(tail),likelihood_clip=str(threshold_lr),
            upper_bound=str(threshold_lr*qbad+tail))),indent=2))
