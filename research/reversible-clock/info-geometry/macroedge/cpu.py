from fractions import Fraction as Q
from math import isqrt, sqrt
from random import Random
from itertools import combinations

GRID = 10**18
def sqrtq(z):
    k=isqrt(z.numerator*GRID**2//z.denominator)
    return Q(k,GRID),Q(k+1,GRID)
def effective(weights, b, x):
    W=sum(weights)
    rr=[sqrtq(x+y) for y in b]
    lo=sum(k*r[0] for k,r in zip(weights,rr))/W
    hi=sum(k*r[1] for k,r in zip(weights,rr))/W
    return lo**2-x,hi**2-x
def interval_energy(weights,b,D):
    def time(x):
        return sum(w/sqrt(x+y) for w,y in zip(weights,b))
    hi=Q(1)
    while time(hi)>D:hi*=2
    lo=Q(0)
    if time(lo)>D:
        for _ in range(80):
            x=(lo+hi)/2
            if time(x)>D:lo=x
            else:hi=x
        x=(lo+hi)/2
    else:x=lo
    # Rational feasible upper and exact priced lower; search accuracy is not relied on.
    roots=[sqrtq(x+m) for m in b]
    tl=[w/r[1] for w,r in zip(weights,roots)]
    if sum(tl)>D: tl=[t*D/sum(tl) for t in tl]
    assert sum(tl)<=D
    upper=sum(w*w/t+m*t for w,m,t in zip(weights,b,tl))
    lower=2*sum(w*r[0] for w,r in zip(weights,roots))-x*D
    return lower,upper

r=Random(20261210);certs=cnt=0
for _ in range(450):
    n=r.randrange(2,7);w=[Q(r.randrange(1,15)) for i in range(n)]
    b=[Q(x) for x in r.sample(range(1,501),n)]
    W=sum(w);p=[v/W for v in w]
    mean=sum(q*y for q,y in zip(p,b))
    v=sum(p[i]*p[j]*(b[i]-b[j])**2 for i,j in combinations(range(n),2))
    assert v==sum(q*(y-mean)**2 for q,y in zip(p,b))
    prev=None
    for x in map(Q,(0,1,7,19,237,3010,71333)):
        l,h=effective(w,b,x)
        assert l<=h<mean
        if prev is not None:assert prev<l
        prev=h
        lower=mean-v/(4*(x+min(b)));upper=mean-v/(4*(x+max(b)))
        assert lower<=l and h<=upper
        cnt+=1
    # Rational-root fixtures for exact variance identity at some price.
    l=[Q(x+3) for x in r.sample(range(4,33),n)]
    x=Q(r.randrange(1,18)); b=[z*z-x for z in l]
    bbar=sum(q*y for q,y in zip(p,b)); beta=sum(q*y for q,y in zip(p,l))**2-x
    assert bbar-beta==sum(p[i]*p[j]*(b[i]-b[j])**2/(l[i]+l[j])**2
                        for i,j in combinations(range(n),2))
    certs+=1

print("certified monotone variance and two-sided defect checks:",cnt)
print("exact rational-root variance identities:",certs)
left,right=Q(70,100),Q(76,100)
for _ in range(22):
    d=(left+right)/2
    p=interval_energy([1,1],[Q(1),Q(9)],d)
    m=interval_energy([2],[Q(9,2)],d)
    if p[0]>m[1]:left=d
    elif p[1]<m[0]:right=d
    else:raise AssertionError("uncertified proposed step")
assert Q(70,100)<left<right<Q(76,100)
scale=10**8
print("example hard-deadline switch bounds / 1e8:",
      (left*scale).__floor__(),(right*scale).__ceil__())

for n in (2,3,4,7):
    xx=[Q(r.randrange(3,33)) for _ in range(n)]
    labels=sorted(map(Q,r.sample(range(1,50),n)))
    moments=[sum(t*x**k for t,x in zip(xx,labels)) for k in range(n)]
    for i in range(n):
        choose=[Q(1)]
        for j in range(n):
            if i==j:continue
            nxt=[Q(0)]*(len(choose)+1)
            for k,c in enumerate(choose):
                nxt[k]-=c*labels[j]/(labels[i]-labels[j])
                nxt[k+1]+=c/(labels[i]-labels[j])
            choose=nxt
        assert sum(c*m for c,m in zip(choose,moments))==xx[i]
print("exact spectrum recovery regression at 4 finite supports")
