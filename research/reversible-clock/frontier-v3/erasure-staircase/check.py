#!/usr/bin/env python3
"""Exhaustive finite-state label search; no continuous numeric optimizer is trusted."""
from fractions import Fraction as Q
from math import isqrt,sqrt
from collections import deque
from functools import lru_cache
from itertools import accumulate

def dom(a,b): return all(x<=y for x,y in zip(a,b))
def exact_labels(n,m):
    # Tuple is (L, #edges whose smaller endpoint has size >=1, >=2,...,>=m-1, e).
    # Injection by sorted levels proves domination at all deadlines.
    init=(0,)*(m+1); labels={0:{init}}; todo=deque([(0,init)])
    while todo:
        u,a=todo.popleft()
        if a not in labels[u]: continue
        for i in range(n):
            b=1<<i; v=u^b
            if v.bit_count()>m: continue
            eras= not(i==0 or u & (b>>1))
            if eras and not(u&b): continue
            # Erase at an already reversible removal is weakly worse for any nonnegative fee;
            # use the reversible label. We do not report all zero-price labelled ties.
            h=min(u.bit_count(),v.bit_count())
            z=tuple(t+int(j<=h) for j,t in enumerate(a[:-1]))+(a[-1]+int(eras),)
            old=labels.setdefault(v,set())
            if any(dom(y,z) for y in old):continue
            old.difference_update([y for y in old if dom(z,y)]);old.add(z);todo.append((v,z))
    hist=[]
    for a in sorted(labels.get(1<<(n-1),())):
        hist.append((tuple(p-q for p,q in zip(a[:-1],a[1:-1]+(0,))),a[-1]))
    return hist
def hmodel(n,k,m):
    h=[1,2*n-2-2*k,2*k];return tuple((h+[0]*m)[:m])
def rootbox(q,p=10**18):
    a=isqrt(q.numerator*p*p//q.denominator)
    return Q(a,p),Q(a+1,p)
@lru_cache(None)
def clocks(h,D):
    # choose approximate price; certify interval from weak duality + explicit rational times.
    hm=[(j+Q(1,2),a) for j,a in enumerate(h) if a]
    def tm(l):return sum(a/sqrt(float(j)+l) for j,a in hm)
    l,r=0.,1.
    while tm(r)>float(D): r*=2.
    if tm(0)<=float(D): z=Q(0)
    else:
        for _ in range(60):
            c=(l+r)/2.
            if tm(c)>float(D):l=c
            else:r=c
        z=Q(str((l+r)/2))
    roots=[rootbox(j+z) for j,a in hm]; lo=2*sum(a*s[0] for (_,a),s in zip(hm,roots))-z*D
    # rounded-up inverse denom, then shrink if it overshoots D
    times=[1/s[1] for s in roots];total=sum(a*t for (_,a),t in zip(hm,times)); scale=min(1,D/total)
    hi=sum(a*(1/(t*scale)+j*(t*scale)) for (j,a),t in zip(hm,times))
    assert lo<=hi and hi-lo<Q(1,10**13),(h,D,float(hi-lo))
    return lo,hi

def allchecks():
    labels=0;bands=0;ordering=0
    print("N M frontier_labels")
    for n in range(3,9):
        kmax=(n-1)//2; e0=n-2
        for m in range(2,n+1):
            frontier=exact_labels(n,m); labels+=len(frontier)
            print(n,m,len(frontier))
            for h,e in frontier:
                k=max(0,e0-e);assert h[0]==1 and sum(h)>=2*n-1 and sum(h[2:])>=2*k
            if m==2: assert frontier==[(hmodel(n,0,2),e0)];continue
            # Independent graph must retain every model histogram that has a strictly exposed point.
            for k in range(kmax+1):assert (hmodel(n,k,m),e0-k) in frontier
            for fee in [Q(1,2),Q(1),Q(5,4)]:
                z=(2/fee-fee/8)**2-Q(3,2)
                d0=1/sqrt(float(z)+.5)+(2*n-2)/sqrt(float(z)+1.5)
                per=2/sqrt(float(z)+1.5)-2/sqrt(float(z)+2.5)
                # rational deadlines in the interiors and beyond the walkway end
                for j in range(2*kmax+1):
                    q=-.25+j*.5; D=Q(round((d0-per*q)*1000),1000)
                    frac=(d0-float(D))/per
                    from math import floor,ceil
                    cand=set(max(0,min(kmax,i)) for i in (floor(frac),ceil(frac)))
                    vals=[]
                    for h,e in frontier:
                        lo,hi=clocks(h,D);vals.append((lo+e*fee,hi+e*fee,h,e))
                    best=min(z[1] for z in vals);wins=[(h,e) for l,u,h,e in vals if l<=best]
                    assert all((h,e) in [(hmodel(n,k,m),e0-k) for k in cand] for h,e in wins),(n,m,D,fee,wins,cand)
                    if n==6 and m==6 and fee==1 and j%2==0:print("case N6 M6 fee1",str(D),"erasures",*[e for h,e in wins],"E",f"{float(best):.9f}")
                    bands+=1
            # Independent rational enclosures for successive F_k strict slopes at an active deadline.
            D=Q(n,4);iv=[clocks(hmodel(n,k,m),D) for k in range(kmax+1)]
            for a,b,c in zip(iv,iv[1:],iv[2:]):assert c[0]+a[0]>2*b[1];ordering+=1
    print("nondominated terminal labels",labels,"certified minimum/candidate comparisons",bands,"strict marginal-order checks",ordering)
if __name__=="__main__":allchecks()

