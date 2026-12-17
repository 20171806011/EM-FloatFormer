"""Exact arithmetic for joint-error replay design; no RF archives opened."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def two_references():
    seen=0
    for B in range(9):
        for e in range(6):
            R=min(B+e,3*e)
            truths=defaultdict(list)
            for x,h,a,b in product(range(-13,14),range(-B,B+1),range(-e,e+1),range(-e,e+1)):
                r1,r2=x+h+a,x+2*h+b
                assert abs(r1-x)<=B+e
                assert abs((2*r1-r2)-x)<=3*e
                truths[(r1,r2)].append(x)
                seen+=1
            worst=max(Q(max(v)-min(v),2) for v in truths.values())
            assert worst==R
            assert min(truths[(0,0)])==-R and max(truths[(0,0)])==R
    print(f"Two-route exact lower/upper: {seen:,} integer parameter worlds; 54 radii attained at report (0,0)")


def same_archived_law():
    cancel_noise=Counter()
    reinforce_noise=Counter()
    cancel_report=Counter()
    reinforce_report=Counter()
    truths=[]
    for theta,phi in product((-1,1),repeat=2):
        xn,xe=((phi,phi),(theta,-theta))
        en,ee=((theta,-theta),(phi,phi))
        cancel_noise[en]+=1
        reinforce_noise[ee]+=1
        rn=tuple(x+y for x,y in zip(xn,en))
        re=tuple(x+y for x,y in zip(xe,ee))
        assert rn==re and sum(xn)!=sum(xe)
        cancel_report[rn]+=1
        reinforce_report[re]+=1
        truths.append((rn,sum(xn),sum(xe)))
    assert cancel_report==reinforce_report
    for i in range(2):
        assert {t:sum(v for u,v in cancel_noise.items() if u[i]==t) for t in (-1,1)}=={
            t:sum(v for u,v in reinforce_noise.items() if u[i]==t) for t in (-1,1)}
    print(f"Same full two-report law and same per-edge error marginals; {len(truths)} aliased outcomes, "
          "truth changes in all 4; conditional support radii from complete loading records 0 vs 2")


def primal_box_vertices(a,b,radii):
    if not any(b):
        return sum(r*abs(t) for r,t in zip(radii,a))
    vals=[]
    for j, coef in enumerate(b):
        if not coef:
            continue
        other=[i for i in range(len(a)) if i!=j]
        for signs in product((-1,1),repeat=len(other)):
            z=[Q(0)]*len(a)
            for i,s in zip(other,signs):
                z[i]=s*radii[i]
            z[j]=-Q(dot(b,z),coef)
            if abs(z[j])<=radii[j]:
                vals.append(dot(a,z))
    return max(vals)


def circulation_examples():
    # Two directed two-edge paths, equal true total. Internal states are unknown.
    # w0 routes all flow top; c is the signed circulation.
    w0=(1,1,0,0)
    c=(1,1,-1,-1)
    I=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    rand=Random(20261209)
    best=0
    for it in range(512):
        H=[tuple(rand.randint(-3,3) for _ in range(4)) for j in range(2)]+I
        R=[rand.randint(0,4) for _ in H]
        a=[dot(w0,v) for v in H]
        b=[dot(c,v) for v in H]
        support=lambda t:sum(r*abs(x+t*y) for r,x,y in zip(R,a,b))
        points={Q(0),Q(-1)}|{-Q(x,y) for x,y in zip(a,b) if y}
        dual=min(support(t) for t in points)
        primal=primal_box_vertices(a,b,R)
        route_convex=min(support(t) for t in points if -1<=t<=0)
        assert dual==primal and dual<=route_convex
        best+=dual<route_convex
    assert best>0
    print(f"Diamond LP replay: 512 exact rational primal/dual matches; "
          f"{best} strict signed-circulation gains beyond any convex path mixture")


if __name__=="__main__":
    two_references()
    same_archived_law()
    circulation_examples()
