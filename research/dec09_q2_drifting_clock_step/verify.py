#!/usr/bin/env python3
"""Exact polytope oracle and analytic waveform checks; no recordings."""
from fractions import Fraction as Q
from itertools import combinations, product


def solve3(rows):
    a=[list(map(Q,r)) for r in rows]
    for j in range(3):
        i=next((i for i in range(j,3) if a[i][j]),None)
        if i is None:
            return None
        a[j],a[i]=a[i],a[j]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for i in range(3):
            if i!=j and a[i][j]:
                f=a[i][j]
                a[i]=[x-f*y for x,y in zip(a[i],a[j])]
    return tuple(r[3] for r in a)


def epigraph_min(F,k,A,K,J):
    rows=[(1,0,0,K),(-1,0,0,K),(0,1,0,K),(0,-1,0,K),
          (-1,1,0,J),(1,-1,0,J),(0,0,-1,0),(0,0,1,A)]
    # Check the original raw phase-difference vector, not the reduced objective.
    taps=[(0,0,0),(-F,F-k,-A),(0,-2*k,0)]
    for x,y in combinations(taps,2):
        b,c,offset=(u-v for u,v in zip(x,y))
        for sign in (-1,1):
            rows.append((sign*b,sign*c,-1,-sign*offset))
    best=None
    for triple in combinations(rows,3):
        s=solve3(triple)
        if s is not None and all(sum(q*v for q,v in zip(row,s))<=row[-1]
                                 for row in rows):
            best=s[-1] if best is None else min(best,s[-1])
    assert best is not None
    return best


def closed(F,k,A,K,J):
    x0=A/F if A<=F*K else (A+k*K)/(F+k)
    x=min(J,x0)
    z=k*max(Q(0),x-K)
    c=min(K,max(x-K,Q(0)))
    return z+max(A-F*x,z), c-x, c


def clock(H,k,x):
    return H*(x+1)+k*(1-x*x)


def phase(x,H,F,k,c,ramp=Q(0)):
    t,tc=clock(H,c,x),clock(H,c,0)
    if ramp==0:
        dist = -t if t<=tc else (t-2*tc)
    elif t<=tc-ramp:
        dist=-t
    elif t>=tc+ramp:
        dist=t-2*tc
    else:
        dist=-(tc-ramp)+((t-tc)**2-ramp*ramp)/(2*ramp)
    return F*t+k*dist


def spread(z):
    return max(z)-min(z)


def test_oracle():
    n=0
    for F,H,hc,ramp,load in product((Q(2),Q(5),Q(9)),(Q(3),Q(5)),
                                    (Q(0),Q(1,6),Q(2,5)),
                                    (Q(0),Q(1,4)),(Q(0),Q(1,2),Q(1))):
        k=Q(1)
        K=hc*H
        tau=H*ramp
        assert tau<H-K
        C=k*tau/2
        A=k*H-C
        J=2*K*load
        out,b,c=closed(F,k,A,K,J)
        assert epigraph_min(F,k,A,K,J)==out
        assert abs(b)<=K and abs(c)<=K and abs(b-c)<=J
        D=[phase(Q(i),H,F,k,c,tau)-F*clock(H,b,Q(i)) for i in (-1,0,1)]
        assert spread(D)==out
        n+=1
    print(f"{n} exact raw-phase polytope minima; includes continuous linear frequency ramps")


def exact_fixture():
    H,F,k,K = Q(1,1000),Q(100),Q(1),Q(20,10**6)
    A=k*H
    eta_t,eta_p=Q(9,4*10**6),Q(1,10000)
    for q,expect in [(Q(0),Q(550,10**6)),(Q(1,2),Q(400,10**6)),
                     (Q(3,4),Q(0)),(Q(1),Q(0)),(Q(-1,2),Q(400,10**6))]:
        w=1-q*q
        J=2*K if not w else min(2*K,2*eta_t/w)
        assert closed(F,k,A,K,J)[0]==epigraph_min(F,k,A,K,J)==expect
    c=Q(0)
    b=-Q(6,10**6)
    q=Q(1,2)
    t0,t1=clock(H,b,q),clock(H,c,q)
    commonT=(t0+t1)/2
    assert abs(commonT-t0)==eta_t==abs(commonT-t1)
    Qs=[Q(-1),Q(0),Q(1)]
    flat=[F*clock(H,b,t) for t in Qs]
    step=[Q(2,10000)+phase(t,H,F,k,c) for t in Qs]
    commonP=[(x+y)/2 for x,y in zip(flat,step)]
    assert commonP==[Q(1,10000),Q(993,10000),Q(2001,10000)]
    assert all(abs(z-x)==eta_p==abs(z-y) for x,y,z in zip(flat,step,commonP))
    assert (F+k)*(H+K)+2*eta_p<Q(1,2)
    # Dual exact-input comparator: after exact three target taps, an interior
    # one-coherent-phase extra tap sees the original two-world physical contrast.
    b=-A/F
    assert all(phase(t,H,F,k,c)==F*clock(H,b,t) for t in Qs)
    for i in range(-16,17):
        q=Q(i,16)
        got=phase(q,H,F,k,c)-F*clock(H,b,q)
        assert got==A*abs(q)*(1-abs(q))
    print("SI pilot: center gap 550, half-offset gap 400 (contact), 3/4-offset gap 0 microturns")
    print("contact ledger: common phase taps [1,993,2001]/10000 turns, timing errors +/- 9/4 microseconds")
    print("33 raw phase shape checks; exact-input one additional target tap best at +/- 1/2")
    print("scope: coherent synthetic data and calibrated deterministic bounds, no receiver measurement")


if __name__=="__main__":
    test_oracle()
    exact_fixture()
