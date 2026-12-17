#!/usr/bin/env python3
"""Exact turn arithmetic for wrapped coherent clock/step aliases."""
from fractions import Fraction as Q
from itertools import product


H=Q(1,1000)
F=100000
K=Q(20,10**6)
KSTEP=Q(1000)
ETA0=Q(1,1000)


def clk(b,x):
    return H*(x+1)+b*(1-x*x)


def phase_flat(b,x):
    return F*clk(b,x)


def phase_step(c,x,k=KSTEP):
    if x<=0:
        return (F-k)*clk(c,x)
    return (F+k)*clk(c,x)-2*k*clk(c,Q(0))


def short(y):
    return y - ((y+Q(1,2))//1)


def dist(y):
    return abs(short(y))


def margin(s, B):
    """Evaluate actual integrated phases for each exact-base competing world."""
    return min(dist(phase_step(Q(0),s)-phase_flat(-Q(j,F),s))
               for j in range(-B,B+1))


def exact_alias_checks():
    B=2
    grid=[]
    n=0
    for i in range(101):
        s=Q(i,100)
        for j in range(-B,B+1):
            for x in [s,-s]:
                flat=-Q(j,F)
                direct=phase_step(Q(0),x)-phase_flat(flat,x)
                assert direct == j-1+s-j*s*s
                assert all(dist(phase_step(Q(0),Q(t))-phase_flat(flat,Q(t)))==0
                           for t in (-1,0,1))
                n+=1
        grid.append(margin(s,B))
    assert max(grid)==Q(2059,10**4)
    assert [i for i,g in enumerate(grid) if g==max(grid)]==[71]
    assert grid[50]==0 and grid[25]==Q(1,8)
    assert (Q(1,2)+2*(ETA0+Q(102,1000)))**2 < Q(1,2)
    assert max(grid)<2*(ETA0+Q(102,1000))
    assert grid[71]>2*(ETA0+Q(1,10))
    print(f"{n} exact phase-shape comparisons; 101-slot grid unique |q|=71/100, margin 2059/10000")
    print("|q|=1/2 aliases; |q|=1/4 margin 1/8; ideal irrational > .206, grid optimum < .206")


def noisy_brackets():
    n,xn,exclude=0,0,0
    assert 2*KSTEP*K+4*ETA0<1 and F*K+2*ETA0*(F/KSTEP+1)<3
    q=Q(71,100)
    for j,m,be,e1,e2 in product(range(-4,5),(-1,0,1),
                                 (-2*ETA0,Q(0),2*ETA0),
                                 (-2*ETA0,Q(0),2*ETA0),
                                 (-2*ETA0,Q(0),2*ETA0)):
        c=-(m+e2-be)/(2*KSTEP)
        b=((F-KSTEP)*c-j-e1+be)/F
        if max(abs(b),abs(c))>K:
            exclude+=1
            continue
        assert m==0 and -2<=j<=2
        assert be+phase_step(c,Q(0))-phase_flat(b,Q(0))==j-1+e1
        assert be+phase_step(c,Q(1))-phase_flat(b,Q(1))==e2
        for s in (q,-q,Q(1,2),-Q(1,2)):
            raw=be+phase_step(c,s)-phase_flat(b,s)
            vs=be if s<0 else e2
            unresolved=(1-s*s)*e1+s*s*vs
            assert abs(unresolved)<=2*ETA0
            assert raw==j-1+abs(s)-j*s*s+unresolved
            xn+=1
        n+=1

    # At the sharp noisy-grid threshold choose a pair and construct their
    # actual shared circular reports (rather than comparing only ranges).
    step_origin=-2*ETA0
    flat=-Q(1,F)
    eta1=Q(2059,10**4)/2-ETA0
    for x, err in ((Q(-1),ETA0),(Q(0),ETA0),(Q(1),ETA0),(q,eta1)):
        X=phase_flat(flat,x)
        Y=phase_step(Q(0),x)+step_origin
        R=X+short(Y-X)/2
        assert dist(R-X)==err==dist(R-Y)
    print(f"{n} shared-base controls, {exclude} impossible winding/error tuples, {xn} extra-tap perturbations")
    print("constructive common report at grid contact eta1=2039/20000 turns")


def detuned_fixed_menu():
    # Bound the whole declared k-range analytically; endpoints and center
    # are also reproduced with raw phase formulas.
    kmin,kmax=Q(990),Q(1010)
    assert 2*kmax*K+4*ETA0<1
    assert F*K+2*ETA0*(F/kmin+1)+Q(1,100)<3
    assert Q(2059,10**4)-Q(1,400)>2*(ETA0+Q(1,10))
    for k in (kmin,KSTEP,kmax):
        a=k*H
        n=1 if a<=1 else -3
        b=-(a+n)/F
        assert abs(b)<=K
        assert all(dist(phase_step(Q(0),Q(t),k)-phase_flat(b,Q(t)))==0
                   for t in (-1,0,1))
        assert dist(phase_step(Q(0),Q(1,2),k)-phase_flat(b,Q(1,2)))<=Q(1,400)
    print("one-percent area detuning: .71 still passes and .50 still fails at same errors")
    print("scope: exact analytic phase/clock checks, no field data")


if __name__=="__main__":
    exact_alias_checks()
    noisy_brackets()
    detuned_fixed_menu()
