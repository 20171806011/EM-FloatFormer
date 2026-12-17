#!/usr/bin/env python3
"""Exact rational interventions, adversarial scores, and a finite table oracle."""
from fractions import Fraction as Q
from itertools import combinations, product


def g(p1,p2,u):
    return 1/(1+2*p1+p2+u)


def at(a,p2,u):
    return g(Q(1)+a,p2,u)


def cutoff(y):
    return min(Q(1,56),max(Q(0),Q(1,7)-y))


def direct(a,y):
    return a*Q(1,56)


def fixture():
    base=(0,Q(1),Q(2))
    target=(1,Q(1),Q(2))
    foil=(0,Q(2),Q(2))
    clamp=(1,Q(1),Q(0))
    assert [at(*x) for x in (base,target,foil,clamp)]==list(map(Q,["1/6","1/8","1/7","1/6"]))
    ys=[(direct(x[0],at(*x)),cutoff(at(*x))) for x in (base,target,foil,clamp)]
    assert ys[:3]==[(Q(0),Q(0)),(Q(1,56),Q(1,56)),(Q(0),Q(0))]
    assert ys[3]==(Q(1,56),Q(0))
    print("equal added physical power: direct and gain-only both score [0,1/56,0]")
    print("only one new lawful exact clamp: gain stays 1/6; direct 1/56 versus gain-only 0")


def lawful_gains(p1,p2,u0,low,up):
    g0=g(p1,p2,u0)
    gmin=g(p1+1,p2,up)
    gmax=g(p1+1,p2,low)
    return g0,gmin,gmax


def clip_interval(x,a,b):
    return max(a,min(b,x))


def witnesses():
    n=0
    for p1,p2,u0,low,L,nu in product(map(Q,[1,2]),map(Q,[1,3]),map(Q,[1,2,3]),
                                      map(Q,[0,1]),map(Q,[0,1,2]),
                                      [Q(0),Q(1,60),Q(1,11)]):
        if low>u0:
            continue
        up=u0+1
        g0,gmin,gmax=lawful_gains(p1,p2,u0,low,up)
        near=clip_interval(g0,gmin,gmax)
        d=abs(g0-near)
        S0=1+2*p1+p2+u0
        r=max(Q(0),Q(2)-u0+low)
        assert d==r/(S0*(S0+r))
        wt=Q(1)/near-(1+2*(p1+1)+p2)
        assert low<=wt<=up and g(p1+1,p2,wt)==near

        def sep(a,y,sign):
            return sign*(nu+L*abs(y-clip_interval(y,gmin,gmax))) if a else -sign*nu

        def null(a,y):
            return L*y

        def alternative(a,y):
            return L*y-2*nu-2*L*max(Q(0),y-gmax) if a else L*y+2*nu

        for a,uv in product((0,1),[low+i*(up-low)/8 for i in range(9)]):
            y=g(p1+a,p2,uv)
            assert abs(sep(a,y,+1))<=nu and abs(sep(a,y,-1))<=nu
            shared=(null(a,y)+alternative(a,y))/2
            assert abs(shared-null(a,y))<=nu and abs(shared-alternative(a,y))<=nu
        assert sep(1,g0,+1)-sep(0,g0,+1)==L*d+2*nu
        assert sep(1,g0,-1)-sep(0,g0,-1)==-(L*d+2*nu)
        assert alternative(1,g0)-alternative(0,g0)==-2*(L*d+2*nu)
        cases=[g0,gmin,gmax,near]+[k*gmax/5+(5-k)*gmin/5 for k in range(6)]
        for x,y in combinations(cases,2):
            for a in (0,1):
                for f in (null,alternative):
                    assert abs(f(a,x)-f(a,y))<=L*abs(x-y)
        n+=1
    print(f"{n} calibration/reserve/noise panels: sharp matched edit and all-report lower witnesses")


def finite_table_oracle():
    # All compatible integer score tables on a gain-normalized finite lattice.
    # The baseline report is zero; complete target-arm report panel is zero;
    # class constraints on scores only: unit Lipschitz, bounded error.
    n=0
    for d,nu in product(range(4),range(3)):
        gs=[0,1,2]
        g0=2+d
        points=sorted(set(gs+[g0]))
        index={v:i for i,v in enumerate(points)}
        ranges=[range(-nu,nu+1) if x in gs else range(-nu-d,nu+d+1) for x in points]
        tau=[]
        for vals in product(*ranges):
            if any(abs(vals[i+1]-v)>points[i+1]-points[i] for i,v in enumerate(vals[:-1])):
                continue
            for base in range(-nu,nu+1):
                tau.append(vals[index[g0]]-base)
                n+=1
        assert min(tau)==-(d+2*nu) and max(tau)==d+2*nu
    print(f"{n} feasible direct finite-table evaluations; all-edit worst radii exact")


def margin_case():
    # Removing only one unit of ballast leaves a deterministic positive gap.
    g0,lo,hi=lawful_gains(Q(1),Q(1),Q(2),Q(1),Q(2))
    assert g0-hi==Q(1,42)
    gamma=Q(1,56)
    nu=Q(1,500)
    assert 2*(0+2*nu)<gamma<2*(Q(1,42)+2*nu)
    print("gain reserves: drop 2 -> d=0; drop only 1 -> d=1/42")
    print("scope: deterministic synthetic front-end and bounded score errors; no physical data or host run")


if __name__=="__main__":
    fixture()
    witnesses()
    finite_table_oracle()
    margin_case()
