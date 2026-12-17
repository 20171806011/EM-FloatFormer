"""Exact lattice checks and a phase signature for missing OFDM tones."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod, tau
import cmath
import json
import random


def egcd(a,b):
    if b==0: return a,1,0
    g,s,t=egcd(b,a%b)
    return g,t,s-(a//b)*t


def coefficients(d):
    g=0; out=[]
    for x in d:
        g,s,t=egcd(g,x)
        out=[s*y for y in out]+[t]
    assert g==gcd(*d) and sum(x*y for x,y in zip(out,d))==g
    return g,out


def phase_signature(indices, u):
    assert len(indices)==len(u)>=2 and all(a<b for a,b in zip(indices,indices[1:]))
    assert all(abs(abs(x)-1)<1e-10 for x in u)
    d=[x-indices[0] for x in indices[1:]]
    g,a=coefficients(d)
    r=[x*u[0].conjugate() for x in u[1:]]
    z=prod(x**k for x,k in zip(r,a)); z/=abs(z)
    return tuple(x*z.conjugate()**(v//g) for x,v in zip(r,d))


def local_index(gaps):
    m=len(gaps)
    assert m>=2
    out,rem=divmod(gcd(*gaps)*prod(gaps[1:-1]),
        prod(gcd(x,y) for x,y in zip(gaps,gaps[1:])))
    assert rem==0
    return out


def det(a):
    a=[list(map(Fraction,row)) for row in a]
    n=len(a); d=Fraction(1)
    for j in range(n):
        k=next((k for k in range(j,n) if a[k][j]),None)
        if k is None: return 0
        if k!=j: a[k],a[j]=a[j],a[k]; d=-d
        t=a[j][j]; d*=t
        for k in range(j+1,n):
            v=a[k][j]/t
            a[k]=[x-v*y for x,y in zip(a[k],a[j])]
    assert d.denominator==1
    return int(d)


def local_rows(gs):
    m=len(gs)
    rows=[]
    for k,(x,y) in enumerate(zip(gs,gs[1:])):
        h=gcd(x,y)
        z=[0]*m
        z[k],z[k+1]=y//h,-x//h
        rows.append(z)
    return rows


def anchored_rows(indices):
    d=[x-indices[0] for x in indices[1:]]
    out=[]
    for i,j in combinations(range(len(d)),2):
        x,y=d[i],d[j]
        h=gcd(x,y)
        row=[0]*len(d)
        row[i],row[j]=y//h,-x//h
        out.append(row)
    return out


def check():
    rng=random.Random(3827)
    cases=800; anchor_cases=0
    for k in range(cases):
        num=rng.randrange(2,9)
        gs=[rng.randrange(1,13) for _ in range(num)]
        rows=local_rows(gs)
        div=gcd(*(det([r[:j]+r[j+1:] for r in rows]) for j in range(num)))
        assert div==local_index(gs)
        n=[0]
        for g in gs: n.append(n[-1]+g)
        u=[cmath.exp(1j*rng.uniform(-tau,tau)) for _ in n]
        r=phase_signature(n,u)
        t,b=rng.uniform(-tau,tau),rng.uniform(-tau,tau)
        v=[z*cmath.exp(1j*(t+b*j)) for j,z in zip(n,u)]
        rv=phase_signature(n,v)
        assert max(abs(a-b) for a,b in zip(r,rv))<1e-9
        if num<=5 and anchor_cases<80:
            R=anchored_rows(n)
            div=0
            for subset in combinations(R,num-1):
                for j in range(num):
                    div=gcd(div,det([row[:j]+row[j+1:] for row in subset]))
                    if div==1: break
                if div==1: break
            assert div==1
            anchor_cases+=1
    n=[0,1,3,4]; u=[1,1,1,-1]
    p=[b/a for a,b in zip(u,u[1:])]
    assert all(prod(v**k for v,k in zip(p,row))==1 for row in local_rows([1,2,1]))
    assert phase_signature(n,u)==(1,1,-1)
    # Repeat (1,k) gaps, starting and ending with 1: k^(number of k's).
    sharp={}
    for k,m in product((2,4,8),(1,2,5)):
        gs=[1]+[x for _ in range(m) for x in (k,1)]
        assert local_index(gs)==k**m
        sharp[f"{k}^{m}"]=k**m
    return dict(exact_minor_checks=cases,numeric_ramp_checks=cases,
        anchored_saturation_checks=anchor_cases,missing_bin_witness=[0,1,3,4],
        alternating_gap_alias_counts=sharp)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
