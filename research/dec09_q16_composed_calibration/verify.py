#!/usr/bin/env python3
"""Exact complex rational pilots and held crossed-pair predictions."""
from fractions import Fraction as Q
from itertools import product

ONE=(Q(1),Q(0))
I=(Q(0),Q(1))


def add(*zs):
    return tuple(sum(z[i] for z in zs) for i in (0,1))


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0],-a[1]


def scale(a,p):
    return a[0]*p,a[1]*p


def norm(a):
    return sum(x*x for x in a)


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def hcoeff(a,b,c):
    return add(mul(b,conj(a)),mul(a,conj(c))),mul(b,conj(c))


def port(coeff,z):
    return norm(add(coeff[0],mul(coeff[1],z),mul(coeff[2],conj(z))))


def paired(w,z,m):
    return mul(w,z if m==1 else mul(z,z))[0]


def passive_panel():
    mixed=(ONE,scale(ONE,2),I)
    cancelled=(ONE,ONE,scale(ONE,-1))
    aligned=(ONE,ONE,ONE)
    path=[scale(ONE,Q(1,2))]*3
    receiver=[scale(a,Q(1,3)) for a in mixed]
    assert sum(map(norm,path))<=1 and sum(map(norm,receiver))<=1
    wired=[mul(a,b) for a,b in zip(path,receiver)]
    assert wired==[scale(a,Q(1,6)) for a in mixed]
    plus,minus=ONE,scale(ONE,-1)
    assert port(wired,plus)==Q(10,36) and port(wired,minus)==Q(2,36)
    assert mul(plus,plus)==mul(minus,minus)==ONE
    h1,h2=hcoeff(*mixed)
    assert h1==(2,-1) and h2==(0,-2)
    assert mul(h2,mul(conj(h1),conj(h1)))==(8,-6)
    return mixed,cancelled,aligned


def sweep():
    mixed,cancelled,aligned=passive_panel()
    Z=[circle(Q(i,5)) for i in range(-12,13)]+[scale(ONE,-1)]
    n,obstructions=0,0
    for w in Z:
        misses1=False
        misses2=False
        for z in Z:
            t=mul(w,z)
            u=mul(conj(t),conj(w))
            assert paired(w,z,1)==paired(w,u,1)
            assert paired(w,z,2)==paired(w,scale(z,-1),2)
            H=port(mixed,z); Ht=port(mixed,u)
            misses1 |= H!=Ht
            misses2 |= H!=port(mixed,scale(z,-1))
            h1,h2=hcoeff(*mixed)
            g1,g2=mul(h1,conj(w)),mul(h2,conj(mul(w,w)))
            C=tuple(sum(norm(v) for v in mixed) if i==0 else 0 for i in (0,1))
            expected=C[0]+2*add(mul(g1,t),mul(g2,mul(t,t)))[0]
            odd_half=2*t[1]*(g1[1]+2*t[0]*g2[1])
            assert H==expected and H-Ht==-2*odd_half
            assert max(H,Ht)-(H+Ht)/2==abs(odd_half)
            assert port(cancelled,z)==3-2*paired(ONE,z,2)
            assert port(aligned,z)==(1+2*paired(ONE,z,1))**2
            reconstructed=paired(ONE,z,1),paired(scale(I,-1),z,1)
            assert reconstructed==z and port(mixed,reconstructed)==H
            # A library-origin rotation must not change misalignment.
            assert mul(g2,mul(conj(g1),conj(g1)))==(8,-6)
            n+=1
        assert misses1 and misses2
        obstructions+=1
    print("matched exact modules + carrier + complex sideband ratio: held mixed powers 10/36 versus 2/36")
    print(f"{n} rational lift, Fourier, margin and reconstruction checks; {obstructions} phases with one-pair counterfits")
    print("nonzero three-mode cancellation: sideband real contrast alone sufficient; aligned harmonics: first contrast enough")
    print("scope: synthetic exact coherent sum at one tick; no held measurement, host or hardware run")


if __name__=="__main__":
    sweep()
