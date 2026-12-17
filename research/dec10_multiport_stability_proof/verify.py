#!/usr/bin/env python3
"""Exact rational reciprocal calibrations; no RF input or model required."""
import json
from fractions import Fraction as F

Z = (F(0), F(0))
ONE = (F(1), F(0))
I = (F(0), F(1))


def add(a,b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a,b):
    return (a[0]-b[0], a[1]-b[1])


def conj(a):
    return (a[0], -a[1])


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def scale(k,a):
    return (k*a[0], k*a[1])


def norm2(a):
    return a[0]**2+a[1]**2


def zsum(rs):
    return tuple(sum(z[k] for z in rs) for k in (0,1))


def phases(t):
    return ((1-t*t)/(1+t*t), (2*t)/(1+t*t))


def family(r,s,z):
    g=(2*r*s,s*s-r*r)
    u=((scale(r,z),scale(s,I)),(scale(s,I),scale(r,conj(z))))
    v0=((scale(s,z),scale(r,I)),(scale(r,I),scale(s,conj(z))))
    v=tuple(tuple(mul(g,q) for q in row) for row in v0)
    return u,v,g


def power(row,z):
    return norm2(zsum([mul(a,b) for a,b in zip(row,z)]))


def anchors(u):
    return tuple(zsum(row) for row in u)


def ksum(row,j):
    return mul(row[j],conj(zsum([v for k,v in enumerate(row) if k!=j])))


def validate_unitary(u):
    for i in range(len(u)):
        for j in range(len(u)):
            assert u[i][j]==u[j][i]
            assert zsum([mul(a,conj(b)) for a,b in zip(u[i],u[j])])==(ONE if i==j else Z)


def contrast(u,v):
    a=anchors(u);b=anchors(v)
    n=len(u)
    for i in range(n):
        for j in range(i+1,n):
            dv=sub(v[i][j],u[i][j])
            lhs=mul(dv,conj(sub(a[i],a[j])))
            dk=sub(sub(ksum(v[i],j),ksum(u[i],j)),sub(ksum(v[j],i),ksum(u[j],i)))
            dc=sub(sub(b[i],a[i]),sub(b[j],a[j]))
            rhs=sub(dk,mul(v[i][j],conj(dc)))
            assert lhs==rhs


def stencil(u):
    n=len(u)
    for row in u:
        base=power(row,[ONE]*n)
        for j in range(n):
            points=[]
            for a in (scale(-1,ONE),I,scale(-1,I)):
                zv=[ONE]*n;zv[j]=a
                points.append(power(row,zv))
            k=((base-points[0])/4,(points[2]-points[1])/4)
            assert k==ksum(row,j)
    return n*n


def householder(w):
    d=sum(a*a for a in w)
    return tuple(tuple((F(i==j)-F(2*a*b,d),F(0))
                       for j,b in enumerate(w)) for i,a in enumerate(w))


def test_main():
    checks=0
    for tv in [F(1,k) for k in range(3,16)]:
        r,s=phases(tv)
        for ta in [F(1,k) for k in range(4,25)]:
            z=phases(ta)
            u,v,g=family(r,s,z)
            validate_unitary(u);validate_unitary(v)
            c=anchors(u);d=anchors(v)
            assert ksum(u[0],0)==ksum(v[0],0)
            assert ksum(u[1],0)==ksum(v[1],0)
            for m,(ca,da) in enumerate(zip(c,d)):
                zphase=z if m==0 else conj(z)
                assert sub(da,ca)==mul(sub(scale(s,g),scale(r,ONE)),sub(zphase,ONE))
                assert norm2(sub(da,ca))==(r*r-s*s)**2*norm2(sub(zphase,ONE))
            assert norm2(sub(c[0],c[1]))==4*r*r*z[1]**2
            contrast(u,v)
            checks+=1

    u,v,_=family(F(4,5),F(3,5),phases(F(1,7)))
    c=anchors(u);d=anchors(v)
    midpoint=[scale(F(1,2),add(ci,di)) for ci,di in zip(c,d)]
    midpoint_sq=max(norm2(sub(a,b)) for a,b in zip(c,midpoint))
    assert midpoint_sq==F(49,31250) and midpoint_sq<F(1,25)**2
    edit0=[(F(1,2),F(0)),ONE]
    edit1=[ONE,(F(1,2),F(0))]
    edit=[]
    for x in (u,v):
        base=power(x[0],[ONE,ONE])
        edit.append([base-power(x[0],edit0),base-power(x[0],edit1)])
    assert edit[0][0]>edit[0][1] and edit[1][0]<edit[1][1]
    assert (edit[0][0]-edit[0][1])==F(21,100)
    pilot=[(F(12,13),F(0)),(F(5,13),F(0))]
    powers=[power(x[0],pilot) for x in (u,v)]
    assert powers[0]-powers[1]==F(833,4225)
    assert (powers[0]-powers[1])>2*F(1,20)
    k=ksum(u[0],0)
    pError=F(1,500)
    eta=F(1,20)
    estimate_envelope=(eta+2*pError*F(60,169))/F(119,169)
    assert estimate_envelope<F(7,50)
    a=householder([1,2,3,5])
    b=householder([1,2,3,6])
    validate_unitary(a);validate_unitary(b)
    contrast(a,b)
    stencil_n=stencil(a)+stencil(b)+stencil(u)+stencil(v)
    return dict(exact_family_pair_replays=checks, grouped_stencil_coefficients_checked=stencil_n,
                common_anchor_midpoint_error_squared=str(midpoint_sq),
                admissible_old_anchor_radius='1/25',
                old_anchor_gap=str(F(56,125)),
                opposite_indexed_power_drop_ranks=[[str(q) for q in t] for t in edit],
                one_nonzero_pilot_powers=[str(p) for p in powers],
                one_pilot_gap=str(powers[0]-powers[1]),
                one_pilot_noisy_power_estimate_bound=str(estimate_envelope))


if __name__=='__main__':
    print(json.dumps(test_main(),indent=2,sort_keys=True))
