#!/usr/bin/env python3
"""Paired binary gates with arbitrary unary addresses. Run after paired.py.
See paired_extra.md. Integer checks only, no installed dependencies needed.
"""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import paired as old
from paired import (SCALE,STRATS,COVERS,KERNEL,bit,bit2,bits,F,B,E,ceil,
                    LIM,CAP,PRICE,flip,canonical)
import paired_extra_paths as paths
from paired_extra_paths import SINGLE,BASE,SPECIAL,single

def ex_masks(f):
    if f in SINGLE:return (0,)
    return canonical(f)+(12,)
def admissible(f):
    return {v for g in ex_masks(f) for v in (g,flip(g))}
def extra_cases():
    for code,label in enumerate(SPECIAL):
        f,w,g,hs=label
        for l,t in product(ex_masks(g),ex_masks(f)):
            if label in BASE and 12 not in (l,t):continue
            yield code,l,t
def records(code,l,t):
    f,w,g,hs=SPECIAL[code]
    n=len(w)
    for X in bits(n+1):
        for Y in bits(n+1):
            z=1
            for i in range(n):
                z*=KERNEL(w[i],hs[i],X[i],Y[i+1],Y[i],X[i+1])
            if g in SINGLE:A=[(u==0)*single(g,Y[0],X[0]) for a,u in bit2]
            else:A=[KERNEL(g,l,Y[0],u,X[0],a) for a,u in bit2]
            if f in SINGLE:C=[(v==0)*single(f,X[-1],Y[-1]) for b,v in bit2]
            else:C=[KERNEL(f,t,X[-1],v,Y[-1],b) for b,v in bit2]
            W=[z*A[2*a+u]*C[2*b+v] for a,b,u,v in bits(4)]
            yield X,Y,W
def raw(code,l,t,i,j):
    s=extra=0
    for X,Y,W in records(code,l,t):
        rows=[]
        for a0 in bit:
            row=[]
            for u,v in bit2:
                a=0 if i==-2 else a0 if i==-1 else v if i==0 else Y[i]
                b=0 if j==-2 else a0 if j==-1 else u if j==0 else X[j-1]
                row.append(W[8*a+4*b+2*u+v])
            rows.append(row)
        mass=max(map(sum,rows))
        extra+=sum(map(max,zip(*rows)))-mass
        s+=mass
    return s,extra
def internals():
    hi0=hi1=act=zero=one=0
    for code,(f,w,g,hs) in enumerate(SPECIAL):
        n=len(w);div=B**(n+2)
        for l,t in product((0,)if g in SINGLE else range(16),(0,)if f in SINGLE else range(16)):
            total=sum(max(sum(W[j:j+4]) for j in (0,4,8,12)) for X,Y,W in records(code,l,t))
            if total<div:continue
            assert l in admissible(g) and t in admissible(f),(code,l,t,total/div)
            # A singleton has no omitted label. Its second coordinate is a
            # dummy zero in the switch certificate. No reference may point to it.
            left=(-2,)if g in SINGLE else range(-1,n+1)
            right=(-2,)if f in SINGLE else range(-1,n+1)
            for i,j in product(left,right):
                if i<=-1 and j<=-1:continue
                if (i,j) in ((0,0),(0,-2),(-2,0)):continue
                s,A=raw(code,l,t,i,j)
                assert s*1000<999*div and A*1000<=LIM*999*div,(code,l,t,i,j)
                # Top up the component to .999 by an input-independent atom.
                if i==-1 or j==-1:
                    one+=1;hi1=max(hi1,ceil(E*s,div));act=max(act,ceil(E*A*1000,999*div))
                else:
                    zero+=1;hi0=max(hi0,ceil(E*s,div))
    print('internal addresses, zero/one external',zero,one,
          'masses, activation /',E,hi0,hi1,act,flush=True)
def switches():
    hi=cap=0
    with Path(__file__).with_name('paired_extra.tbl').open() as fp:
        for code,l,t in extra_cases():
            n=len(SPECIAL[code][1])
            assert tuple(map(int,fp.readline().split()))==(code,l,t)
            sums=[0]*48;div=B**(n+2)
            for X,Y,W in records(code,l,t):
                v=list(map(int,fp.readline().split()))
                assert len(v)==48 and min(v)>=0
                for a,idx in zip(W,COVERS):
                    assert sum(v[i] for i in idx)*div>=SCALE*a,(code,l,t,X,Y)
                sums=[x+y for x,y in zip(sums,v)]
            off=0;sw=[[0,0],[0,0]];act=[0,0,0]
            for m,(j,t,w) in zip(sums,STRATS):
                if j>=0:
                    sw[j][t]+=m
                else:
                    off+=m
                    a=w[0]^w[1];b=w[2]^w[3]
                    act=[u+m*z for u,z in zip(act,(a,b,a*b))]
            assert all(u==v for u,v in sw)
            on=sum(u for u,v in sw)
            assert off>0 and on<=CAP*(off+on)
            assert max(act[:2])<=LIM*off and act[2]<=LIM**2*off
            assert off+(1+PRICE)*on<SCALE
            hi=max(hi,off+(1+PRICE)*on);cap=max(cap,Q(on,off+on))
        assert not fp.read().strip()
    print('switch cases',len(tuple(extra_cases())),
          'cap and final upper /',E,ceil(E*cap.numerator,cap.denominator),
          ceil(E*hi.numerator,SCALE*hi.denominator))

if __name__=='__main__':
    old.G=tuple(range(16))
    old.check_local()
    paths.check()
    internals()
    old.switches()
    switches()
    print('Arbitrary unary addresses verified. Additional dependencies in paired_extra.md.')

