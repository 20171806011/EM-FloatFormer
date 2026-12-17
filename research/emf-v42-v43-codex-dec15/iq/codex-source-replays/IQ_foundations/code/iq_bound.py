#!/usr/bin/env python3
"""Certified interval for a population idealization of a V39 flat0 subtask.

No trials, model, GPU, waveform replay or floating point. See PROOFS.zh.md.
All scalars through the integration are integers in units 10**(-36).
The lower endpoint survives any information loss after observing the wave.
The upper endpoint requires the extra oracle information and ideal real IQ.
"""
from math import isqrt
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
import json

S=10**36
def up(a,b):return -((-a)//b)
def rootup(a):
    z=isqrt(a)
    return z+(z*z<a)
def uppermul(a,b):return up(a*b,S)
def decimal(y):return str(y//S)+'.'+str(y%S).zfill(36)

def atan_reciprocal(k):
    # Positive alternating terms. Partial sums ending in a negative
    # (positive) term are lower (upper) bounds including the tail.
    L=H=0
    for i in range(41):
        den=k**(2*i+1)*(2*i+1)
        num=S*(-1 if i%2 else 1)
        L+=num//den;H+=up(num,den)
        if i==39:low=L
    return low,H

def normal_const():
    a,b=atan_reciprocal(5);c,d=atan_reciprocal(239)
    piL=16*a-4*d;piH=16*b-4*c
    assert 3*S<piL<piH<4*S
    # c=1/sqrt(2*pi), brackets by integer square roots
    return isqrt(S**3//(2*piH)),rootup(up(S**3,2*piL))
CL,CH=normal_const()

@cache
def phi(i):
    # Bounds on Phi(i/100) by the integrated exponential series.
    if i<0:
        a,b=phi(-i)
        return S-b,S-a
    assert i<=650
    a=b=S*i//100;L=H=0
    for j in range(141):
        if j&1:L-=b;H-=a
        else:L+=a;H+=b
        if j==139:lo=L
        # The ratio for t_(j+1) / t_j is eventually below one.
        num=i*i*(2*j+1)
        den=20000*(j+1)*(2*j+3)
        a=(a*num)//den;b=up(b*num,den)
    assert 0<=lo<=H
    low=S//2+lo*CL//S;high=S//2+uppermul(H,CH)
    assert 0<=low<=high<=S and high-low<10**17
    return low,high

@cache
def exp100(i):
    if i<0:
        a,b=exp100(-i)
        return S*S//b,up(S*S,a)
    assert i<=1600
    a=b=S;L=H=S
    for k in range(1,161):
        a=a*i//(100*k);b=up(b*i,100*k)
        L+=a;H+=b
    # Remaining ratios are <1/2, so residual sum < last term.
    assert 0<=H+b-L<10**17
    return L,H+b

def lower(x,k):return x**k//S**(k-1)
def upper(x,k):return up(x**k,S**(k-1))

def certified():
    n=192;m=2*n;r=m-2
    edge=(r*(r-2)+2)//2
    C=9*n*(n-1)//2
    scale=(S//20,S)
    tmin,tmax=150,600
    F0={i:phi(i)for i in range(tmin,tmax+1)}
    A={i:exp100(4*i-800) for i in F0}
    powers={i:(lower(l,m-1),upper(h,m-1))for i,(l,h)in F0.items()}
    parts={};moment={}
    for i in range(tmin,tmax):
        l,h=F0[i];v,w=F0[i+1]
        parts[i]=(max(0,v-h),max(0,powers[i+1][0]-powers[i][1]),
                  max(0,lower(v,m)-upper(h,m)-uppermul(m*(w-l),powers[i][1])))
    for j,(fl,fh) in F0.items():
        e=phi(j-400)[0]*S//fh;eh=up(phi(j-400)[1]*S,fl)
        vh=up(exp100(1600)[1]*phi(j-800)[1],fl)-(e*e//S)
        assert 0<=e<=eh and vh>0
        moment[j]=(e,eh,vh)
    # Bounds accumulated as integer products with denominator S**2.
    lo=[0,0];deficit=[0,0];mass=0;bins=0;positive=0
    for i in range(tmin,tmax):
        X=A[i][0];Xu=A[i+1][1]
        for j in range(tmin,i+1):
            bins+=1
            # probability both top Z are in bin i, or max in i and second in j
            p=(parts[i][2] if i==j else m*parts[i][0]*parts[j][1]//S)
            # Use only different-symbol top two. Other mass contributes
            # zero to the lower bound, at most tau to the upper.
            p=p*(m-2)//(m-1)
            if not p:continue
            mass+=p;positive+=1
            Y=A[j][0];Yu=A[j+1][1]
            e,eh,v=moment[j]
            # Ignore opposite edit as a LOWER bound. U is the sum over
            # graph edges between the 384 directional likelihood ratios.
            mean=(X*Y+(X+Y)*(r-1)*e+edge*e*e)//(C*S)
            # Variance exact before rounding by the multilinear expansion.
            t=(r-2)*(X+Y+(r-2)*eh)**2+(X+(r-1)*eh)**2+(Y+(r-1)*eh)**2
            var=up(v*t+v*v*edge*S,C*C*S) # units 1/S**2
            fixed=X*Y//(S*C)
            # UPPER expectation uses the full alternative, including
            # opposite edits. The partner product is the opposite LR.
            eu=moment[j+1][1]
            x=Xu+uppermul(S+Xu,eu);y=Yu+uppermul(S+Yu,eu)
            w=2*eu+uppermul(eu,eu)
            hi=up(x*y+(n-2)*(x+y)*w+(n-2)*(n-3)//2*w*w,C*S)
            for k,tau in enumerate(scale):
                b=(tau+mean-rootup((tau-mean)**2+var))//2
                b=max(b,min(tau,fixed))
                assert 0<=b<=min(tau,hi)
                lo[k]+=p*b
                deficit[k]+=p*max(0,tau-hi)
    assert 0<mass<S
    interval=[(lo[k]//S,t-deficit[k]//S)for k,t in enumerate(scale)]
    miss=(interval[0][0]-S//100)*20
    b0,b1=interval[1][0]//2,up(interval[1][1],2)
    assert miss>S*251//1000 and b0>S*4269//100000 and b1<S*5436//100000
    constants={'normalization':(CL,CH),'cdf':F0,'exp':A,'moments':moment}
    return dict(scope='Ideal independent AWGN, 0 dB, four samples/symbol, QPSK, 192 symbols, two uniform distinct edits; oracle knows clean word and reference phase. One isolated query.',
      grid_step='1/100',grid_range=['1.50','6.00'],bins=bins,positive_bins=positive,
      certified_mass_used_at_least=decimal(mass),normalization=tuple(map(decimal,(CL,CH))),
      integer_brackets_sha256=sha256(json.dumps(constants,sort_keys=True).encode()).hexdigest(),
      E_true_min_tau_LR={decimal(t):list(map(decimal,v))for t,v in zip(scale,interval)},
      lower_miss_if_false_admit_at_most_1_percent=decimal(miss),
      balanced_oracle_error_interval=[decimal(b0),decimal(b1)],
      upper_requires_extra_oracle_information=True,
      model_qualifications='Population only. No finite-seed, host, non-AWGN, V42, or hardware claim.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(certified(),indent=2,sort_keys=True))
