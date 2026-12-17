#!/usr/bin/env python3
"""Actual nonperiodic address encoder/one-read decoder. Not a rate fit."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING
import json, random, sys
SEED=2026112911
rng=random.Random(SEED)
def fl(x): return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x): return int(x.to_integral_value(rounding=ROUND_CEILING))
def nearest(x): return fl(x+D('.5'))
def uniform(): return D(rng.getrandbits(53))/D(2**53)
def pell(B):
    p,q,e=3,2,1
    assert B>=q
    while p+q<=B: p,q,e=p+2*q,p+q,-e
    assert p*p-2*q*q==e and e*e==1 and D(q)<=B<3*q
    return p,q,e
with localcontext() as ctx:
    ctx.prec=200
    S=D(2).sqrt(); L=D(2).ln(); ts=(D(0),D('.5'),D(1),S-1)
    F=lambda s:s+s.exp()
    rows=[]
    for power in (40,80,120,256):
        r=D(2)**(-power); sigma=r.sqrt(); h=sigma.sqrt()/2
        U=(2*(128/r**2).ln()).sqrt(); step=r/8
        p,q,e=pell(1/(8192*sigma*U)); qr=D(q)
        def address(x):
            j=fl(qr*x); n=(e*p*j)%q; m=(j-p*n)//q
            assert q*m+p*n==j and 0<=n<q
            a=D(m)+D(n)*S
            assert abs(x-a)<=2/qr+D('1e-100')
            assert -2*q<=m<=4 and -1<=a<=4
            return m,n,a
        def encode(s,v,z):
            anchor=fl(s/h); s0=h*anchor; c=1+s0.exp()
            wbin=fl((z-c*v+3*L)/sigma)
            mz,nz,az=address(z); mf,nf,af=address(F(s))
            jz=fl((z-az)/step); jf=fl((F(s)-af)/step)
            return (anchor,wbin,jz,jf)
        def decode(message,t,y):
            anchor,wbin,jz,jf=message
            s0=h*anchor; c=1+s0.exp()
            wq=-3*L+(D(wbin)+D('.5'))*sigma
            coarse=wq+c*y+t*(c*s0-F(s0))
            offset=step*(D(jz)-t*D(jf)); b=coarse-offset
            center=nearest(2*qr*b); candidates=[]
            for k in range(center-10,center+11):
                b0=(e*p*k)%q
                for ell in range(-8,9):
                    B=b0+ell*q
                    if abs(B)>8*q: continue
                    assert (k-p*B)%q==0
                    A=(k-p*B)//q; value=(D(A)+D(B)*S)/2
                    if abs(value)<=8: candidates.append(value)
            value=min(candidates,key=lambda x:abs(x-b)) if candidates else D(0)
            return min(D(1),max(-F(L),offset+value))
        states=[((1+uniform()).ln(),(1+uniform()).ln(),uniform()) for _ in range(70)]
        states += [(s,v,z) for s in (D(0),L) for v in (D(0),L) for z in (D(0),D(1))]
        for index in (0,fl(L/h)//3,fl(L/h)-1):
            for delta in (-r,D(0),r):
                s=h*index+delta
                if 0<=s<=L: states.append((s,L/2,D('.5')))
        maxerr=D(0); checks=0
        for s,v,z in states:
            message=encode(s,v,z)
            for t in ts:
                for noise in (-U,D(0),U,D(str(rng.gauss(0,1)))):
                    y=v-t*s+sigma*noise
                    out=decode(message,t,y); err=abs(out-(z-t*F(s)))
                    if abs(noise)<=U: assert err<=r/4+D('1e-90'),(power,s,t,noise,err/r)
                    maxerr=max(maxerr,err/r); checks+=1
        rows.append(dict(r_power=power,p=p,q=q,pell_norm=e,states=len(states),outputs=checks,
            maximum_error_over_r=str(maxerr),guard_gap_over_sigmaU=str(1/(160*qr*sigma*U)),
            residual_field_alphabet_bound=2*ce(2/(qr*step))+3))
    counts=[]
    for power in (40,80,120,256,512,1024,2048):
        ctx.prec=int(power*.31)+150
        r=D(2)**(-power); sigma=r.sqrt();h=sigma.sqrt()/2
        U=(2*(128/r**2).ln()).sqrt();p,q,e=pell(1/(8192*sigma*U))
        nS=fl(L/h)+1;nW=fl((1+3*L)/sigma)+1;nR=2*ce(16/(D(q)*r))+3
        bits=(nS*nW*nR*nR-1).bit_length()
        counts.append(dict(r_power=power,fixed_bits_upper=bits,log2_inverse_epsilon=2*power,
            normalized_bits=str(D(bits)/(2*power))))
print(json.dumps(dict(python=sys.version,precision_test=200,seed=SEED,rows=rows,counts=counts,
    scope='explicit continuous-source encoder and one-read decoder tests; constants deliberately loose; no numerical lower-bound inference'),indent=2))
