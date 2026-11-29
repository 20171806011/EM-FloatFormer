#!/usr/bin/env python3
"""Deterministic finite geometry and actual cache/late-query/one-read fixtures.
The growing-degree asymptotic table is NOT implemented or inferred from these tests.
Uses Decimal for numerical diagnostics, not a substitute for the Lean kernels.
"""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
from itertools import product
from math import ceil,log
from random import Random
import json
getcontext().prec=150
ONE=D(1); TWO=D(2)
ALPHA=ONE.exp()-2; L=TWO.ln()

def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def rnd(x):return fl(x+D('0.5'))
def F(s):return s+s.exp()
def clipped(x):return min(ONE,max(-F(L),x))

def greedy_fixture():
    # A genuine rounded d=2,N=2 polynomial pattern, with no cyclic wrap.
    digits=list(product(range(2),repeat=2))
    A=sorted({rnd(10*(D(a)+D(b)*ALPHA)) for a,b in digits})
    assert A==[0,7,10,17]
    P=list(product(A,A)); Mz,Mu=48,24; J=max(A)
    R=set(product(range(Mz+1),range(Mu+1)))
    V=list(product(range(-J,Mz+1),range(-J,Mu+1)))
    for x in R:
        shifts={(x[0]-a,x[1]-b) for a,b in P}
        assert len(shifts)==len(P) and all(v in V for v in shifts)
    all_covers={v:{(v[0]+a,v[1]+b) for a,b in P}&R for v in V}
    remaining=set(R); chosen=[]; sizes=[]
    while remaining:
        v=min(V,key=lambda v:(-len(all_covers[v]&remaining),v))
        covered=all_covers[v]&remaining
        assert len(V)*len(covered)>=len(P)*len(remaining)
        sizes.append([len(remaining),len(covered)])
        remaining-=covered;chosen.append(v)
    bound=ceil(len(V)/len(P)*(log(len(R))+1))
    assert len(chosen)<=bound
    assert R<=set().union(*(all_covers[v] for v in chosen))
    return dict(pattern=A,rectangle=[Mz,Mu],points=len(R),translations_available=len(V),
        multiplicity=len(P),chosen=len(chosen),bound=bound,translation_list=chosen,
        greedy_sizes=sizes,scope='complete finite nonwrapping cover; independent of critical-risk fixture')

class Codec:
    """A lazy, valid translation cover for a FIXED four-point scalar pattern.
    It uses {0,J} subset A to cover each coordinate. It does not claim the
    optimal growing-N greedy cardinal, or a finite-precision rate advantage.
    """
    def __init__(self,power):
        self.r=TWO**(-power);self.sigma=self.r.sqrt();self.h=self.sigma.sqrt()/2
        self.delta=self.r/32;self.U=(2*(128/self.r**2).ln()).sqrt()
        self.H=16*(self.sigma+self.r+3*self.sigma*self.U);self.B=16*self.h
        self.Mz=ce(self.B/self.delta);self.Mu=ce(3*self.h/self.delta)
        self.kmax=fl(ONE/self.B);self.S=self.h/64
        self.digits=list(product(range(2),repeat=2))
        self.G=[self.S*(a+b*ALPHA) for a,b in self.digits]
        self.A=[rnd(g/self.delta) for g in self.G]
        self.J=rnd(self.S/self.delta)
        assert 0 in self.A and self.J in self.A and len(set(self.A))==4
        self.queries=[D(0),D('.5'),D(1),ALPHA]
        self.gap_ratios=[]
        for qi,t in enumerate(self.queries):
            groups={}
            for i,(a0,a1) in enumerate(self.digits):
                for j,(b0,b1) in enumerate(self.digits):
                    if qi==0:key=(a0,a1,0)
                    elif qi==1:key=(2*a0-b0,2*a1-b1,0)
                    elif qi==2:key=(a0-b0,a1-b1,0)
                    else:key=(a0,a1-b0,-b1)
                    orig=self.G[i]-t*self.G[j]
                    rounded=self.delta*(self.A[i]-t*self.A[j])
                    groups.setdefault(key,[]).append((orig,rounded))
            originals=[]
            for vals in groups.values():
                assert max(x[0] for x in vals)-min(x[0] for x in vals)<self.r**2
                assert max(x[1] for x in vals)-min(x[1] for x in vals)<=2*self.delta
                originals.append(vals[0][0])
            gap=min(abs(x-y) for i,x in enumerate(originals) for y in originals[i+1:])
            assert gap>16*self.H
            self.gap_ratios.append(str(gap/self.H))
        assert self.H<=self.h and 29*self.h-2*self.delta>16*self.H

    def shift(self,n):
        # n=2J*k+b+bit*J, 0<=b<J. Same global cover for every source.
        k,rem=divmod(n,2*self.J)
        return 2*self.J*k+rem%self.J

    def encode(self,s,v,z):
        anchor=fl(s/self.h);s0=anchor*self.h;c=1+s0.exp()
        wbin=fl((z-c*v+3*L)/self.sigma)
        block=fl(z/self.B);u0=F(s0)
        xz=rnd((z-block*self.B)/self.delta);xu=rnd((F(s)-u0)/self.delta)
        vz,vu=self.shift(xz),self.shift(xu)
        assert 0<=xz<=self.Mz and 0<=xu<=self.Mu
        assert xz-vz in self.A and xu-vu in self.A
        return (anchor,wbin,block%3,vz,vu)

    def observe(self,s,v,t,noise):
        return v-t*s+self.sigma*noise

    def decode(self,message,t,y):
        # This entry point has NO state or noise argument.
        anchor,wbin,colour,vz,vu=message
        s0=anchor*self.h;c=1+s0.exp();u0=F(s0)
        Wq=(D(wbin)+D('.5'))*self.sigma-3*L
        B_t=Wq+c*y+t*(c*s0-u0)
        local=[]
        for az,au in product(self.A,self.A):
            xz,xu=vz+az,vu+au
            if 0<=xz<=self.Mz and 0<=xu<=self.Mu:
                local.append(self.delta*(xz-t*xu)-t*u0)
        assert local
        # Exact nearest block for EACH local target; no huge block enumeration.
        # Allowed block indices are colour+3j in [0,kmax].
        jmax=(self.kmax-colour)//3
        assert jmax>=0
        candidates=[]
        for offset in local:
            center=(B_t-offset-colour*self.B)/(3*self.B)
            for j in {max(0,min(jmax,fl(center))),max(0,min(jmax,ce(center)))}:
                block=colour+3*j
                candidates.append(block*self.B+offset)
        best=min(candidates,key=lambda x:(abs(B_t-x),x))
        return clipped(best)

    def run(self,power,rng):
        sources=[(D(0),D(0),D(0)),(L,L,ONE),(self.h,L/2,self.B),
                 (self.h-self.r,L/2,self.B-self.r),(self.h+self.r,L/2,self.B+self.r)]
        for _ in range(8):
            sources.append(tuple(D(rng.randrange(1,10**10))/D(10**10)*width for width in (L,L,ONE)))
        maxerr=D(0);cases=0;records=[]
        for s,v,z in sources:
            message=self.encode(s,v,z)  # exactly once, before the query
            for qi,t in enumerate(self.queries):
                for noise in (-self.U,D(-1),D(0),D(1),self.U):
                    y=self.observe(s,v,t,noise)
                    out=self.decode(message,t,y);target=z-t*F(s)
                    er=abs(out-target)/self.delta
                    assert er<=D(3),dict(power=power,query=qi,noise=str(noise),error_delta=str(er))
                    if er>maxerr:
                        maxerr=er
                        records=[dict(source=list(map(str,(s,v,z))),message=message,
                         query=qi,noise=str(noise),observation=str(y),output=str(out),
                         target=str(target),error_delta=str(er))]
                    cases+=1
        return dict(power=power,cases=cases,max_error_in_delta=str(maxerr),
          original_projection_gap_over_H=self.gap_ratios,witness=records,
          pattern_size=len(self.A),scope='original continuous source / late query / one actual read; fixed N=2 mechanism fixture, NOT asymptotic rate test')

rng=Random(2026112903)
result=dict(arithmetic='150-digit Decimal diagnostic; exact integer greedy cover',
    greedy=greedy_fixture(),actual_interface=[Codec(p).run(p,rng) for p in (128,192,256)],
    theoretical_guarded_risk_bound='265/1024*r^2, from proof and Lean, not Monte Carlo')
print(json.dumps(result,indent=2))
