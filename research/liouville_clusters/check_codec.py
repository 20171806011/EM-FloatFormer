#!/usr/bin/env python3
"""True Liouville query, fixed j=3 base, variable length, one noisy read.
Numerical interface evidence only. The optimal finite cover is proved, not
materialized at astronomical scale; this fixture uses the full translation
rectangle and explicitly does NOT certify its label count as optimal.
"""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from fractions import Fraction as Fq
from math import factorial
from random import Random
import json


def floor(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def nearest(x):return floor(x+D('.5'))
def ff(x):return x+x.exp()

def phase(power,j):
    r=Fq(1,10**power);sigma=Fq(1,10**(power//2));h=Fq(1,2*10**(power//4))
    low=Fq(1,10**factorial(j+1));high=2*low
    if high*h<=r:kind='merge-safe: entire beta*h bound <= r'
    elif low*h>r and high*h<sigma:kind='transition: r < beta*h < sigma'
    elif low*h>=sigma:kind='above-sigma: beta*h >= sigma'
    else:kind='boundary interval overlaps thresholds'
    return dict(r_power=power,truncation=j,beta_lower_power=factorial(j+1),
                beta_upper_multiplier=2,exact_rational_classification=kind)

def finite_budget(power,m):
    # Exact finite EXISTENCE bound for the greedy subcover, distinct from
    # the full-rectangle fixture encoder. No table materialization or slope fit.
    r=Fq(1,10**power);sigma=Fq(1,10**(power//2));h=Fq(1,2*10**(power//4))
    q=10**6;N=10**16;S=h/(4*N);beta_lower=Fq(1,10**24)
    # log x <= x-1 gives U^2 <=254+36*power <=[16(power+1)]^2.
    U_upper=16*(power+1)
    H_upper=16*(sigma+r+3*sigma*U_upper)
    assert S*beta_lower**(m+1)/(4*q)>=16*H_upper
    T=10**(3*power//4)
    R=(256*T+1)*(48*T+1)
    V=(264*T+1)*(56*T+1)
    P=N**(2*m)
    # ln R < log2 R < bit_length(R); round up the exact rational bound.
    cover=(V*(R.bit_length()+1)+P-1)//P
    anchors=2*10**(power//4)+1
    wbins=4*10**(power//2)+2
    labels=3*anchors*wbins*cover
    bits=(labels-1).bit_length()
    return dict(cache_bits_upper=bits,cover_index_bits_upper=(cover-1).bit_length(),
      guard_certificate='exact Fraction inequality using beta>=10^-24 and U<=16(power+1)',
      exact_comparison_to_normalization=(1<<bits)<10**(2*power),
      interpretation='finite code-existence cardinal bound from the greedy theorem; NOT the fixture encoder label count')

class Codec:
    def __init__(self,power):
        self.power=power;self.r=D(10)**(-power);self.sigma=self.r.sqrt();self.h=self.sigma.sqrt()/2
        self.delta=self.r/32;self.U=(2*(128/self.r**2).ln()).sqrt()
        self.H=16*(self.sigma+self.r+3*self.sigma*self.U);self.block=16*self.h
        self.L=D(2).ln();self.q=10**6;self.p=110001;self.N=10**16;self.D=2*self.q
        self.alpha=D(0);k=1
        while factorial(k)<=power+200:
            self.alpha+=D(10)**(-factorial(k));k+=1
        self.omitted_tail_upper_power=factorial(k)
        self.beta=self.alpha-D(self.p)/self.q
        self.S=self.h/(4*self.N)
        x=(self.S/(64*self.q*self.H)).ln()/(-self.beta.ln())
        self.m=floor(x)-1
        assert self.m>=1
        assert self.S*self.beta**(self.m+1)/(4*self.q)>=16*self.H
        self.C=D(3*self.D*(self.N-1))
        self.tail_guard=self.beta*self.C/(1-self.beta)
        assert self.tail_guard<D('.25')
        self.kmax=floor(1/self.block)
        self.Mz=floor(self.block/self.delta)+1;self.Mu=floor(3*self.h/self.delta)+1
        self.queries=[D(0),D('.5'),D(1),self.alpha]
        self.parameters=[(0,0),(self.q,0),(self.D,0),(2*self.p,1)]

    def digits(self,x):
        # An explicit covering translate in the full rectangle. Selection is
        # replaced by the fixed greedy-cover index in the proven rate theorem.
        a=[]
        for _ in range(self.m):a.append(x%self.N);x//=self.N
        return a

    def value(self,a):
        out=D(0)
        for x in reversed(a):out=D(x)+self.beta*out
        return out

    def encode(self,s,v,z):
        anchor=floor(s/self.h);s0=anchor*self.h;c=1+s0.exp();u0=ff(s0)
        wbin=floor((z-c*v+3*self.L)/self.sigma)
        block=floor(z/self.block)
        xz=nearest((z-block*self.block)/self.delta);xu=nearest((ff(s)-u0)/self.delta)
        az,au=self.digits(xz),self.digits(xu)
        gz,gu=self.S*self.value(az),self.S*self.value(au)
        assert 0<=gz<=self.h/2 and 0<=gu<=self.h/2
        vz=xz-nearest(gz/self.delta);vu=xu-nearest(gu/self.delta)
        message=(anchor,wbin,block%3,vz,vu)
        witness=dict(az=az,au=au,block=block)
        return message,witness

    def observe(self,s,v,t,noise):return v-t*s+self.sigma*noise

    def decode(self,message,t,y):
        # ONLY complete message, actual question and the single observed Y.
        anchor,wbin,colour,vz,vu=message
        s0=anchor*self.h;c=1+s0.exp();u0=ff(s0)
        wq=(D(wbin)+D('.5'))*self.sigma-3*self.L
        coarse=wq+c*y+t*(c*s0-u0)
        offset=self.delta*(D(vz)-t*vu)-t*u0
        jmax=(self.kmax-colour)//3
        j=max(0,min(jmax,nearest((coarse-offset-colour*self.block)/(3*self.block))))
        block=colour+3*j;offset+=block*self.block
        residual=self.D*(coarse-offset)/self.S
        coeff=[]
        for _ in range(self.m+1):
            d=nearest(residual);coeff.append(d);residual=(residual-d)/self.beta
        answer=offset+self.S/self.D*self.value(coeff)
        answer=min(D(1),max(-ff(self.L),answer))
        return answer,dict(block=block,coefficients=coeff)

    def run(self,rng):
        sources=[(D(0),D(0),D(0)),(self.L,self.L,D(1)),
           (self.h,self.L/2,self.block),(self.h-self.r,self.L/2,self.block-self.r),
           (self.h+self.r,self.L/2,self.block+self.r)]
        for _ in range(4):
            sources.append(tuple(D(rng.randrange(1,10**12))/10**12*w for w in (self.L,self.L,D(1))))
        count=0;maxerr=D(0);witness=None
        for s,v,z in sources:
            message,enc=self.encode(s,v,z) # before query and noise
            for qi,t in enumerate(self.queries):
                p,e=self.parameters[qi]
                a=enc['az']+[0];b=enc['au']+[0]
                expected=[self.D*a[i]-p*b[i]-(e*self.D*b[i-1] if i else 0) for i in range(self.m+1)]
                for noise in (-self.U,D(-1),D(0),D(1),self.U):
                    y=self.observe(s,v,t,noise)
                    answer,trace=self.decode(message,t,y)
                    assert trace['block']==enc['block']
                    assert trace['coefficients']==expected
                    error=abs(answer-(z-t*ff(s)))/self.delta
                    assert error<=3,(self.power,qi,str(error))
                    count+=1
                    if error>maxerr:
                        maxerr=error
                        witness=dict(source=list(map(str,(s,v,z))),message=message,
                          query=qi,noise=str(noise),error_delta=str(error),
                          decoded_coefficients=trace['coefficients'])
        return dict(r_power=self.power,fixed_truncation=3,alphabet=self.N,length=self.m,
          cases=count,max_error_delta=str(maxerr),tail_digit_guard=str(self.tail_guard),
          finite_cover_budget=finite_budget(self.power,self.m),
          first_omitted_alpha_term_power=self.omitted_tail_upper_power,
          true_alpha_approximation_error_bound='2*10^(-first_omitted_alpha_term_power)',
          source_and_message_witness=witness,
          later_truncation_phases=[phase(self.power,j) for j in (3,4,5)],
          scope='full real-query variable-length reader; full-rectangle translate fixture, not asymptotic cover implementation')

rng=Random(2026112904);rows=[]
for power in (400,800,1200):
    with localcontext() as ctx:
        ctx.prec=power+180
        rows.append(Codec(power).run(rng))
print(json.dumps(dict(arithmetic='Decimal with precision r_power+180; exact integer coefficient recovery; separate Fraction interval classifications',
 results=rows,total_cases=sum(x['cases'] for x in rows),
 transition_audit=[phase(p,j) for p,j in ((24,3),(48,3),(72,3),(120,3))]),indent=2))
