#!/usr/bin/env python3
"""CST-90 exact CPU audit. Python 3 stdlib, no data or network."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import factorial, isqrt
from itertools import product
from collections import Counter
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Run without -O: assertion checks are required")
assert sha256(Path(__file__).with_name("PREREG.md").read_bytes()).hexdigest() == (
    "8a9cd894e2739d8051e7868312d561005d4ab9ba2f4f5ffaafe4cfa11b6a1e13")
sgns = (-1,1)
def sgn(x):
    return 1 if x>=0 else -1

# Intervals of rationals; all printed decimals are outward, not floats.
@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __post_init__(self):
        assert self.lo<=self.hi
    def __add__(self,a):
        a=iv(a);return I(self.lo+a.lo,self.hi+a.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,a):
        return self+(-iv(a))
    def __rsub__(self,a):
        return iv(a)+(-self)
    def __mul__(self,a):
        a=iv(a)
        v=[x*y for x in (self.lo,self.hi) for y in (a.lo,a.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,a):
        a=iv(a);assert a.lo*a.hi>0
        return self*I(Q(1)/a.hi,Q(1)/a.lo)
    def __rtruediv__(self,a):
        return iv(a)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        if self.lo>=0:return I(self.lo**n,self.hi**n)
        if self.hi<=0:return ((-self)**n)*((-1)**n)
        if n%2:return I(self.lo**n,self.hi**n)
        return I(0,max((-self.lo)**n,self.hi**n)) if n else iv(1)
    def __str__(self):
        d=10**12
        def show(n):
            return ('-' if n<0 else '')+str(abs(n)//d)+'.'+str(abs(n)%d).zfill(12)
        return '['+show(self.lo*d//1)+','+show(-((-self.hi)*d//1))+']'

def iv(q):
    return q if isinstance(q,I) else I(Q(q),Q(q))
def meet(a,b):
    a,b=iv(a),iv(b)
    return max(a.lo,b.lo)<=min(a.hi,b.hi)
def arctan_inv(d):
    x=Q(1,d)
    p=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(40))
    return I(p,p+x**81/81)
def sqrt(n):
    d=10**42;k=isqrt(n*d*d)
    assert k*k <= n*d*d < (k+1)*(k+1)
    return I(Q(k,d),Q(k+1,d))

pm=16*arctan_inv(5)-4*arctan_inv(239)
D=10**42
pi=I(Q(pm.lo*D//1,D),Q(-((-pm.hi)*D//1),D))
assert pi.lo>Q(31415926,10**7) and pi.hi<Q(31415927,10**7)
def trig(x,kind):
    # Degree-47 Taylor polynomial and absolute Lagrange remainder.
    off={'s':1, 'c':0}[kind]
    x=iv(x)
    r=max(abs(x.lo),abs(x.hi))**48/factorial(48)
    return sum(((-1)**j*x**(2*j+off)/factorial(2*j+off) for j in range(24)),I(-r,r))

def phase_integral_checks():
    # Laurent polynomials for the circular density, z=exp(i*delta).
    def mult(a,b):
        c=Counter()
        for i,s in a.items():
            for j,t in b.items(): c[i+j]+=s*t
        return c
    c={1:Q(1,2),-1:Q(1,2)}
    u={0:1,**c}
    kernel=Counter({n:v*Q(16,45) for n,v in mult(mult(u,u),u).items()})
    kernel[0]+=Q(1,9)
    assert kernel[0]==1 and all(kernel[i]==kernel[-i] for i in range(4))
    assert kernel[1]==Q(2,3)
    assert mult(c,kernel)[0]==Q(2,3)
    assert kernel[1]*kernel[-1]==Q(4,9)
    sign=lambda x,y:Q(7,8) if x==y else Q(1,8)
    for s,t in product(sgns,repeat=2):
        mean=sum(S*T*sign(s,S)*sign(t,T) for S,T in product(sgns,repeat=2))
        assert mean==s*t*Q(9,16)
        assert mean*kernel[1]*kernel[-1]==s*t*Q(1,4)
        assert mean*Q(8,9)==s*t*Q(1,2)
    # Integral of the two terminal densities on a half interval for
    # both truth signs, checked as rational polynomial identities.
    def integrate_half(c0,c1,side):
        return c0+side*c1/2
    for u,q in product(sgns,[Q(1,8),Q(3,8),Q(1,2),Q(7,8)]):
        y=[integrate_half(Q(1,2),u*q/2,a) for a in sgns]
        assert min(y)>0 and sum(y)==1 and y[sgns.index(u)]==Q(1,2)+q/4
    print('K Fourier coeffs 0..3:',*[str(kernel[i]) for i in range(4)])
    print('Pair correlations polarity 9/16, phase 4/9, product 1/4; signed terminal half laws PASS')

def exact_bounds():
    # Independent of the kernel proofs: interval Taylor v. radical
    # checks and an alternate tangent (2π/7 vs. π/4 in Lean).
    print('pi',pi)
    f=lambda m:trig(pi/m,'s')*m/pi
    assert meet(f(1),0) and meet(f(2),2/pi)
    assert meet(f(3),3*sqrt(3)/(2*pi)) and meet(f(4),2*sqrt(2)/pi)
    for m in [1,2,3,4,5,7,8,16,32,1024]:
        score=f(m)
        assert 1-score.hi>=Q(2,3*m*m)
        assert 1-score.lo<=(pi**2/(6*m*m)).hi
        print('H optimum M='+str(m),score)
    gate=Q(9,10)
    assert f(3).hi<gate<f(4).lo
    minority=(1-gate)/(2*(1-Q(2,9)))
    assert minority==Q(9,140)
    for t in [2*pi/7,pi/4]:
        c=trig(t,'c');s=trig(t,'s')
        bound=c+7*(s-t*c)/(2*pi)+(1-c)*minority
        assert bound.hi<Q(896,1000)<gate
        print('Shared M<=7 ceiling tangent t/pi',t/pi,'upper expression',bound)
    mzero=Q(5,8);gain=3/(64*pi)
    print('U baseline',mzero,'oracle improvement',gain,'oracle U,V',mzero+gain)
    print('U 90% gate',mzero+gain*gate,'H four-sector lower margin over gate',gain*(f(4)-gate))
    # Anti-leak control: swapping future port alignment affects H, not E.
    # Exact disagreement of two angular half-planes: represent suffix angle
    # in units of pi; integrate lengths of table cells, no Monte Carlo.
    def switch(w):
        return {w+Q(i,2) for i in (-3,-1,1,3) if -1<w+Q(i,2)<1}
    r=Q(1,3)
    cuts=sorted({-1,1}|switch(r)|switch(-r))
    def action(w,t):
        return any(abs(w-t+2*k)<Q(1,2) for k in (-1,0,1))
    disagree=sum((b-a)/2 for a,b in zip(cuts,cuts[1:])
                 if action(r,(a+b)/2)!=action(-r,(a+b)/2))
    assert disagree==Q(2,3)
    print('Mirrored centre disagreement E=0 H='+str(disagree))
    dE=Q(3,64)*(2/pi)*(1-Q(2,9))
    dHp=Q(3,64)*trig(pi/12,'c')
    dHn=Q(3,64)*trig(7*pi/12,'c')
    assert min(dE.lo,dHp.lo)>Q(1,100) and dHn.hi<Q(-1,100)
    print('Both I windows: min contrast E >=',dE, 'H+ >=',dHp, 'H- <=',dHn)
    print('Acceptance decisions E=2 H=4 delayed E/H=8 (lower and witness)')

# Two independent raw front ends. IQ pilots sampled at four quadrature
# instants. Optical analyzer powers, a Jones polarization line and two rails.
def stokes(j):
    x,y=j
    return x*x-y*y,2*x*y
def synth_rf(j,p):
    x,y=stokes(j)
    return p+x,p+y,p-x,p-y
def read_rf(raw):
    a,b,c,d=raw
    return sgn((a+b+c+d)/4),(a-c)/2,(b-d)/2
def synth_opt(j,p):
    a,b=j
    return (1+p)/2,(1-p)/2,a*a,b*b,(a+b)**2/2,(a-b)**2/2
def read_opt(raw):
    a,b,c,d,e,f=raw
    return sgn(a-b),c-d,e-f

def rf_fringe(j,k):
    X=synth_rf(j,Q(0));Y=synth_rf(k,Q(0))
    coherent=sum(x*y for x,y in zip(X,Y))/2
    return Q(8,9)*(1+coherent/2),coherent  # E coefficient of 1/pi; H value
def opt_fringe(j,k):
    a,b=j;c,d=k
    par=(a*c+b*d)**2;cross=(a*d-b*c)**2
    assert par>=0 and cross>=0 and par+cross==1
    return Q(4,9)*(3*par+cross),par-cross

# A forward-only policy. The first map sees neither the later read,
# action history, time, query, target, route, episode ID nor settings.
# The choice of hardware reader is fixed for the entire instrument run.
def pack_late(X):
    s,x,y=X
    return 4*(s>0)+2*(x>0)+(y>0)
def pack_known_H(X):
    s,x,y=X
    return 2*(s*x>0)+(s*y>0)
def pack_known_E(X):
    s,_,_=X
    return int(s>0)
def pack_phase_only(X):
    _,x,y=X
    return 2*(x>0)+(y>0)
def bit(m,k):
    return 1 if m&(1<<k) else -1
def choose(m,Y,mode):
    t,x,y=Y
    if mode=='E':return bit(m,2)*t
    return bit(m,2)*t*sgn(bit(m,1)*x+bit(m,0)*y)
def choose_H(m,Y):
    t,x,y=Y
    return t*sgn(bit(m,1)*x+bit(m,0)*y)
def choose_E(m,Y):
    return bit(m,0)*Y[0]
def late_answers(state,query):
    # Terminal state alone. No access to original action, label or receipts.
    return bit(state,1 if query=='U' else 0)
def end_rf(raw):
    a,b=raw
    return 2*(a+b>0)+(a-b>0)
def end_opt(raw):
    a,b,c,d=raw
    return 2*(a>b)+(c>d)

def posterior(fringe,st):
    # Mix over hidden sign errors. Each bridge is affine in first-harmonic
    # coherence, so K convolves its nonconstant term by exactly 4/9.
    out=[]
    for d,offset in zip(fringe,[Q(8,9),Q(0)]):
        v=sum(a*b*pa*pb*(offset+Q(4,9)*(d-offset))
              for a,pa in ((1,Q(7,8)),(-1,Q(1,8)))
              for b,pb in ((1,Q(7,8)),(-1,Q(1,8))))
        out.append(st*v)
    return tuple(out)

def forced_delta(g):
    # Compare the two interventions after integrating either signed truth.
    # For E, rational multiples of 1/pi are carried by a coefficient.
    def success(a):
        # coefficient of gain over 5/8, computed by integrating U*r.
        return sum(Q(1,2)*u*Q(3,8)*a*g*u/4 for u in sgns)
    return success(1)-success(-1)

def ray(x):
    return (1-x*x)/(1+x*x),2*x/(1+x*x)

def raw_tests():
    slopes=[Q(1,4),Q(2,7),Q(3,11),Q(3,10)]
    inI=[ray(t) for t in slopes]
    # Unit Jones rays; independently certify membership via decreasing cos.
    for j in inI:
        a,b=stokes(j)
        assert b>0 and trig(9*pi/24,'c').hi<a<trig(7*pi/24,'c').lo
    rays=[]
    for a,b in inI:
        rays.extend([(a,b),(a,-b),(-b,a),(b,a)])
    assert len(set(stokes(j) for j in rays))==16
    assert all(a*a+b*b==1 for a,b in rays)
    # Each record's sign is independent of the analog reliability carrier.
    # Test arbitrary magnitude changes with identical label and decisions.
    records=[]
    for j,s in product(rays,sgns):
        xy=stokes(j);assert xy[0] and xy[1] and abs(xy[0])!=abs(xy[1])
        answer=(s,*xy)
        for mag in [Q(1,13),Q(5,7)]:
            assert read_rf(synth_rf(j,s*mag))==read_opt(synth_opt(j,s*mag))==answer
            assert synth_opt(j,s*mag)==synth_opt((-j[0],-j[1]),s*mag)
        records.append((j,answer))
    assert len(set(pack_late(X) for j,X in records))==8
    assert len(set(pack_known_H(X) for j,X in records))==4
    assert len(set(pack_known_E(X) for j,X in records))==2
    print('Raw bridge recodings:',2*2*len(records),'(RF+optical), both amplitudes, global Jones sign PASS')
    policies=['constant','polarity','phase_only','matched','swapped','oracle']
    scores={(mode,p):0 for mode,p in product('EH',policies)}
    grouped=Counter()
    tested=Counter()
    # Labels really are frozen before traversing suffixes. The harness
    # retains source provenance for scoring, never as a policy argument.
    for j,X in records:
        m=pack_late(X);h=pack_known_H(X);e=pack_known_E(X)
        q=pack_phase_only(X);s,x,y=X
        for k,Y in records:
            t,c,d=Y
            v=x*c+y*d
            rfg=rf_fringe(j,k);opg=opt_fringe(j,k)
            assert rfg==opg==(Q(8,9)*(1+v/2),v)
            gains=posterior(rfg,s*t)
            assert gains==(s*t*Q(1,2)*(1+Q(2,9)*v),s*t*v/4)
            for mode,g in zip('EH',gains):
                a=choose(m,Y,mode)
                forced=forced_delta(g)
                assert forced==Q(3,16)*g
                assert a in sgns
                assert a==(choose_E(e,Y) if mode=='E' else choose_H(h,Y))
                prev=choose(m,(t,c,-d),mode)
                truth_opt=sgn(g)
                roles=[1,choose_E(e,Y),choose_H(q,Y),a,prev,truth_opt]
                for role,act in zip(policies,roles):
                    scores[mode,role]+=act*g
                grouped[mode,e,Y]+=g
                assert a*forced<=truth_opt*forced
                tested['action']+=1
            if s==t==1 and k in inI:
                mirrored=(j[0],-j[1])
                if j in inI or mirrored in inI:
                    where='plus' if j in inI else 'minus'
                    de=forced_delta(gains[0])/pi
                    dh=forced_delta(gains[1])
                    assert de.lo>Q(1,100)
                    assert (dh if j in inI else -dh)>Q(1,100)
                    tested[where]+=1
    # Symmetric paired probes deliberately exclude axis and diagonal ties
    # in the four-sector decoder. These are NOT prior weights for the law.
    assert tested['plus']==tested['minus']==len(inI)**2
    assert all(g==0 for (mode,e,Y),g in grouped.items() if mode=='H')
    assert all(scores[mode,'constant']==scores[mode,'phase_only']==0 for mode in 'EH')
    assert scores['E','polarity']==scores['E','oracle']==scores['E','matched']==scores['E','swapped']
    assert scores['H','polarity']==0<scores['H','matched']<=scores['H','oracle']
    assert scores['H','swapped']<scores['H','matched']
    print('Joint paired action interventions:',tested['action'],'conditional tables,',
          tested['plus'],'positive and',tested['minus'],'mirrored pairs, both modes PASS')
    print('Grid-only ratio over grid oracle (not the continuous score):')
    for mode in 'EH':
        print(mode, ' '.join(p+'='+str(scores[mode,p]/scores[mode,'oracle']) for p in policies))
    print('H polarity-only first-cell gain is zero for EACH grid suffix, regardless of remapping PASS')
    print('Mirror mutation loses coherent gain and preserves E PASS')
    # Terminal action-free readout and query-order checks.
    n=0
    for r,w in product([Q(x,4) for x in [-3,-1,1,3]], repeat=2):
        state=end_rf((r+w,r-w))
        assert 0<=state<4 and state==end_opt(((1+r)/2,(1-r)/2,(1+w)/2,(1-w)/2))
        for query_order in ('UV','VU'):
            obs={q:late_answers(state,q) for q in query_order}
            assert obs=={'U':sgn(r),'V':sgn(w)}
            n+=1
    print('Terminal readouts:',n,'query-order tests with no action or label input PASS')
    # If the mode were leaked before compression, a mode-aware packing
    # could use four names, intentionally violating the blind contract.
    assert all(0<=p(X)<4 for p in (pack_known_E,pack_known_H) for j,X in records)
    print('Intentional early-mode control: four names suffice if mode leaks; not a valid delayed code')

def diagonal_audit():
    # Post-freeze generalization. f(n)=sin(t)/t where t=pi/n.  Bounds
    # follow coefficients of t^3, from 0<t<=4/5 and n>=4.
    assert pi.hi/4<Q(4,5)
    lhs=(Q(1,3)-Q(4,5)**2/24)/(2*pi)
    rhs=Q(9,14)*Q(1,2)*Q(1,6)*Q(4,5)
    assert lhs.lo>rhs
    print('Equal target all n>=4: cap(t)/2 lower coefficient', lhs, 'penalty upper coefficient',rhs)
    t=iv(Q('1.1169'))
    minority=Q('0.11128')
    assert (3*sqrt(3)/(2*pi)).lo>Q('.8269')
    assert Q(9,14)*(1-Q('.8269'))<=minority
    assert (1-minority-5*t/(2*pi)).hi<0
    ceiling=minority+5*(t-t**3/6+t**5/120)/(2*pi)
    assert ceiling.hi<Q('.8269')
    print('Equal target n=3: H upper at m<=5',ceiling)
    A=pi/2+Q('.28');C=pi/2-Q('.37')
    assert trig(A,'c').hi<Q('-.276') and trig(C,'c').hi<Q('.362')
    assert ((trig(A,'s')-A*trig(A,'c'))/pi).hi<Q('.472')
    assert ((trig(C,'s')-C*trig(C,'c'))/pi).hi<Q('.159')
    assert (2/pi).lo>Q('.6365') and (2/(9*pi)).hi<Q('.071')
    assert Q('.6365')-Q('.071')>Q('.565')
    hpair=Q('.362')-Q('.638')*Q('.565')+Q('.472')+Q('.159')
    assert hpair<Q('.6365')
    heavy=(trig(2,'s')+2*trig(1,'c')+2)/(2*pi)
    assert (trig(2,'c')-trig(1,'s')+1).hi<0 and heavy.hi<(2/pi).lo
    print('Equal target n=2 at three names: H upper heavy',heavy,'pair',hpair)
    print('Equal target n>=2: delayed mode needs 2n vs. n. Numbers check bound arithmetic, not all policies.')

def spread_stress():
    # Added after the primary raw audit. The frozen I cells all agree with
    # a quadrant on their grid, which makes grid-only scores optimistic.
    # These fixed out-of-cell directions exercise mistaken route choices.
    rays=[ray(Q(j,31)) for j in range(-30,31) if j!=0]
    records=[(j,(s,*stokes(j))) for j in rays for s in sgns]
    opp=0;tot=0;ideal=0;sector=0
    for j,X in records:
        m=pack_late(X)
        for k,Y in records:
            tor=choose(m,Y,'H')
            assert tor==choose_H(pack_known_H(X),Y)
            assert read_rf(synth_rf(j,Q(X[0],17)))==X
            assert read_opt(synth_opt(k,Q(Y[0],19)))==Y
            g=opt_fringe(j,k);assert g==rf_fringe(j,k)
            h=X[0]*Y[0]*g[1]
            if h*tor<0:opp+=1
            tot+=1;ideal+=abs(h);sector+=tor*h
    assert 0<opp<tot and 0<sector<ideal
    print('Post-freeze stress only:',opp,'misrouted H pairs of',tot,
          'on 60 additional rational rays; not a prior or a fitted score')

def main():
    print('CST-90: exact symbolic and rational/interval CPU evidence; no real signals')
    phase_integral_checks()
    exact_bounds()
    raw_tests()
    diagonal_audit()
    spread_stress()
    print('PASS')
if __name__=='__main__':
    main()

