"""One-shot slot outage. Python >=3.10; no dependencies, files or network besides prediction.json."""
from pathlib import Path
from fractions import Fraction as F
from random import Random
from itertools import product
from math import log2
import json

LOCK=json.loads(Path(__file__).with_name('prediction.json').read_text())
d,m,p,e=LOCK['d'],LOCK['m'],F(LOCK['p']),F(LOCK['eps'])
pred=LOCK['prediction']
eta=(e-p)/(F(1,2)-p)
assert eta==F(5,98)
def log_interval(x):
    # Bound ln(x) by range reduction and the first 32 terms of 2*atanh(z).
    assert x>0
    def base(y):
        z=(y-1)/(y+1)
        lo=2*sum(z**(2*k+1)/(2*k+1) for k in range(32))
        return lo,lo+2*z**65/(65*(1-z*z))
    k=0
    while x<1: x*=2;k-=1
    while x>2: x/=2;k+=1
    a,b=base(x);u,v=base(F(2))
    # log2 x = k + log2 reduced x
    return k+a/v,k+b/u
def fi(t):
    # lower and upper rational enclosure of 1-H_2(t)
    if t>=F(1,2):return (F(0),F(0))
    if t==0:return (F(1),F(1))
    return tuple(1+t*a+(1-t)*b for a,b in zip(log_interval(t),log_interval(1-t)))
def certify():
    q0,qd,q1=map(F,LOCK['q'])
    assert qd==(d-1)*eta and eta<1/d and d<=2**m
    assert p+(1-p)*q0/(d-1)<=e
    assert (1-q1)==q1/(d-1) and q1>qd
    assert [m,m+(d-1).bit_length(),d*m]==pred['min_deterministic_early']
    assert [m*((d+1)//2)]*3==pred['min_deterministic_late']
    low_l=fi(e/(1-q0))[0]/2
    high_e=fi(e/(1-q1))[0]
    high_l=fi((e-p)/((1-q1)*(1-2*p)))[1]/2
    assert low_l>F('0.3879') and high_e>F('0.4157') and high_l<F('0.2623')
    assert low_l>F(1,4) and high_e>high_l
    # Independent post-lock analytical witness; not a held-out fitted estimate.
    h,l,pi=F('.58'),F('.14'),F(3,8)
    assert h+3*l==1
    mix_E=(1+3*fi(F('.35'))[1])/4
    mix_L=fi(F('.08'))[1]/2
    mix_h=(1-pi)*(p+h*(1-2*p)*F('.08'))
    mix_l=pi*(l*F('.35')+(1-l)*p)+(1-pi)*(p+l*(1-2*p)*F('.08'))
    lb_E=(fi(e/h)[0]+3*fi(e/l)[0])/4
    lb_L=fi(e/h)[0]/2
    assert max(mix_h,mix_l)<e
    assert max(mix_E,mix_L)<F('.29945') < F('.30933') < min(lb_E,lb_L)
    return dict(randomized_separation=[float(x) for x in (low_l,high_e,high_l)],
                timing_witness=[float(x) for x in (mix_h,mix_l,mix_E,mix_L,lb_E,lb_L)])
def bit(x,i):return (x>>i)&1
def write_early(x,theta,m,d):
    return sum(bit(x,g*d+theta)<<g for g in range(m)) | (theta<<m)
def write_late(x,m,d):
    y=0; j=0
    for g in range(m):
        for i in range(0,d,2):
            a=bit(x,g*d+i)
            b=bit(x,g*d+i+1) if i+1<d else 0
            y|=(a^b)<<j;j+=1
    return y
def plan(mode,code,g,i,k,m,d,coin):
    # Return action index and answer truth table for read result 0,1,erasure.
    # Self read even when ignored; no access to x except that single bit.
    if mode=='late':
        if i!=k:return i,(0,1,coin)
        v=bit(code,g*((d+1)//2)+i//2); j=i^1
        if j>=d:return i,(v,v,v)
        return j,(v,1-v,coin)
    if mode=='tag':
        v=bit(code,g)
        if i==(code>>m):return i,(v,v,v)
        return i,(0,1,coin)
    if mode=='raw':return i,(bit(code,g*d+i),)*3
    assert mode=='untag'
    return i,(0,1,bit(code,g))
def readout(mode,code,g,i,k,m,d,coin,noise,x):
    # The early policy's argument excludes the post-seal state.
    j,truth=plan(mode,code,g,i,k if mode=='late' else None,m,d,coin)
    observation=2 if j==k else bit(x,g*d+j)^noise
    return truth[observation]
def exact():
    checks=0
    for w in (2,3,4,5):
        for theta,x,i in product(range(w),range(1<<w),range(w)):
            early=write_early(x,theta,1,w);late=write_late(x,1,w)
            for drift in (F(0),F(1,5),F(w-1,w)):
                h,l=1-drift,drift/(w-1);a=h if theta==i else l
                for noise_p in (F(0),p):
                    for mode,code in [('tag',early),('untag',early&1),('late',late),('raw',x)]:
                        risk=0
                        for k,r,b in product(range(w),range(2),range(2)):
                            ans=readout(mode,code,0,i,k,1,w,b,r,x)
                            risk+=(h if k==theta else l)*(noise_p if r else 1-noise_p)*(ans!=bit(x,i))/2
                        expect={'tag':0 if theta==i else noise_p*(1-l)+l/2,
                                'untag':noise_p*(1-a)+a*(bit(x,i)!=bit(x,theta)),
                                'late':noise_p*(1-a) if (i^1)>=w else noise_p,
                                'raw':F(0)}[mode]
                        assert risk==expect
                        checks+=1
    return checks
def simulate():
    rng=Random(LOCK['seed']);N=LOCK['trials_per_q']; results=[]
    for z,qs in enumerate(LOCK['q']):
        q=F(qs);want=F(pred['tagged_early_light_risk'][z])
        assert want==p+(F(1,2)-p)*q/(d-1)
        hits=[0]*4;count=[0,0]
        for _ in range(N):
            x=rng.getrandbits(m*d);theta=rng.randrange(d);g=rng.randrange(m)
            i=theta if rng.randrange(2) else (theta+1+rng.randrange(d-1))%d
            k=theta
            if rng.randrange(q.denominator)<q.numerator:k=(theta+1+rng.randrange(d-1))%d
            r=int(rng.randrange(p.denominator)<p.numerator); b=rng.getrandbits(1)
            code=write_early(x,theta,m,d);parity=write_late(x,m,d)
            truth=bit(x,g*d+i); idx=int(i!=theta);count[idx]+=1
            hits[idx]+=readout('tag',code,g,i,k,m,d,b,r,x)!=truth
            hits[2+idx]+=readout('late',parity,g,i,k,m,d,b,r,x)!=truth
        empirical=[a/b for a,b in zip(hits,count*2)]
        assert all(abs(f-float(t))<=LOCK['empirical_abs_tolerance'] for f,t in zip(empirical,[0,want,p,p]))
        results.append(dict(q=qs,counts=count,errors=hits,rates=[round(x,7) for x in empirical]))
    return results
if __name__=='__main__':
    print(json.dumps(dict(certified=certify(),exact_checks=exact(),fresh_synthetic=simulate()),indent=2))
