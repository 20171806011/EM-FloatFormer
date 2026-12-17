#!/usr/bin/env python3
"""A pooled scalar realization for a continuum of possible drift promises.
This is the ternary example with gamma = 1/2 and a = 1/18. No future endpoint
or cap is visible to the controller. All control calculations use integers or
rationals. Decimal output is for display only. Replay seeds are not a proof.
"""
from fractions import Fraction as Q
from math import isqrt
from random import Random
from collections import Counter
import json
from all_drift_check import A,B,base,s_const,s_curve,hi

class Agent:
    def __init__(self,seed):
        self.time=self.quiet=self.misses=self.mode=self.changes=0
        self.rng=Random(seed)
        self.forecast=Random(seed+10000)
        self.level=self.account=self.debt=0
        self.epoch=self.h=self.scale=0
        self.reserve=self.used=0
        self.x=self.peak=Q(0)

    def add_credit(self,l,r,weight):
        """Conservative arithmetic for weight*integral_l^r (s-b)_+.
        Source intervals are never relabelled. Only a scalar balance persists.
        No storage proportional to the number of quadrature nodes.
        """
        r=min(r,Q(1))
        if weight==0 or l>=r: return
        v=Q(0)
        if l<A:
            v=(min(A,r)-l)*self.ex0
            l=A
        if l<r and l<B:
            v+=(min(B,r)-l)*self.ex1
            l=B
        if l<r:
            width=(r-l)*self.h
            n=(width.numerator+width.denominator-1)//width.denominator
            d=l.denominator*r.denominator
            delta=r.numerator*l.denominator-r.denominator*l.numerator
            start=l.numerator*r.denominator*n
            right=sum(max(s_curve(start+delta*k,d*n,self.zc,self.scale)[0]-self.b2,0)
                      for k in range(1,n+1))
            v+=(r-l)*right/n
        self.reserve+=int(weight*v/self.scale) # v is scaled by scale**2

    def prepare(self):
        self.time+=1
        j=self.time.bit_length()
        if j!=self.epoch:
            self.epoch=j
            self.scale=9 << (2*j+12)
            self.debt*=4
            self.reserve*=4
            self.level=0
            self.h=isqrt((1<<(j-1))-1)+1
            self.zc=int((Q(10,9)+10*hi)*self.scale)
            self.b2=self.scale**2//9
            self.ex0=int((Q(2,3)-120*hi-base)*self.scale**2)
            self.ex1=s_const(hi,self.scale)[0]-self.b2
        self.account+=1
        left=self.x*self.quiet-self.used
        eligible=left>=1
        bonus=min(8*self.scale//9,int(self.reserve/left)) if eligible else 0
        rate=self.scale//9+bonus
        # lambda = Q_virtual / ceil(sqrt(current miss epoch))
        den=self.scale*(isqrt((1<<((self.misses+1).bit_length()-1))-1)+1)
        q=self.debt
        if 10*q<=den:
            decode=(self.rng.randrange(3),None)
        elif 2*q>=den:
            sacr=min(2,self.rng.randrange(7))
            decode=tuple(i for i in range(3) if i!=sacr)
        else:
            decode=(0,1) if self.rng.randrange(5*q+den)<5*q else (2,None)
        return (decode,rate,eligible)

    @staticmethod
    def seal(x,decision):
        dec=decision[0]
        if dec[1] is None: return int(x!=dec[0])
        return int(x==dec[1])

    def select(self):
        return self.mode ^ int(self.forecast.randrange(4*self.h)<self.level)

    def finish(self,decision,bit,arm,response):
        decode,rate,eligible=decision
        miss=response is None
        new_mode=arm^int(miss)
        self.level=min(2*self.h,max(0,self.level+(1 if new_mode!=self.mode else -1)))
        self.changes+=int(self.mode!=new_mode)
        self.mode=new_mode
        ask=buy=False
        if miss:
            self.misses+=1
            if eligible:
                self.used+=1
                self.reserve-=rate-self.scale//9
                assert self.reserve>=0
            response=decode[bit]
            ask=response is None
            self.debt=max(0,self.debt+self.scale*int(ask)-rate)
            m=self.misses+1
            if m&(m-1)==0: self.debt=0
            if ask and self.account>=18:
                buy=True
                self.account-=18
            elif ask:
                response=0
        n=max(self.quiet,self.time-2*self.misses)
        self.peak=max(self.peak,Q(self.changes,self.time))
        if 2*self.peak>=1:
            new_x=Q(self.time)
        else:
            new_x=min(Q(self.time),self.peak/(1-2*self.peak))
        self.add_credit(self.x,new_x,self.quiet)
        self.add_credit(Q(0),new_x,n-self.quiet)
        self.x=new_x
        self.quiet=n
        return response,ask,buy

def probe(cap,seed,T=65536):
    a=Agent(seed)
    modes=Random(seed+20000)
    labels=Random(seed+30000)
    switches=mode=0
    # Concentrate changes after a quiet interval; cap is used only by nature.
    quiet=max(0,T-int(2*cap*T))
    logs=Counter()
    total_planned=Q(0)
    for t in range(1,T+1):
        if t>quiet and (cap==1 or modes.getrandbits(1)) and (switches+1)*cap.denominator<=cap.numerator*t:
            switches+=1
            mode^=1
        decision=a.prepare()
        x=labels.choice((0,1,2,2))
        bit=a.seal(x,decision)
        assert bit in (0,1)
        arm=a.select()
        first=x if arm==mode else None
        y,ask,buy=a.finish(decision,bit,arm,first)
        if first is None:
            logs['misses']+=1
            if not decision[2]: logs['overflow']+=1
            total_planned+=Q(decision[1],a.scale)
        if buy:
            assert arm^1==mode
            y=x
        logs['requested']+=int(ask)
        logs['paid']+=int(buy)
        logs['loss_times_five']+=(1 if x==2 else 5)*int(y!=x)
        assert 18*logs['paid']<=t
        assert a.account==t-18*logs['paid']
        assert a.mode==mode and a.misses==logs['misses'] and a.changes==switches
        assert a.peak<=cap and a.x<=a.time
        if cap<Q(1,2): assert a.x<=cap/(1-2*cap)
        assert a.used<=a.x*a.quiet
        # Exact pathwise envelope (lower Riemann sums are deliberately conservative).
        assert total_planned+Q(a.reserve,a.scale)<=Q(a.quiet+2*a.misses,18)
        assert a.debt<=a.scale*(isqrt((1<<(a.misses+1).bit_length()-1)-1)+2)
    assert a.used+logs['overflow']==logs['misses']
    return dict(cap=str(cap),seed=seed,ticks=T,switches=switches,
                remaining_bonus=float(Q(a.reserve,a.scale)),used=a.used,
                assigned_service=float(total_planned),peak_exposure=str(a.x),
                actual_mean_loss=logs['loss_times_five']/(5*T),**logs)

if __name__=='__main__':
    cases=[Q(0),Q(1,12),Q(1,8),Q(1,6),Q(2,9),Q(3,10),Q(159,500),Q(2,5),Q(1,2),Q(1)]
    print(json.dumps([probe(c,52000+j) for j,c in enumerate(cases)],sort_keys=True,indent=2))
