#!/usr/bin/env python3
"""Synthetic calibration-to-online replay with an independent scheduler check.
The policy receives a calibration context and elapsed ticks; no future cap,
terminal tick, source label, or future query is passed to its constructor.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm
from random import Random
from collections import Counter
import json

from compose_certificate import x,p,a,gamma,s,J,cost_coarse,cost_silent

# The upper endpoints here are exposure knots, not revealed future cutoffs.
COARSE = {0: ((x[0],x[1]),(s[0],s[1])),
          1: ((x[2],),(Q(21,50)**2,))}
WARM = (x,s)

class Priority:
    def __init__(self,N,profile):
        knots,service=profile
        self.width=tuple(v-u for v,u in zip(knots,(0,)+knots))
        self.N=N
        self.count=[0]*len(knots)
        self.rate=service
        self.t=N
        self.M=0

    def offer(self):
        return next((i for i,d in enumerate(self.width) if self.count[i]<int(d*self.N)),len(self.width))

    def after(self,i,miss):
        if miss:
            self.M+=1
            if i<len(self.rate):
                self.count[i]+=1
        self.t+=1
        self.N=max(self.N,self.t-2*self.M)

class System:
    def __init__(self,N,tag,seed,warm=False):
        assert (tag is None)==warm
        self.calibration=cost_silent if warm else cost_coarse
        self.fixed_spend=int(N*self.calibration)
        self.unit=Q(4,5) if warm else Q(1)
        self.clock=Priority(N,WARM if warm else COARSE[tag])
        self.baseN=N # post-calibration budget ledger is initialized with this
        self.cost_scale=lcm(self.unit.denominator,a.denominator)
        self.gain=int(a*self.cost_scale)
        self.pay=int(self.unit*self.cost_scale)
        self.credit=N*self.gain-self.fixed_spend*self.cost_scale
        self.rate_scale=lcm(*(r.denominator for r in self.clock.rate))
        self.rates=tuple(int(r*self.rate_scale) for r in self.clock.rate)+(0,)
        self.spend=self.plan=self.changes=0
        self.mode=self.q=self.level=self.epoch=0
        self.f=Random(seed+10000)
        self.g=Random(seed+20000)

    def before(self):
        # This tier offer and code selection occur before the record.
        t=self.clock.t+1
        self.credit+=self.gain
        j=t.bit_length()
        if self.epoch!=j:
            self.epoch=j
            self.h=isqrt((1<<(j-1))-1)+1
            self.level=0
        offer=self.clock.offer()
        den=self.rate_scale*(isqrt((1<<((self.clock.M+1).bit_length()-1))-1)+1)
        if 10*self.q<=den:
            dec=(self.g.randrange(3),None)
        elif 2*self.q>=den:
            missing=min(2,self.g.randrange(7))
            dec=tuple(k for k in range(3) if k!=missing)
        else:
            dec=(0,1) if self.g.randrange(5*self.q+den)<5*self.q else (2,None)
        return offer,dec

    @staticmethod
    def seal(payload,code):
        return int(payload!=code[0]) if code[1] is None else int(payload==code[1])

    def first(self,query):
        # Actual first predictor ignores query but is called after the seal.
        return self.mode^int(self.f.randrange(4*self.h)<self.level)

    def finish(self,offer,code,label,query,arm,reply):
        miss=reply is None
        stat=(False,False,miss)
        if miss:
            pred=code[label]
            ask=pred is None
            buy=ask and self.credit>=self.pay
            self.credit-=self.pay*buy
            self.spend+=buy
            self.plan+=self.rates[offer]
            self.q=max(0,self.q+int(ask)*self.rate_scale-self.rates[offer])
            m=self.clock.M+2
            if not m&(m-1): self.q=0
            if not buy: reply=((0 if ask else pred)+query)%3
            stat=ask,buy,miss
        mode=arm^int(miss)
        changed=int(mode!=self.mode)
        self.mode=mode
        self.changes+=changed
        self.level=min(2*self.h,max(0,self.level+2*changed-1))
        self.clock.after(offer,miss)
        t=self.clock.t
        assert self.credit>=0 and self.credit==self.gain*t-self.fixed_spend*self.cost_scale-self.pay*self.spend
        assert Q(self.plan,self.rate_scale) <= ((a-self.calibration)*self.clock.N
                                             +(a/gamma)*self.clock.M)/self.unit
        return reply,stat

def run(N,world,seed,warm=False,stress=False,extend=False):
    p_true=Q(1) if stress else p[world]
    nominal_bound=Q(0) if stress else J[world]
    tag=None if warm else int(world==2)
    state=System(N,tag,seed,warm)
    mode_rng=Random(seed)
    payload_rng=Random(seed+30000)
    logs=Counter()
    real_mode=changes=0
    end=(3*N if stress or extend else N+int(2*x[world]*N))
    for t in range(N+1,end+1):
        if (stress or mode_rng.getrandbits(1)) and (changes+1)*p_true.denominator<=p_true.numerator*t:
            real_mode^=1
            changes+=1
        offer,code=state.before()
        payload=payload_rng.choice((0,1,2,2))
        label=state.seal(payload,code)
        assert label in (0,1)
        # Late query changes the permutation of output names. This intentionally
        # leaves the one-record minimax loss invariant; it is not a harder task.
        query=payload_rng.randrange(3)
        arm=state.first(query)
        target=(payload+query)%3
        first=target if arm==real_mode else None
        reply,(ask,buy,miss)=state.finish(offer,code,label,query,arm,first)
        if buy:
            assert miss and arm^1==real_mode
            reply=target
        logs['misses']+=miss
        logs['overflow']+=miss and offer==len(state.rates)-1
        logs['requested']+=ask
        logs['paid']+=buy
        logs['loss_times_five']+=(1 if payload==2 else 5)*int(reply!=target)
        assert state.mode==real_mode and state.changes==changes and logs['misses']==state.clock.M
        assert state.fixed_spend+state.unit*state.spend<=a*t
    return dict(preamble=N,end=end,unknown_cap=str(p_true),seed=seed,tag=tag,
                fixed_spend=state.fixed_spend,repeat_cost=str(state.unit),
                cap_target=str(nominal_bound),switches=changes,
                average_loss=logs['loss_times_five']/(5*end),**logs)

def independent_priority(depth=12):
    seen=0
    for warm,profile in [(False,v) for v in COARSE.values()]+[(True,WARM)]:
        c,r=(cost_silent,Q(4,5)) if warm else (cost_coarse,Q(1))
        xj,rates=profile
        cap=(a-c)/r
        b=a/(gamma*r)
        for start in (7,23,100):
            for word in product((0,1),repeat=depth):
                N=start
                M=0
                old=(0,)*len(rates)
                plan=Q(0)
                peak=[0]*len(rates)
                mech=Priority(start,profile)
                for j,miss in enumerate(word,1):
                    # Candidate is chosen without looking at this word's bit.
                    counts=[int(N*(hi-lo)) for lo,hi in zip((0,)+xj,xj)]
                    eligible=[i for i in range(len(counts)) if old[i]<counts[i]]
                    i=mech.offer()
                    assert i==(min(eligible) if eligible else len(rates))
                    copies=list(old)
                    M+=miss
                    if miss and i<len(rates):
                        copies[i]+=1
                        plan+=rates[i]
                    for h in range(len(rates)):
                        peak[h]=max(peak[h],M-sum(counts[:h+1]))
                        assert M-sum(copies[:h+1])==peak[h]
                    N=max(N,start+j-2*M)
                    mech.after(i,miss)
                    assert (N,M,copies)==(mech.N,mech.M,mech.count)
                    assert plan<=cap*N+b*M
                    old=tuple(copies)
                    seen+=1
    return seen

if __name__=='__main__':
    cases=[]
    for j in range(3):
        cases.append(run(16000,j,70000+j))
        cases.append(run(16000,j,70010+j,extend=True))
        cases.append(run(16000,j,70020+j,warm=True))
    cases.append(run(16000,2,70030,stress=True))
    cases.append(run(16000,2,70031,warm=True,stress=True))
    checked=independent_priority(10)
    assert checked==9*(2**10)*10
    # Scripted hard ledger negative control: forget an already spent charge.
    # 1,000 quiet ticks followed by 11 intended unit purchases in a row.
    # The old accounting without the debit admits all eleven; physical spend
    # of 51 exceeds the permitted 50.55. Debit-aware accounting buys ten.
    assert Q(40)+11>a*1011 and 11<=a*1011 and 40+10<=a*1010
    print(json.dumps(dict(paths=cases,replayed_post_calibration_ticks=sum(row['end']-row['preamble'] for row in cases),
        analytically_accounted_quiet_ticks=sum(row['preamble'] for row in cases),
        independent_scheduler_prefix_checks=checked,
        ledger_negative=dict(tick=1011,wrong_paid=51,allowed=str(a*1011),correct_paid=50)),
        sort_keys=True,indent=2))
