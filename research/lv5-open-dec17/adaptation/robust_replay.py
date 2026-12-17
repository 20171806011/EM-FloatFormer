#!/usr/bin/env python3
"""Three-mode synthetic handoff, with a genuinely late query on a one-bit seal.

No physical samples or private weights. Only the test harness sees true
modes, target bits, fallback errors or true receipt status.
"""
from fractions import Fraction as F
from collections import Counter
from math import lcm, isqrt
from random import Random
import json

A=F(1,40)
C=F(1,250)
P=(F(1,12),F(1,4))
G=F(2,3)
Q=F(1,2)
X=tuple(G*p/(G-p) for p in P)
PROFILES={
    'tight': ((X[0],),(F(1,4),)),
    'open': (X,(F(3,16),F(1,20))),
}

def loss_curve(s):
    return F(1,4)-Q/2*min(s,F(1,2))

class Reader:
    def __init__(self,N,tag,actual_debit,seed):
        if tag not in PROFILES: raise ValueError('unknown context')
        self.width,self.rates=PROFILES[tag]
        self.width=tuple(v-u for u,v in zip((0,)+self.width,self.width))
        self.used=[0]*len(self.width)
        self.scale=lcm(*(s.denominator for s in self.rates))
        self.rates=tuple(int(s*self.scale) for s in self.rates)+(0,)
        self.quiet2=2*N
        self.t=N
        self.misses=0
        self.last=self.level=self.epoch=0
        self.debt=self.buys=self.planned=0
        if not 0<=actual_debit<=A*N: raise ValueError('unaffordable setup')
        self.initial_debit=actual_debit
        self.balance=N-40*actual_debit # physical account scaled by 40
        self.f=Random(seed+5000)
        self.g=Random(seed+10000)

    def choose_code(self):
        # Runs before the fresh two-bit record and the later index.
        self.t+=1
        self.balance+=1
        b=self.t.bit_length()
        if b!=self.epoch:
            self.epoch=b
            self.level=0
            self.h=isqrt((1<<(b-1))-1)+1
        tier=next((i for i,w in enumerate(self.width)
                   if self.used[i]<int(w*self.quiet2/2)),len(self.width))
        misses_in_epoch=1<<((self.misses+1).bit_length()-1)
        price_den=self.scale*(isqrt(misses_in_epoch-1)+1)
        request=4*self.debt<price_den
        return tier,self.g.getrandbits(1),self.g.getrandbits(1),request

    @staticmethod
    def seal(raw,code):
        return (raw>>code[1])&1

    @staticmethod
    def decode(label,query,code):
        return (label,False) if query==code[1] else (code[2],code[3])

    def first_arm(self,query):
        # This forecast never inspects the label, current raw record or query.
        return self.f.randrange(3) if self.f.randrange(3*self.h)<self.level else self.last

    def advance(self,code,ask,flag,report):
        report=self.last if report is None else report
        self.level=max(0,min(3*self.h,self.level+3*int(report!=self.last)-2))
        self.last=report
        buy=False
        if flag:
            self.misses+=1
            tier=code[0]
            if tier<len(self.used):
                self.used[tier]+=1
            rate=self.rates[tier]
            self.planned+=rate
            self.debt=max(0,self.debt+self.scale*int(ask)-rate)
            l=self.misses+1
            if l&(l-1)==0: self.debt=0
            if ask and self.balance>=40:
                self.balance-=40
                self.buys+=1
                buy=True
        self.quiet2=max(self.quiet2,2*self.t-3*self.misses)
        L=1<<((self.misses+1).bit_length()-1)
        assert self.debt<=self.scale*(isqrt(L-1)+2)
        assert self.balance==self.t-40*(self.buys+self.initial_debit)>=0
        assert self.planned<=self.scale*((A-C)*self.quiet2/2+(A/G)*self.misses)
        return buy

def case(seed,cap,tag,case,N=16000):
    controller=Reader(N,tag,int(C*N),seed)
    modes=Random(seed)
    payload=Random(seed+1000)
    receipts=Random(seed+2000)
    faulty=case in {'corrupted','wrong_tag','stress'}
    selected=case=='selected'
    stress=case=='stress'
    end=3*N if stress else N*2
    theta=K=0
    log=Counter()
    min_slack=controller.balance
    peakS=0
    peak_detector_bias=0
    for t in range(N+1,end+1):
        if (stress or modes.randrange(3)!=0) and (K+1)*cap.denominator<=cap.numerator*t:
            K+=1
            theta=(theta+1+modes.getrandbits(1))%3
        code=controller.choose_code()
        raw=payload.randrange(4)
        label=controller.seal(raw,code)
        assert label in (0,1)
        i=payload.getrandbits(1) # not passed before seal
        truth=(raw>>i)&1
        arm=controller.first_arm(i)
        valid_mode=arm==theta
        fallback,ask=controller.decode(label,i,code)
        b=int(fallback!=truth)
        log['expected_port_in_context']+=int(cap in (P if tag=='open' else P[:1]))
        # Faults may see the action and current code coin, after the seal.
        FP=bool(faulty and valid_mode and (t+11*code[2]+2*arm)%113==0)
        FN=bool(faulty and not valid_mode and (t+31*code[2]+2*arm)%97==0)
        flag=(not valid_mode and not FN) or FP
        wrong1=bool(not flag and (not valid_mode or (faulty and (t+arm)%157==0)))
        report=theta
        if faulty and (t+arm)%89==0: report=None
        elif faulty and (t+11*code[2])%127==0: report=(theta+1)%3
        imputed=controller.last if report is None else report
        paid=controller.advance(code,ask,flag,report)
        assert paid <= (flag and ask)
        if paid:
            # The selected stress violates the conditional reliability premise:
            # it only returns the truth when the fallback was already right.
            good=bool((b==0) if selected else receipts.getrandbits(1))
            false=bool(faulty and not good and (t+3*arm)%33==0)
            e=(0 if good else 1 if false else b)
            log['true_receipts']+=good
            log['wrong_valid_receipts']+=false
            log['flagged_unusable_receipts']+=not good and not false
            log['fallback_errors_paid']+=b
            log['fallback_errors_repaired']+=b*good
            log['weighted_shortfall_times_two']+=b*(1-2*good)
        elif flag:
            e=b
        else:
            e=wrong1
        log['actual_errors']+=e
        log['first_matched']+=valid_mode
        log['first_mismatched']+=not valid_mode
        log['detector_false_alarms']+=FP
        log['detector_silent_misses']+=FN
        log['wrong_accepted_first']+=wrong1
        log['telemetry_erased']+=report is None
        log['telemetry_wrong_after_impute']+=imputed!=theta
        log['first_flagged']+=flag
        log['first_accepted']+=not flag
        log['intended']+=flag and ask
        log['paid']+=paid
        log['refused']+=flag and ask and not paid
        log['model_flagged_loss_times_two']+=flag*b*(2-int(ask))
        log['tier_overflow']+=flag and code[0]==len(controller.used)
        # Exact trajectory identity except for one-sided refusal and wrong-cert
        # inequalities. Positivity of the aggregate audit terms is not assumed.
        assert 2*log['actual_errors'] <= (log['model_flagged_loss_times_two']
             +log['weighted_shortfall_times_two']+2*(log['refused']
               +log['wrong_accepted_first']+log['wrong_valid_receipts']))
        assert controller.misses==log['first_flagged']==log['first_mismatched']+log['detector_false_alarms']-log['detector_silent_misses']
        assert controller.buys==log['paid']==log['true_receipts']+log['wrong_valid_receipts']+log['flagged_unusable_receipts']
        peakS=max(peakS,log['weighted_shortfall_times_two'])
        min_slack=min(min_slack,controller.balance)
        peak_detector_bias=max(peak_detector_bias,abs(log['first_flagged']-log['first_mismatched']))
    if faulty:
        assert all(log[v]>0 for v in ('wrong_accepted_first','telemetry_wrong_after_impute',
           'detector_false_alarms','detector_silent_misses','wrong_valid_receipts'))
    if selected:
        assert log['weighted_shortfall_times_two']==log['fallback_errors_paid']>0
        assert log['fallback_errors_repaired']==0
    return dict(name=case,seed=seed,quiet=N,end=end,world_cap=str(cap),retained_context=tag,
                calibration_debit=controller.initial_debit,paid_unit_cost=1,ticks_after_setup=end-N,
                true_switches=K,peak_signed_weighted_shortfall_times_two=peakS,
                minimum_balance_scaled_by_40=min_slack,peak_detector_count_bias=peak_detector_bias,
                **log)

if __name__=='__main__':
    tests=[
        (9401,P[0],'tight','clean'),
        (9402,P[1],'open','clean'),
        (9403,P[0],'tight','corrupted'),
        (9404,P[1],'open','corrupted'),
        (9405,P[1],'tight','wrong_tag'),
        (9406,P[0],'tight','selected'),
        (9407,P[1],'open','selected'),
        (9408,F(1),'open','stress'),
    ]
    data=[case(*t) for t in tests]
    print(json.dumps(dict(rows=data,post_setup_prefixes=sum(d['ticks_after_setup'] for d in data),
           designed_rates={'accrual':str(A),'calibration':str(C),'retry_truth':str(Q)}),
           sort_keys=True,indent=2))
