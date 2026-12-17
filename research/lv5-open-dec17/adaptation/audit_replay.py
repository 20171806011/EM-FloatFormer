#!/usr/bin/env python3
"""Paid blind audits, with exact integer arithmetic for conservative boundaries."""
from dataclasses import dataclass
from functools import lru_cache
from math import isqrt
from random import Random
import json

DELTA_INV=200 # For each of 6 CS tails, 2 rare tests, and 1 null.
QUIET=128
DEBIT=4
POLICY_LIMITS=(10,11,16)

def ceil_sqrt(n):
    return isqrt(n-1)+1 if n else 0

def dyadic_chapter(v4):
    # least j>=0 s.t. 2**j >= v4/4, all exact
    return max(0,(v4-1).bit_length()-2)

@lru_cache(maxsize=None)
def integer_boundary(j,b):
    x=(DELTA_INV*(j+1)*(j+2)-1).bit_length()
    # x >= log_e(1/delta_j). b is a nonnegative jump bound.
    return ceil_sqrt((2<<j)*x)+(b*x+2)//3

def padded(v4,b):
    return integer_boundary(dyadic_chapter(v4),b) if v4>0 else 0

@dataclass
class Study:
    center2: int
    rare: bool=False
    estimate2: int=0
    skipped: int=0
    count: int=0
    variance4: int=0
    maxden: int=0
    audited: int=0
    detected: int=0

    def offer(self,den):
        self.count+=1
        if den:
            self.estimate2+=self.center2
            self.variance4+=den-1
            self.maxden=max(self.maxden,den)
        else:
            self.skipped+=1

    def observed(self,den,truth2):
        assert den and abs(truth2-self.center2)<=1
        self.audited+=1
        self.estimate2+=den*(truth2-self.center2)
        self.detected+=int(self.rare and truth2==2)

    def bounds2(self):
        # Funded jump bound <= (16-1)/2 < 8 real score units.
        h2=2*padded(self.variance4,8)
        lo=max(self.count*(self.center2-1),self.estimate2
            + self.skipped*(self.center2-1)-h2)
        hi=min(self.count*(self.center2+1),self.estimate2
            + self.skipped*(self.center2+1)+h2)
        if self.rare and not self.detected:
            # -ln(1-p_min) >= p_min; log_e(1/delta) <= this integer.
            hi=min(hi,2*(self.skipped+self.maxden*(DELTA_INV-1).bit_length()))
        return lo,hi

class Accounts:
    def __init__(self,inv_audit_rate):
        self.inv=inv_audit_rate
        self.main=0
        self.audits=0

    def audit_den(self,t,desired):
        return desired if self.inv*(1+self.audits)<=t else 0

    def check(self,t):
        assert 3*(self.main+DEBIT)<=t
        assert self.inv*self.audits<=t
        assert 3*self.inv*(self.main+DEBIT+self.audits)<=(self.inv+3)*t

def run(scenario,seed,T):
    cost=Accounts(64 if scenario=='budget_clipping' else 4)
    streams=[Study(0),Study(1,rare=True),Study(1,rare=True)]
    audit_rng=Random(seed+95000)
    nature=Random(seed)
    true2=[0,0,0]
    verified_wrong=False
    read_success=paid_fallback_errors=apparent_reference=0
    zero_overbudget=zero_by_design=0
    first_pass=None
    first_reject=[None,None,None]
    q_refuted=None
    for n in range(1,T+1):
        t=QUIET+n
        paid=n%3==0
        # Manufacture the actual target and delivered result without the audit.
        # These values are immediately frozen in the hypothetical pre-audit
        # transcript; the auditor is not allowed to read the latent scores.
        if paid:
            cost.main+=1
            b=(cost.main&1) ^ (scenario=='adaptive' and verified_wrong)
            good=bool(not b) if scenario=='selected' else bool(nature.getrandbits(1))
            false=bool(scenario=='false_accept' and not good and nature.randrange(4)==0)
            certified=good or false
            read_success+=good
            paid_fallback_errors+=b
            apparent_reference+=certified
            obs=[(0,b*(1-2*int(good)))]
            if certified: obs.append((1,2*int(false)))
        else:
            # A first value is accepted, but acceptance does not label truth.
            wrong=(nature.randrange(5)==0) if scenario=='silent' else (nature.randrange(128)==0)
            obs=[(2,2*int(wrong))]
        desired=8 if paid or verified_wrong else 16
        if scenario=='unsupported' and paid and cost.main%2==1:
            zero_by_design+=1
            den=0
        else:
            den=cost.audit_den(t,desired)
            zero_overbudget+=not den
        # The audit coin is independent of the latent frozen scores.
        for k,v in obs:
            streams[k].offer(den)
            true2[k]+=v # replay-only oracle; never supplied for selection
        if den and audit_rng.randrange(den)==0:
            cost.audits+=1
            verified_wrong=any(v>0 for _,v in obs)
            for k,v in obs:
                streams[k].observed(den,v)
        cost.check(t)
        bounds=[s.bounds2() for s in streams]
        # Statistical regression oracle; does not feed sampling or gate logic.
        assert all(l<=e<=h for (l,h),e in zip(bounds,true2)),(scenario,n,bounds,true2)
        if bounds[0][0]>2*padded(cost.main,0) and q_refuted is None:
            q_refuted=n
        for k in range(3):
            if first_reject[k] is None and bounds[k][0]*POLICY_LIMITS[k]>2*streams[k].count:
                first_reject[k]=n
        if first_pass is None and all(s.count>0 and h*c<=2*s.count
                for s,(_,h),c in zip(streams,bounds,POLICY_LIMITS)):
            first_pass=n
    if scenario=='healthy':
        assert first_pass is not None and q_refuted is None and all(r is None for r in first_reject)
    if scenario=='selected':
        assert 2*read_success==cost.main and first_reject[0] is not None and q_refuted is not None
        assert true2[0]==paid_fallback_errors
    if scenario=='false_accept': assert first_reject[1] is not None
    if scenario=='silent': assert first_reject[2] is not None
    if scenario=='unsupported': assert zero_by_design>0 and first_pass is None
    if scenario=='budget_clipping': assert zero_overbudget>0
    return dict(scenario=scenario,seed=seed,post_setup_ticks=T,
        initial_debit=DEBIT,paid_primary_attempts=cost.main,paid_audits=cost.audits,
        truthful_reference_count=read_success,apparent_reference_count=apparent_reference,
        fallback_errors_on_paid=paid_fallback_errors,zero_probability_funding=zero_overbudget,
        zero_probability_design=zero_by_design,metric_names=['shortfall','false_ref','silent_first'],
        first_joint_pass_post_setup=first_pass,first_metric_rejection_post_setup=first_reject,
        first_conditional_rejection_post_setup=q_refuted,tally2=true2,end_bounds2=bounds,
        denominators=[s.count for s in streams],audited_per_metric=[s.audited for s in streams],
        worst_case_uncovered_events_per_metric=[s.skipped for s in streams],
        observed_flagged_defects=[s.detected for s in streams])

if __name__=='__main__':
    cases=('healthy','selected','false_accept','silent','adaptive','unsupported','budget_clipping')
    rows=[run(v,81001+i,32768 if v=='budget_clipping' else 131072) for i,v in enumerate(cases)]
    print(json.dumps(dict(charges='per attempt, not per success',rows=rows,
                          executed_post_setup_prefixes=sum(r['post_setup_ticks'] for r in rows)),
                     sort_keys=True,indent=2))
