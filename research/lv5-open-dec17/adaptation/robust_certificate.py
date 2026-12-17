#!/usr/bin/env python3
"""Independent exact tests. No online controller or external package imported."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
import json

def hull(points):
    out=[]
    for x,y in sorted((x,min(y for xx,y in points if xx==x))
                      for x in {x for x,y in points}):
        while len(out)>=2:
            a,b=out[-2:]
            if (b[1]-a[1])*(x-b[0]) < (y-b[1])*(b[0]-a[0]): break
            out.pop()
        out.append((x,y))
    return out

def binary_seal():
    rates=(F(0),F(1,7),F(1,2),F(5,7),F(1))
    hist=set()
    codes=0
    for enc in product((0,1),repeat=4):
        for pred,ask in product(product((0,1),repeat=4),repeat=2):
            a=b=bs=0
            for x,i in product(range(4),range(2)):
                j=2*enc[x]+i
                bad=pred[j]!=((x>>i)&1)
                a+=ask[j]
                b+=bad
                bs+=bad*ask[j]
            hist.add((a,b,bs))
            codes+=1
    assert codes==4096
    for q in rates:
        pts={(F(a,8),(b-q*bs)/8) for a,b,bs in hist}
        expected=[(0,F(1,4)), (1,(1-q)/4)]
        if q: expected.insert(1,(F(1,2),(1-q)/4))
        assert hull(pts)==expected
        assert min(b for a,b in pts if a==1)==(1-q)/4
    return {'deterministic_codes':codes,'distinct_integer_profiles':len(hist),
            'truth_rate_trials':list(map(str,rates)),
            'risk_half_truth_all_requests':'1/8',
            'perfect_curve_with_mean_truth_as_service':'0'}

def weighted_shortfall():
    t=1024
    out=[]
    for favor_errors in (False,True):
        # Same number of physical costs, true good receipts and bad fallbacks.
        seen=[(i%2,int((i%2)==favor_errors)) for i in range(t)]
        B=sum(b for b,z in seen)
        good=sum(z for b,z in seen)
        got=sum(b*(1-z) for b,z in seen)
        model=F(B,2)
        short=sum(b*(F(1,2)-z) for b,z in seen)
        assert (B,good)==(512,512)
        assert model+short==got and got==(0 if favor_errors else 512)
        out.append({'attempts':t,'true_good':good,'fallback_errors':B,
                    'modeled_error_units':str(model),'actual_error_units':got,
                    'weighted_shortfall':str(short)})
    attempts_path=(0,)*5 + (1,)*6
    # In this stress instance exactly ten units are available.
    true_spent=good_spent=0
    for good in attempts_path:
        if true_spent<10: true_spent+=1
        if good_spent<10: good_spent+=good
    assert true_spent==10 and good_spent==6 and len(attempts_path)>10
    return {'correlated_receipts':out,'success_meter_negative':
       {'correct_attempts':true_spent,'wrong_attempts':len(attempts_path),'meter_claims_spent':good_spent}}

def predictor_certificate(horizon=5):
    # Enumerate all true-mode and reported-mode words over three modes.
    # Check the deterministic mean comparison on every subinterval and
    # against sticky on every prefix, not just stationary reports.
    sizes=[1<<i for i in range(horizon.bit_length())]
    hs=[isqrt(d-1)+1 for d in sizes]
    D=lcm(*(9*h for h in hs))
    checks=0
    for seq in product(range(9),repeat=horizon):
        val=epoch=th=reported=0
        true_switches=0
        fm=[0]
        er=[0]
        for t,z in enumerate(seq,1):
            theta,report=divmod(z,3)
            j=t.bit_length()-1
            if t==sizes[j]: epoch=j;val=0
            h=hs[epoch]
            wrong=theta!=reported
            # Conditional expected miss with mixture v/(3h) against true mode.
            scale=D//(9*h)
            mean=scale*(9*h*wrong+val*(2-3*wrong))
            fm.append(fm[-1]+mean)
            er.append(er[-1]+int(theta!=report))
            true_switches+=theta!=th
            val=max(0,min(3*h,val+3*int(report!=reported)-2))
            th,reported=theta,report
            slack=sum((D*(hs[i]*hs[i]+sizes[i])//(2*hs[i]) + 1)
                      for i in range(j+1))
            assert fm[-1] <= D*(true_switches+2*er[-1])+slack
            checks+=1
            for u in range(t):
                assert fm[-1]-fm[u] <= (2*D//3)*(t-u)+D*(er[-1]-er[u])+slack
                checks+=1
    assert checks==9**horizon*(horizon*(horizon+1)//2+horizon)
    return {'all_mode_report_words':9**horizon,'prefix_interval_checks':checks}

if __name__=='__main__':
    print(json.dumps(dict(binary_seal=binary_seal(),selection=weighted_shortfall(),
                          forecast=predictor_certificate()),sort_keys=True,indent=2))
