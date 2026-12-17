#!/usr/bin/env python3
"""Independent finite audits of sampling algebra and identifiability.
This checks exact probability identities, not numerical confidence coverage.
"""
from fractions import Fraction as Q
from itertools import combinations,product
import json

def adaptive_tree(depth=10):
    # The current target may depend on earlier coins, never the present one.
    total=correction=wealth=Q(0)
    leaves=local=0
    def rec(t,h,prob,cum,capital):
        nonlocal total,correction,wealth,leaves,local
        if t==depth:
            total+=prob
            correction+=prob*cum
            wealth+=prob*capital
            leaves+=1
            return
        pi=Q(1,4) if (h*3+t)%5<3 else Q(3,4)
        z=(Q(-1,2),Q(0),Q(1,2))[(h+t*t)%3]
        y=(h+t)%3==0
        values=[(1-Q(a)/pi)*z for a in (0,1)]
        assert (1-pi)*values[0]+pi*values[1]==0
        assert (1-pi)*values[0]**2+pi*values[1]**2==(1/pi-1)*z*z
        local+=1
        for a,p in [(0,1-pi),(1,pi)]:
            mul=(Q(0) if a else 1/(1-pi)) if y else Q(1)
            rec(t+1,2*h+a,prob*p,cum+values[a],capital*mul)
    rec(0,0,Q(1),Q(),Q(1))
    assert leaves==2**depth and local==leaves-1
    assert total==wealth==1 and correction==0
    return dict(leaves=leaves,local_conditional_moment_checks=2*local,
                expected_centered_error=str(correction),
                expected_zero_detection_wealth=str(wealth))

def independent_block():
    # Reveal nothing inside a block. k/n is its first-order inclusion, not
    # a positive conditional propensity given preceding audit outcomes.
    n,k=5,2
    subsets=list(combinations(range(n),k))
    inc=[sum(i in A for A in subsets) for i in range(n)]
    assert inc==[4]*5
    for y in product((Q(-1,2),Q(0),Q(1,2)),repeat=n):
        estimate=sum(Q(n,k)*sum(y[j] for j in A) for A in subsets)/len(subsets)
        assert estimate==sum(y)
    return dict(population=n,samples=k,subsets=len(subsets),
                exact_value_vectors=3**n,prob_retained=str(Q(inc[0],len(subsets))))

def partial_identification():
    # Locked reply and fallback are the same in both worlds.
    raw_log=(('paid','certified',0,0,True,0),('paid','erasure',None,0,False,None))
    logs=[]
    shorts=[]
    for truth in [(0,0),(0,1)]:
        visible=[]
        weighted=0
        for (kind,status,cert,fb,a,verified),x in zip(raw_log,truth):
            good=status=='certified' and cert==x
            visible.append((kind,status,cert,fb,a,x if a else None))
            weighted+=(fb!=x)*(Q(1,2)-good)
        logs.append(visible)
        shorts.append(weighted)
    assert logs[0]==logs[1]==list(raw_log) and shorts==[0,Q(1,2)]
    # No audited ground truth on first accepted value: truth 0 versus 1
    # changes silent wrong from zero to one with identical log.
    assert [int(0!=x) for x in (0,1)]==[0,1]
    return dict(observed_logs_equal=True,weighted_shortfalls=list(map(str,shorts)),
                first_accept_errors=[0,1],affordable=2,eligible=3,
                all_selected_probability_exemplar=str(Q(1,7)*Q(1,5)*Q(1,3)))

if __name__=='__main__':
    print(json.dumps(dict(adaptive=adaptive_tree(),block=independent_block(),
                          minimal_negative=partial_identification()),indent=2,sort_keys=True))
