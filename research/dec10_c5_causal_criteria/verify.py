#!/usr/bin/env python3
"""C5 trial ruling for a frozen reader; exact finite fixtures, no Torch.
A/B native, C/D only swap H. Predictions are angles in radians (None for
abstention/invalid). Donor panel scoring is separate from the native gate.
"""
from collections import Counter
from itertools import product
import json
import math


def circular_error(a, b):
    return abs(math.remainder(a-b, 2*math.pi))


def assess(phase0, angles, tol=math.pi/4):
    if not (0 < tol < math.pi/2 and math.isfinite(phase0)):
        raise ValueError('finite reference and disjoint angular tolerance required')
    y = [phase0, phase0+math.pi]
    errs = {}
    sides = {}
    s = {}
    for arm in 'ABCD':
        a = angles[arm]
        if a is None or not math.isfinite(a):
            errs[arm]=None
            sides[arm]='invalid'
            continue
        d0,d1=(circular_error(a,t) for t in y)
        errs[arm]=[d0,d1]
        s[arm]=math.cos(a-phase0)
        sides[arm]='0' if d0<=tol else ('1' if d1<=tol else 'neither')
    faint = sides['A']!='0' or sides['B']!='1'
    if faint: verdict='factual_fail'
    elif (sides['C'],sides['D'])==('1','0'): verdict='two_direction_donor_following'
    elif (sides['C'],sides['D'])==('0','1'): verdict='two_direction_recipient_following'
    elif (sides['C'],sides['D']) in [('0','0'),('1','1')]: verdict='one_direction_only'
    else: verdict='off_target_or_invalid'
    if len(s)==4:
        A,B,C,D=(s[k] for k in 'ABCD')
        contrasts=dict(H0_on_L0=A-C,H0_on_L1=D-B,L0_on_H0=A-D,L0_on_H1=C-B,
            H_main=(A-C+D-B)/4,L_main=(A-D+C-B)/4,interaction=(A+B-C-D)/4)
    else:
        contrasts=None
    return dict(verdict=verdict,sides=sides,wrapped_error_to_truths=errs,contrasts=contrasts)


def score_panel(pred, y, tol=math.pi/4):
    """Predictions for fixed L and all phase×declared-nuisance H combinations.
    y[q] gives preregistered truth angle. Invalid outputs are failures."""
    if not (0 < tol < math.pi/2) or not all(math.isfinite(t) for t in y.values()):
        raise ValueError('finite panel phases and valid tolerance required')
    if len(y)<2 or any(circular_error(a,b) <= 2*tol
                       for i,a in enumerate(y.values()) for b in list(y.values())[i+1:]):
        raise ValueError('phase bands must be disjoint')
    nuisances=set(n for _,n in pred)
    if len(nuisances)<2 or set(pred) != set(product(y,nuisances)):
        raise ValueError('score a complete truth×nuisance rectangle, with >=2 nuisance levels')
    return {(q,n):a is not None and math.isfinite(a) and circular_error(a, y[q])<=tol
            for (q,n),a in pred.items()}


def fixture():
    binary={(0,0):'A',(1,1):'B',(0,1):'C',(1,0):'D'}
    outcomes=Counter()
    for observed in product(range(2),repeat=4):
        classed=assess(0,dict(zip('ABCD',[i*math.pi for i in observed])))
        outcomes[classed['verdict']]+=1
    assert outcomes=={
        'factual_fail':12,'one_direction_only':2,
        'two_direction_recipient_following':1,'two_direction_donor_following':1}
    r90=assess(0,dict(A=0,B=math.pi,C=math.pi/2,D=-math.pi/2))
    assert r90['verdict']=='off_target_or_invalid'
    donor_hits=0
    changed_origin_hits=0
    for origin in range(2):
        try_role=lambda l,h:(origin^l)^l^h
        t={a:math.pi*try_role(l,h) for (l,h),a in binary.items()}
        assert assess(origin*math.pi,t)['verdict']=='two_direction_donor_following'
        donor_hits+=1
        for role in range(2):
            y_donor=(1-origin)^(1-role) # stays the same truth as recipient
            changed_origin_hits+=try_role(role,1-role)==y_donor
    h_only=max(sum(p[r]==o^r for o,r in product(range(2),repeat=2))
               for p in product(range(2),repeat=2))
    assert donor_hits==2 and changed_origin_hits==0 and h_only==2
    good=score_panel({(q,n):math.pi*q for q,n in product(range(2),repeat=2)},{0:0,1:math.pi})
    tag=score_panel({(q,n):math.pi*n for q,n in product(range(2),repeat=2)},{0:0,1:math.pi})
    assert sum(good.values())==4 and sum(tag.values())==2
    return dict(binary_grid_counts=dict(outcomes),orthogonal_rotation=r90['verdict'],
                role_only_donor_following_parent_count=donor_hits,
                role_only_same_truth_opposite_role_correct_of_4=changed_origin_hits,
                optimal_role_only_h_only_correct_of_4=h_only,
                fixed_L_panel_literal_correct_of_4=sum(good.values()),
                fixed_L_panel_role_correct_of_4=sum(tag.values()))


if __name__=='__main__':
    print(json.dumps(fixture(),indent=2,sort_keys=True))
