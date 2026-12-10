#!/usr/bin/env python3
"""Exact half-tick C5 interval checks; standard library only."""
from collections import defaultdict
from itertools import combinations
from math import ceil
import json


def circular_distance(a, b, period):
    d=(a-b)%period
    return min(d,period-d)


def best_third(period, endpoints, radii, candidates=None):
    """Angles on a lifted circle in common units (int or rational advisable).
    Return design and maximal allowable third budget before strict separation."""
    a0,a1=radii
    x,y=(v%period for v in endpoints)
    half=period/2
    shortest=circular_distance(x,y,period)
    longest=period-shortest
    direction=-1 if (y-x)%period<=half else 1
    if candidates is None:
        if a0-a1>shortest: q=(x+half)%period
        elif a1-a0>shortest: q=(y+half)%period
        else: q=(x+direction*(longest+a0-a1)/2)%period
        clear=min(half-a0,half-a1,(longest-a0-a1)/2)
        return q,clear
    return max(((q,min(circular_distance(q,x,period)-a0,
                      circular_distance(q,y,period)-a1)) for q in candidates),
               key=lambda r:r[1])


def common_possible(period2, phases2, radii2, bias_allowed2=None):
    """Maximal circular range in doubled ticks; per-phase acceptance radii
    input in doubled ticks. Return witness common bias or None.
    Unbounded bias on quotient cycle by default. To handle a bounded bias
    band on this grid, supply a set of allowed doubled ticks."""
    domain=range(period2) if bias_allowed2 is None else bias_allowed2
    return next((b for b in domain
                 if all(circular_distance(0,q+b,period2)<=r
                        for q,r in zip(phases2,radii2))),None)


def cyclic_gaps(p, q):
    return [b-a for a,b in zip(q,q[1:])]+[p-q[-1]+q[0]]


def test_single():
    checked=0
    for p in range(4,25,2):
        for d in range(p//2+1):
            for a0 in range(p+1):
                for a1 in range(p+1):
                    q,score=best_third(p,(0,d),(a0,a1))
                    brute=max(min(circular_distance(t,0,2*p)-2*a0,
                                  circular_distance(t,2*d,2*p)-2*a1)
                              for t in range(2*p))
                    assert 2*score==brute
                    assert 2*min(circular_distance(q,0,p)-a0,
                                 circular_distance(q,d,p)-a1)==brute
                    checked+=1
    return checked


def test_common():
    configs=0
    witness_checks=0
    for p in range(2,13):
        min_largest_gap=defaultdict(lambda:p)
        # Fix one point at 0 without loss for uniform unbounded bias.
        for m in range(1,p+1):
            for tail in combinations(range(1,p),m-1):
                points=[0,*tail]
                gap=max(cyclic_gaps(p,points))
                min_largest_gap[m]=min(min_largest_gap[m],gap)
                cfg2=[2*q for q in points]
                for r2 in range(p+1):
                    witness=common_possible(2*p,cfg2,[r2]*m)
                    assert (witness is not None)==(r2+gap>=p)
                    witness_checks+=1
                configs+=1
            assert min_largest_gap[m]==ceil(p/m)
    return configs,witness_checks


if __name__=='__main__':
    trials=test_single()
    c,w=test_common()
    q,lim=best_third(360,(0,180),(55,5),(65,90,105,115,135))
    assert (q,lim)==(115,60)
    q90,lim90=best_third(360,(0,180),(55,5),(90,))
    assert (q90,lim90)==(90,35)
    bounded=list(range(0,61))+list(range(300,360))
    pair=(60,-60) # +30° and -30° on a doubled-angle quotient of length 360
    individual=[common_possible(360,[phase],[30],bounded) for phase in pair]
    combined=common_possible(360,pair,[30,30],bounded)
    assert all(x is not None for x in individual) and combined is None
    print(json.dumps(dict(single_hyperparameter_cases=trials,
        distinct_common_bias_point_sets=c,common_bias_collision_checks=w,
        hetero_degree_example=dict(optimal_phase=q,limit=lim,
            right_angle_limit=lim90,requested_budget=50),
        shared_bias_cases=dict(individually_possible=True,jointly_possible=False,
            nominal_donor_degrees=[30,-30],allowed_shared_bias_degrees=30,
            each_report_tolerance_degrees=15)),indent=2,sort_keys=True))
