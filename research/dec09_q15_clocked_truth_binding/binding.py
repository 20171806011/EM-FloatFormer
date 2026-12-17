#!/usr/bin/env python3
"""Exact, synthetic-friendly single-window clock qualification from asserted receipts."""
import json
import sys
from fractions import Fraction as Q

def interval(x):
    a,b=map(Q,x)
    if a>b: raise ValueError('reversed interval')
    return a,b

def model(rate,anchors):
    m,M=interval(rate)
    if m<=0 or not anchors:
        raise ValueError('positive rate bounds and at least one paired anchor required')
    rows=[(*interval(a['record']),*interval(a['truth'])) for a in anchors]
    def lo(x):
        return max(l+min(m*(x-b),M*(x-b)) for a,b,l,u in rows)
    def hi(x):
        return min(u+max(m*(x-a),M*(x-a)) for a,b,l,u in rows)
    if any(lo(a)>u for a,b,l,u in rows):
        return None
    return lo,hi

def qualify(doc):
    if doc.get('clock_and_receipts_eligible') is not True:
        return {'status':'blocked_unverified_clock_or_receipt'}
    bounds=model(doc['relative_rate'],doc['anchors'])
    if bounds is None:
        return {'status':'inconsistent_anchors'}
    a,b=interval(doc['candidate_window'])
    lo,hi=bounds
    outer=(lo(a),hi(b))
    inner=(hi(a),lo(b)) 
    possible=[]
    sure=[]
    seen=set()
    for ev in doc['events']:
        i=ev['event_id']
        if i in seen: raise ValueError('duplicate event id')
        seen.add(i)
        l,u=interval(ev['truth_interval'])
        if max(l,outer[0])<=min(u,outer[1]):
            possible.append(i)
        if inner[0]<=l<=u<=inner[1]:
            sure.append(i)
    if doc.get('catalog_complete_for_scope') is not True:
        status='blocked_incomplete_catalog'
    elif len(possible)>1:
        status='ambiguous_time_binding'
    elif not possible:
        status=('inconsistent_external_presence' if doc.get('one_catalog_event_present') is True
                else 'no_catalog_time_match_not_a_physical_negative')
    elif sure:
        status='time_binding_certified'
    elif doc.get('one_catalog_event_present') is True:
        status='time_binding_given_external_presence'
    else:
        status='unique_possible_presence_unproved'
    return {'status':status,'compatible_ids':sorted(possible),'guaranteed_time_ids':sorted(sure),
            'possible_time_union':list(map(str,outer)),
            'common_time_core':list(map(str,inner)) if inner[0]<=inner[1] else None}

if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit('usage: binding.py receipt.json')
    with open(sys.argv[1],encoding='utf-8') as f:
        print(json.dumps(qualify(json.load(f)),indent=2,sort_keys=True))
