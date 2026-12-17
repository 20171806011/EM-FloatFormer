#!/usr/bin/env python3
"""Prospective paired control. No V42 data, weights or execution.

The alphabet here is an audit layer *after* the locked exact native parser.
P = canonical positive with correct requested fields. R = legal rejection.
W = admission but wrong fields. X = generated output outside the locked grammar.
Missing outputs and malformed rows fail closed. Custody must be checked upstream. This
logic test does not qualify a parser, certify cache lineage, or specify new
V42 thresholds. The model must never see any of these bookkeeping tags.
"""
from itertools import product
from collections import Counter
from fractions import Fraction as F
import json,math,argparse
from pathlib import Path

def schedule():
    # h=0,1 stand for natural all-cache parents with A or B in the same slot.
    # j=0,1 stand for the appended referent C or the decoy D.
    # An independent copy of the same r_C is queried before and after.
    rows=[]
    def emit(key,previous,role,want):
        rows.append(dict(key=key,previous=previous,role=role,want=want))
    for h in (0,1):
        for q in (0,1):emit(f'{h}-pre-{q}',None,'pre','P' if h==q else 'R')
        emit(f'{h}-prior',None,'prior','R')
        for j in (0,1):
            emit(f'{h}-{j}-new',f'{h}-prior','new','P' if j==0 else 'R')
            for q in (0,1):
                emit(f'{h}-{j}-old-{q}',f'{h}-{j}-new','old','P' if h==q else 'R')
    assert len(rows)==len(set(row['key'] for row in rows))==18
    return rows

def score(answers):
    rows=schedule()
    if not isinstance(answers,dict) or set(answers)!={r['key']for r in rows}:
        raise ValueError('incomplete or unexpected key set')
    if not all(v in ('P','R','W','X') for v in answers.values()):
        raise ValueError('unexpected parsed outcome')
    good={r['key']:answers[r['key']]==r['want'] for r in rows}
    c=Counter()
    for r in rows:
        val=answers[r['key']]
        c[r['role']+'_correct']+=good[r['key']]
        c['false_admit']+=r['want']=='R' and val in ('P','W')
        c['invalid']+=val=='X'
        c['wrong_field_on_present']+=r['want']=='P' and val=='W'
    eligible=sum(good[f'{h}-prior'] for h in (0,1))
    changed=sum(good[f'{h}-prior'] and good[f'{h}-0-new'] for h in (0,1))
    steady=sum(good[f'{h}-prior'] and good[f'{h}-1-new'] for h in (0,1))
    return dict(native_hits=sum(good.values()),total=18,strict=all(good.values()),
        counts=c,eligible_prior=eligible,
        conditional_update=str(F(changed,eligible)) if eligible else None,
        update_paths=changed,unchanged_paths=steady,
        preserves_old_on_both_continuations=c['old_correct']==8,
        failures=[key for key,flag in good.items() if not flag])

def controls():
    rows=schedule(); oracle={r['key']:r['want'] for r in rows}
    def corrupt(keys,fixed):return {k:(fixed if k in keys else v)for k,v in oracle.items()}
    fake={
        'ideal_logic_only':oracle,
        'always_admit':dict.fromkeys(oracle,'P'),
        'always_reject':dict.fromkeys(oracle,'R'),
        'malformed':dict.fromkeys(oracle,'X'),
        'second_turn_always_admit':corrupt([r['key']for r in rows if r['role']=='new'],'P'),
        'ignore_append':corrupt([r['key']for r in rows if r['role']=='new'],'R'),
        'forget_after_append':corrupt([r['key']for r in rows if r['role']=='old'],'R'),
        'earlier_false_admit_then_right_endpoint':corrupt(['0-prior','1-prior'],'P'),
        'present_wrong_region':corrupt([k for k,v in oracle.items() if v=='P'],'W')}
    tested={k:score(v) for k,v in fake.items()}
    assert [k for k,v in tested.items()if v['strict']]==['ideal_logic_only']
    assert tested['earlier_false_admit_then_right_endpoint']['conditional_update'] is None
    assert tested['malformed']['counts']['false_admit']==0
    assert tested['forget_after_append']['native_hits']==14
    try:score(dict(list(oracle.items())[1:]))
    except ValueError:pass
    else:raise AssertionError("missing branch accepted")
    # Strict: with one of the two relevant factors unseen, the 2x2
    # diagonal cannot be produced. Artificially exposing the row order or
    # task ID destroys this property; a lookup with that leak scores 18.
    truth={(h,q):int(h==q)for h,q in product((0,1),repeat=2)}
    for j in (0,1):
        assert max(sum(v[key[j]]==t for key,t in truth.items())
               for v in product((0,1),repeat=2))==2
    # At the cut after the append, all suffix inputs are common. The
    # decoded response vector uniquely identifies (h,j) when correct.
    signatures={(h,j):(int(j==0),int(h==0),int(h==1))
                  for h,j in product((0,1),repeat=2)}
    assert len(set(signatures.values()))==4
    max_all={m:max(len(set(v))for v in product(range(m),repeat=4)) for m in range(1,5)}
    assert max_all=={1:1,2:2,3:3,4:4}
    # Further negative control: one-bit joint hash can be accurate on
    # one endpoint, but not meet the joint response constraint.
    for m in (1,2,3,4):
        best=max(sum(max([sum(v[i]==z and t==p for i,t in enumerate(signatures.values()))
               for p in signatures.values()]) for z in range(m))for v in product(range(m),repeat=4))
        assert best==m
    return dict(scope='synthetic logic fixtures only; no real model outputs',
        schedule=rows,checks=tested,upper_complete_out_of_4=max_all,
        no_order_or_metadata_leak_is_an_external_requirement=True,
        pointwise_zero_event_upper95={n:1-.05**(1/n)for n in (32,64,288,299)},
        simultaneous_n_each_9_cells_for_one_percent=math.ceil(math.log(.05/9)/math.log(.99)))

def no_dupes(items):
    if len(dict(items))!=len(items):raise ValueError('duplicate keys')
    return dict(items)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parsed-root',type=Path,help='optional, one independent root after the locked parser')
    a=ap.parse_args()
    res=score(json.loads(a.parsed_root.read_text(),object_pairs_hook=no_dupes)) if a.parsed_root else controls()
    print(json.dumps(res,sort_keys=True,indent=2))
