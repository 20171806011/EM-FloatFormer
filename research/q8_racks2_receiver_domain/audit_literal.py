#!/usr/bin/env python3
"""Retrospective numerical-domain audit; never changes or trims locked scores."""
import csv, sys, collections as cc
import numpy as np
from pathlib import Path
from decimal import Decimal
import trial as T
m,w,model=T.init(Path(sys.argv[1])); raw=Path(sys.argv[2]); work=Path(sys.argv[3]); grid=Path(sys.argv[4]);dest=Path(sys.argv[5])
assert T.digest(grid)=='4a8f6c32bbe35def0b4e1c9122ef06c97bd1dc13618dde9904e2021917492f63'
extreme=-(2**31);pair=w['selected_anchors'];meta={}
for lab,p in [('racks2',raw/'racks2'/'processed.csv'),('grid',grid)]:
    cnt=cc.Counter();tot=0
    with p.open(newline='') as f:
        for r in csv.DictReader(f):
            if r['anchor'].upper() not in pair:continue
            tot+=1
            for fld in ['rx_power','fp_power']:
                if r[fld] and Decimal(r[fld])==extreme:
                    cnt[r['anchor'].upper()+'_'+fld]+=1
    meta[lab]={'rows_over_two_named_receivers':tot,'exact_value_field_count':cnt}
rows=[]; lab=[];mids=[]; cases=cc.Counter(); rawbad=cc.Counter()
o=T.get(work/'old.json');v=T.get(work/'sealed.json');c=T.get(work/'actions.json')
tt=m.truth(raw,'racks2')
for (k,p),(j,t,arms),(u,a0,a,_,_) in zip(o['rows'],v['rows'],c['rows'],strict=True):
    assert k==j==u and a0==0
    gt=m.join(*tt,t)
    if gt is None or any(x is None for ar in arms for x in ar):continue
    y=gt[0][:2];lab.append(y)
    old_bad=extreme in p;current_bad=any(extreme in ar for ar in arms)
    cases['old_yes' if old_bad else 'old_no']+=1
    cases['current_any_yes' if current_bad else 'current_any_no']+=1
    if old_bad and current_bad: cases['both_yes']+=1
    if old_bad or current_bad: cases['either_yes']+=1
    if extreme in arms[a]:cases['chosen_current_yes']+=1
    forecasts=[m.outputs(j,p,arms[j],w) for j in [0,a]]
    loss=((np.stack(forecasts)-y)**2).sum(axis=1)
    rows.append(loss);mids.append([k[1],old_bad,current_bad])
L=np.array(rows);G=np.array(lab);ii=np.argsort(-L[:,1]);c2=ii[:2];rest=ii[2:]
assert len(c2)==2
T.put(dest,{'diagnostic_only':True,'literal':'-2147483648.000','role_of_literal_in_publisher_export':'not documented here; exact finite lexeme, equal to signed int32 minimum, not verified missing-code semantics',
'source_counts':meta,'held_scored_record_counts':cases,'locked_MSE_rows_unchanged':len(L),
'optical_xy_min_m':m.concise(G.min(axis=0)),'optical_xy_max_m':m.concise(G.max(axis=0)),
'median_row_squared_error_fixed_route_m2':m.concise(np.median(L,axis=0)),
'largest_two_router_losses_have_old_literal':[bool(mids[i][1]) for i in c2],
'largest_two_router_losses_have_current_candidate_literal':[bool(mids[i][2]) for i in c2],
'sum_of_two_largest_router_losses_m2':m.concise(L[c2,1].sum()),'sum_of_all_other_router_losses_m2':m.concise(L[rest,1].sum()),
'largest_two_router_losses_m2':m.concise(L[c2,1]),'max_remaining_row_router_loss_m2':m.concise(L[rest,1].max())})
