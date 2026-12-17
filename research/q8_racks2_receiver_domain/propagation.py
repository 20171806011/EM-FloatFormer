#!/usr/bin/env python3
"""Post-score trace: development membership and frozen-reader field sensitivity. No refit."""
from pathlib import Path
import collections as C, sys
import numpy as np
import trial as T
base,raw,work,gfile,dest=map(Path,sys.argv[1:])
m,w,_=T.init(base); S=-(2**31);groot=gfile.parent.parent
if gfile.resolve()!=(groot/'grid'/'processed.csv').resolve():raise ValueError('expected grid/processed.csv')
points,_=m.rf(groot,'grid'); old,v,_=m.gate(points,w['selected_anchors']); gt=m.truth(groot,'grid')
pool=[]
for (k,p),(j,t,aa) in zip(old,v,strict=True):
    if m.join(*gt,t) is not None and all(x is not None for ar in aa for x in ar):
        pool.append((sum(t)//2,p,aa))
order=np.argsort([r[0] for r in pool]); n=len(order)*m.POLICY['grid_fit_fraction_percent']//100
last=pool[order[n-1]][0];gap=m.POLICY['grid_purge_ns_from_last_fit']
spl={'fit':order[:n],'cal':[i for i in order[n:] if pool[i][0]-last>gap],'purge':[i for i in order[n:] if pool[i][0]-last<=gap]}
def loc(p,aa):
    q=['older_'+str(i//2)+'_'+('rx' if not i%2 else 'fp') for i,x in enumerate(p) if x==S]
    for a,ar in enumerate(aa):
        q+=['current_'+str(a)+'_'+('rx' if i==0 else 'fp') for i,x in enumerate(ar) if x==S]
    return '+'.join(q)
membership={}
for nm,ii in spl.items():
    cnt=C.Counter(loc(pool[i][1],pool[i][2]) for i in ii);cnt.pop('',None)
    membership[nm]={'rows':len(ii),'literal_roles':cnt}
assert membership['fit']['rows']==w['n_fit'] and membership['cal']['rows']==w['n_cal']
# Apply published feature and terminal functions, not a new fitted estimator.
p0=np.full(4,-90.);curr=[-90.,-90.];sens={}
for a in (0,1):
    p1=p0.copy();p1[2*a]+=1;d=m.feat(p1)-m.feat(p0)
    gv=[float((d@np.array(f)).sum()) for f in w['forecast']]
    sens['older_RX_'+str(a)]={'B_minus_A_forecast_gain_change':m.concise(gv[1]-gv[0]),'A_B_xy_output_changes':m.concise([m.outputs(j,p1,curr,w)-m.outputs(j,p0,curr,w) for j in [0,1]])}
    sens['current_RX_'+str(a)]={'same_arm_xy_output_change':m.concise(m.outputs(a,p0,[-89.,-90.],w)-m.outputs(a,p0,curr,w)),'action_selector_has_access':False}
# Actual paths, no counterfactual edits to the held records.
o=T.get(work/'old.json');v=T.get(work/'sealed.json');c=T.get(work/'actions.json');gt=m.truth(raw,'racks2');spots={}
for (k,p),(j,t,aa),(h,a0,act,_,f) in zip(o['rows'],v['rows'],c['rows'],strict=True):
    assert k==h==j
    where=loc(p,aa)
    y=m.join(*gt,t)
    if not where or y is None or any(x is None for ar in aa for x in ar):continue
    term=[m.outputs(a,p,aa[a],w) for a in (0,1,act)]
    le=((np.stack(term)-y[0][:2])**2).sum(axis=1); rr=spots.setdefault(where,[])
    rr.append((act,le,np.sum(np.array(f),axis=1)))
groups={k:{'n':len(rr),'selected_A_B':[sum(a==j for a,_,_ in rr) for j in (0,1)],'loss_columns':['fixed_A','fixed_B','grid_forecast_route'],'loss_m2_min':m.concise(np.min([v for _,v,_ in rr],axis=0)),'loss_m2_max':m.concise(np.max([v for _,v,_ in rr],axis=0)),'grid_gain_forecast_A_B_min_m2':m.concise(np.min([g for _,_,g in rr],axis=0)),'grid_gain_forecast_A_B_max_m2':m.concise(np.max([g for _,_,g in rr],axis=0))} for k,rr in spots.items()}
T.put(dest,{'diagnostic_only':True,'grid_membership':membership,'arm_labels':{'0':'A = 0XE36B','1':'B = 0XE589'},'unit_change_probe_all_other_fields_minus90':sens,'qualified_scored_racks2_literal_frame_groups':groups})
