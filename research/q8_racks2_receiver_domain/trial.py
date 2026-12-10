#!/usr/bin/env python3
"""Held Racks 2 only; no fitting, threshold selection or physical intervention."""
import sys, json, hashlib, importlib.util, collections as cc
from pathlib import Path
import numpy as np
BAG='OKT23_FL2_E5CE_2-TDOA-app_rh_2023_Nov_21_11_26_15_2023-11-21-10-26-28'
SRC={
'processed.csv':'99fd5ae1954f61304445f7620b78485440ec14a7cccae38500b23212cbfed0b4',
'info.txt':'63138dbcf634cf2848ce513eb9671539883c11264a820d83af9e9c46aa866bdc',
'gt.csv':'170c09971a1a01ca36a9ec2c72e05aff5544fc446c3d02dab6951ea7d6ebc7eb'}
HERE=Path(__file__).resolve().parent
def digest(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def put(p,x):
    p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
def get(p):return json.loads(p.read_text())
def chk(x,s):
    if not x:raise ValueError(s)
def init(base):
    reader=base/'replay.py'; model=base/'MODEL.json'
    chk(digest(reader)=='d546da3781d444e4e8a26a1c6fd0e59a8322d03f39fdec578c46b26740f74715','reader mismatch')
    chk(digest(model)=='046d20437ac73c6d2d29e22f5ee833db21daa1bd420915a0dd7ad490a0dfa821','weights mismatch')
    spec=importlib.util.spec_from_file_location('q8_reader',reader)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    m.PIN['racks2']=SRC; m.BAGS['racks2']=BAG
    w=m.load_model(model);chk(w['fixed_arm']==0 and w['selected_anchors']==['0XE36B','0XE589'],'wrong actions')
    return m,w,model
def broker(m,w,model,raw,work):
    pts,meta=m.rf(raw,'racks2')
    chk(meta['logtime_min_max_ns'][0]>w['development']['logtime_min_max_ns'][1],'not later than development')
    chk(set(w['selected_anchors'])<=set(meta['anchor_rows']),'receiver names missing')
    chk(len(meta['channel_rows_if_exported'])<=1,'inconsistent channels')
    old,both,counts=m.gate(pts,w['selected_anchors'])
    chk(len(old)>0,'no eligible pairs; report source admission failure')
    put(work/'old.json',{'model_sha256':digest(model),'rows':old})
    put(work/'sealed.json',{'model_sha256':digest(model),'old_sha256':digest(work/'old.json'),'rows':both,'gate':counts,'meta':meta})
def lock(m,w,model,old_path,out):
    # No held raw directory, current receiver values, or optical truth argument.
    old=get(old_path);chk(old['model_sha256']==digest(model),'wrong model')
    rows=[]
    for k,prev in old['rows']:
        f=np.stack([m.feat(prev)@np.array(s) for s in w['forecast']]);g=f.sum(axis=1)
        route=int(g[1]>g[0]); strong=int(prev[2]>prev[0])
        rows.append([k,w['fixed_arm'],route,strong,m.concise(f)])
    put(out,{'source':BAG,'old_sha256':digest(old_path),'model_sha256':digest(model),'rows':rows})
def score(m,w,model,raw,work,out):
    o=get(work/'old.json');v=get(work/'sealed.json');c=get(work/'actions.json')
    oldsha=digest(work/'old.json');msha=digest(model)
    chk(v['old_sha256']==c['old_sha256']==oldsha and o['model_sha256']==c['model_sha256']==v['model_sha256']==msha,'lineage')
    chk(c['source']==BAG,'wrong instrument scope')
    truth=m.truth(raw,'racks2');losses=[];ae=[];hits=[];rout=[];fcast=[];dt=[];steps=[];tt=[];d=cc.Counter()
    for (k,v0),(j,ts,arms),(h,fix,a,st,f) in zip(o['rows'],v['rows'],c['rows'],strict=True):
        chk(k==j==h and fix==0,'key or fixed policy mismatch')
        lab=m.join(*truth,ts)
        if lab is None:d['no_qualisys_bracket']+=1;continue
        if any(x is None for pair in arms for x in pair):d['missing_candidate_inputs']+=1;continue
        y,lag,step=lab
        # Each terminal receives just its chosen current receiver; the offline
        # scorer evaluates unchosen arms separately on this matched cohort.
        one=lambda i:m.outputs(i,v0,arms[i],w)
        err=np.stack([m.feat(v0)@np.array(w['b0']),one(fix),one(1),one(a),one(st)])-y[:2]
        le=(err**2).sum(axis=1);losses.append(le);ae.append(abs(err));hits.append((abs(err)<=1).all(axis=1))
        rout.append(a);fcast.append(np.asarray(f).sum(axis=1));dt.append([abs(ts[1]-ts[0]),lag]);steps.append(step);tt.append(sum(ts)//2)
    chk(bool(losses),'no eligible labeled cohort; do not search alternatives')
    L=np.array(losses);R=np.array(rout);F=np.array(fcast);wins=np.sign(L[:,1]-L[:,3]);rank=np.sign(F[:,1]-F[:,0]);trank=np.sign(L[:,1]-L[:,2])
    sw=(R==1);q=m.concise
    ans={'bag':BAG,'new_held_bags':1,'model_sha256':msha,'old_sha256':oldsha,'actions_sha256':digest(work/'actions.json'),'sources':SRC,'rf_receipt':v['meta'],'eligibility':v['gate'],'preread_commitments':len(c['rows']),'postcommit_exclusions':d,'qualisys_unique_timestamps':len(truth[0]),'scored':len(L),'first_last_scored_logtime_mid_ns':[min(tt),max(tt)],'column_order':['old_only','A_fixed_or_gate_default','B','grid_router','older_stronger_RX'],'mse_xy_sum_m2':q(L.mean(axis=0)),'mae_xy_m':q(np.mean(ae,axis=0)),'both_coords_within_1m':np.sum(hits,axis=0).tolist(),'fair_coin_expected_mse':q(np.mean(.5*(L[:,1]+L[:,2]))),'hindsight_minimum_mse':q(np.mean(np.minimum(L[:,1],L[:,2]))),'grid_router_A_B':np.bincount(R,minlength=2).tolist(),'grid_router_beats_ties_loses_on_switch':[int(np.sum(sw&(wins==k))) for k in [1,0,-1]],'switched_sum_A_minus_router_m2':q((L[:,1]-L[:,3])[sw].sum()),'forecast_correct_nontied_denominator':[int(np.sum((rank==trank)&(trank!=0))),int(np.sum(trank!=0))],'pair_and_truth_bracket_ns_median_max':[q(np.median(dt,axis=0)),np.max(dt,axis=0).tolist()],'max_bracket_displacement_m':q(max(steps)),'new_gate_switches':0,'new_gate_positive_certificate':False,'finite_sample_gate_enabled':False,'numpy_version':np.__version__}
    chk(len(c['rows'])==len(L)+sum(d.values()),'missing outcome denominator');put(out,ans)
if __name__=='__main__':
    a=sys.argv;m,w,weight=init(Path(a[2]))
    if a[1]=='broker' and len(a)==5:broker(m,w,weight,Path(a[3]),Path(a[4]))
    elif a[1]=='lock' and len(a)==5:lock(m,w,weight,Path(a[3]),Path(a[4]))
    elif a[1]=='score' and len(a)==6:score(m,w,weight,Path(a[3]),Path(a[4]),Path(a[5]))
    else:raise SystemExit('broker BASE RAW WORK | lock BASE OLDJSON ACTJSON | score BASE RAW WORK OUT')
