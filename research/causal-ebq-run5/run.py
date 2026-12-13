"""Blind replay of a fixed finite public-session pilot. Releases aggregates only."""
import json
from hashlib import sha256
from pathlib import Path
import os
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from subset import ROWS,filename,META
from decode import require,extract
from beam import answer


def digest(data):
    return sha256(data).hexdigest()


def read_inputs(base):
    pinned=json.loads((HERE/'pinned.json').read_bytes())
    keys=set(META)|{filename(i) for i in ROWS}
    require(set(pinned)==keys,'wrong subset')
    for k in sorted(keys):
        p=base/k
        require(not p.is_symlink() and p.is_file() and p.stat().st_size<300000,'file type')
        require(digest(p.read_bytes())==pinned[k],'changed bytes')
    spec=json.loads((base/'spec.json').read_bytes())
    offset=json.loads((base/'offset.json').read_bytes())
    return {k:spec[k] for k in ('antennas','frequency','bandwidth')},offset


def blind(base,test_rows):
    spec,offset=read_inputs(base)
    roster=list(range(32))
    secrets.SystemRandom().shuffle(roster)
    # Only strip CSI from test frames for numerical processing. Auxiliary data
    # are fixed metadata. No index, timestamps, raw examples or paths are sent.
    panel=np.asarray([extract(base,test_rows[i],'csi') for i in roster],dtype='<c16')
    require(panel.shape==(32,32,1024),'frequency shape')
    shifted=np.fft.fftshift(panel,axes=-1)
    require(np.array_equal(shifted[...,:512],panel[...,512:]) and
            np.array_equal(shifted[...,512:],panel[...,:512]),'frequency order')
    wire=json.dumps([spec,offset]).encode()+b'\n'+shifted.tobytes()
    with TemporaryDirectory() as wd:
        env={k:'1' for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS')}
        p=subprocess.run([sys.executable,'-I','-B',str(HERE/'estimate.py')],
                         input=wire,capture_output=True,check=True,cwd=wd,env=env,timeout=180)
    main,ablate,power=json.loads(p.stdout)
    require(len(main)==len(ablate)==len(power)==32,'missing prediction')
    def seal(values):
        return tuple(tuple(x) for x in values)
    # State is two integers (degrees, cm) per slot, no pointer back to CSI.
    return tuple(roster),seal(main),seal(ablate),tuple(power)


def ask(roster,cells):
    # Reveals only the operation and the blinded slots. Canonicalization and
    # original ordering are evaluator data, not predictor features.
    at=tuple(roster.index(i) for i in range(32))
    requests=[]
    for k,n in [('bearing',1),('distance',2),('lateral',4)]:
        for i in range(0,32,n):
            requests.append((k,at[i:i+n]))
    ans=answer(cells,requests)
    order=list(range(len(ans)))
    secrets.SystemRandom().shuffle(order)
    require(answer(cells,[requests[i] for i in order])==tuple(ans[i] for i in order),'order dependence')
    packed=np.array([cells[j] for j in at],dtype='<i2').tobytes()
    return np.array(ans[:32]),np.array(ans[32:48]),np.array(ans[48:]),digest(packed)


def tasks(ref):
    angle,r,y,t=ref
    a,b=r[::2],r[1::2]
    return angle,(a>b).astype(int),np.abs(a-b),y.reshape(8,4)


def rank_outcomes(pair,peak,truth):
    _,near,delt,axis=truth
    err=axis.max(axis=1)-axis[np.arange(8),peak]
    ok=pair==near
    wide=delt>=1.
    return dict(range_all=int(ok.sum()),range_wide=int(ok[wide].sum()),
                lateral_exact=int((err==0).sum()),lateral_075=int((err<=.75).sum()),
                lateral_avg_regret_m=float(np.mean(err)))


def score(pred,truth):
    a,n,d,y=truth
    ang,pair,slot,tag=pred
    dif=np.abs(ang-a)
    out=rank_outcomes(pair,slot,truth)
    out['mae_deg']=float(dif.mean())
    out['within_15deg']=int((dif<=15).sum())
    out['complete_quartets']=int(np.sum(np.all((dif<=15).reshape(8,4),axis=1) &
              np.all((pair==n).reshape(8,2),axis=1) &
              (y.max(axis=1)==y[np.arange(8),slot])))
    return out


def monotone_lower(feature,target):
    # Exact in-sample L1 envelope for a nondecreasing function of a scalar.
    # A block median can be chosen at a target value; ties share one output.
    grid=np.unique(target)
    price=np.zeros(len(grid))
    for f in np.unique(feature):
        loss=np.abs(target[feature==f,None]-grid[None,:]).sum(axis=0)
        price=np.minimum.accumulate(price)+loss
    return float(np.min(price)/len(target))


def baselines(truth,t,power):
    out={}
    for key,f in [('time_up',t),('time_down',-t),('mean_power_up',power),('mean_power_down',-power)]:
        # For each feature orientation, predict the high feature is nearer
        # and select the high-feature slot for lateral excursion.
        first=f[::2]
        second=f[1::2]
        pred=np.where(first==second,-1,(first<second).astype(int))
        out[key]=rank_outcomes(pred,np.argmax(f.reshape(8,4),axis=1),truth)
        out[key]['oracle_monotone_mae_lower_deg']=monotone_lower(f,truth[0])
    return out


def substitutions(cells,roster,truth):
    null=[]
    axis=tuple(cells[roster.index(i)] for i in range(32))
    for k in range(32):
        z=axis[k:]+axis[:k]
        null.append(score(ask(tuple(range(32)),z),truth))
    return {field:dict(as_good_of_31=sum(x[field]<=null[0][field] if field=='mae_deg'
                             else x[field]>=null[0][field] for x in null[1:]),
                     nonidentity=[x[field] for x in null[1:]])
            for field in ('mae_deg','range_wide','lateral_exact','lateral_075','complete_quartets')}


def registration_pair(cells,pred,truth):
    # A coordinate-frame experiment, not a simulated change to the channel.
    # Visible representations include the identical prompt and absent-bit marker.
    shown=np.asarray(cells,dtype='<i2').tobytes()
    def view(orientation,keep):
        chart=(b'+' if orientation==1 else b'-') if keep else b'?'
        return b'LAB-SIGNED-AZIMUTH|'+chart+shown
    require(view(1,False)==view(-1,False) and view(1,True)!=view(-1,True),'orientation mask')
    a,near,delta,axis=truth
    require(np.array_equal(abs(a),abs(-a)),'reflection')
    return dict(counterfactual_only=True,
        visible_bytes_equal_without_chart=True,distinct_signed_labels=int((a!=0).sum()),
        balanced_hidden_chart_l1_optimum_deg=float(np.mean(np.abs(a))),
        registered_pair_mae_deg=float(np.mean((abs(pred[0]-a)+abs(-pred[0]+a))/2)))


def round_report(x):
    if isinstance(x,dict):
        return {k:round_report(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):
        return [round_report(v) for v in x]
    if isinstance(x,float):
        return round(x,6)
    return x


def temporal(rows,times):
    t=np.asarray(times,dtype=float)
    require(len(rows)==len(t)==40 and len(set(rows))==40,'row cardinality')
    if not np.isfinite(t).all():
        return None,None,dict(clock_supported=False,why='nonfinite timestamps')
    ix=np.argsort(t,kind='stable')
    st=t[ix]
    gaps=np.diff(st)
    order=tuple(rows[j] for j in ix)
    report=dict(
        clock_supported=bool(gaps.min()>0 and gaps.max()<=90 and st[-1]-st[0]>=600),
        negative_gaps_in_file_order=int((np.diff(t)<0).sum()),
        positive_gaps_in_file_order=int((np.diff(t)>0).sum()),
        span_s=float(st[-1]-st[0]),gap_min_s=float(gaps.min()),gap_max_s=float(gaps.max()),
        boundary_gap_s=float(st[8]-st[7]),order_sha256=digest(np.array(order,dtype='<i4').tobytes()))
    return order,st,report


def spread(a,t,min_distinct,min_diameter):
    dist=np.linalg.norm(a[:,None,:]-a[None,:,:],axis=2)
    jumps=np.linalg.norm(np.diff(a,axis=0),axis=1)
    n=len(np.unique(a,axis=0))
    return dict(distinct=n,diameter_m=float(dist.max()),max_step_m=float(jumps.max()),
        max_sampled_secant_m_per_s=float(np.max(jumps/np.diff(t))),
        support=bool(n>=min_distinct and dist.max()>=min_diameter and jumps.max()>=.5))


def area2(z):
    import itertools
    def twice(x,y,z):
        a,b=y-x
        c,d=z-x
        return abs(a*d-b*c)
    return float(max(twice(*tri) for tri in itertools.combinations(z,3)))


def admission(lidar,raw,t):
    # No motion inferred from repeated positions; no classifier sees this data.
    # Missing independent reference removes *verification*, not the prediction.
    meta=dict(sensor_age='NOT_IDENTIFIABLE',failed=[])
    bad=meta['failed']
    if raw is None:
        bad.append('leica_absent')
        return False,None,meta
    require(lidar.shape==(40,2) and raw.shape==(40,3) and t.shape==(40,),'reference shape')
    for label,values in (('lidar',lidar),('leica',raw)):
        if not np.isfinite(values).all() or (values==0).all(axis=1).any():
            bad.append(label+'_nonfinite_or_zero')
    if bad:
        return False,None,meta
    leica=raw[:,:2]
    for label,values in [('lidar',lidar),('leica',leica)]:
        a=area2(values[:6])
        meta[label+'_first6_max_area2_m2']=a
        if a<.01:
            bad.append(label+'_degenerate')
        for block,s,c,e in [('registration',slice(0,8),6,.5),('query',slice(8,40),24,1.)]:
            m=spread(values[s],t[s],c,e)
            meta[label+'_'+block]=m
            if not m['support']:
                bad.append(label+'_'+block+'_motion')
    stale=(np.diff(leica,axis=0)==0).all(axis=1)&(np.linalg.norm(np.diff(lidar,axis=0),axis=1)>.25)
    meta['repeat_discordance']=int(stale.sum())
    if stale.any():
        bad.append('repeat_discordance')
    # A registration-only isometry never reaches the blind producer.
    x,y=lidar[:6],leica[:6]
    residual=np.linalg.norm(x-y,axis=1)
    meta['native_first6_max_m']=float(residual.max())
    if residual.max()<=.25:
        xy=lidar
        meta['frame']='native'
    else:
        u,w,v=np.linalg.svd((x-x.mean(axis=0)).T@(y-y.mean(axis=0)))
        if w[-1]<=1e-8:
            bad.append('rank')
            return False,None,meta
        xy=(lidar-x.mean(axis=0))@u@v+y.mean(axis=0)
        meta['frame']='isometry_on_first_six'
        meta['reflection']=bool(np.linalg.det(u@v)<0)
    diff=np.linalg.norm(xy-leica,axis=1)
    meta['max_displacement_vector_mismatch_m']=float(np.linalg.norm(np.diff(xy-leica,axis=0),axis=1).max())
    for block,s,m in [('first6',slice(0,6),.25),('next2',slice(6,8),.35),('test',slice(8,40),.35)]:
        meta[block+'_max_m']=float(diff[s].max())
        meta[block+'_over']=int(sum(diff[s]>m))
        if diff[s].max()>m:
            bad.append(block+'_mismatch')
    for k,z in [('lidar',xy),('leica',leica)]:
        r=np.hypot(*z.T)
        if r.min()<=0:
            bad.append(k+'_nonpositive_radius')
        if (r[8::2]==r[9::2]).any():
            bad.append(k+'_pair_tie')
    return not bad,(xy,leica),meta


def target(xy,t):
    x,y=xy[8:].T
    return tasks((np.rad2deg(np.arctan2(-y,-x)),np.hypot(x,y),np.abs(y),t[8:]))


def bench(seal,roster,normal,minus,power,truth,t,decision):
    a,near,gaps,y=truth
    metrics=score(normal,truth)
    wide=int((gaps>=1).sum())
    out=dict(range_wide_eligible=wide,true_exact_range_ties=int((gaps==0).sum()),
        true_extremum_ties=int(((y==y.max(axis=1)[:,None]).sum(axis=1)>1).sum()),
        bearings_outside_grid=int((np.abs(a)>89).sum()),main=metrics,no_calibration=score(minus,truth),
        no_chart=registration_pair(seal,normal,truth),
        constant_broadside_mae_deg=float(np.mean(abs(a))),
        best_constant_oracle_mae_deg=float(np.mean(abs(a-np.median(a)))),
        nuisance=baselines(truth,t[8:],power),
        wrong_alignment=substitutions(seal,roster,truth))
    mirrored=ask(roster,tuple((-angle,r) for angle,r in seal))
    require(np.array_equal(mirrored[0],-normal[0]) and
            np.array_equal(mirrored[1],normal[1]) and
            np.array_equal(mirrored[2],normal[2]),'reflected rankings')
    out['no_chart']['registered_reversal_preserves_both_ranks']=True
    if decision:
        out['criteria']=dict(bearing=metrics['mae_deg']<=15,
            distance=wide>=6 and 4*metrics['range_wide']>=3*wide,
            lateral=metrics['lateral_exact']>=3 and metrics['lateral_075']>=6)
    return out


def heldout(x,y):
    a,l,dl,yl=x
    b,k,dk,yk=y
    return dict(bearing_mae_deg=float(np.mean(abs(a-b))),
        nearer_disagreements=int((l!=k).sum()),
        wide_mask_disagreements=int(((dl>=1)!=(dk>=1)).sum()),
        extremum_disagreements=int((np.argmax(yl,axis=1)!=np.argmax(yk,axis=1)).sum()))


def run(base):
    report=dict(session='dichasus-0157',acquisition_parents=1,queries=56,
        primary_scores=None,status='NO_GO_REFERENCE')
    read_inputs(base)
    rows,t,clock=temporal(ROWS,[extract(base,i,'clock') for i in ROWS])
    report['record_clock']=clock
    if not clock['clock_supported']:
        return round_report(report)
    roster,seal,control,power=blind(base,rows[8:])
    normal=ask(roster,seal)
    minus=ask(roster,control)
    v=np.asarray([power[roster.index(i)] for i in range(32)])
    report.update(canonical_main_sha256=normal[3],canonical_uncalibrated_sha256=minus[3])
    # No calls to reference parser until BOTH full answer tables are available.
    lidar,raw,t2=map(np.array,zip(*(extract(base,i,'ref') for i in rows)))
    require(np.array_equal(t,t2),'row/clock mismatch')
    ok,coords,meta=admission(lidar,raw,t)
    report['dual_support']=meta
    withheld,_,audit=admission(lidar,None,t)
    repeated=ask(roster,seal)
    require(not withheld and audit['failed']==['leica_absent'] and
            repeated[3]==normal[3] and
            all(np.array_equal(x,y) for x,y in zip(repeated[:3],normal[:3])),'loss control')
    report['withhold_leica']=dict(dual_eligible=withheld,same_answer_table=True)
    def complete_mask(truth):
        a,n,d,y=truth
        alpha,pair,slot,tag=normal
        return np.all((abs(alpha-a)<=15).reshape(8,4),axis=1) & (
            np.all((pair==n).reshape(8,2),axis=1)) & (
            y.max(axis=1)==y[np.arange(8),slot])
    def both(pair,decision):
        x,y=(target(z,t) for z in pair)
        return dict(lidar=bench(seal,roster,normal,minus,v,x,t,decision),
                    leica=bench(seal,roster,normal,minus,v,y,t,decision),
                    joint_complete_quartets=int((complete_mask(x)&complete_mask(y)).sum()),
                    disagreement=heldout(x,y))
    if ok:
        table=both(coords,True)
        report['primary_scores']=table
        passed=all(all(table[k]['criteria'].values()) for k in ('lidar','leica'))
        report['status']='GO_RECORD_LEVEL_DUAL_REFERENCE_ONLY' if passed else 'NO_GO_PILOT'
    elif all(np.isfinite(z).all() and np.min(np.hypot(*z[8:].T))>0
             for z in (lidar,raw[:,:2])):
        report['native_diagnostics_only']=both((lidar,raw[:,:2]),False)
    return round_report(report)


if __name__=='__main__':
    print(json.dumps(run(Path(sys.argv[1]).resolve(strict=True)),allow_nan=False,
                     indent=2,sort_keys=True))

