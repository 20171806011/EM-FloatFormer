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
from subset import ROWS,SEED_ROWS,TEST_ROWS,filename,META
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


def blind(base):
    spec,offset=read_inputs(base)
    roster=list(range(32))
    secrets.SystemRandom().shuffle(roster)
    # Only strip CSI from test frames for numerical processing. Auxiliary data
    # are fixed metadata. No index, timestamps, raw examples or paths are sent.
    panel=np.asarray([extract(base,TEST_ROWS[i],'csi') for i in roster],dtype='<c16')
    wire=json.dumps([spec,offset]).encode()+b'\n'+panel.tobytes()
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


def reference(base):
    triplets=[extract(base,i,'ref') for i in ROWS]
    lidar,leica,t=map(np.array,zip(*triplets))
    require(np.isfinite(t).all() and np.all(np.diff(t)>0),'clock')
    ok=np.isfinite(leica).all(axis=1) & np.any(leica!=0,axis=1)
    mask=np.flatnonzero(ok[:8])
    report=dict(registration_valid=len(mask), test_valid=int(ok[8:].sum()),
                test_nonfinite=int((~np.isfinite(leica[8:]).all(axis=1)).sum()),
                test_all_zero=int((leica[8:]==0).all(axis=1).sum()),
                test_valid_distinct=len(np.unique(leica[8:][ok[8:]],axis=0)),
                lidar_all_finite=bool(np.isfinite(lidar).all()),
                test_time_span_s=round(float(t[-1]-t[8]),3),
                leica_test_present=''.join('1' if b else '0' for b in ok[8:]))
    if len(mask)<8 or not report['lidar_all_finite']:
        return None,report
    init=mask[:6]
    s=lidar[init]
    d=leica[init,:2]
    absolute=np.linalg.norm(s-d,axis=1)
    report['native_registration_max_m']=float(absolute.max())
    if absolute.max()<=.25:
        xy=lidar
        report['registration']='native'
    else:
        a=s-s.mean(axis=0)
        b=d-d.mean(axis=0)
        u,w,v=np.linalg.svd(a.T@b)
        if w[-1]<=1.e-8:
            return None,report
        xy=(lidar-s.mean(axis=0))@u@v+d.mean(axis=0)
        report['registration']='orthogonal+translation'
        report['reflection']=bool(np.linalg.det(u@v)<0)
    delta=np.linalg.norm(xy-leica[:,:2],axis=1)
    report['two_early_validation_m']=delta[mask[6:]].tolist()
    report['further_pair_discrepancy_m']=delta[8:][ok[8:]].tolist()
    if max(report['two_early_validation_m'])>.35:
        return None,report
    x,y=xy[8:].T
    radius=np.hypot(x,y)
    if np.min(radius)<=0:
        return None,report
    return (np.rad2deg(np.arctan2(-y,-x)),radius,np.abs(y),t[8:]),report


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


def run(base):
    roster,sealed,control,mean=blind(base)
    normal=ask(roster,sealed)
    minus=ask(roster,control)
    # The evaluator has now materialized every reply before parsing truth.
    report=dict(session='dichasus-0158',acquisition_parents=1,queries=56,
                canonical_main_sha256=normal[3],canonical_uncalibrated_sha256=minus[3])
    refs,meta=reference(base)
    report['instrument']=meta
    if refs is None:
        report['status']='NO_GO_REFERENCE'
        return round_report(report)
    truth=tasks(refs)
    a,near,gaps,y=truth
    metrics=score(normal,truth)
    wide=int((gaps>=1).sum())
    report.update(range_wide_eligible=wide,
                  true_exact_range_ties=int((gaps==0).sum()),
                  true_extremum_ties=int(((y==y.max(axis=1)[:,None]).sum(axis=1)>1).sum()),
                  bearings_outside_grid=int((np.abs(a)>89).sum()),
                  main=metrics,no_calibration=score(minus,truth),
                  no_chart=registration_pair(sealed,normal,truth),
                  constant_broadside_mae_deg=float(np.mean(abs(a))),
                  best_constant_oracle_mae_deg=float(np.mean(abs(a-np.median(a)))),
                  nuisance=baselines(truth,refs[3],np.asarray([mean[roster.index(i)] for i in range(32)])),
                  wrong_alignment=substitutions(sealed,roster,truth))
    rules=dict(bearing=metrics['mae_deg']<=15,
               distance=wide>=6 and 4*metrics['range_wide']>=3*wide,
               lateral=metrics['lateral_exact']>=3 and metrics['lateral_075']>=6)
    report['rules']=rules
    report['status']='GO_ONE_SESSION_PILOT_ONLY' if all(rules.values()) else 'NO_GO_PILOT'
    return round_report(report)


if __name__=='__main__':
    print(json.dumps(run(Path(sys.argv[1]).resolve(strict=True)),allow_nan=False,
                     indent=2,sort_keys=True))
