"""Compare logger cadences, not hardware or cache policies."""
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import numpy as np
from fetch import paths, PIN

D="%m-%d-%Y %H:%M:%S.%f"
SEED=20261207
TRIALS=1024

def decode(i):
    detail=Path(f"data/{i}_mlperf_log_detail.txt").read_bytes()
    spl=Path(f"data/{i}_spl.txt").read_bytes()
    tags={}
    for line in detail.decode().splitlines():
        if line.startswith(":::MLLOG ") and any(f'"{k}"' in line for k in ("power_begin","power_end","result_validity")):
            row=json.loads(line[len(":::MLLOG "):])
            if row["key"] in ("power_begin","power_end","result_validity"):
                assert row["key"] not in tags
                tags[row["key"]]=row["value"]
    assert tags["result_validity"]=="VALID"
    start,end=(datetime.strptime(tags[k],D) for k in ("power_begin","power_end"))
    cur=[]
    for line in spl.decode().splitlines():
        if not line.startswith("Time,"):
            assert not line.strip()
            continue
        fields=line.split(",")
        assert fields[2]=="Watts"
        p=float(fields[3])
        assert p>0
        if all(ch in fields for ch in ("Ch1","Ch2","Ch3")):
            ch_w=[]
            for s in ("Ch1","Ch2","Ch3"):
                j=fields.index(s)
                assert fields[j+1]=="Watts"
                ch_w.append(float(fields[j+2]))
            assert abs(sum(ch_w)-p)<1e-5
        cur.append(((datetime.strptime(fields[1],D)-start).total_seconds(),p))
    frac=start.microsecond*1e-6
    first=0 if frac==0 else 1-frac
    count=int(np.floor((end-start).total_seconds()-first+1e-8))
    tx=np.array(cur)
    t,p=tx.T
    dt=np.diff(t)
    assert np.all(dt>0)
    grid=first+np.arange(count+1,dtype=float)
    assert t[0]<=grid[0]<grid[-1]<=t[-1]
    prefix=np.r_[0,np.cumsum(dt*(p[:-1]+p[1:])/2)]
    j=np.searchsorted(t,grid,side="right")-1
    j=np.minimum(j,len(t)-2)
    tau=grid-t[j]
    slope=np.diff(p)/dt
    energy=prefix[j]+tau*(p[j]+tau*slope[j]/2)
    return np.diff(energy),dict(source_sha256=sha256(spl).hexdigest(),
        detail_sha256=sha256(detail).hexdigest(),seconds=count,samples=len(p),
        logging_interval_median_s=round(float(np.median(dt)),6),
        logging_gap_max_s=round(float(np.max(dt)),6))

def q95(values):
    return float(np.quantile(values, .95))

def report():
    rng=np.random.default_rng(SEED)
    sources=[]
    data=[]
    for i,path in enumerate(paths()):
        one,md=decode(i)
        data.append(one)
        sources.append(dict(path=path,**md,mean_meter_w=round(float(one.mean()),4)))
    unique={}
    for a,md in zip(data,sources):
        key=(md["source_sha256"],md["detail_sha256"])
        if key in unique:
            md["identical_to"]=unique[key][0]
        else:
            unique[key]=(md["path"],a)
    rows=[]
    for w in (20,600):
        for h in (2,5,10):
            fixed=[]; jitter=[]; rm=[]; flips=0; pairs=0; breakdown=[]
            max_shape_fidelity=0.
            for path,a in unique.values():
                frac=a[:len(a)//w*w].reshape(-1,w//h,h)
                if not len(frac):
                    continue
                measured=frac.sum(axis=(1,2))
                candidate=frac.sum(axis=1)*h
                max_shape_fidelity=max(max_shape_fidelity,float(abs(candidate.mean(axis=1)-measured).max()))
                errs=abs(candidate/measured[:,None]-1)
                sse=frac.var(axis=2).sum(axis=1)
                rms=h*np.sqrt(sse)/measured
                replace_count=(.973*candidate[:,:,None]>=candidate[:,None,:]).sum()
                flips+=int(replace_count); pairs+=candidate.shape[0]*h*h
                fixed.extend(errs.ravel())
                rm.extend(rms)
                replay_errors=[]
                for block,e in zip(frac,measured):
                    ix=rng.integers(h,size=(TRIALS,len(block)))
                    estimates=h*block[np.arange(len(block))[None,:],ix].sum(axis=1)
                    replay_errors.extend(abs(estimates/e-1))
                jitter.extend(replay_errors)
                breakdown.append(dict(path=path, windows=len(measured),
                    fixed_abs_p95_percent=round(100*q95(errs.ravel()),6),
                    fixed_abs_max_percent=round(100*float(errs.max()),6),
                    jitter_abs_p95_percent=round(100*q95(replay_errors),6),
                    counterfactual_reversals_or_ties=int(replace_count)))
            assert max_shape_fidelity<1e-7
            rows.append(dict(window_s=w,cadence_s=h,windows=len(rm),
                fixed_abs_p95_percent=round(100*q95(fixed),6),
                fixed_abs_max_percent=round(100*max(fixed),6),
                jitter_abs_p95_percent=round(100*q95(jitter),6),
                jitter_mean_conditional_rms_percent=round(100*float(np.mean(rm)),6),
                counterfactual_phase_pair_reversals_or_ties=flips,
                counterfactual_phase_pairs=pairs,runs=breakdown))
    return dict(source_commit=PIN, rng_seed=SEED, jitter_draws_per_window=TRIALS,
            sources=sources,replays=rows)

if __name__=="__main__":
    print(json.dumps(report(),indent=2))
