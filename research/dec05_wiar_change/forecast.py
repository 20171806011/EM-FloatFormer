"""Hold out volunteer F for a trial-grouped change prediction benchmark."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import re
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "dec05_wiar_transfer"))
from transfer import cls, LAGS, KEEP, PANELS, ANCHOR, HASHES, records
from rarread import members

DIGESTS = dict(HASHES,F="97675071879f9381f6df85bd027eb66eb564f8511d2eef1da1591e4a516a8d3d")

def decode(path,group):
    assert sha256(Path(path).read_bytes()).hexdigest() == DIGESTS[group]
    selected = {}
    for name,raw in members(path):
        a,j = map(int,re.search(r"a(\d+)_(\d+)",Path(name).name).groups())
        if a not in range(12,17):
            continue
        frames = list(records(raw))
        assert all(nt==1 for _,nt,_ in frames)
        assert (a,j) not in selected
        selected[a,j] = np.abs(np.stack([v for _,_,v in frames]))
    assert set(selected) == {(a,j) for a in range(12,17) for j in range(1,11 if group=="F" else 21)}
    return [selected[k] for k in sorted(selected)]

def examples(path,group):
    count=Counter()
    result=[]
    for amp in decode(path,group):
        for i in range(32,len(amp)-16,32):
            old=amp[i]
            a=old[ANCHOR]
            if not a:
                count["excluded_anchors"]+=1
                continue
            prev=float(np.max(np.abs(amp[i-4:i,ANCHOR]/a-1)))
            count["opportunities"]+=1
            limits=np.quantile(old[KEEP],[1/3,2/3],method="linear")
            mag=old[PANELS]
            prior=cls(mag,limits)
            active=mag>0
            low=np.divide(np.r_[0.,limits][prior],mag,out=np.zeros_like(mag),where=active).max(axis=1)
            high=np.divide(np.r_[limits,np.inf][prior],mag,out=np.full_like(mag,np.inf),where=active).min(axis=1)
            assert ((low<=1)&(high>1)).all()
            old_ordered=np.sort(prior,axis=1)
            outcomes=[]
            for lag in LAGS:
                f=amp[i+lag]
                gain=f[ANCHOR]/a
                after=cls(mag*gain,limits)
                now=np.sort(after,axis=1)
                truth=np.sort(cls(f[PANELS],limits),axis=1)
                change=(now!=old_ordered).any(axis=1)
                oldright=(old_ordered==truth).all(axis=1)
                newright=(now==truth).all(axis=1)
                assert np.array_equal(change,(after!=prior).any(axis=1))
                outcomes.append((gain,change,~oldright&newright,oldright&~newright))
            result.append((prev,limits,mag,prior,low,high,outcomes))
    return result,count

def search_cutoffs(x,mag,prior,limits):
    """Find endpoints for evaluated IEEE floats, including ties."""
    counts=[]
    for direction in (-1,1):
        lo=np.zeros(len(mag),dtype=int)
        hi=np.full(len(mag),len(x),dtype=int)
        while np.any(lo<hi):
            mid=(lo+hi)//2
            grade=cls(mag*x[np.minimum(mid,len(x)-1),None],limits)
            before=((grade<prior).any(1) if direction<0 else ~(grade>prior).any(1))
            lo=np.where((lo<hi)&before,mid+1,lo)
            hi=np.where((lo<hi)&~before,mid,hi)
        counts.append(lo)
    return counts[0],counts[1]

def summarize(p,y,hurt,helped):
    def slice_stats(mask):
        return dict(panels=int(mask.sum()),actual_changes=int(y[mask].sum()),
                    helped=int(helped[mask].sum()),harmed=int(hurt[mask].sum()))
    order=np.argsort(p,kind="stable")
    return dict(brier=float(np.mean((p-y)**2)),mean_probability=float(p.mean()),
        calibration=[dict(bin=k,expected=float(p[mask].sum()),**slice_stats(mask))
            for k in range(10) if (mask:=np.minimum((10*p).astype(int),9)==k).any()],
        fixed_stable={str(t):slice_stats(p<=t) for t in (.10,.25)},
        ranked_stable={str(q):slice_stats(np.isin(np.arange(len(p)),order[:len(p)*q//100])) for q in (10,25,50)})

def run(paths):
    d,dc=examples(paths[0],"D")
    e,ec=examples(paths[1],"E")
    dev=d+e
    f,fc=examples(paths[2],"F")
    cuts=np.quantile([v[0] for v in dev],[.25,.5,.75],method="linear")
    buckets=np.searchsorted(cuts,[v[0] for v in dev],side="right")
    results={}
    for ix,l in enumerate(LAGS):
        rate=float(np.concatenate([v[-1][ix][1] for v in dev]).mean())
        gains=np.array([v[-1][ix][0] for v in dev]); allg=np.sort(gains)
        by_bucket={k:np.sort(gains[buckets==k]) for k in range(4)}
        pred=[[],[],[]]
        outcome=[]; helped=[]; harmed=[]
        direct_mismatches=0; calibration_count_mismatches=0
        for prev,limits,mag,prior,low,high,outcomes in f:
            g,y,hl,hr=outcomes[ix]
            outcome.extend(y); helped.extend(hl); harmed.extend(hr)
            direct_mismatches+=np.sum(y!=((g<low)|(g>=high)))
            pred[0].extend(np.full(len(mag),rate))
            bucket=np.searchsorted(cuts,prev,side="right")
            for pred_idx,arr in ((1,allg),(2,by_bucket[bucket])):
                if len(arr)==0:
                    arr=allg
                la,ua=search_cutoffs(arr,mag,prior,limits)
                assert ((la<=ua)&(ua<=len(arr))).all()
                count=la+len(arr)-ua
                raw=np.searchsorted(arr,low)+len(arr)-np.searchsorted(arr,high)
                calibration_count_mismatches+=np.sum(count!=raw)
                pred[pred_idx].extend(count/len(arr))
        y=np.asarray(outcome); hh=np.asarray(harmed); hp=np.asarray(helped)
        results[l]=dict(actual_change_rate=float(y.mean()),panels=len(y),helped=int(hp.sum()),
            harmed=int(hh.sum()),outcome_boundary_mismatches=int(direct_mismatches),
            calibration_boundary_mismatches=int(calibration_count_mismatches),
            predictors={k:summarize(np.asarray(p),y,hh,hp)
            for k,p in zip(("constant","two_boundaries","history_stratified"),pred)})
    return dict(archive_sha256=DIGESTS,roles={"D":"train","E":"train","F":"test"},
        counts={"D":dc,"E":ec,"F":fc},history_quartile_edges=cuts.tolist(),results=results)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archives",nargs=3)
    print(json.dumps(run(p.parse_args().archives),indent=2,sort_keys=True,allow_nan=False))
