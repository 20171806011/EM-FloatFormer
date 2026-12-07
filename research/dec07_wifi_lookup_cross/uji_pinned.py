#!/usr/bin/env python3
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
import csv, hashlib, io, json, sys
import numpy as np

EXPECTED="893512b82dfd7a7c345d84195b1c8019fbca0fa0d7820ce491ce5aa45ec3782f"
ARMS=("mask","absolute","offset","permuted_offset",
      "absolute_plus15","absolute_minus15","offset_plus15","offset_minus15")

def load(z, part):
    p=f"UJIndoorLoc/{part}Data.csv"
    with z.open(p) as f:
        lines=csv.reader(io.TextIOWrapper(f,newline=""))
        head=next(lines)
        idx=[head.index(k) for k in ("BUILDINGID","FLOOR","PHONEID")]
        assert head[:520] == [f"WAP{i:03d}" for i in range(1,521)]
        rows=list(lines)
    x=np.array([r[:520] for r in rows], dtype=np.int16)
    tags=np.array([[r[i] for i in idx] for r in rows], dtype=np.int32)
    assert np.all((x==100)|((x>=-104)&(x<=0)))
    return x,tags

def cache(x,k):
    order=np.argsort(np.where(x!=100,-x,300),axis=1,kind="stable")[:,:k]
    out=np.full(x.shape,100,dtype=np.int16)
    np.put_along_axis(out,order,np.take_along_axis(x,order,axis=1),axis=1)
    return out

def readouts(ref, queries):
    seen=(ref!=100)
    n=seen.sum(axis=1)
    out=np.full((len(queries),len(ARMS)),-1,dtype=np.int32)
    perm=np.random.default_rng(20261207)
    for i,q in enumerate(queries):
        keys=np.flatnonzero(q!=100)
        overlap=seen[:,keys].sum(axis=1)
        shared=overlap>0
        if not shared.any(): continue
        distance=1.-overlap/(n+len(keys)-overlap)
        distance[~shared]=np.inf
        short=np.argsort(distance,kind="stable")[:min(512,shared.sum())]
        d=distance[short]
        out[i,0]=short[0]
        vals=ref[np.ix_(short,keys)]
        ok=vals!=100
        den=overlap[short]
        correct=q[keys]
        shuffled=perm.permutation(correct)
        def calc(v,adjust):
            z=(v-vals).astype(np.float64)
            if adjust:
                tmp=np.where(ok,z,np.inf)
                s=np.sort(tmp,axis=1)
                row=np.arange(len(short))
                median=(s[row,(den-1)//2]+s[row,den//2])/2.
                z-=np.where(den>=3,median,0.)[:,None]
            err=np.sum(np.where(ok,np.abs(z),0),axis=1)/den
            return short[np.argmin(d+0.25*np.minimum(err,30.)/30.)]
        for j,(v,correct_offset) in enumerate(((correct,False),(correct,True),
            (shuffled,True),(correct+15,False),(correct-15,False),
            (correct+15,True),(correct-15,True)),1):
            out[i,j]=calc(v,correct_offset)
    return out

def report(tr,te,out):
    IS_UNSEEN=~np.isin(te[:,2],np.unique(tr[:,2]))
    cohorts={"unseen":IS_UNSEEN,"seen":~IS_UNSEEN,"all":np.ones(len(te),dtype=bool)}
    cohorts |= {f"phone_{i}":te[:,2]==i for i in sorted(set(te[:,2]))}
    all_stats={}
    seen=out>=0
    pred=tr[np.maximum(out,0),:2]
    building=(pred[:,:,0]==te[:,0,None])&seen
    joint=(pred==te[:,None,:2]).all(axis=2)&seen
    for cohort,idx in cohorts.items():
        row={"n":int(idx.sum())}
        for j,k in enumerate(ARMS):
            base=joint[idx,0]
            now=joint[idx,j]
            row[k]={"joint":int(now.sum()),"building":int(building[idx,j].sum()),
                    "answered":int(seen[idx,j].sum()),"different_ref_vs_mask":
                    int((out[idx,j]!=out[idx,0]).sum()),"gained_vs_mask":int((now&~base).sum()),
                    "lost_vs_mask":int((~now&base).sum())}
        row["offset_shift_ref_changes"]=[int((out[idx,2]!=out[idx,j]).sum()) for j in (6,7)]
        row["offset_fallback_changed_under_shift"]=[
            int(((out[idx,2]!=out[idx,j]) & (out[idx,2]>=0)).sum()) for j in (6,7)]
        all_stats[cohort]=row
    return all_stats

if __name__=="__main__":
    archive=Path(sys.argv[1])
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==EXPECTED
    with ZipFile(archive) as z:
        train,tr=load(z,"training")
        test,te=load(z,"validation")
    sizes=(8,16)
    stats={str(k):report(tr,te,readouts(cache(train,k),cache(test,k))) for k in sizes}
    print(json.dumps(stats,indent=2))
