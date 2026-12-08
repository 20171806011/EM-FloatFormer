"""Scan without optical timestamps; use them for scoring and train-fold choice."""
import csv
import json
import sys
from datetime import datetime
from pathlib import Path
import numpy as np
from parent_wav import wav

STEP=125000
PREFIX=30_000_000
TAU=np.arange(6.,60.25,.5)
BUDGETS=(12,24,48,96,192,384)
METHODS=("humain","strongest","two_station","shifted_coincidence")

def spectra(x,pps,rate,bc,times):
    pos=np.rint(np.interp(times,pps[:,1],pps[:,0])).astype(int)
    w=round(rate*.25)
    ix=pos[:,None]+np.arange(w)-w//2
    assert ix.min()>=0 and ix.max()<len(x)
    f=np.fft.rfftfreq(4096,1/rate)
    mask=(abs(f-bc)>=8)&(abs(f-bc)<=100)
    taper=np.hanning(w)
    return np.concatenate([abs(np.fft.rfft(x[ii]*taper,n=4096,axis=1)[:,mask])**2
                           for ii in np.array_split(ix,(len(ix)+255)//256)])

def digests(root,m):
    e=m["event"]
    full={}
    for s,z in m["sources"].items():
        x,pps,rate,bc,digest=wav(root/"data"/f"{e}_{s}.wav")
        assert z["sha256"]==digest
        full[s]=(x,pps,rate,bc)
    return full

def scan(full):
    # Center the grid at an absolute time shared by all files, not near a label.
    begin=max(int(a[1][0,1]) for a in full.values())
    end=min(int(a[1][-1,1]) for a in full.values())
    t=np.arange((begin//STEP+2)*STEP,end-STEP,STEP,dtype=np.int64)
    base=t<=t[0]+PREFIX
    test=t>=t[0]+PREFIX+2*STEP
    rows=[]
    for s,a in full.items():
        power=spectra(*a,t)
        rel=power[test]/np.maximum(np.median(power[base],axis=0),1)
        db=10*np.log10(np.maximum(1e-12,np.partition(rel,-4,axis=1)[:,-4:].mean(axis=1)))
        rows.append(db)
    x=np.asarray(rows)
    trail=np.lib.stride_tricks.sliding_window_view(
        np.pad(x,((0,0),(3,0)),constant_values=-np.inf),4,axis=1).max(2)
    assert len(full)>=3
    out={"humain":trail[list(full).index("BEHUMA_SYS001")],"strongest":trail.max(0),
         "two_station":np.partition(trail,-2,axis=0)[-2]}
    # Secondary misalignment control: keep Humain as-is and cyclically
    # offset the other station score streams by fixed multiples of 8 s.
    ci=np.stack([np.roll(v,0 if s=="BEHUMA_SYS001" else 64*(k+1))
                 for k,(s,v) in enumerate(zip(full,trail))])
    out["shifted_coincidence"]=np.partition(ci,-2,axis=0)[-2]
    return t[test],out

def matching(pick,t,ref):
    ds=(t[pick]-ref)/1e6
    near=ds[abs(ds)<=2]
    far=abs(ds)>4
    return dict(hit=int(len(near)>0),off=int(far.sum()),border=int(np.sum((abs(ds)>2)&~far)),
                triggers=len(ds),nearest_s=float(near[np.argmin(abs(near))]) if len(near) else None)

def trigger(x,a):
    hit=np.flatnonzero(x>=a)
    used=[]
    for p in hit:
        if not used or p-used[-1]>=16:
            used.append(p)
    return used

def run(root):
    raw=json.loads((root/"results.json").read_text())
    with (root/"events.csv").open() as f:
        times={r["event"]:int(datetime.fromisoformat(r["utc"]+"+00:00").timestamp()*1e6)
               for r in csv.DictReader(f)}
    blocks=[]
    for m in raw:
        e=m["event"]; ts,out=scan(digests(root,m)); r=times[e]
        assert ts[0]<r-4e6 and ts[-1]>r+4e6
        off_seconds=int((abs(ts-r)>4e6).sum())*STEP/1e6
        arm={n:[matching(trigger(x,h),ts,r) for h in TAU] for n,x in out.items()}
        blocks.append(dict(event=e,stations=len(m["sources"]),off_seconds=off_seconds,
                           peak_near_db={n:float(x[abs(ts-r)<=2e6].max()) for n,x in out.items()},
                           arm=arm))
    counts={}
    for b in BUDGETS:
        counts[b]={}
        for n in METHODS:
            folds=[]
            for k,a in enumerate(blocks):
                tr=[v for j,v in enumerate(blocks) if j!=k]
                train_h=sum(v["off_seconds"] for v in tr)/3600
                burden=np.array([sum(v["arm"][n][i]["off"] for v in tr)/train_h
                                 for i in range(len(TAU))])
                eligible=np.flatnonzero(burden<=b)
                assert len(eligible)
                i=int(eligible[0])
                folds.append(dict(event=a["event"],threshold=float(TAU[i]),train_per_h=float(burden[i]),
                                  **a["arm"][n][i]))
            exposure=sum(v["off_seconds"] for v in blocks)/3600
            counts[b][n]=dict(hits=sum(z["hit"] for z in folds),
                 off=sum(z["off"] for z in folds),off_per_h=sum(z["off"] for z in folds)/exposure,
                 border=sum(z["border"] for z in folds),folds=folds)
    return dict(exposure_hours=sum(v["off_seconds"] for v in blocks)/3600,
                results=counts,blocks=[{k:v for k,v in z.items() if k!="arm"} for z in blocks])
if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1])),separators=(",",":")))
