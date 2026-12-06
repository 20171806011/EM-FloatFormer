"""Date-held-out cross-receiver CSI analysis. No hardware transmission."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys
import zipfile
import numpy as np
import pyarrow.parquet as pq
from scipy.optimize import nnls

ARCHIVES = {
 "ax210_averaging":"c5ee94f6f81724490bab37f816283a06",
 "methodology":"46b876b59089dc44b6ce9a2bc0fc5eed"}
TRAIN = ("alternating_magnitude","magnitude_block")
SOURCE = ("iwl5300","x310")
TARGET = "ax210"
FAR = (-26,-25,24,25)
TEST = tuple(range(-18,-13))

def load(path,name):
    archive=path/f"{name}.zip"
    assert hashlib.md5(archive.read_bytes()).hexdigest()==ARCHIVES[name]
    with zipfile.ZipFile(archive) as z:
        with z.open(f"{name}/meta.parquet") as f:
            meta={r["meta_id"]:r for r in pq.read_table(f).to_pylist()}
        with z.open(f"{name}/csi.parquet") as f:
            rows=pq.read_table(f,columns=["meta_id","timestamp","sequence_number","csi_abs"]).to_pylist()
    out={}
    grouped=defaultdict(list)
    for row in rows:
        m=meta[row["meta_id"]]; dev=m["receiver_name"]; s=m["schedule_name"]
        if dev in (*SOURCE,TARGET) and (name=="methodology" or s in TRAIN):
            grouped[row["meta_id"]].append(row)
    for k,group in grouped.items():
        m=meta[k]
        key=(m["schedule_name"],m["collection_name"].endswith("_warmup"),m["receiver_name"])
        assert key not in out and m["channel"]==11 and m["bandwidth"]==20
        if name=="methodology":
            assert m["modified_idx"]==-16 and m["scale"]==2
        tones=tuple(m["subcarrier_idxs"])
        seq=np.array([r["sequence_number"] for r in group])
        time=np.array([r["timestamp"].value for r in group],dtype=np.int64)
        M=np.asarray([r["csi_abs"][0][0] for r in group],float)
        assert M.shape==(len(group),len(tones)) and len(tones)==len(set(tones))
        assert len(seq)==len(set(seq)) and np.all(np.diff(seq)>0)
        out[key]=(tones,seq,time,M)
    return out

def audit(a,b):
    common,ia,ib=np.intersect1d(a[1],b[1],return_indices=True)
    assert len(common)>=450
    gap=np.median(np.diff(a[2][ia])/np.diff(common))
    assert gap>0
    offsets=b[2][ib]-a[2][ia]
    q99=float(np.quantile(abs(offsets),.99))
    return dict(seq_overlap=len(common),median_abs_delta_us=round(float(np.median(abs(offsets)))/1e3,5),
                p99_abs_delta_us=round(q99/1e3,5),median_gap_us=round(float(gap)/1e3,5),
                same_frame_timing_pass=bool(q99<=gap/4)),ia,ib

def med(row,inds):
    tones,_,_,M=row
    z=M[inds]
    # Fail-closed instead of hiding zeros/NaNs by tweaking the normalize step.
    valid=(np.isfinite(z).all(1)&(z>0).all(1))
    if not valid.all():
        raise ValueError(f"{(~valid).sum()} invalid CSI amplitude rows")
    refs=z[:,[tones.index(k) for k in FAR]]
    return dict(zip(tones,np.median(z/np.exp(np.log(refs).mean(1))[:,None],axis=0)))

def response(table,s,source):
    shape={}
    stats={}
    modes={}
    for warm in (True,False):
        a,b=(table[s,warm,i] for i in (source,TARGET))
        k,ia,ib=audit(a,b)
        stats["warm" if warm else "run"]=k
        if source=="iwl5300" and not k["same_frame_timing_pass"]:
            raise ValueError(f"Exact-join arm rejected: {s}, {warm}, {k}")
        if not k["same_frame_timing_pass"]:
            ia,ib=np.arange(len(a[1])),np.arange(len(b[1]))
        modes[warm]=(med(a,ia),med(b,ib))
    for i in (0,1):
        shape[i]={k:modes[False][i][k]/v-1 for k,v in modes[True][i].items()}
    common=sorted(set(shape[0])&set(shape[1]))
    assert set(FAR).issubset(common) and set(TEST).issubset(common)
    return shape[0],shape[1],common,stats

def design(x,common):
    idx=[k for k in common if all(k+t in common for t in range(-2,3))]
    return idx,np.array([[x[k+t] for t in range(-2,3)] for k in idx])

def summary(path):
    tr=load(path,"ax210_averaging")
    te=load(path,"methodology")
    assert set(k[0] for k in te)=={"idx_16_run"}
    physical=np.asarray([float(k==-16) for k in TEST])
    report={}
    for src in SOURCE:
        mm=[]; yy=[]; joins={}
        for s in TRAIN:
            x,y,common,stats=response(tr,s,src)
            ii,m=design(x,common)
            mm.append(m); yy.append(np.array([y[k] for k in ii]))
            joins[s]=stats
        z=np.concatenate(mm); y=np.concatenate(yy)
        w=nnls(z,y)[0]
        scalar=float(np.dot(z[:,2],y)/np.dot(z[:,2],z[:,2]))
        x,y,common,stats=response(te,"idx_16_run",src)
        joins["held_out"]=stats
        X=np.array([[x[k+j] for j in range(-2,3)] for k in TEST])
        reference=np.array([y[k] for k in TEST])
        rmse=lambda a,b:round(float(np.sqrt(np.mean((a-b)**2))),8)
        desc=lambda a:dict(profile=np.round(a,8).tolist(),rmse_to_ax210=rmse(a,reference),
                            rmse_to_command=rmse(a,physical))
        report[src]=dict(common_tones=common,joins=joins,scalar=round(scalar,8),weights=np.round(w,8).tolist(),
            copy=desc(X[:,2]),scaled=desc(scalar*X[:,2]),five_tone=desc(X@w),ax210_observed=desc(reference))
    return dict(training=list(TRAIN),test="idx_16_run",tone_window=list(TEST),physical=physical.tolist(),
                archive_md5=ARCHIVES,arms=report)
if __name__=="__main__":
    print(json.dumps(summary(Path(sys.argv[1])),sort_keys=True,indent=2))
