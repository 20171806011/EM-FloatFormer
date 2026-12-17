"""Date-held-out cross-receiver CSI analysis. No hardware transmission."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys
import zipfile
import numpy as np
import pyarrow.parquet as pq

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

