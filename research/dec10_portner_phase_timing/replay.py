"""Fixed single-condition phase and timing audit; no recorded sample output."""
import hashlib
import io
import json
from pathlib import Path
import sys
import zipfile

import pyarrow.parquet as pq
import numpy as np

ARCHIVE = "9e36612b6769ade7d96349ad0a4b42d18eac25fb018e03c769e4fdca2e8d42aa"
PROTOCOL = "b4548910bd1daf9caf861b13c3a06d420b1fc39ab8c87aba1508d509e7f6ec9d"
OLD = "idx_16_run_warmup"
NEW = "idx_16_run_run"
A, B, X = "iwl5300", "ax210", "x310"
TRIPLES = {"touched":(-16,-15,-14), "untouched_left":(-19,-18,-17),
           "untouched_right":(-15,-14,-13)}
PHASE_CUT = np.pi/4
DISCREPANCY_CUT = np.pi/8

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

def verify_protocol():
    p = Path(__file__).with_name("PROTOCOL.md")
    assert digest(p.read_bytes()) == PROTOCOL

def render(data):
    print(json.dumps(data, sort_keys=True, indent=2, allow_nan=False))

def load(path):
    b = path.read_bytes()
    assert digest(b) == ARCHIVE
    z = zipfile.ZipFile(io.BytesIO(b))
    def read(n, cols):
        return pq.read_table(io.BytesIO(z.read("methodology/"+n+".parquet")), columns=cols).to_pandas()
    m = read("meta", ["meta_id", "collection_name", "schedule_name", "receiver_name", "filter_frame",
                      "antenna_idxs", "stream_idxs", "subcarrier_idxs","modified_idx","scale"])
    c = read("csi", ["meta_id", "sequence_number", "timestamp", "csi_phase"])
    d = c.merge(m,on="meta_id",validate="many_to_one")
    assert len(d) == 11880 and set(d.schedule_name) == {"idx_16_run"}
    assert set(d.modified_idx) == {-16} and set(d.scale) == {2}
    assert not d.duplicated(["collection_name","receiver_name","sequence_number"]).any()
    return d

def subset(d, stage, rx):
    if stage in ("fit","old_hold"):
        sel = (d.collection_name == OLD)
        sel &= (d.sequence_number < 250) if stage == "fit" else (d.sequence_number >= 250)
    else:
        assert stage == "run_hold"
        sel = (d.collection_name == NEW)
    out = d[sel & (d.receiver_name == rx)].sort_values("sequence_number")
    assert len(set(out.filter_frame)) == 1
    return out

def pack(d, phase):
    seq = d.sequence_number.to_numpy(dtype=np.int64)
    t = d.timestamp.to_numpy(dtype="datetime64[ns]").astype(np.int64)
    values = None
    if phase:
        assert d.antenna_idxs.map(lambda a: a[0]==0).all() and d.stream_idxs.map(lambda a: a[0]==0).all()
        cols = list(TRIPLES)
        values = {col: [] for col in cols}
        for tones, phs in zip(d.subcarrier_idxs,d.csi_phase,strict=True):
            tones = list(tones)
            for col,(a,b,c) in TRIPLES.items():
                j,k,l = (tones.index(x) for x in (a,b,c))
                v = phs[0][0]
                values[col].append(v[j]-2*v[k]+v[l])
        values = {col: np.exp(1j*np.array(xs,dtype=np.float64)) for col,xs in values.items()}
        assert len(values["touched"]) == len(seq)
        assert all(np.isfinite(x).all() for x in values.values())
    return seq,t,values

def checked_pair(d, stage, a, b, phase):
    x,y = (subset(d,stage,k) for k in (a,b))
    assert x.filter_frame.iloc[0] == y.filter_frame.iloc[0]
    return pack(x,phase),pack(y,phase)

def exact(p,q):
    seqs, li, ri = np.intersect1d(p[0],q[0],assume_unique=True,return_indices=True)
    assert len(seqs)
    return li,ri

def fit(d):
    entries = {}
    for k in (B,X):
        p,q=checked_pair(d,"fit",A,k,False)
        left,right=exact(p,q)
        offset=int(np.rint(np.median(q[1][right]-p[1][left])))
        period=int(np.rint(np.median(np.diff(p[1])/np.diff(p[0]))))
        assert period>0
        entries[k]={"offset_ns_added_to_left":offset,"anchor_period_ns":period,
                    "timing_cap_ns":period//4,"exact_calibration_keys":len(left)}
    centers={}
    for rx in (A,B):
        p=pack(subset(d,"fit",rx),True)
        mean = {k: np.mean(v) for k,v in p[2].items()}
        assert all(abs(x)>0 for x in mean.values())
        centers[rx]={k:{"calibration_count":len(p[0]),"concentration":float(abs(v)),
                        "angle_rad":float(np.angle(v))} for k,v in mean.items()}
    return {"archive_sha256":ARCHIVE,"protocol_sha256":PROTOCOL,
            "calibration":centers,"pair_offsets":entries}

def robust_q(v, quantile=0.99):
    return int(np.quantile(v,quantile,method="higher"))

def nearest(v,w):
    """One nearest index for each value; select timestamps without packet IDs."""
    order=np.argsort(w,kind="stable")
    assert len(set(w))==len(w)
    sorted_w=w[order]
    j=np.clip(np.searchsorted(sorted_w,v,side="left"),1,len(w)-1)
    return order[np.where(v-sorted_w[j-1]<=sorted_w[j]-v,j-1,j)]

def timepair(p,q,offset,cap):
    lp,rp=p[1]+offset,q[1]
    r=nearest(lp,rp)
    l=nearest(rp,lp)
    left=np.flatnonzero((l[r]==np.arange(len(lp))) & (np.abs(lp-rp[r])<=cap))
    return left,r[left]

def counts_for_same(p,q,left,right,timing_cap):
    eq=p[0][left]==q[0][right]
    return {"pairs":len(left),"same_sequence_keys":int(np.count_nonzero(eq)),
            "wrong_sequence_keys":int(np.count_nonzero(~eq)),"timing_cap_ns":timing_cap}

def time_audit(p,q,configuration):
    shift=configuration["offset_ns_added_to_left"]
    cap=configuration["timing_cap_ns"]
    x,y=exact(p,q)
    exact_residual=q[1][y]-p[1][x]
    p99=robust_q(np.abs(exact_residual-shift))
    ok=p99<=cap
    raw=timepair(p,q,0,cap)
    trained=timepair(p,q,shift,cap)
    return ({"exact_keys":len(x),
             "exact_raw_p99_abs_ns":robust_q(np.abs(exact_residual)),
             "exact_old_offset_p99_abs_ns":p99,"timing_cap_ns":cap,
             "exact_timing_gate_pass":bool(ok),
             "time_nearest_raw":counts_for_same(p,q,*raw,cap),
             "time_nearest_old_offset":counts_for_same(p,q,*trained,cap)},
             (x,y),trained)

def relative(v,centers):
    return {k:np.angle(x*np.exp(-1j*centers[k]["angle_rad"])) for k,x in v.items()}

def feature_read(x):
    return {"observed":len(x),"alarm_abs_ge_pi_over_4":int(np.sum(np.abs(x)>=PHASE_CUT)),
            "positive_ge_pi_over_4":int(np.sum(x>=PHASE_CUT)),
            "negative_le_minus_pi_over_4":int(np.sum(x<=-PHASE_CUT)),
            "circular_mean_rad":float(np.angle(np.mean(np.exp(1j*x))))}

def pair_read(r,s,x,y):
    rep={}
    for k,xx in r.items():
        a,b=xx[x],s[k][y]
        p,q=np.abs(a)>=PHASE_CUT,np.abs(b)>=PHASE_CUT
        diff=np.abs(np.angle(np.exp(1j*(a-b))))
        rep[k]={"pairs":len(a),"agree_alarm":int(np.count_nonzero(p==q)),
                "both_alarm":int(np.count_nonzero(p&q)),
                "both_quiet":int(np.count_nonzero(~p&~q)),
                "abs_circular_gap_le_pi_over_8":int(np.count_nonzero(diff<=DISCREPANCY_CUT)),
                "abs_circular_gap_median_rad":float(np.median(diff))}
    return rep

def score(d,lock):
    assert lock["archive_sha256"]==ARCHIVE and lock["protocol_sha256"]==PROTOCOL
    out={}
    gates={}
    for stage in ("old_hold","run_hold"):
        part={}
        for k in (B,X):
            p,q=checked_pair(d,stage,A,k,k==B)
            res,correct,near=time_audit(p,q,lock["pair_offsets"][k])
            result={"timing":res}
            if k==B:
                l=relative(p[2],lock["calibration"][A])
                r=relative(q[2],lock["calibration"][B])
                result["individual_radio_features"]={rx:{k:feature_read(a) for k,a in z.items()}
                                                    for rx,z in ((A,l),(B,r))}
                result["qualified_exact_pair"]=(pair_read(l,r,*correct) if res["exact_timing_gate_pass"] else None)
                result["comparative_host_time_pair"]=(pair_read(l,r,*near)
                                                      if res["exact_timing_gate_pass"] and len(near[0]) else None)
            part[k]=result
        out[stage]=part
    for rx in (A,B):
        base=out["old_hold"][B]["individual_radio_features"][rx]
        treat=out["run_hold"][B]["individual_radio_features"][rx]
        def low(r):
            return 20*r["alarm_abs_ge_pi_over_4"]<=r["observed"]
        center=treat["touched"]
        gates[rx]={"held_old_each_low":all(low(r) for r in base.values()),
                   "run_touched_high":10*center["alarm_abs_ge_pi_over_4"] >= 9*center["observed"],
                   "run_untouched_both_low":all(low(r) for k,r in treat.items() if k!="touched")}
    pair=out["run_hold"][B]["qualified_exact_pair"]
    gates["exact"]={"held_old_timing":out["old_hold"][B]["timing"]["exact_timing_gate_pass"],
                    "run_timing":pair is not None,
                    "run_touched_decision_agreement":pair is not None and
                        10*pair["touched"]["agree_alarm"]>=9*pair["touched"]["pairs"],
                    "run_touched_numeric_agreement":pair is not None and
                        10*pair["touched"]["abs_circular_gap_le_pi_over_8"]>=9*pair["touched"]["pairs"]}
    return {"verdict":"LOCAL_RELATIVE_PASS" if all(all(v.values()) for v in gates.values()) else "NO_GO",
            "gates_by_radio_and_exact_alignment":gates,"holdouts":out,"subset_scope":"one_wired_deployment",
            "phase_change_cut_rad":PHASE_CUT,"raw_gap_cut_rad":DISCREPANCY_CUT,
            "native_gate_tested":False}

if __name__=="__main__":
    verify_protocol()
    d=load(Path(sys.argv[2]))
    if sys.argv[1]=="fit":
        render(fit(d))
    else:
        assert sys.argv[1]=="score"
        p=Path(sys.argv[3])
        result=score(d,json.loads(p.read_text()))
        result["fit_lock_sha256"]=digest(p.read_bytes())
        render(result)
