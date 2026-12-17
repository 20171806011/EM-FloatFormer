"""External WiAR pilot; protocol in PROTOCOL.md."""
import argparse, hashlib, json, re, sys
from collections import Counter
from pathlib import Path
import numpy as np

from rarread import members
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dec05_paired_evidence_updates"))
from audit import records, ANCHOR, ORDER, table

HASHES = {
    "D": "c6f92d1e49910c54c2804775255f8e8a9f46b1b612f05a9a57aba9486fe881f6",
    "E": "cabc413a7a9c856a8fc401718794a35193bed41b94564876d44ebad283c9a2eb",
}
LAGS = (1,4,16)
KEEP = np.delete(np.arange(30), ANCHOR)
PANELS = np.stack([np.roll(ORDER, -i)[:6] for i in range(29)])

def trials(path, group):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == HASHES[group]
    seen = set()
    for name, raw in members(path):
        a, j = map(int,re.search(r"a(\d+)_(\d+)",Path(name).name).groups())
        if a not in range(12,17):
            continue
        assert (a,j) not in seen
        seen.add((a,j))
        frames = list(records(raw))
        assert len(frames) >= 17 and all(t == 1 for _,t,_ in frames)
        yield (a,j), np.abs(np.stack([v for _,_,v in frames]))
    assert seen == {(a,j) for a in range(12,17) for j in range(1,21)}

def opportunities(amp):
    for i in range(0,len(amp)-16,32):
        yield i, amp[i], amp[i+np.array(LAGS)]

def cls(x,t):
    return np.searchsorted(t,x,side="right")

def run(dpath,epath):
    errors = {l:[] for l in LAGS}
    ddrop=edrop=0
    for _,amp in trials(dpath,"D"):
        maxima= {l:[] for l in LAGS}
        for _,old,futures in opportunities(amp):
            if not old[ANCHOR]:
                ddrop+=1; continue
            for lag,f in zip(LAGS,futures):
                maxima[lag].append(abs(f[ANCHOR]/old[ANCHOR]-1))
        for lag in LAGS:
            assert maxima[lag]
            errors[lag].append(max(maxima[lag]))
    radii = {lag: {"0":0.0, **{str(p):float(np.quantile(errors[lag],p/100,method="higher")) for p in (50,80,95)}, "all":None} for lag in LAGS}
    evaluation={l:Counter() for l in LAGS}
    certs={l:{k:Counter() for k in radii[l]} for l in LAGS}
    witness={}
    for (a,j),amp in trials(epath,"E"):
        has_miss = {l:Counter() for l in LAGS}
        eligible = 0
        for ref,old,futures in opportunities(amp):
            if not old[ANCHOR]:
                edrop+=1; continue
            eligible += 1
            thresholds=np.quantile(old[KEEP],[1/3,2/3],method="linear")
            base=cls(old,thresholds)
            for lag,f in zip(LAGS,futures):
                gain=f[ANCHOR]/old[ANCHOR]
                out,truth=cls(old*gain,thresholds),cls(f,thresholds)
                bo,uo=base[KEEP]==truth[KEEP],out[KEEP]==truth[KEEP]
                sy=np.sort(truth[PANELS],axis=1)
                bp=(np.sort(base[PANELS],axis=1)==sy).all(axis=1)
                up=(np.sort(out[PANELS],axis=1)==sy).all(axis=1)
                changed=(out[PANELS]!=base[PANELS]).any(axis=1)
                evaluation[lag].update(opportunities=1)
                evaluation[lag].update({"bin_"+k:v for k,v in table(bo,uo).items()})
                evaluation[lag].update({"panel_"+k:v for k,v in table(bp,up).items()})
                mixed = bp & ~up & ((out[PANELS]==truth[PANELS]).sum(1)>(base[PANELS]==truth[PANELS]).sum(1))
                evaluation[lag].update(mixed=int(mixed.sum()))
                for key,r in radii[lag].items():
                    lo,hi=(0,np.inf) if r is None else (max(0,1-r),1+r)
                    xmin=cls(old*lo,thresholds)
                    top=old.copy()
                    if not np.isinf(hi):
                        top*=hi
                    else:
                        top[old>0]=np.inf
                    xmax=cls(top,thresholds)
                    certified=(xmin[PANELS]==xmax[PANELS]).all(axis=1)
                    miss=not lo<=gain<=hi
                    false=certified & changed
                    assert not np.any(false) or miss
                    certs[lag][key].update(opportunity_misses=int(miss),panels=int(certified.sum()),false_panels=int(false.sum()))
                    has_miss[lag][key] |= int(miss)
                    if key=="95" and np.any(false) and lag not in witness:
                        p=int(np.flatnonzero(false)[0])
                        witness[lag]=dict(activity=a,trial=j,reference_index=ref,panel=p,gain_magnitude=float(gain),old=base[PANELS[p]].tolist(),updated=out[PANELS[p]].tolist(),truth=truth[PANELS[p]].tolist())
        assert eligible>0
        for lag in LAGS:
            for key in radii[lag]:
                certs[lag][key]["trials_with_miss"]+=has_miss[lag][key]
    return dict(archive_sha256=HASHES,trials_per_archive=100,excluded_zero_anchors={"D":ddrop,"E":edrop},
       radii=radii,transitions=evaluation,certificates=certs,transfer_false_certificate=witness)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("D");p.add_argument("E")
    args=p.parse_args()
    print(json.dumps(run(args.D,args.E),indent=2,sort_keys=True,allow_nan=False))
