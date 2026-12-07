"""Replay aging of a frequency reference; score only held-out beacon peaks."""
from collections import defaultdict
from pathlib import Path
import json
import sys
import numpy as np
from parent_wav import wav

AGES=(5,30,60,120)
TARGETS=tuple(range(130,271,5))
CALIBRATION_MINUS_BEACON_HZ=500.
METHODS=("nominal","old_calibrator","old_beacon","fresh_calibrator","fresh_plus_old_bias")

def tone(power, freq, nominal):
    band=np.flatnonzero(abs(freq-nominal)<=60)
    i=band[power[band].argmax()]
    med=max(float(np.median(power[band])),1e-24)
    if i<=band[0] or i>=band[-1] or power[i]<100*med:
        return None
    l,c,r=np.log(np.maximum(power[i-1:i+2],1e-24))
    curv=l-2*c+r
    if curv >= 0:
        return None
    return float(freq[i]+.5*(l-r)/curv*(freq[1]-freq[0])-nominal)

def extract(x,pps,bc,nominal_rate=None):
    epoch=pps[0,1]
    pieces={}
    for t in range(0,276,5):
        ti=epoch+t*1_000_000
        endpoints=[ti,ti+5_000_000]
        assert pps[0,1]<=endpoints[0]<=endpoints[1]<=pps[-1,1]
        bounds=np.interp(endpoints,pps[:,1],pps[:,0])
        i,j=np.rint(bounds).astype(int)
        local_rate=(bounds[1]-bounds[0])/5. if nominal_rate is None else nominal_rate
        s=x[i:j]*np.hanning(j-i)
        n=1<<(4*len(s)-1).bit_length()
        f=np.fft.rfftfreq(n,1/local_rate)
        p=abs(np.fft.rfft(s,n=n))**2
        pieces[t]=(tone(p,f,bc),tone(p,f,bc+CALIBRATION_MINUS_BEACON_HZ))
    return pieces

def group_stats(files):
    out={}
    for lag in AGES:
        per=[a[lag] for a in files if len(a[lag])]
        if not per:
            continue
        e=np.concatenate(per,axis=0)
        out[lag]=dict(n=len(e),files=len(per),by_method={name:dict(
            median_hz=round(float(np.median(e[:,j])),6),
            mean_hz=round(float(np.mean(e[:,j])),6),
            p95_hz=round(float(np.quantile(e[:,j],.95)),6),
            per_wav_mean_hz=round(float(np.mean([z[:,j].mean() for z in per])),6),
            within_1_hz=int((e[:,j]<=1).sum()))
            for j,name in enumerate(METHODS)})
    return out

def replay(root, nominal_axis=False):
    parent=json.loads((root/"results.json").read_text())
    groups=defaultdict(list)
    meta=[]
    for event in parent:
        for station,m in event["sources"].items():
            x,pps,rate,bc,digest=wav(root/"data"/f'{event["event"]}_{station}.wav')
            assert m["sha256"]==digest
            a=extract(x,pps,bc,rate if nominal_axis else None)
            measures=defaultdict(list)
            n=0
            for t in TARGETS:
                b,c=a[t]
                if any(v is None for t0 in [t]+[t-lag for lag in AGES] for v in a[t0]):
                    continue
                n+=1
                for lag in AGES:
                    b0,c0=a[t-lag]
                    measures[lag].append([abs(b-q) for q in (0.,c0,b0,c,c+b0-c0)])
            z={lag:np.array(measures[lag]) for lag in AGES}
            groups[station].append(z)
            groups["ALL"].append(z)
            meta.append(dict(event=event["event"],station=station,reference_hz=bc,
                             n=n,valid_beacon_bins=sum(u is not None for u,v in a.values()),
                             valid_calibrator_bins=sum(v is not None for u,v in a.values())))
    return dict(parent_commit="91925acd42a1de063383e5ae5256073826da9ac1",
                axis="nominal" if nominal_axis else "local_clock",
                potential_targets=len(meta)*len(TARGETS),files=meta,
                summaries={k:group_stats(v) for k,v in sorted(groups.items())})
if __name__=="__main__":
    print(json.dumps(replay(Path(sys.argv[1]),"--nominal-axis" in sys.argv[2:]),indent=2))
