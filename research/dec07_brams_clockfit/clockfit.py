"""Change the frequency scale only, preserving exact PCM windows and FFT choices."""
import json
from collections import defaultdict
from pathlib import Path
import sys
import numpy as np
from replay import AGES, TARGETS, extract, wav

def fit(pps):
    idx,t=pps.T
    us=(t-t[0]).astype(float)
    slope,offset=np.polyfit(idx,us,1)
    return 1e6/slope, us-np.polyval([slope,offset],idx)

def run(root):
    parent=json.loads((root/"results.json").read_text())
    rows=defaultdict(list)
    details=[]
    for event in parent:
        for station,info in event["sources"].items():
            x,pps,header,bc,digest=wav(root/"data"/f"{event['event']}_{station}.wav")
            assert info["sha256"]==digest
            nominal=extract(x,pps,bc,header)
            local=extract(x,pps,bc)
            affine,resid=fit(pps)
            epoch=pps[0,1]
            n=0
            for t in TARGETS:
                starts=[t]+[t-a for a in AGES]
                if any(v is None for t0 in starts for v in local[t0]+nominal[t0]):
                    continue
                n+=1
                cutoff=epoch+(t+5)*1_000_000
                causal,_=fit(pps[pps[:,1]<=cutoff])
                for lag in AGES:
                    for label,raw,scale in (
                        ("local",local,1),("header",nominal,1),
                        ("affine",nominal,affine/header),
                        ("pybrams_011_rule",nominal,affine/header if header==6048 else 1),
                        ("causal_common",nominal,causal/header)):
                        b=(bc+raw[t][0])*scale
                        c=(bc+500+raw[t][1])*scale
                        old=(bc+500+raw[t-lag][1])*scale
                        e=(abs(old-500-b),abs(c-500-b))
                        for group in ("ALL",station):
                            rows[group,lag,label].append((digest,e))
            details.append(dict(event=event["event"],station=station,n=n,
                 header_rate=header,fit_rate=round(affine,9),marker_count=len(pps),
                 median_marker_spacing_s=round(float(np.median(np.diff(pps[:,1])))*1e-6,6),
                 residual_rms_ms=round(float(np.sqrt(np.mean(resid**2)))*1e-3,6),
                 residual_5_50_95_ms=np.round(np.quantile(resid,[.05,.5,.95])*1e-3,6).tolist()))
    summary=defaultdict(lambda:defaultdict(dict))
    for (g,a,k),r in sorted(rows.items()):
        blocks=defaultdict(list)
        for d,e in r:
            blocks[d].append(e)
        z=np.array([e for _,e in r])
        per_wav=np.array([np.mean(es,axis=0) for es in blocks.values()])
        summary[g][a][k]=dict(n=len(z),wavs=len(blocks),mean_hz=z.mean(0).round(6).tolist(),
            per_wav_mean_hz=per_wav.mean(0).round(6).tolist(),
            fresh_better_wavs=int((per_wav[:,1]<per_wav[:,0]).sum()))
    return dict(summary=summary,files=details)
if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1])),indent=2))
