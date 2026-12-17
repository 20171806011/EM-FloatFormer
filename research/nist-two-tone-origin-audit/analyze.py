#!/usr/bin/env python3
"""Run with numpy 2.x: python analyze.py --data POINT_TO_UNZIPPED --output result.json ."""
import argparse, hashlib, json, pathlib
import numpy as np
P=argparse.ArgumentParser(); P.add_argument('--data',type=pathlib.Path,required=True);P.add_argument('--output',type=pathlib.Path,required=True);arg=P.parse_args()
def file(name):
    path=arg.data/name
    return path if path.is_file() else arg.data/name.replace('/','__')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
meta=['sdr0.json','measurement_space_imd3_imd2.json','measurement_space_fundemental.json','measurement_space_50Omega_term.json']
defs,k0,k1,k2=[json.loads(file(n).read_bytes()) for n in meta]
fs=defs['sample_rate'][1]; L=262144
assert fs==5e6
f=np.fft.fftfreq(L,1/fs);w=np.hanning(L); out={}
def summary(x,ref):
    starts=range(0,len(x)-L+1,L)
    assert len(starts)>0
    p=np.mean([np.abs(np.fft.fft(w*x[i:i+L].astype('complex128')))**2/w.sum()**2 for i in starts],axis=0)
    def measure(hz):
        dif=np.abs(f-hz)
        wide=dif<=1000; noise=p[(dif>=3000)&(dif<=10000)]
        floor=np.median(noise); assert floor>0
        idx=np.flatnonzero(wide)[np.argmax(p[wide])]
        return {'peak_hz':round(f[idx],3),'above_local_median_db':round(10*np.log10(p[idx]/floor),3),'peak_db_au':round(10*np.log10(p[idx]),3),'narrow_db_au':round(10*np.log10(np.max(p[dif<=2*fs/L])),3)}
    return {'segments':len(starts),'product':measure(ref),'direct':measure(1.e6),'mirror':measure(-ref)}
for alias,spec,i,folder in [('two_high',k0,14,'2f1-f2'),('two_low',k0,0,'2f1-f2'),('terminated',k2,0,'50_omega_term'),('direct',k1,0,'fundemental')]:
    row=next(row for row in spec['parameters'] if row['index']==i)
    assert row['sdr0_center_freq']==701500000 and row['sdr0_gain']==15
    rr=k0['parameters'][0];ref=2*rr['nisg_0_freq']-rr['nisg_1_freq']-rr['sdr0_center_freq']
    if alias.startswith('two'):
        assert (row['nisg_0_freq'],row['nisg_1_freq'])==(rr['nisg_0_freq'],rr['nisg_1_freq'])
    m=f'{folder}/test_{i}.bin';path=file(m);x=np.memmap(path,'<c8',mode='r')
    if not np.isfinite(x).all():raise ValueError("non-finite")
    halves=np.array_split(x,2)
    out[alias]={'member':m,'sha256':sha(path),'samples':len(x),'parameters':row,'full':summary(x,ref),'halves':[summary(half,ref) for half in halves]}
res={'format':'GNU Radio complex float32 I,Q little endian','sample_rate_hz':fs,'segment_samples':L,'bin_width_hz':fs/L,'calibration_files_sha256':{m:sha(file(m)) for m in meta},'captures':out}
arg.output.write_text(json.dumps(res,indent=2,sort_keys=True)+'\n')
