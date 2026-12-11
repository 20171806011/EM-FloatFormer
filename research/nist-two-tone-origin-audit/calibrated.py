#!/usr/bin/env python3
"""Phase-2 offline replay of a frequency gate locked against two previously unread captures."""
import argparse,hashlib,json
from pathlib import Path
import numpy as np
ap=argparse.ArgumentParser();ap.add_argument('--data',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
def path(n):
 p=args.data/n
 return p if p.is_file() else args.data/n.replace('/','__')
def j(n):return json.loads(path(n).read_bytes())
N=262144;fs=j('sdr0.json')['sample_rate'][1]; f=np.fft.fftfreq(N,1/fs);w=np.hanning(N);assert fs==5e6
def spec(x):
 return np.mean([abs(np.fft.fft(w*x[i:i+N].astype('complex128')))**2/w.sum()**2 for i in range(0,len(x)-N+1,N)],axis=0)
def peak(p,mask):
 idx=np.flatnonzero(mask);return idx[np.argmax(p[idx])]
def read(n):
 return np.memmap(path(n),'<c8',mode='r')
def score(p,fc):
 idx=peak(p,abs(f-fc)<=750); noise=np.median(p[(abs(f-fc)>=3000)&(abs(f-fc)<=10000)])
 return {'peak_hz':round(f[idx],3),'above_local_median_db':round(10*np.log10(p[idx]/noise),3),'peak_db_au':round(10*np.log10(p[idx]),3),'rank_among_positive_bins_above_20khz':int(1+np.count_nonzero(p[f>20000]>p[idx])) if fc>0 else None}
def digest(n):
 return hashlib.sha256(path(n).read_bytes()).hexdigest()
mr=j('measurement_space_imd3_imd2.json')['parameters']; row={r['index']:r for r in mr}
fd=j('measurement_space_fundemental.json')['parameters'][0];rr=row[14];d=fd['nisg_0_freq']-fd['sdr0_center_freq']
cal_name='fundemental/test_0.bin'
p=spec(read(cal_name)); k=peak(p,abs(f-d)<=5000);off=f[k]-d
product=2*rr['nisg_0_freq']-rr['nisg_1_freq']-rr['sdr0_center_freq']; assert 1000122<product<1000123
locked=product+off
out={'calibrator':cal_name,'calibrator_sha256':digest(cal_name),'calibration_nominal_baseband_hz':d,'calibration_measured_peak_hz':float(f[k]),'offset_hz':float(off),'uncorrected_product_hz':product,'gate_center_hz':locked,'gate_half_width_hz':750,'bin_hz':fs/N,'files':{}}
for label,folder,i in [('exploratory_high','2f1-f2',14),('control_low','2f1-f2',0),('term','50_omega_term',0),('holdout_11','2f1-f2',11),('holdout_12','2f1-f2',12)]:
 name=f'{folder}/test_{i}.bin'; x=read(name); assert np.isfinite(x).all()
 record=row[i] if folder=='2f1-f2' else j('measurement_space_50Omega_term.json')['parameters'][0]
 assert record['sdr0_center_freq']==701500000 and record['sdr0_gain']==15
 if label.startswith('holdout'):assert record['nisg_0_power']==record['nisg_1_power']==-8 and record['nisg_0_freq']==rr['nisg_0_freq'] and record['nisg_1_freq']==rr['nisg_1_freq']
 full=spec(x);parts=[score(spec(a),locked) for a in np.array_split(x,2)]
 out['files'][label]={'member':name,'sha256':digest(name),'samples':len(x),'parameters':record,'positive':score(full,locked),'mirror':score(full,-locked),'halves':parts,'passes_both_halves':all(v['above_local_median_db']>=10 for v in parts)}
args.output.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
