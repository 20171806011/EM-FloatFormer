"""Independent post-commit scorer for the physical digital edit.

Subtract actual edited slices and independently reproduce short-support and
early/late signed DFT coefficients using scalar cosine sums (not codec scores).
"""
import argparse
import math
from pathlib import Path
import numpy as np
from source import (M,CELLS,raw,targets,calib,render,tid,digest,write_json,read_json,
                    flat_blocks,LENGTH,K,MODES,START_MS)
from encode import readblind

def signed_check(d,k):
    n=len(d)
    return math.fsum(float(v)*math.sqrt(2/n)*math.cos(2*math.pi*k*i/n)
                     for i,v in enumerate(d))

def rms(z,n):
    return math.sqrt(math.fsum(float(x)**2 for x in z)/n)

def main(p,seal):
    if digest(p/'commit.json')!=seal:raise ValueError('commit identity failed')
    c=read_json(p/'commit.json')
    if c['blind_sha256']!=digest(p/'blind.npz'):raise ValueError('blind input changed')
    tokens,modes,scales,samples=readblind(p/'blind.npz')
    if tokens!=c['tokens']:raise ValueError('changed input order')
    row_map=dict(zip(tokens,zip(modes,scales,samples)))
    out={};max_dev=0.
    for row in M['inputs']:
        fs=row['sample_rate_hz']; orig=raw(row); base=targets(orig,fs); scales0=calib(orig,fs)
        for mode,s,r,g in CELLS:
            h=tid(row['sha256'],mode,render(base,scales0,mode,s,r,g))
            if h not in row_map or h in out:raise ValueError('source/edit identity mismatch')
            mo,sc,ed=row_map[h]; assert mo==mode and tuple(sc)==scales0
            visible=flat_blocks(ed); deltas=[a-b for a,b in zip(visible,base)]
            a=[signed_check(d,k) for d,k in zip(deltas,K)]
            supported=[j for j in (0,1) if np.any(deltas[j]!=0)]
            if len(supported)!=1: raise ValueError('injection support')
            ss=1 if supported[0]==1 else -1
            rr=1 if a[2]*a[3]>0. else -1
            if ss!=s or rr!=r or a[supported[0]]<=0.:
                raise ValueError('independent waveform truth disagrees')
            ampS,ampL=MODES[mode]
            predicted=[(ampS*sc[1])*(s==-1),(ampS*sc[1])*(s==1),2*sc[3]*g,ampL*sc[3]*g*r]
            err=max(abs(y-z)/max(1.,abs(z)) for y,z in zip(a,predicted));max_dev=max(max_dev,err)
            assert err<2e-12
            inj_ratio=[rms(deltas[j],LENGTH[j])/max(1.e-20,rms(base[j],LENGTH[j]))
                       for j in (supported[0],2,3)]
            out[h]={'s':ss,'r':rr,'mode':int(mo),'sample_rate_hz':fs,'day':row['day'],
                     'station':row['station'],'wav_sha256':row['sha256'],
                     'start_samples':[t*fs//1000 for t in START_MS],
                     'rms_ratios_short_early_late':inj_ratio}
    if set(out)!=set(row_map):raise ValueError('nonmatching support')
    print('independent truth',len(out),write_json(p/'truth.json',
          {'commit_sha256':seal,'rows':out,'max_amplitude_recomputation_deviation':max_dev}))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('--seal',required=True)
    x=p.parse_args();main(x.out,x.seal)
