"""Causal on the supplied audio layout; freeze each arm independently.

The blind file contains selected samples plus the public prelude calibration,
not labels or a mode hint from a downstream scorer. Front-end working floats
are not part of the stored bit. No policy decoder has access to this file.
"""
import argparse
import math
from pathlib import Path
import numpy as np
from source import CODECS,MODES,LENGTH,TMPL,flat_blocks,digest,write_json

def readblind(p):
    with np.load(p,allow_pickle=False) as f:
        if set(f.files)!={'tokens','modes','scale','samples'}:raise ValueError('extra fields in blind file')
        tokens=f['tokens'];modes=f['modes'];scales=f['scale'];samples=f['samples']
    if tokens.shape!=(384,) or modes.shape!=(384,) or scales.shape!=(384,4) or samples.shape!=(384,sum(LENGTH)):
        raise ValueError('invalid pilot input shape')
    if len(set(tokens.tolist()))!=384 or np.any((modes!=0)&(modes!=1)) or np.any(scales[:,(1,3)]<1):
        raise ValueError('invalid IDs/quality receipt')
    if not np.isfinite(scales).all() or not np.isfinite(samples).all():raise ValueError('nonfinite blind input')
    return tokens.tolist(),modes,scales,samples

def pack(bits):
    return np.packbits(np.asarray(bits,dtype=np.uint8),bitorder='little').tobytes().hex()

def sign(x):return int(x>=0)

def main(p):
    token,modes,scales,samples=readblind(p/'blind.npz')
    enc={k:[] for k in CODECS}
    for mode,scale,y in zip(modes,scales,samples):
        cS,sS,cL,sL=scale
        aS,aL=MODES[mode]
        e=np.dot(flat_blocks(y)[2],TMPL[2])
        left=np.dot(flat_blocks(y)[0],TMPL[0])
        right=np.dot(flat_blocks(y)[1],TMPL[1])
        later=np.dot(flat_blocks(y)[3],TMPL[3])
        mS=math.tanh(aS*(right-left-cS)/sS)
        mR=math.tanh(2*(e-cL)/sL)*math.tanh(aL*(later-cL)/sL)
        enc['shared'].append(sign(mS+mR))
        enc['short_only'].append(sign(mS));enc['long_only'].append(sign(mR))
        enc['both_two_bit'] += [sign(mS),sign(mR)]
    nbits={'shared':1,'short_only':1,'long_only':1,'both_two_bit':2,'zero':0}
    if any(len(enc[k])!=len(token)*nbits[k] for k in CODECS):raise ValueError('wrong retained size')
    frozen={'blind_sha256':digest(p/'blind.npz'),'tokens':token,'bits_per_trial':nbits,
            'caches_packed':{k:pack(enc[k]) for k in CODECS}}
    print(write_json(p/'commit.json',frozen))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);main(p.parse_args().out)
