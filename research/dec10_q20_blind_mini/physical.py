"""Pinned original PCM and the declared digital matched subspace."""
import hashlib
import itertools
import json
from pathlib import Path
import struct
import wave

import numpy as np

ROOT=Path(__file__).resolve().parent
M=json.loads((ROOT/'SOURCE_MANIFEST.json').read_bytes())
N=256
TIMES=(12,20,27,35,60,62)
A=128
H=tuple(np.asarray([(-1)**(i//k) for i in range(N)],dtype=np.int64) for k in (4,8))
SG=(-1,1)
CASES=tuple(itertools.product(range(3),range(3),SG,SG,SG))
FORMAT=struct.Struct('<8f2B')

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def jread(p):return json.loads(p.read_bytes())
def jwrite(p,o):
    with p.open('x',encoding='utf-8') as f:
        f.write(json.dumps(o,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
    return digest(p)
def valid_sha(p,h):
    if digest(p)!=h: raise ValueError(f'{p.name} integrity mismatch')

def original(row,through=3):
    """
    For prefix preparation only through=3 is used. Hash check covers the
    full pinned file but the file only interprets numeric PCM through
    the requested support.
    """
    p=ROOT/'wav'/f"{row['day']:02}-{row['station']}.wav"
    valid_sha(p,row['sha256'])
    fs=row['sample_rate_hz']
    with wave.open(str(p),'rb') as f:
        if f.getsampwidth()!=2 or f.getframerate()!=fs or f.getnframes()<TIMES[through]*fs+N:
            raise ValueError('source format')
        n=f.getnchannels()
        x=np.frombuffer(f.readframes(TIMES[through]*fs+N),dtype='<i2').reshape(-1,n)[:,0]
    return tuple(x[t*fs:t*fs+N].astype(np.float64) for t in TIMES[:through+1])

def proj(x,k):return float(np.dot(x,H[k])/N)

def edit(x,coords):
    b=x.copy()
    for k,u in coords.items():
        b+=(u-proj(x,k))*H[k]
    return b

def shape(raw,case):
    a,b,sa,sb,mode=case
    pref=[edit(raw[0],{0:mode*A})]
    for j in range(3):
        pref.append(edit(raw[j+1],{0:sa*A if j==a else 0,1:sb*A if j==b else 0}))
    return np.concatenate(pref)

def ident(row,case,packet):
    return hashlib.sha256(bytes.fromhex(row['sha256'])+str(case).encode()+
                          np.asarray(packet,dtype='<f8').tobytes()).hexdigest()

def child_truth(case,arm):
    _,_,sa,sb,mode=case
    return (sa if mode>0 else arm,sb)

def encode(waveform):
    x=waveform.reshape(4,N)
    # Exactly 8 float32, no timing/case stamp, no native codec claim.
    return FORMAT.pack(*(proj(x[j],0) for j in (1,2,3)),
                       *(proj(x[j],1) for j in (1,2,3)),proj(x[0],0),proj(x[0],1),0,0).hex()
