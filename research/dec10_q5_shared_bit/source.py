"""Pinned WAV access and public Q5 layout; no sample-dependent address selection."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import wave
import numpy as np

ROOT=Path(__file__).resolve().parent
M=json.loads((ROOT/'SOURCE_MANIFEST.json').read_bytes())
LENGTH=(128,128,1024,1024)
K=(13,13,149,149)
# Slots short-left, short-right, early and late. Index by integer milliseconds.
START_MS=(50500,50625,21000,51000)
OFFSETS=(0,128,256,1280,2304)
TMPL=tuple(np.sqrt(2/n)*np.cos(2*np.pi*k*np.arange(n)/n) for n,k in zip(LENGTH,K))
MODES=((2.,.5),(.5,2.))
CELLS=tuple(product(range(2),(-1,1),(-1,1),(-1,1)))
CODECS=('shared','short_only','long_only','both_two_bit','zero')

def digest(p):return sha256(p.read_bytes()).hexdigest()
def read_json(p):return json.loads(p.read_bytes())
def write_json(p,x):
    with p.open('x',encoding='utf-8') as f:
        f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
    return digest(p)

def raw(row):
    p=ROOT/'wav'/f"{row['day']:02}-{row['station']}.wav"
    if digest(p)!=row['sha256']:raise ValueError('source SHA mismatch')
    fs=row['sample_rate_hz']
    n=START_MS[-1]*fs//1000+LENGTH[-1]
    with wave.open(str(p),'rb') as w:
        if w.getsampwidth()!=2 or w.getframerate()!=fs or w.getnframes()<n:raise ValueError('WAV contract')
        b=np.frombuffer(w.readframes(n),dtype='<i2').reshape(-1,w.getnchannels())[:,0]
    return b

def targets(raw,fs):
    return tuple(raw[m*fs//1000:m*fs//1000+n].astype(np.float64) for m,n in zip(START_MS,LENGTH))

def calib(x,fs):
    dt=TMPL[0]; lt=TMPL[2]; s=[];ell=[]
    for j in range(64):
        t=(1000+250*j)*fs//1000; t2=(1125+250*j)*fs//1000
        s.append(np.dot(x[t2:t2+128],dt)-np.dot(x[t:t+128],dt))
        ell.append(np.dot(x[t:t+1024],lt))
    m=lambda a:float(np.median(a))
    r=lambda a,b:max(1.,1.4826*m(np.abs(np.asarray(a)-b)))
    cs=m(s); cl=m(ell)
    return cs,r(s,cs),cl,r(ell,cl)

def flat_blocks(z):
    return [z[j:k] for j,k in zip(OFFSETS,OFFSETS[1:])]

def tid(source_hash,mode,z):
    return sha256(bytes.fromhex(source_hash)+bytes([mode])+np.asarray(z,dtype='<f8').tobytes()).hexdigest()

def render(x,scale,mode,s,r,g):
    a,b=MODES[mode];_,sigmaS,_,sigmaL=scale
    p=[v.copy() for v in x]
    k=int(s>0)
    p[k]+=a*sigmaS*TMPL[k]
    p[2]+=2*sigmaL*g*TMPL[2]
    p[3]+=b*sigmaL*g*r*TMPL[3]
    return np.concatenate(p)
