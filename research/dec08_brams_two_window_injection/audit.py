"""Benchmark two delayed questions on BRAMS background plus synthetic tone births."""
import hashlib
import itertools
import json
from pathlib import Path
import struct
import numpy as np

from sources import sources

N, START, TILES = 1024,4096,64
WORLDS = list(itertools.product((0,1),repeat=2))
DB = [-18,-12,-6,0,6]
BINS = (193,211)
X = np.arange(N)
TAPER = np.hanning(N)
OSC = 2*np.pi*X/N
PROJ = np.exp(-1j*np.array(BINS)[:,None]*OSC)

def pcm(wav):
    b=wav.read_bytes()
    assert b[:4]==b'RIFF' and b[8:12]==b'WAVE'
    assert struct.unpack_from('<I',b,4)[0]+8==len(b)
    chunks={}
    i=12
    while i<len(b):
        typ,n=struct.unpack_from('<4sI',b,i)
        assert typ not in chunks and i+8+n<=len(b)
        chunks[typ] = b[i+8:i+8+n]
        i+=8+n+n%2
    enc,chan,fs,_,_,bits=struct.unpack_from('<HHIIHH',chunks[b'fmt '])
    assert (enc,chan,bits)==(1,1,16)
    x = np.frombuffer(chunks[b'data'],dtype='<i2')
    assert len(x)>=START+N*TILES
    return x[START:START+N*TILES].astype(np.float64).reshape(TILES,N),fs,hashlib.sha256(b).hexdigest()

def tone(k,p,rms):
    t=np.cos(k*OSC+p)*TAPER
    return t*(rms/np.sqrt(np.mean(t*t)))

def measure(y,where):
    """Freeze wave-derived two-value cache before either question is read."""
    score=np.abs(y @ PROJ.T)
    out={}
    for known in (False,True):
        packed=0
        for k in (0,1):
            region=score[32*k:32*k+32,:]
            j,c=np.unravel_index(np.argmax(region),region.shape) if not known else (
                where[k]-32*k,np.argmax(score[where[k],:]))
            packed |= (int(2*j+c) << (6*k))
        out['given_tiles' if known else 'blind']=packed.to_bytes(2,'little')
    return out

def decode(memory):
    raw=int.from_bytes(memory,'little')
    encoded=((raw & 63),((raw>>6)&63))
    return tuple(v&1 for v in encoded),tuple(32*k+(v>>1) for k,v in enumerate(encoded))

def run():
    out={'inputs':[], 'rows':[], 'missing':[]}
    for d,s,_ in sources():
        p=Path(f'wav/{d}-{s}.wav')
        if not p.is_file():
            out['missing'].append([d,s]);continue
        base,fs,sha=pcm(p)
        rms=np.sqrt(np.mean(base*base))
        assert rms>0
        seed=int.from_bytes(hashlib.sha256(f'202608{d}-{s}'.encode()).digest()[:8],'little')
        rng=np.random.Generator(np.random.PCG64(seed))
        where=(int(rng.integers(0,32)),int(rng.integers(32,64)))
        other=next(k for k in range(64) if k not in where)
        phase=rng.uniform(0,2*np.pi,size=2)
        out['inputs'].append(dict(day=d,station=s,sample_rate_hz=fs,sha256=sha,tiles=where))
        for db in DB:
            scale = rms*10**(db/20)
            waves={}
            predictions={reader:{} for reader in ['blind','given_tiles']}
            same_sham={k: 0 for k in predictions}
            for w in WORLDS:
                waves[w] = xx = base.copy()
                sham=base.copy()
                for k,i in enumerate(where):
                    xx[i] += tone(BINS[w[k]],phase[k],scale)
                    sham[i] += tone(BINS[w[k]],phase[k]+np.pi/2,scale)
                sham[other] += tone(232,.75,scale)
                result,control=measure(xx,where),measure(sham,where)
                for label,v in result.items():
                    predictions[label][w]=decode(v)
                    same_sham[label]+=decode(v)==decode(control[label])==(w,where)
            for w in WORLDS:
                for k in (0,1):
                    z = tuple(w[i]^(i==k) for i in (0,1))
                    assert list(np.flatnonzero(np.any(waves[w]!=waves[z],axis=1)))==[where[k]]
            for name,group in predictions.items():
                out['rows'].append(dict(day=d,station=s,db=db,reader=name,
                    joint=sum(v[0]==w for w,v in group.items()),
                    localized=sum(v[1]==where for v in group.values()),
                    full=sum(v==(w,where) for w,v in group.items()),
                    edges=sum(group[w]==(w,where) and group[z]==(z,where)
                              for w in WORLDS for k in (0,1)
                              for z in [tuple(w[i]^(i==k) for i in (0,1))]),
                    sham_same_and_correct=same_sham[name]))
    summary=[]
    for r in ('given_tiles','blind'):
        for db in DB:
            subset=[row for row in out['rows'] if row['reader']==r and row['db']==db]
            summary.append(dict(reader=r,db=db,files=len(subset),**{
                k:sum(row[k] for row in subset)
                for k in ('joint','localized','full','edges','sham_same_and_correct')}))
    out['summary']=summary
    return out

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
