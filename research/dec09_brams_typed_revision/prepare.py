"""Digital injection/front end. Detection receives only samples; no tile, label or query."""
import hashlib,itertools,json,struct
from pathlib import Path
import numpy as np
from sources import sources
N,START,TILES=1024,4096,64
BINS=(193,211)
WORLDS=list(itertools.product(range(2),repeat=2))
def pcm(path):
    b=path.read_bytes()
    assert b[:4]==b'RIFF' and b[8:12]==b'WAVE' and struct.unpack_from('<I',b,4)[0]+8==len(b)
    i=12; ch={}
    while i<len(b):
        typ,n=struct.unpack_from('<4sI',b,i); assert typ not in ch and i+8+n<=len(b)
        ch[typ]=b[i+8:i+8+n];i+=8+n+n%2
    enc,c,fs,_,_,bits=struct.unpack_from('<HHIIHH',ch[b'fmt '])
    assert (enc,c,bits)==(1,1,16)
    x=np.frombuffer(ch[b'data'],dtype='<i2')[START:START+N*TILES].astype(np.float64)
    return x.reshape(TILES,N),fs,hashlib.sha256(b).hexdigest()
def detect(half):
    mat=np.abs(np.fft.rfft(half,axis=1)[:,BINS])**2
    return int(np.argmax(mat))
def view(codes):
    return ['%s@%02d'%('AB'[v%2],32*k+v//2) for k,v in enumerate(codes)]
def update(old,k,val):
    new=old.copy();new[k]=val;return new
def run():
    inputs=[];states=[];edges=[];missing=[]
    for d,s,url in sources():
        id=f'{d}-{s}'; p=Path(f'wav/{id}.wav')
        if not p.is_file(): missing.append(id);continue
        base,fs,sha=pcm(p)
        sd=int.from_bytes(hashlib.sha256(f'EMFF-0210-202608{d}-{s}'.encode()).digest()[:8],'little')
        rng=np.random.Generator(np.random.PCG64(sd))
        pos=np.array([rng.choice(32,2,replace=False) for _ in range(2)])
        phase=rng.uniform(0,2*np.pi,2);rms=np.sqrt(np.mean(base**2))*10**(-18/20)
        inputs.append(dict(id=id,url=url,fs=fs,sha256=sha,locations=pos.tolist(),seed=str(sd)))
        r={}; waves={}
        for w in WORLDS:
            key=''.join(map(str,w)); wave=base.copy()
            for k,b in enumerate(w):
                tone=np.hanning(N)*np.cos(2*np.pi*np.arange(N)*BINS[b]/N+phase[k])
                wave[32*k+pos[k,b]]+=tone*(rms/np.sqrt(np.mean(tone**2)))
            codes=[detect(half) for half in wave.reshape(2,32,N)]
            plant=[2*int(pos[k,b])+b for k,b in enumerate(w)]
            row=dict(id=id,world=key,truth=view(plant),codes=codes,packed_hex=(codes[0]+(codes[1]<<6)).to_bytes(2,'little').hex(),read=view(codes))
            states.append(row);r[w]=row;waves[w]=wave
        for w,k in itertools.product(WORLDS,range(2)):
            nw=tuple(v^(j==k) for j,v in enumerate(w))
            a=waves[w].reshape(2,32,N);b=waves[nw].reshape(2,32,N)
            assert a[1-k].tobytes()==b[1-k].tobytes()
            assert np.flatnonzero((a[k]!=b[k]).any(axis=1)).tolist()==sorted(pos[k].tolist())
            patch=detect(b[k]); assert update(r[w]['codes'],k,patch)==r[nw]['codes']
            edges.append(dict(id=id,old=r[w]['world'],new=r[nw]['world'],key=k,
                              patch=r[nw]['read'][k],patch_code=patch))
    return dict(inputs=inputs,missing=missing,states=states,edges=edges)
if __name__=='__main__':
    Path('fixtures.json').write_text(json.dumps(run(),indent=2)+'\n')
