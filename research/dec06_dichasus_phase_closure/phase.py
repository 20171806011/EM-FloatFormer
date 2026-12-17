"""Fixed-protocol cross-view DICHASUS closure replay (NumPy only)."""
import hashlib
import json
from pathlib import Path
import struct
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"dec06_dichasus_cross_view"))
from cross_view import frame, mask, crc

TRAIN=(51,52,53,54,56)
TEST=(55,57)
STRIDE=8

def read(path, assign):
    raw = path.read_bytes()
    assert len(raw)==16777216
    b=memoryview(raw)
    def packet(p):
        n,h=struct.unpack_from("<QI",b,p)
        if not 262144<=n<=270336 or p+n+16>len(b) or mask(b[p:p+8])!=h:
            return None
        part=b[p+12:p+12+n]
        if mask(part)!=struct.unpack_from("<I",b,p+12+n)[0]:
            return None
        return part,p+n+16
    for start in range(270352):
        found=packet(start)
        if found is not None: break
    else: raise ValueError("missing complete frame")
    clocks=[]; out=[]
    for j in range(60):
        part,p=found
        f=frame(part)
        c=f["csi"][assign].astype(np.float64)
        out.append(np.fft.fftshift(c[...,0]+1j*c[...,1], axes=-1).reshape(2,16,4,256))
        clocks.append(f["time"])
        if j<59:
            found=packet(p)
            assert found is not None
    clocks=np.asarray(clocks)
    order=np.argsort(clocks,kind="stable")
    sorted_t=clocks[order]
    assert np.isfinite(sorted_t).all() and np.all(np.diff(sorted_t)>0)
    return np.stack(out)[order],dict(sha256=hashlib.sha256(raw).hexdigest(),
        record_start=start, first=float(sorted_t[0]), last=float(sorted_t[-1]),
        inversions=int(np.sum(np.diff(clocks)<0)))

def unit(z):
    return np.divide(z,np.abs(z),out=np.ones_like(z),where=np.abs(z)>0)

def closure(z):
    w=unit(z)
    return w[...,:-2*STRIDE]*w[...,2*STRIDE:]*np.conj(w[...,STRIDE:-STRIDE])**2

def numeric_check():
    rng=np.random.default_rng(18701)
    z=rng.normal(size=(11,256))+1j*rng.normal(size=(11,256))
    phase=rng.uniform(-np.pi,np.pi,size=(11,1))
    slope=rng.uniform(-np.pi,np.pi,size=(11,1))
    rotated=z*np.exp(1j*(phase+slope*np.arange(256)))
    e=float(np.abs(closure(z)-closure(rotated)).max())
    assert e < 1e-11
    return e

def train_power(z):
    a=np.abs(z)**2
    q=np.median(a,axis=-1,keepdims=True)
    assert np.isfinite(a).all() and (q>0).all()
    d=a/q
    return np.minimum(np.minimum(d[...,:-2*STRIDE],d[...,2*STRIDE:]),d[...,STRIDE:-STRIDE])

def summary(z, keep):
    # Aggregate individually calibrated antenna/triple phasors, before prediction.
    w=closure(z)
    can=(w*keep).sum(axis=(2,4))/keep.sum(axis=(1,3))
    assert np.isfinite(can).all()
    for tones in (z[...,:-2*STRIDE],z[...,STRIDE:-STRIDE],z[...,2*STRIDE:]):
        assert not np.any((tones==0) & keep)
    short=can.reshape(15,2,2,2,4).mean(axis=2)
    old,new=short[:,0],short[:,1]
    ctx=old.reshape(15,8)
    return ctx,new[:,0]-old[:,0],old[:,1],new[:,1]

def real_columns(x):
    return np.column_stack((x.real,x.imag))

def fit(x,y):
    x=real_columns(x)
    mu=x.mean(0); s=np.maximum(x.std(0),1e-8); b=y.mean(0)
    z=(x-mu)/s
    w=np.linalg.solve(z.T@z/len(z)+.10*np.eye(z.shape[1]),z.T@(y-b)/len(z))
    return lambda x:b+((real_columns(x)-mu)/s)@w

def metrics(obs, pred):
    roundout=lambda v: round(float(v),10)
    return dict(circular={k:roundout(np.mean(1-(unit(v)*np.conj(unit(obs))).real)) for k,v in pred.items()},
        complex_mse={k:roundout(np.mean(np.abs(v-obs)**2)) for k,v in pred.items()},
        target_resultant=roundout(np.mean(np.abs(obs))),
        target_exact_zero=int(np.sum(obs==0)),
        forecast_exact_zero={k:int(np.sum(v==0)) for k,v in pred.items()})

def run(old, prior, new):
    locations=dict.fromkeys((51,52,53),Path(old))
    locations.update(dict.fromkeys((54,56),Path(prior)))
    locations.update(dict.fromkeys(TEST,Path(new)))
    specs={p.joinpath("spec.json").read_bytes() for p in locations.values()}
    assert len(specs)==1
    spec=specs.pop()
    d=json.loads(spec)
    assert d["identifier"]=="dichasus-0d5x"
    assign=np.asarray([np.ravel(a["assignments"]) for a in d["antennas"]])
    assert assign.shape==(2,16) and sorted(assign.ravel())==list(range(32))
    assert crc(b"123456789")==0xe3069283
    error=numeric_check()
    meta={}
    def read_run(r):
        items=[read(locations[r]/f"r{r}-{q}.bin",assign) for q in range(1,4)]
        meta[r]=[m for _,m in items]
        return [z for z,_ in items]
    dev={r:read_run(r) for r in TRAIN}
    pool=np.concatenate([train_power(z).astype(np.float32) for zs in dev.values() for z in zs])
    keep=np.median(pool,axis=0)>=0.25
    del pool
    ready=[summary(z,keep) for zs in dev.values() for z in zs]
    del dev
    c,x,o,n=(np.concatenate(xs) for xs in zip(*ready))
    context=fit(c,n-o)
    matched=fit(np.column_stack((c,x)),n-o)

    def predict(z):
        c,x,o,n=summary(z,keep)
        return n[1:],dict(persistence=o[1:],context=o[1:]+context(c[1:]),
            matched=o[1:]+matched(np.column_stack((c[1:],x[1:]))),
            previous_block=o[1:]+matched(np.column_stack((c[1:],x[:-1]))))

    outcome={}
    for r in TEST:
        cases=[predict(z) for z in read_run(r)]
        obs=np.concatenate([y for y,_ in cases])
        arms={k:np.concatenate([pr[k] for _,pr in cases]) for k in cases[0][1]}
        outcome[r]=dict(blocks=len(obs),aggregate=metrics(obs,arms),
            ranges=[metrics(y,p) for y,p in cases])
    return dict(development_blocks=len(c),spec_sha256=hashlib.sha256(spec).hexdigest(),
        array_names=[a["name"] for a in d["antennas"]],
        kept_triples=keep.sum(axis=(1,3)).tolist(),rotation_check="<1e-11",
        range_manifest=meta,tests=outcome)

if __name__=="__main__":
    print(json.dumps(run(*sys.argv[1:]),sort_keys=True,indent=2,allow_nan=False))
