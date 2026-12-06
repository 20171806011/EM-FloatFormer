"""Bounded, CRC-checked DICHASUS cross-view benchmark without TensorFlow."""
import hashlib
import json
from pathlib import Path
import struct
import sys
import numpy as np

TABLE=[]
for i in range(256):
    x=i
    for _ in range(8):
        x=(x>>1)^(0x82f63b78 if x&1 else 0)
    TABLE.append(x)

def crc(data):
    x=0xffffffff
    for b in data:
        x=TABLE[(x^b)&255]^(x>>8)
    return x^0xffffffff

def mask(data):
    x=crc(data)
    return ((x>>15 | x<<17)+0xa282ead8)&0xffffffff

def var(b,i):
    n=0
    for s in range(0,70,7):
        x=b[i]; i+=1; n|=(x&127)<<s
        if x<128:
            return n,i
    raise ValueError("invalid varint")

def fields(b):
    i=0
    while i<len(b):
        key,i=var(b,i)
        k,t=divmod(key,8)
        if t==0:
            x,i=var(b,i)
        else:
            if t==2:
                n,i=var(b,i)
            else:
                n={1:8,5:4}[t]
            if i+n>len(b):
                raise ValueError("short protobuf field")
            x=b[i:i+n]; i+=n
        yield k,t,x

def grab(b,k,t):
    return next(v for a,z,v in fields(b) if a==k and z==t)

def frame(b):
    out={}
    for _,_,entry in fields(grab(b,1,2)):
        k=bytes(grab(entry,1,2)).decode()
        v=grab(entry,2,2)
        if k=="time":
            out[k],=struct.unpack("<f",grab(grab(v,2,2),1,2))
        if k=="csi":
            tensor=grab(grab(v,1,2),1,2)
            assert grab(tensor,1,0)==1  # DT_FLOAT
            dims=tuple(grab(s,1,0) for k,t,s in fields(grab(tensor,2,2)) if (k,t)==(2,2))
            assert dims==(32,1024,2)
            out[k]=np.frombuffer(grab(tensor,4,2),dtype="<f4").reshape(dims)
    assert set(out)=={"time","csi"}
    return out

def parse(path,assign):
    raw=Path(path).read_bytes()
    assert len(raw)==16777216
    b=memoryview(raw)
    taken=[]
    # Only record lengths below 2^19 are allowed here, with 32x1024 CSI.
    # Scan candidate starts only before the next expected record span.
    def packet(p):
        n,h=struct.unpack_from("<QI",b,p)
        if not 262144<=n<=270336 or p+n+16>len(b):
            return None
        if mask(b[p:p+8])!=h:
            return None
        part=b[p+12:p+12+n]
        if mask(part)!=struct.unpack_from("<I",b,p+12+n)[0]:
            return None
        return part,p+n+16
    start=None
    for p in range(270352):
        found=packet(p)
        if found is not None:
            start=p
            break
    assert start is not None
    for _ in range(60):
        part,p=found
        x=frame(part)
        csi=x["csi"].astype(np.float64)
        a=np.array([np.mean(csi[arr,:,0]**2+csi[arr,:,1]**2) for arr in assign])
        assert np.isfinite(a).all() and (a>0).all()
        taken.append([x["time"],*list(10*np.log10(a))])
        if len(taken)<60:
            found=packet(p)
            assert found is not None
    f=np.asarray(taken)
    assert np.isfinite(f).all()
    inversions=int(np.sum(np.diff(f[:,0])<0))
    f=f[np.argsort(f[:,0],kind="stable")]
    assert np.all(np.diff(f[:,0])>0)
    v=f[:,1:].reshape(-1,4,2)
    z=v[:,2:].mean(1)-v[:,:2].mean(1)
    return z,dict(sha256=hashlib.sha256(raw).hexdigest(),first_complete_offset=start,
        time_start=float(f[0,0]),time_end=float(f[-1,0]),records=len(f),
        file_order_backsteps=inversions)

def metrics(y,arms):
    return {k:float(np.round(np.mean((y-v)**2),10)) for k,v in arms.items()}

def run(location):
    spec=Path(location,"spec.json").read_bytes()
    parsed=json.loads(spec)
    assert parsed["identifier"]=="dichasus-0d5x"
    assign=np.asarray([np.ravel(a["assignments"]) for a in parsed["antennas"]])
    assert assign.shape==(2,16) and sorted(assign.ravel())==list(range(32))
    assert crc(b"123456789")==0xe3069283
    values={}; meta={}
    for r in (51,52,53):
        q=[parse(Path(location,f"r{r}-{j}.bin"),assign) for j in (1,2,3)]
        values[r]=[z for z,_ in q]
        meta[r]=[m for _,m in q]
    train=np.concatenate(values[51],axis=0)
    mean=train[:,1].mean()
    intercept,slope=np.linalg.lstsq(np.column_stack([np.ones(len(train)),train[:,0]]),train[:,1],rcond=None)[0]
    by_run={}
    for r in (52,53):
        preds={}; stats=[]
        for test in values[r]:
            z,y=test.T
            arms={"zero":np.zeros_like(y),"training_mean":np.full_like(y,mean),
                "matched":intercept+slope*z,"offset":intercept+slope*np.roll(z,-1)}
            stats.append(metrics(y,arms))
            for k,v in arms.items():
                preds.setdefault(k,[]).append(v)
        y=np.concatenate(values[r])[:,1]
        by_run[r]=dict(blocks=len(y),per_range=stats,aggregate=metrics(y,{k:np.concatenate(v) for k,v in preds.items()}))
    return dict(spec_sha256=hashlib.sha256(spec).hexdigest(),
        range_manifest=meta,array_names=[x["name"] for x in parsed["antennas"]],
        fit=dict(run=51,blocks=len(train),intercept=round(float(intercept),10),slope=round(float(slope),10)),
        tests=by_run)

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),sort_keys=True,indent=2,allow_nan=False))
