"""Public CSI location ordering with no fitted model."""
import hashlib
import json
from pathlib import Path
from itertools import product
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
        if k in {"time","gt-interp-age-lidar"}:
            out[k],=struct.unpack("<f",grab(grab(v,2,2),1,2))
        if k in {"csi","pos-lidar"}:
            t=grab(grab(v,1,2),1,2)
            dims=tuple(grab(s,1,0) for a,z,s in fields(grab(t,2,2)) if (a,z)==(2,2))
            dtype=grab(t,1,0)
            assert (dtype,dims)==((1,(32,1024,2)) if k=="csi" else (2,(2,)))
            out[k]=np.frombuffer(grab(t,4,2),dtype=("<f4" if k=="csi" else "<f8")).reshape(dims)
    assert all(k in out for k in {"time","csi","pos-lidar","gt-interp-age-lidar"})
    return out

def parse(path,assign):
    raw=Path(path).read_bytes()
    assert len(raw)==16777216
    view=memoryview(raw)
    def packet(p):
        n,h=struct.unpack_from("<QI",view,p)
        if not 262144<=n<=270336 or p+n+16>len(view): return None
        if mask(view[p:p+8])!=h: return None
        part=view[p+12:p+12+n]
        if mask(part)!=struct.unpack_from("<I",view,p+12+n)[0]: return None
        return part,p+n+16
    for p in range(270352):
        found=packet(p)
        if found is not None: break
    assert found is not None
    rows=[]
    for j in range(60):
        b,off=found
        f=frame(b)
        q=f["csi"][assign][:,:,::16]
        z=(q[:,:,:,0]+1j*q[:,:,:,1]).reshape(2,-1)
        norm=np.linalg.norm(z,axis=1,keepdims=True)
        assert np.isfinite(z).all() and (norm>0).all()
        rows.append((f["time"],f["pos-lidar"].copy(),f["gt-interp-age-lidar"],z/norm))
        if j!=59:
            found=packet(off)
            assert found is not None
    rows.sort(key=lambda f:f[0])
    assert np.isfinite(np.array([x[1] for x in rows])).all()
    assert len({r[0] for r in rows})==60
    return rows,dict(path=Path(path).name,sha256=hashlib.sha256(raw).hexdigest(),offset=p,
        first_time=rows[0][0],last_time=rows[-1][0],max_lidar_age=max(v[2] for v in rows))

def run(root):
    root=Path(root)
    assert crc(b"123456789")==0xe3069283
    p=root/"spec.json"
    spec=json.loads(p.read_text())
    assert spec["identifier"]=="dichasus-0d5x"
    assign=np.asarray([np.ravel(x["assignments"]) for x in spec["antennas"]])
    assert assign.shape==(2,16) and sorted(assign.ravel())==list(range(32))
    rows=[]; meta=[]; runs=[]; anchor=[]; range_id=[]
    for r,j in product(range(51,58),range(1,4)):
        block,m=parse(root/f"r{r}-{j}.bin",assign)
        anchor+=list(range(len(rows),len(rows)+60,10))
        rows+=block; meta.append(m); runs += [r]*len(block);range_id+=[j]*len(block)
    pos=np.stack([x[1] for x in rows]); z=np.stack([x[3] for x in rows]); runs=np.array(runs)
    rng=np.random.default_rng(20261206)
    trip=[]
    for a in anchor:
        dist=np.linalg.norm(pos[a]-pos,axis=1)
        for r in range(51,58):
            if r==runs[a]: continue
            near=np.flatnonzero((runs==r)&(dist<=.25))
            far=np.flatnonzero((runs==r)&(dist>=.75)&(dist<=2))
            if len(near) and len(far): trip.append((a,rng.choice(near),rng.choice(far)))
    assert trip, "No cross-run eligible triplets"
    a,b,c=np.array(trip).T
    dist1=np.linalg.norm(pos[a]-pos[b],axis=1);dist2=np.linalg.norm(pos[a]-pos[c],axis=1)
    raw={}
    arms={}
    phase_rng=np.random.default_rng(2026120601)
    phases={name:np.exp(1j*phase_rng.uniform(-np.pi,np.pi,(len(z),size,1)))
            for name,size in (("shared",1),("arraywise",2))}
    def scores(data,ix):
        xx=data[a]
        yy=data[ix]
        cross=np.sum(xx.conj()*yy,axis=2)
        return np.stack([cross.real.mean(1),np.abs(cross.mean(1)),np.abs(cross).mean(1),
                         np.sum(np.abs(xx)*np.abs(yy),axis=2).mean(1)],axis=1)
    names=("signed","global_phase_invariant","per_array_phase_invariant","amplitude_only")
    def metric(d):
        return {k:round(float(np.mean((v>1e-6)+.5*(abs(v)<=1e-6))),7) for k,v in zip(names,d.T)}
    for name,p in {"original":1,**phases}.items():
        za=z*p
        close,far=scores(za,b),scores(za,c)
        raw[name]=np.stack([close,far])
        delta=close-far
        arms[name]={"all_triplets":metric(delta),"source_run":{
             str(r):{"triplets":int((runs[a]==r).sum()),"ranking_accuracy":metric(delta[runs[a]==r])}
             for r in range(51,58) if np.any(runs[a]==r)}}
    for n,cols in (("shared",(1,2,3)),("arraywise",(2,3))):
        assert np.max(abs(raw[n][:,:,cols]-raw["original"][:,:,cols]))<1e-6
    return dict(triplets=len(trip),anchors=len(np.unique(a)),
        eligible_run_pairs=len(set(zip(runs[a].tolist(),runs[b].tolist()))),
        med_near_m=float(np.round(np.median(dist1),6)),med_far_m=float(np.round(np.median(dist2),6)),
        manifest=meta,spec_sha256=hashlib.sha256((root/"spec.json").read_bytes()).hexdigest(),
        metrics=arms)

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True))
