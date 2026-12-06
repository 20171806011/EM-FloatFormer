"""Independent public factory CSI revisit benchmark."""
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

FILES=("ad10","ad11","ad12","ad13","ad21","ad23","ad27")
ASSIGN=np.array([
    [58,12,24,29,16,2,33,38,34,9,36,32,22,62,39,10],
    [26,35,59,53,19,20,17,54,1,48,61,44,5,49,6,60],
    [31,15,4,14,30,47,11,3,56,23,25,41,27,0,8,40],
    [57,45,42,28,63,55,46,43,7,18,52,21,13,37,50,51],
])
NAMES=("array_phase","array_grid_delay","per_tone_spatial","amplitude")
TONES=np.arange(0,1024,16)
IDS=dict(zip(FILES,(664452,664453,664454,664455,664462,664464,664468)))
CONDITION={r:("no_wall" if i<4 else "wall") for i,r in enumerate(FILES)}

def records(path):
    raw=path.read_bytes()
    assert len(raw)==2097152
    b=memoryview(raw)
    for i in range(526272):
        n,h=struct.unpack_from("<QI",b,i)
        if 524300<=n<=526256 and mask(b[i:i+8])==h: break
    else: raise ValueError(f"No record start {path.name}")
    out=[]
    while i+16+524300<=len(b):
        n,h=struct.unpack_from("<QI",b,i)
        assert 524300<=n<=526256 and mask(b[i:i+8])==h
        if i+n+16>len(b): break
        payload=b[i+12:i+n+12]
        assert mask(payload)==struct.unpack_from("<I",b,i+n+12)[0]
        row={}
        for _,_,entry in fields(grab(payload,1,2)):
            k=bytes(grab(entry,1,2)).decode()
            v=grab(entry,2,2)
            if k in ("time","gt-interp-age-tachy"):
                row[k],=struct.unpack("<f",grab(grab(v,2,2),1,2))
            elif k in ("csi","pos-tachy"):
                t=grab(grab(v,1,2),1,2)
                dims=tuple(grab(s,1,0) for a,z,s in fields(grab(t,2,2)) if (a,z)==(2,2))
                dtype=grab(t,1,0)
                assert (dtype,dims)==((1,(64,1024,2)) if k=="csi" else (2,(3,)))
                data=np.frombuffer(grab(t,4,2),dtype="<f4" if k=="csi" else "<f8").reshape(dims)
                if k=="csi":
                    p=data[ASSIGN][:,:,TONES,:].astype(np.float64)
                    data=p[:,:,:,0]+1j*p[:,:,:,1]
                    norm=np.linalg.norm(data,axis=(1,2),keepdims=True)
                    assert np.isfinite(data).all() and (norm>0).all()
                    data=data/norm
                row[k]=data
        out.append(row)
        i+=n+16
    out.sort(key=lambda x:x["time"])
    return [r for r in out if 0<=r["gt-interp-age-tachy"]<=0.08 and np.isfinite(r["pos-tachy"]).all()],hashlib.sha256(raw).hexdigest()

def score(x,y):
    cs=np.sum(x.conj()*y,axis=2)
    return np.stack([np.abs(cs.sum(axis=2)),np.max(np.abs(np.fft.fft(cs,axis=2)),axis=2),
        np.abs(cs).sum(axis=2),(np.abs(x)*np.abs(y)).sum(axis=(2,3))],axis=-1).mean(axis=1)

def run(root):
    root=Path(root)
    assert crc(b"123456789")==0xe3069283
    assert sorted(ASSIGN.ravel())==list(range(64))
    anchors=[]; run_id=[]; rows=[]; entries={}
    for r,j in product(FILES,range(1,17)):
        name=f"{r}-{j:02}.bin"
        block,h=records(root/name)
        entries[name]={"sha256":h,"eligible_records":len(block)}
        if block: anchors.append(len(rows)+len(block)//2)
        rows+=block; run_id+=[r]*len(block)
    p=np.stack([x["pos-tachy"][:2] for x in rows])
    run_id=np.asarray(run_id); n=len(rows)
    offsets={}; cal_hash={}
    for r in FILES:
        raw=(root/"cal"/f"{r}.json").read_bytes()
        cal_hash[r]=hashlib.sha256(raw).hexdigest()
        d=json.loads(raw)
        cpo,sto=np.asarray(d["cpo"]),np.asarray(d["sto"])
        assert cpo.shape==sto.shape==(64,)
        coords=cpo[ASSIGN][:,:,None]+2*np.pi*sto[ASSIGN][:,:,None]*TONES/1024
        offsets[r]=np.exp(-1j*coords)
    z=np.stack([x["csi"] for x in rows]); w=z*np.stack([offsets[r] for r in run_id])
    results={}
    for gate,seed in ((.6,20261206160),(1.5,20261206161)):
        rng=np.random.default_rng(seed)
        triplets={}
        for a in anchors:
            r=run_id[a]
            d=np.linalg.norm(p-p[a],axis=1)
            for s in FILES:
                if s==r: continue
                near=np.flatnonzero((run_id==s)&(d<=gate))
                far=np.flatnonzero((run_id==s)&(d>=2.5)&(d<=7))
                if not len(near) or not len(far): continue
                group=CONDITION[r] if CONDITION[r]==CONDITION[s] else "changed_wall"
                triplets.setdefault(group,[]).append((a,rng.choice(near),rng.choice(far)))
        rendered={}
        for group in ("no_wall","wall","changed_wall"):
            tr=triplets.get(group,[])
            group_info=dict(triplets=len(tr),anchors=len({a for a,b,c in tr}),
                file_pairs=len({tuple(sorted((run_id[a],run_id[b]))) for a,b,c in tr}))
            if group_info["anchors"]<8 or group_info["file_pairs"]<2:
                rendered[group]={**group_info,"scored":False}
                continue
            a,b,c=np.asarray(tr).T
            ds=lambda x,y: np.round(np.linalg.norm(p[x]-p[y],axis=1),9)
            def metric(zz):
                dscr=score(zz[a],zz[b])-score(zz[a],zz[c])
                half=(dscr>1e-6)+.5*(abs(dscr)<=1e-6)
                def summary(ix):
                    return {n:{"score":float(half[ix,j].sum()),"accuracy":float(np.round(half[ix,j].mean(),7)),
                        "anchor_macro_accuracy":float(np.round(np.mean([half[ix&(a==u),j].mean() for u in np.unique(a[ix])]),7))}
                         for j,n in enumerate(NAMES)}
                return {"aggregate":summary(np.ones(len(a),dtype=bool)),"directed_files":{
                    f"{r}->{s}":{"n":int(ix.sum()),"values":summary(ix)}
                    for r,s in product(FILES,repeat=2) if np.any(ix:=(run_id[a]==r)&(run_id[b]==s))}}
            assert np.max(abs(score(z[a],z[b])[:,-1]-score(w[a],w[b])[:,-1]))<1e-12
            assert np.max(abs(score(z[a],z[c])[:,-1]-score(w[a],w[c])[:,-1]))<1e-12
            rendered[group]={**group_info,"scored":True,"med_near_m":float(np.median(ds(a,b))),
                 "med_far_m":float(np.median(ds(a,c))),"raw":metric(z),"published_offsets":metric(w)}
        results[str(gate)]=rendered
    return dict(ids=IDS,calibration_sha256=cal_hash,ranges=entries,
        total_eligible_records=n,largest_age_s=max(x["gt-interp-age-tachy"] for x in rows),eligible_anchors=len(anchors),results=results)
if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),separators=(",",":"),sort_keys=True))
