"""Byte-exact cache experiment for the already-published factory replay."""
import json
from itertools import product
from pathlib import Path
import sys
import numpy as np
P=Path(__file__).resolve().parent.parent/"dec06_factory_phase_proximity"
sys.path.insert(0,str(P))
from factory_replay import records,FILES,CONDITION

def upper32(x):
    y=x.astype("<f4")
    return np.where(y.astype(np.float64)<x,np.nextafter(y,np.float32(np.inf)),y).astype("<f4")

def coords(z):
    return np.stack((z.real,z.imag),axis=-1).reshape(*z.shape[:-1],2*z.shape[-1])

def encode(z,b):
    # Inputs contain four arrays, 64 tones and 16 antennas in that order.
    pivot=np.take_along_axis(z,np.argmax(abs(z),axis=-1)[...,None],axis=-1)
    rotate=np.divide(pivot.conj(),abs(pivot),out=np.ones_like(pivot),where=abs(pivot)>0)
    u=z*rotate
    uv=coords(u)
    scale=upper32(np.max(abs(uv),axis=-1))
    assert np.all(scale.astype(float)>=np.max(abs(uv),axis=-1))
    L=2**(b-1)-1
    coord=np.divide(uv,scale[...,None],out=np.zeros_like(uv),where=scale[...,None]>0)
    idx=np.rint(coord*L).astype(np.int16)
    assert np.max(abs(idx))<=L
    dec=(idx.astype(float)/L)*scale[...,None].astype(float)
    eta=np.linalg.norm(uv-dec,axis=-1)
    tag=upper32(eta+1e-12) # empirical floating-point guard, not an interval arithmetic verifier
    bits=((idx[...,None]+L)>>np.arange(b))&1
    wire=np.packbits(bits.reshape(-1),bitorder="little").tobytes()
    shared=wire+scale.tobytes()
    extra=shared+tag.tobytes()
    assert len(shared)==1024*b+1024 and len(extra)==1024*b+2048
    zz,ss,rr=decode(extra,b)
    assert np.array_equal(coords(zz),dec) and np.array_equal(rr,tag)
    assert np.array_equal(ss,scale)
    bare,bscale,flag=decode(shared,b)
    assert flag is None and np.array_equal(bare,zz) and np.array_equal(bscale,ss)
    assert np.all(eta<=rr) and np.all(eta<=np.sqrt(32)*ss/(2*L)+1e-12)
    return zz, np.sqrt(32)*ss.astype(float)/(2*L),rr.astype(float),len(shared),len(extra)

def decode(w,b):
    L=2**(b-1)-1
    raw=np.frombuffer(w,dtype=np.uint8,count=1024*b)
    bits=np.unpackbits(raw,bitorder="little").reshape(4,64,32,b)
    idx=np.sum(bits*(1<<np.arange(b)),axis=-1)-L
    s=np.frombuffer(w,dtype="<f4",count=256,offset=1024*b).reshape(4,64)
    rr=(np.frombuffer(w,dtype="<f4",count=256,offset=1024*b+1024).reshape(4,64)
        if len(w)==1024*b+2048 else None)
    uv=(idx.astype(float)/L)*s[...,None].astype(float)
    return uv[...,::2]+1j*uv[...,1::2],s,rr

def run(root):
    old=json.loads((P/"results.json").read_text())
    p=[]; z=[]; names=[]; anchors=[]
    root=Path(root)
    for r,j in product(FILES,range(1,17)):
        block,_=records(root/f"{r}-{j:02}.bin")
        if block: anchors.append(len(p)+len(block)//2)
        p += [x["pos-tachy"][:2] for x in block]
        z += [x["csi"].transpose(0,2,1) for x in block]
        names += [r]*len(block)
    p=np.stack(p); z=np.stack(z); names=np.array(names)
    enc={}
    for bit in (2,3,4,6,8):
        all=[encode(z[x],bit) for x in anchors]
        rec,rad,tag,nbytes,tbytes=zip(*all)
        enc[bit]=(np.stack(rec),np.stack(rad),np.stack(tag),nbytes[0],tbytes[0])
    at={a:i for i,a in enumerate(anchors)}
    out={}
    for gate,seed in ((.6,20261206160),(1.5,20261206161)):
        rng=np.random.default_rng(seed); rr={}
        for a in anchors:
            r=names[a]; d=np.linalg.norm(p-p[a],axis=1)
            for s in FILES:
                if s==r: continue
                near=np.flatnonzero((names==s)&(d<=gate))
                far=np.flatnonzero((names==s)&(d>=2.5)&(d<=7))
                if not len(near) or not len(far): continue
                group=CONDITION[r] if CONDITION[r]==CONDITION[s] else "changed_wall"
                rr.setdefault(group,[]).append((a,rng.choice(near),rng.choice(far)))
        for group,trip in rr.items():
            a,b,c=np.asarray(trip).T; i=np.asarray([at[k] for k in a])
            ref=old["results"][str(gate)][group]
            assert len(a)==ref["triplets"] and len(np.unique(a))==ref["anchors"]
            actual,near,far=z[a],z[b],z[c]
            margin=lambda x: (abs(np.sum(x.conj()*near,axis=-1))-abs(np.sum(x.conj()*far,axis=-1))).sum(axis=(1,2))/4
            m0=margin(actual)
            assert int((m0>1e-6).sum())+.5*int((abs(m0)<=1e-6).sum())==ref["raw"]["aggregate"]["per_tone_spatial"]["score"]
            weights=(np.linalg.norm(near,axis=-1)+np.linalg.norm(far,axis=-1))/4
            q={"n":len(a),"anchors":len(np.unique(a)),"full_near_first":int((m0>1e-6).sum()),"bits":{}}
            for bit,(rec,rad,tag,nbytes,tbytes) in enc.items():
                m=margin(rec[i])
                scored={"near_first":int((m>1e-6).sum()),"ties":int((abs(m)<=1e-6).sum()),
                    "strict_agrees_full":int(((m*m0>0)&(abs(m)>1e-6)&(abs(m0)>1e-6)).sum())}
                for key,e,byte in (("grid",rad,nbytes),("tagged",tag,tbytes)):
                    bound=np.sum(e[i]*weights,axis=(1,2))
                    assert np.all(abs(m-m0)<=bound+1e-10)
                    cert=abs(m)>bound+1e-10
                    assert np.all(m[cert]*m0[cert]>0)
                    scored[key]={"anchor_bytes":byte,"certified":int(cert.sum()),
                       "certified_near_first":int((cert&(m>0)).sum()),
                       "mean_bound":float(np.round(bound.mean(),9))}
                q["bits"][bit]=scored
            out.setdefault(str(gate),{})[group]=q
    return {"anchors_encoded":len(anchors),"shape":[4,64,16],"cohorts":out}
if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),sort_keys=True,separators=(",",":")))
