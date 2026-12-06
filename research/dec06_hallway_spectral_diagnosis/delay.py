"""Diagnostic replay of the same hallway cases, with spectral phase restored."""
import json
from itertools import product
from pathlib import Path
import sys
import numpy as np
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"dec06_hallway_cache_holdout"))
from hallway import FILES, fr, encode

def similarities(x,y):
    # Input: record × array × tone × antenna
    c=np.sum(x.conj()*y,axis=-1)
    return np.stack([abs(c.sum(axis=2)),np.max(abs(np.fft.fft(c,axis=2)),axis=2),
       abs(c).sum(axis=2)],axis=1)

def canary():
    p=np.zeros((2,64,32),complex)
    p[:,0:3,0]=1/np.sqrt(3)
    q=p.copy();q[:,2,0]*=-1
    for bits in (2,4,6,8):
        zp,rp,sp=encode(p,bits)
        zq,rq,sq=encode(q,bits)
        assert np.array_equal(zp,zq) and np.array_equal(rp,rq) and sp==sq
        # Independently verify equality of every packed field using the
        # serialized coordinates, scale, and tag reconstruction.
        s=np.float32(1/np.sqrt(3))
        lim=(1<<(bits-1))-1
        def wire(z,r):
            scales=np.zeros((2,64),dtype="<f4")
            # Match the outward scale from the codec.
            scales[:,0:3]=np.nextafter(s,np.float32(np.inf)) if float(s)<float(1/np.sqrt(3)) else s
            c=np.stack((z.real,z.imag),axis=-1).reshape(2,64,64)
            k=np.rint(np.divide(c,scales[...,None],out=np.zeros_like(c),where=scales[...,None]!=0)*lim).astype(int)
            d=((k[...,None]+lim)>>np.arange(bits))&1
            return np.packbits(d.reshape(-1),bitorder="little").tobytes()+scales.tobytes()+r.astype("<f4").tobytes()
        wp,wq=wire(zp,rp),wire(zq,rq)
        assert len(wp)==sp and wp==wq
    one=similarities(p[None],p[None])[0]
    two=similarities(p[None],q[None])[0]
    assert np.allclose(one[1],1) and np.allclose(two[1],np.sqrt(5)/3) and np.allclose(two[2],1)
    return {"full_delay_self":float(np.round(one[1,0],12)),
        "full_delay_cross":float(np.round(two[1,0],12)),"identical_packed_fields":[2,4,6,8],"closure_signs":[1,-1]}

def run(root):
    root=Path(root); xyz=[]; z=[]; ids=[]; anchors=[]
    for f,j in product(FILES,range(1,13)):
        rows,_=fr.records(root/f"{f}-{j:02}.bin")
        if rows: anchors.append(len(z)+len(rows)//2)
        z += [x["csi"].transpose(0,2,1) for x in rows]
        xyz += [x["pos-tachy"][:2] for x in rows]
        ids += [f]*len(rows)
    z=np.stack(z);xyz=np.stack(xyz);ids=np.array(ids)
    r=np.random.default_rng(202612061840)
    shape=(len(z),2,1,1)
    on_grid=np.exp(1j*(r.uniform(-np.pi,np.pi,shape)+2*np.pi*r.integers(-2,3,shape)*np.arange(64)[None,None,:,None]/64))
    arbitrary=np.exp(1j*r.uniform(-np.pi,np.pi,(len(z),2,64,1)))
    arms=dict(original=z,on_grid_ramp=z*on_grid,per_tone_scramble=z*arbitrary)
    old=json.loads((ROOT/"dec06_hallway_cache_holdout"/"results.json").read_text())
    out={}
    names=("raw_coherent","grid_delay","per_tone")
    for band,lo,hi,seed in (("easy",2.5,7.,202612061801),("hard",.75,1.5,202612061802)):
        rng=np.random.default_rng(seed); groups={}
        for a in anchors:
            d=np.linalg.norm(xyz-xyz[a],axis=1)
            for f in FILES:
                if f==ids[a]: continue
                n=np.flatnonzero((ids==f)&(d<=.6))
                v=np.flatnonzero((ids==f)&(d>=lo)&(d<=hi))
                if not len(n) or not len(v): continue
                group="repeat" if {ids[a],f}=={"dc31","dc32"} else "cross_path"
                groups.setdefault(group,[]).append((a,rng.choice(n),rng.choice(v)))
        res={}
        for group,trip in groups.items():
            a,b,c=np.asarray(trip).T
            base=old["results"][band][group]
            assert len(trip)==base["n"] and len(np.unique(a))==base["anchors"]
            raw={k:np.stack([similarities(z[a],z[b]),similarities(z[a],z[c])]) for k,z in arms.items()}
            s=raw["original"]
            d0=(s[0]-s[1]).mean(axis=2)[:,2]
            assert (d0>1e-6).sum()==base["per_tone_full"]["near_first"]
            assert np.all(abs(d0)>1e-6)
            for arm,j in (("on_grid_ramp",1),("on_grid_ramp",2),("per_tone_scramble",2)):
                assert np.max(abs(raw[arm][:,:,j]-s[:,:,j]))<1e-12
            def count(v):
                good=v>1e-6
                bad=v< -1e-6
                return {"near_first":int(good.sum()),"far_first":int(bad.sum()),"ties":int((~(good|bad)).sum()),
                   "wrong_to_right":int(((d0<0)&good).sum()),"right_to_wrong":int(((d0>0)&bad).sum())}
            res[group]={"n":len(a),"anchors":len(np.unique(a)),"arms":{
               k:{n:count((v[0]-v[1])[:,j].mean(axis=1)) for j,n in enumerate(names)} for k,v in raw.items()},
               "single_array_original":{
                  str(i):{n:count((s[0]-s[1])[:,j,i]) for j,n in enumerate(names)} for i in range(2)}}
        out[band]=res
    return {"results":out,"canary":canary()}
if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),separators=(",",":"),sort_keys=True))
