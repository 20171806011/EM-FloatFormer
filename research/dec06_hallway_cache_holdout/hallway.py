"""Independent-site holdout for the frozen cache/readout mechanism."""
import json
from itertools import product
from pathlib import Path
import sys
import numpy as np
ROOT=Path(__file__).resolve().parent.parent
for folder in ("dec06_shared_quantized_certificate","dec06_factory_phase_proximity"):
    sys.path.insert(0,str(ROOT/folder))
import factory_replay as fr
from pair_joint import local
from exact_audit import ints, scale, vector, tag_ok
FILES=("dc31","dc32","dc33","dc34")
IDS={f:f"10.18419/DARUS-3831/{i}" for f,i in zip(FILES,range(12,16))}
SHAPE=(2,64,32)
FR_ASSIGN=np.array([
 [58,12,24,29,16,2,33,38,57,7,45,18,42,52,28,21,63,13,55,37,46,50,43,51,34,9,36,32,22,62,39,10],
 [60,54,6,17,49,20,5,19,40,8,0,27,41,25,23,56,44,53,61,59,48,35,1,26,3,11,47,30,14,4,15,31]
])
fr.ASSIGN=FR_ASSIGN
assert sorted(FR_ASSIGN.ravel())==list(range(64))
from wire_replay import upper32, coords
# Same existing wire arithmetic with a different documented block shape.
def encode(z,b):
    assert z.shape==SHAPE
    pivot=np.take_along_axis(z,np.argmax(abs(z),axis=-1)[...,None],axis=-1)
    rotate=np.divide(pivot.conj(),abs(pivot),out=np.ones_like(pivot),where=abs(pivot)>0)
    v=coords(z*rotate)
    s=upper32(np.max(abs(v),axis=-1))
    L=(1<<(b-1))-1
    q=np.rint(np.divide(v,s[...,None],out=np.zeros_like(v),where=s[...,None]>0)*L).astype(np.int16)
    assert np.max(abs(q))<=L
    u=q.astype(float)/L*s[...,None].astype(float)
    r=upper32(np.linalg.norm(v-u,axis=-1)+1e-12)
    block=np.packbits((((q[...,None]+L)>>np.arange(b))&1).reshape(-1),bitorder="little").tobytes()
    wire=block+s.tobytes()+r.tobytes()
    n=1024*b
    assert len(wire)==n+1024
    bits=np.unpackbits(np.frombuffer(wire,dtype=np.uint8,count=n),bitorder="little").reshape(2,64,64,b)
    qi=np.sum(bits*(1<<np.arange(b)),axis=-1)-L
    ss=np.frombuffer(wire,dtype="<f4",count=128,offset=n).reshape(2,64)
    rr=np.frombuffer(wire,dtype="<f4",count=128,offset=n+512).reshape(2,64)
    uu=qi.astype(float)/L*ss[...,None].astype(float)
    assert np.array_equal(u,uu) and np.array_equal(rr,r)
    return uu[...,::2]+1j*uu[...,1::2],rr.astype(float),len(wire)

def audit_tags(x,u,r):
    k=scale(x,u,r)
    xr,xi=ints(x,k); ur,ui=ints(u,k); rs=np.ldexp(r,k)
    count=0
    for a,b,c,d,t in zip(xr.reshape(-1,32),xi.reshape(-1,32),
                         ur.reshape(-1,32),ui.reshape(-1,32),rs.reshape(-1)):
        assert int(t)==t and tag_ok(vector(a,b),vector(c,d),int(t))
        count+=1
    return count

def test(root):
    root=Path(root); anchors=[]; z=[]; ids=[]; pos=[]; mani={}
    assert fr.crc(b"123456789")==0xe3069283
    for f,j in product(FILES,range(1,13)):
        fn=f"{f}-{j:02}.bin"
        rows,h=fr.records(root/fn)
        if rows: anchors.append(len(z)+len(rows)//2)
        z.extend(x["csi"].transpose(0,2,1) for x in rows)
        pos.extend(x["pos-tachy"][:2] for x in rows)
        ids.extend([f]*len(rows));mani[fn]={"sha256":h,"valid":len(rows)}
    z=np.stack(z); pos=np.stack(pos); ids=np.array(ids)
    ai={a:i for i,a in enumerate(anchors)}
    data={}
    audits={}
    for bit in (4,6):
        rec,tag,sizes=zip(*(encode(z[a],bit) for a in anchors))
        xx,tt=np.stack(rec),np.stack(tag)
        audits[bit]=audit_tags(z[anchors],xx,tt)
        data[bit]=(xx,tt,sizes[0])
    result={}
    for band,fmin,fmax,seed in (("easy",2.5,7.,202612061801),("hard",.75,1.5,202612061802)):
        rng=np.random.default_rng(seed); groups={}
        for a in anchors:
            dist=np.linalg.norm(pos[a]-pos,axis=1)
            for f in FILES:
                if f==ids[a]: continue
                n=np.flatnonzero((ids==f)&(dist<=.6))
                m=np.flatnonzero((ids==f)&(dist>=fmin)&(dist<=fmax))
                if not len(n) or not len(m): continue
                group="repeat" if {ids[a],f}=={"dc31","dc32"} else "cross_path"
                groups.setdefault(group,[]).append((a,rng.choice(n),rng.choice(m)))
        rr={}
        for group in ("repeat","cross_path"):
            trip=groups.get(group,[])
            top={"n":len(trip),"anchors":len({a for a,b,c in trip}),
                 "directed_paths":{f"{r}->{s}":int(sum(ids[a]==r and ids[b]==s for a,b,_ in trip))
                         for r,s in product(FILES,repeat=2) if any(ids[a]==r and ids[b]==s for a,b,_ in trip)}}
            if top["anchors"]<6:
                rr[group]={**top,"scored":False};continue
            a,b,c=np.asarray(trip).T;i=np.asarray([ai[x] for x in a])
            x,y,w=z[a],z[b],z[c]
            margin=lambda v:(abs(np.sum(v.conj()*y,axis=-1))-abs(np.sum(v.conj()*w,axis=-1))).sum(axis=(1,2))/2
            amp=lambda p,q: (np.abs(p)*np.abs(q)).sum(axis=(1,2,3))/2
            actual=margin(x)
            sign=lambda q:(q>1e-6).astype(int)-(q< -1e-6).astype(int)
            quant={}
            for bit,(rec,tag,size) in data.items():
                mid=margin(rec[i])
                d={"bytes":size,"agrees_full":int((sign(mid)==sign(actual)).sum()),
                   "near_first":int((sign(mid)>0).sum()),"ties":int((sign(mid)==0).sum())}
                for key,mode in (("separate",False),("shared",True)):
                    low,high=local(rec[i],y,w,tag[i],mode)
                    lo,hi=low.sum(axis=(1,2))/2,high.sum(axis=(1,2))/2
                    assert np.all(lo<=actual+1e-10) and np.all(actual<=hi+1e-10)
                    pp,nn=lo>1e-10,hi< -1e-10
                    assert np.all(actual[pp]>0) and np.all(actual[nn]<0)
                    d[key]={"certified":int(pp.sum()+nn.sum()),"near_first_certified":int(pp.sum())}
                assert d["separate"]["certified"]<=d["shared"]["certified"]
                quant[bit]=d
            order=lambda q:dict(near_first=int((sign(q)>0).sum()),ties=int((sign(q)==0).sum()))
            rr[group]={**top,"scored":True,"per_tone_full":order(actual),"amplitude_full":order(amp(x,y)-amp(x,w)),
               "median_distances_m":[round(float(np.median(np.linalg.norm(pos[a]-pos[q],axis=1))),7) for q in (b,c)],
               "quantized":quant}
        result[band]=rr
    return {"ids":IDS,"manifest":mani,"results":result,"anchors":len(anchors),"valid_frames":len(z),
            "exact_tag_audits":audits}
if __name__=="__main__":
    print(json.dumps(test(sys.argv[1]),sort_keys=True,separators=(",",":")))
