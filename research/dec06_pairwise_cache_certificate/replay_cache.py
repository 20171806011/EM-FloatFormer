"""Exact mathematical margin certificates, tested numerically on public factory CSI."""
import json
from itertools import product
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dec06_factory_phase_proximity"))
from factory_replay import records, FILES, CONDITION

def disk(u,v):
    """Distance from u to {z v: |z|<=1}, along the last dimension."""
    sv=np.sum(abs(v)**2,axis=-1)
    dot=np.sum(v.conj()*u,axis=-1)
    d=abs(dot)
    z=np.divide(dot,np.maximum(sv,d),out=np.zeros_like(dot),where=np.maximum(sv,d)>0)
    w=u-z[...,None]*v
    return np.linalg.norm(w,axis=-1),w

def synthetic():
    rng=np.random.default_rng(202612061639)
    gen=lambda shape:rng.normal(size=shape)+1j*rng.normal(size=shape)
    a,b=gen((4096,4)),gen((4096,4))
    upper,w=disk(a,b); lower,_=disk(b,a)
    x=w/np.linalg.norm(w,axis=-1)[:,None]
    margin=lambda x: abs(np.sum(x.conj()*a,axis=-1))-abs(np.sum(x.conj()*b,axis=-1))
    e=float(np.max(abs(margin(x)-upper)))
    xx=gen((16,4096,4)); xx/=np.linalg.norm(xx,axis=-1)[:,:,None]
    mm=margin(xx)
    assert e<1e-12 and np.all(mm<=upper+1e-12) and np.all(mm>=-lower-1e-12)
    assert abs(disk(np.array([1,0],complex),np.array([0,1],complex))[0]-1)<1e-12
    for a,b in (([1,0],[2,0]),([0,0],[2,0]),([1j,2],[1, -2j])):
        upper0,_=disk(np.array(a,dtype=complex),np.array(b,dtype=complex))
        assert upper0<1e-12
    return {"projection_witnesses":4096,"feasible_directions":65536,"max_witness_error":e}

def evaluate(x,a,b,order,rng):
    # Internal axis order: triplet x array x tone x antenna.
    x,a,b=[v.transpose(0,1,3,2) for v in (x,a,b)]
    margins=abs(np.sum(x.conj()*a,axis=-1))-abs(np.sum(x.conj()*b,axis=-1))
    r=np.linalg.norm(x,axis=-1)
    negative=r*disk(b,a)[0]
    positive=r*disk(a,b)[0]
    naive_negative=r*np.linalg.norm(b,axis=-1)
    naive_positive=r*np.linalg.norm(a,axis=-1)
    assert np.all(negative<=naive_negative+1e-12) and np.all(positive<=naive_positive+1e-12)
    pad=1e-10
    sum_at=lambda q,ix:q[:,:,ix].sum(axis=(1,2))/4
    full=sum_at(margins,np.arange(64))
    strict_sign=lambda t: (t>pad).astype(int)-(t< -pad).astype(int)
    target_sign=strict_sign(full)
    def summary(lo,hi):
        assert np.all(lo<=full+pad) and np.all(hi>=full-pad)
        pos=lo>pad; neg=hi< -pad
        assert np.all(target_sign[pos]==1) and np.all(target_sign[neg]==-1)
        return {"certified":int(pos.sum()+neg.sum()),"physical_near_first_given_certified":int(pos.sum()),
                "physical_far_first_given_certified":int(neg.sum()),
                "mean_width":float(np.round(np.mean(hi-lo),9))}
    out={}
    for k in (0,16,32,48,56,64):
        keep,omit=order[:k],order[k:]
        m=sum_at(margins,keep)
        lo0=m-sum_at(naive_negative,omit); hi0=m+sum_at(naive_positive,omit)
        lo=m-sum_at(negative,omit); hi=m+sum_at(positive,omit)
        out[str(k)]={"separate":summary(lo0,hi0),"shared":summary(lo,hi),
                     "anchor_bytes_float64":4*(k*16*16+(64-k)*8)}
        if k in (32,48):
            width=(negative+positive).sum(axis=1)/4
            energy=np.sum(r*r,axis=1)
            choices={"first_omitted":np.full(len(x),min(omit)),
              "uniform_random":rng.choice(omit,size=len(x)),
              "largest_energy":omit[np.argmax(energy[:,omit],axis=1)],
              "largest_pair_width":omit[np.argmax(width[:,omit],axis=1)]}
            released={}
            for name,choice in choices.items():
                ix=np.arange(len(x))
                pull=lambda v: v[ix,:,choice].sum(axis=1)/4
                g=pull(margins); qlo,qhi=lo+pull(negative)+g, hi-pull(positive)+g
                assert np.max(abs(hi-lo-(qhi-qlo)-width[ix,choice]))<pad
                released[name]=summary(qlo,qhi)
            out[str(k)]["with_one_old_tone"]=released
    return {"n":len(x),"full_near_first":int((target_sign>0).sum()),"full_far_first":int((target_sign<0).sum()),
       "full_tied":int((target_sign==0).sum()),"levels":out}

def run(root):
    order=np.random.default_rng(202612061638).permutation(64)
    rng_read=np.random.default_rng(202612061640)
    root=Path(root)
    aidx=[]; names=[]; data=[]
    for r,j in product(FILES,range(1,17)):
        rows,_=records(root/f"{r}-{j:02}.bin")
        if rows: aidx.append(len(data)+len(rows)//2)
        data+=rows; names+=[r]*len(rows)
    p=np.stack([x["pos-tachy"][:2] for x in data]); z=np.stack([x["csi"] for x in data])
    names=np.asarray(names)
    report={}
    prior_path=Path(__file__).resolve().parent.parent/"dec06_factory_phase_proximity"/"results.json"
    prior=json.loads(prior_path.read_text())
    for gate,seed in ((.6,20261206160),(1.5,20261206161)):
        rng=np.random.default_rng(seed); rr={}
        for a in aidx:
            r=names[a]; dist=np.linalg.norm(p-p[a],axis=1)
            for s in FILES:
                if s==r: continue
                b=np.flatnonzero((names==s)&(dist<=gate))
                c=np.flatnonzero((names==s)&(dist>=2.5)&(dist<=7))
                if not len(b) or not len(c): continue
                group=CONDITION[r] if CONDITION[r]==CONDITION[s] else "changed_wall"
                rr.setdefault(group,[]).append((a,rng.choice(b),rng.choice(c)))
        for group,trip in rr.items():
            a,b,c=np.asarray(trip).T
            x=evaluate(z[a],z[b],z[c],order,rng_read)
            old=prior["results"][str(gate)][group]
            assert x["n"]==old["triplets"]
            assert x["full_near_first"]+.5*x["full_tied"]==old["raw"]["aggregate"]["per_tone_spatial"]["score"]
            x["anchors"]=len(np.unique(a))
            x["unordered_file_pairs"]=len({tuple(sorted((names[y],names[w]))) for y,w in zip(a,b)})
            report.setdefault(str(gate),{})[group]=x
    return {"tone_order":order.tolist(),"synthetic":synthetic(),"numbers":report}

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),separators=(",",":"),sort_keys=True))
