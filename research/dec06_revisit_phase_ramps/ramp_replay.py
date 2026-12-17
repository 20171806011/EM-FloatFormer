"""Run fixed similarity ladder on the original public cross-traverse triplets."""
import hashlib
import json
from itertools import product
from pathlib import Path
import sys
import numpy as np

PAR = Path(__file__).resolve().parent.parent / "dec06_geo_phase_revisit"
sys.path.insert(0,str(PAR))
from replay import parse

def run(root):
    root=Path(root)
    spec=json.loads((root/"spec.json").read_text())
    assert spec["identifier"]=="dichasus-0d5x"
    assign=np.asarray([np.ravel(x["assignments"]) for x in spec["antennas"]])
    assert assign.shape==(2,16) and sorted(assign.ravel())==list(range(32))
    rows=[]; runs=[]; anchors=[]; manifests={}
    for r,j in product(range(51,58),range(1,4)):
        b,meta=parse(root/f"r{r}-{j}.bin",assign)
        anchors+=list(range(len(rows),len(rows)+60,10))
        rows+=b; runs+=[r]*len(b)
        manifests[meta["path"]]=meta["sha256"]
    pos=np.stack([x[1] for x in rows]); z=np.stack([x[3] for x in rows]).reshape(-1,2,16,64).astype(np.complex128)
    runs=np.asarray(runs); rng=np.random.default_rng(20261206); trip=[]
    for a in anchors:
        dist=np.linalg.norm(pos[a]-pos,axis=1)
        for r in range(51,58):
            if r==runs[a]: continue
            b=np.flatnonzero((runs==r)&(dist<=.25))
            c=np.flatnonzero((runs==r)&(dist>=.75)&(dist<=2.0))
            if len(b) and len(c): trip.append((a,rng.choice(b),rng.choice(c)))
    a,b,c=np.asarray(trip).T
    assert len(trip)==119 and len(np.unique(a))==77
    prng=np.random.default_rng(2026120614)
    shape=(len(z),2,1,1)
    k=np.arange(64)/64
    jit={name:np.exp(1j*(prng.uniform(-np.pi,np.pi,shape)+2*np.pi*t*k))
         for name,t in (("integer_ramp",prng.integers(-2,3,shape)),
                        ("continuous_ramp",prng.uniform(-2,2,shape)))}
    jit["per_tone_phase"]=np.exp(1j*prng.uniform(-np.pi,np.pi,(len(z),2,1,64)))
    labels=("array_phase","array_grid_delay","per_tone_spatial","amplitude")
    def score(w,idx):
        x,y=w[a],w[idx]
        cs=np.sum(x.conj()*y,axis=2)
        aa=np.stack([np.abs(cs.sum(axis=2)),np.max(np.abs(np.fft.fft(cs,axis=2)),axis=2),
           np.abs(cs).sum(axis=2), (np.abs(x)*np.abs(y)).sum(axis=(2,3))],axis=2)
        assert np.min(np.diff(aa,axis=2))>=-1e-12
        return aa.mean(axis=1)
    def result(d):
        return {k:dict(wins=int((v>1e-6).sum()),ties=int((abs(v)<=1e-6).sum()),losses=int((v< -1e-6).sum()))
                for k,v in zip(labels,d.T)}
    out={}; cache={}
    for n,phase in {"original":1,**jit}.items():
        w=z*phase
        cache[n]=np.stack([score(w,b),score(w,c)])
        d=cache[n][0]-cache[n][1]
        out[n]={"pooled": result(d),"source_run":{str(r):result(d[runs[a]==r]) for r in range(51,58)}}
    assert out["original"]["pooled"]["array_phase"]==dict(wins=101,ties=0,losses=18)
    assert out["original"]["pooled"]["amplitude"]==dict(wins=83,ties=0,losses=36)
    discrepancies={}
    for n,ks in (("integer_ramp",(1,2,3)),("continuous_ramp",(2,3)),("per_tone_phase",(2,3))):
        diff=np.abs(cache[n][:,:,ks]-cache["original"][:,:,ks])
        assert np.max(diff)<1e-12
        discrepancies[n]={labels[j]:float(np.max(diff[:,:,i])) for i,j in enumerate(ks)}
    return {"triplets":len(trip),"unique_anchors":len(np.unique(a)),
            "triplet_indices_sha256":hashlib.sha256(np.asarray(trip,dtype="<i8").tobytes()).hexdigest(),
            "max_invariant_score_difference":discrepancies,
            "ranges_sha256":manifests,"metrics":out}

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True))
