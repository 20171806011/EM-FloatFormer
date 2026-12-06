"""Separates transferred spectral shape from cross-array broadband power."""
import hashlib
import json
from pathlib import Path
import struct
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dec06_dichasus_cross_view"))
from cross_view import frame, mask, crc

RUNS=(51,52,53,54,56)
TEST=(54,56)

def arrays(location):
    raw=(Path(location)/"spec.json").read_bytes()
    spec=json.loads(raw)
    assert spec["identifier"]=="dichasus-0d5x"
    assign=np.asarray([np.ravel(x["assignments"]) for x in spec["antennas"]])
    assert assign.shape==(2,16) and sorted(assign.ravel())==list(range(32))
    return assign,hashlib.sha256(raw).hexdigest()

def slice_features(path,assign):
    raw=Path(path).read_bytes()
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

    found=None
    for j in range(270352):
        found=packet(j)
        if found is not None:
            break
    assert found is not None
    timer=[]; powers=[]
    for i in range(60):
        part,p=found
        f=frame(part)
        c=f["csi"].astype(np.float64)[assign].reshape(2,16,4,256,2)
        a=(c*c).sum(axis=-1).mean(axis=(1,3))
        assert np.isfinite(a).all() and (a>0).all()
        timer.append(f["time"])
        powers.append(a)
        if i<59:
            found=packet(p)
            assert found is not None
    timer=np.asarray(timer)
    idx=np.argsort(timer,kind="stable")
    tms=timer[idx]
    assert np.isfinite(tms).all() and np.all(np.diff(tms)>0)
    val=np.stack(powers)[idx].reshape(15,4,2,4)
    db=10*np.log10(val)
    broadband=10*np.log10(val.mean(axis=-1))
    shape=db-db.mean(axis=-1,keepdims=True)
    shape_delta=shape[:,2:].mean(axis=1)-shape[:,:2].mean(axis=1)
    total_delta=broadband[:,2:].mean(axis=1)-broadband[:,:2].mean(axis=1)
    context=shape[:,:2].mean(axis=1).reshape(15,8)
    return dict(context=context,source_total=total_delta[:,0:1],source_shape=shape_delta[:,0],
         target_shape=shape_delta[:,1],target_total=total_delta[:,1:2]),dict(
         sha256=hashlib.sha256(raw).hexdigest(),first_complete_offset=j,start_time=float(tms[0]),end_time=float(tms[-1]))

def matrix(r,kind,offset=False):
    def use(v):return np.roll(v,-1,axis=0) if offset else v
    if kind==0:return r["context"]
    if kind==1:return np.column_stack([r["context"],use(r["source_total"])])
    return np.column_stack([r["context"],use(r["source_total"]),use(r["source_shape"])])

def fit(x,y):
    mu=x.mean(0);s=np.maximum(x.std(0),1.e-8);b=y.mean(0)
    z=(x-mu)/s
    w=np.linalg.solve(z.T@z/len(z)+.10*np.eye(z.shape[1]), z.T@(y-b)/len(z))
    return lambda x:b+((x-mu)/s)@w

def round_err(x):
    return float(np.round(np.mean(x),10))

def score(r,models,y_name):
    out={k:(p-r[y_name])**2 for k,p in {
        "zero":np.zeros_like(r[y_name]),"context":models[0](matrix(r,0)),
        "context_and_broadband":models[1](matrix(r,1)),
        "context_broadband_and_shape":models[2](matrix(r,2)),
        "offset_broadband_and_shape":models[2](matrix(r,2,offset=True))}.items()}
    return out

def run(old,new):
    assign,spec=arrays(old)
    a,g=arrays(new)
    assert np.array_equal(a,assign) and g==spec
    data={};manifest={}
    assert crc(b"123456789")==0xe3069283
    for r in RUNS:
        q=[slice_features(Path(new if r in TEST else old)/f"r{r}-{j}.bin",assign) for j in (1,2,3)]
        data[r]=[x for x,_ in q]
        manifest[r]=[m for _,m in q]
    parts=[d for r in RUNS if r not in TEST for d in data[r]]
    train={k:np.concatenate([p[k] for p in parts],axis=0) for k in parts[0]}
    reports={}
    for y in ("target_shape","target_total"):
        models=[fit(matrix(train,i),train[y]) for i in range(3)]
        reports[y]={}
        for r in TEST:
            ss=[score(v,models,y) for v in data[r]]
            reports[y][r]=dict(blocks=45,per_slice=[{k:round_err(x) for k,x in s.items()} for s in ss],
                aggregate={k:round_err(np.concatenate([s[k] for s in ss],axis=0)) for k in ss[0]})
    return dict(spec=spec,range_manifest=manifest,train_blocks=len(train["context"]),reports=reports)

if __name__=="__main__":
    assert len(sys.argv)==3
    print(json.dumps(run(*sys.argv[1:]),sort_keys=True,indent=2,allow_nan=False))
