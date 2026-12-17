"""AReM six-byte trial-level order and offset controls."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile
import numpy as np

SHA="a328bd9f4a4017546c2359b371c1a820441e9e83346922fde3c3b058c7209000"
MODES=("absolute","spread","ordered","relative")
SEEDS=32
WINDOWS=48

def load(path):
    with Path(path).open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==SHA
    with ZipFile(path) as z:
        files=[]
        for name in sorted(z.namelist()):
            m=re.fullmatch(r"([a-z0-9]+)/dataset(\d+)\.csv",name)
            if not m: continue
            rows=[]
            for l in z.read(name).decode("ascii").splitlines():
                if not l.strip() or l.startswith("#"): continue
                rows.append(list(map(float,l.replace(","," ").split())))
            a=np.array(rows)
            assert a.shape[1]==7 and len(a) in (479,480) and np.isfinite(a).all()
            assert np.all(np.diff(a[:WINDOWS,0])==250) and np.all(np.diff(a[-WINDOWS:,0])==250)
            files.append((m[1],int(m[2]),a[:,[1,3,5]]))
    assert len(files)==88
    return files

def wire(x,mode):
    sd=x.std(1)
    if mode=="absolute":
        left=(x.mean(1)+16)/96
    elif mode=="relative":
        mu=x.mean(1)
        left=(mu-mu.mean(1,keepdims=True)+48)/96
    elif mode=="spread":
        r=np.quantile(x,[.1,.9],axis=1)
        left=(r[1]-r[0])/32
    elif mode=="ordered":
        left=np.sqrt(np.mean(np.diff(x,axis=1)**2,axis=1))/32
    else:
        raise ValueError(mode)
    raw=np.column_stack([left,sd/32])
    codes=np.rint(255*np.clip(raw,0,1)).astype(np.uint8)
    assert codes.shape[1]==6
    return np.frombuffer(codes.tobytes(),dtype=np.uint8).reshape(codes.shape),int(((raw<0)|(raw>1)).sum())

def score_codes(x,xt,y,fold):
    out=np.full(len(y),-1)
    xf=x.astype(float); xtf=xt.astype(float)
    for f in np.unique(fold):
        tr=fold!=f; te=~tr
        scale=np.maximum(xf[tr].std(0),1.)
        q=(xf[tr][None]-xtf[te][:,None,:])/scale
        ii=np.argsort((q*q).sum(2),axis=1,kind="stable")[:,:3]
        yy=y[tr][ii]
        count=(yy[:,:,None]==np.arange(y.max()+1)[None,None]).sum(1)
        out[te]=count.argmax(1)
    assert np.all(out>=0)
    return out

def one(x,y,fold):
    raw={m:wire(x,m) for m in MODES}
    combos={"clean":{m:[raw[m][0]] for m in MODES}}
    for level in (4,8):
        combos[f"offset_{level}"]={m:[] for m in MODES}
    combos["common_offset_8"]={m:[] for m in MODES}
    combos["shuffle"]={m:[] for m in MODES}
    combos["shuffle_train_test"]={"ordered":[]}
    for k in range(SEEDS):
        rng=np.random.default_rng(k)
        order=np.stack([rng.permutation(WINDOWS) for _ in x])
        z=x[np.arange(len(x))[:,None],order,:]
        zz={m:wire(z,m)[0] for m in MODES}
        assert all(np.array_equal(zz[m],raw[m][0]) for m in ("absolute","spread","relative"))
        for m in MODES:
            combos["shuffle"][m].append(zz[m])
        combos["shuffle_train_test"]["ordered"].append(zz["ordered"])
        d=rng.uniform(-1,1,size=(len(x),1,3))
        common=x+8*d[:,:,:1]
        for m in MODES:
            zz=wire(common,m)[0]
            if m!="absolute": assert np.array_equal(zz,raw[m][0])
            combos["common_offset_8"][m].append(zz)
        for level in (4,8):
            z=x+level*d
            zz={m:wire(z,m)[0] for m in MODES}
            assert all(np.array_equal(zz[m],raw[m][0]) for m in ("spread","ordered"))
            for m in MODES:
                combos[f"offset_{level}"][m].append(zz[m])
    scores={}
    for nm, group in combos.items():
        scores[nm]={}
        for m, xx in group.items():
            h=[]
            for z in xx:
                c=score_codes(z if nm=="shuffle_train_test" else raw[m][0],z,y,fold)
                h.append([(c[y==i]==i).sum().item() for i in np.unique(y)])
            a=np.array(h)
            scores[nm][m]=dict(correct_mean=float(a.sum(1).mean()),
                correct_range=[int(a.sum(1).min()),int(a.sum(1).max())],
                class_correct_mean=a.mean(0).tolist())
    return dict(scores=scores,clean_clipped_coordinates={m:d for m,(_,d) in raw.items()})

def run(path):
    files=load(path)
    names=sorted(set(r[0] for r in files))
    y=np.array([names.index(r[0]) for r in files])
    fold=np.array([r[1] for r in files])
    results={}
    for name, s in (("first",slice(0,WINDOWS)),("last",slice(-WINDOWS,None))):
        x=np.stack([r[2][s] for r in files])
        results[name]=one(x,y,fold)
    return dict(sha256=SHA,samples=WINDOWS,bytes=6,labels=names,label_counts=np.bincount(y).tolist(),
                seeds=SEEDS,results=results)

if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True))
