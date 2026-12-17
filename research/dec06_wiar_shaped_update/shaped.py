"""A same-one-anchor, frequency-dependent update vs matched no-read baselines."""
import hashlib
import json
from collections import Counter
from pathlib import Path
import re
import sys

import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "dec05_wiar_transfer"))
from transfer import cls, LAGS, KEEP, PANELS, ANCHOR, records, HASHES
from rarread import members

DIGESTS = dict(HASHES,A="a0f0a86d4d9d111fdd058dbef0d90a2e814484822f41a4f626dd10b850b306bb",
    B="d1cf536d7695bb6f20442575c8a83d51a998d89b3e24046d19ca17086415106f",
    C="217afeb874b810d26461e1f84c5695b0ce537ed722a2d0446eb690fd4b89b95a",
    F="97675071879f9381f6df85bd027eb66eb564f8511d2eef1da1591e4a516a8d3d")
COLS=np.searchsorted(KEEP,PANELS)

def examples(group,path):
    digest=hashlib.sha256(Path(path).read_bytes()).hexdigest()
    assert digest==DIGESTS[group]
    counts=Counter()
    meta,old,past,targets,thresholds=[],[],[],[],[]
    selected={}
    for name,raw in members(path):
        a,j=map(int,re.search(r"a(\d+)_(\d+)",Path(name).name).groups())
        if a not in range(12,17):
            continue
        assert (a,j) not in selected
        counts["trials_total"]+=1
        try:
            frames=list(records(raw))
        except AssertionError:
            counts["trial_frame_failures"]+=1
            selected[a,j]=None
            continue
        if len(frames)<49 or not all(t==1 for _,t,_ in frames):
            counts["trial_mode_or_length_failures"]+=1
            selected[a,j]=None
            continue
        selected[a,j]=np.abs(np.stack([v for _,_,v in frames]))
    n={"A":30,"B":30,"C":30,"D":20,"E":20,"F":10}[group]
    assert set(selected)=={(a,j) for a in range(12,17) for j in range(1,n+1)}
    for (a,j),data in sorted(selected.items()):
        if data is None:
            continue
        counts["trials_used"]+=1
        for i in range(32,len(data)-16,32):
            cur=data[i]
            sc=np.sqrt(np.mean(cur[KEEP]**2))
            if not sc or not cur[ANCHOR]:
                counts["skipped_opportunities"]+=1
                continue
            meta.append((a,j))
            cur=cur/sc
            old.append(cur)
            past.append(data[i-4:i].mean(axis=0)/sc)
            targets.append(data[i+np.array(LAGS)]/sc)
            thresholds.append(np.quantile(cur[KEEP],[1/3,2/3],method="linear"))
    counts["opportunities"]=len(meta)
    return tuple(np.asarray(x) for x in (meta,old,past,targets,thresholds)),dict(counts)

def features(old,past,k):
    return np.column_stack([old[:,k],old[:,k]-past[:,k],
        old[:,ANCHOR],old[:,ANCHOR]-past[:,ANCHOR]])

def fit(x,y):
    """Center/scale by training data; preserve intercept."""
    mu=x.mean(0); sd=np.maximum(x.std(0),1.e-8)
    z=(x-mu)/sd
    ym=y.mean()
    beta=np.linalg.solve(z.T@z/len(z)+.01*np.eye(z.shape[1]),z.T@(y-ym)/len(z))
    return ym,mu,sd,beta

def predict(model,x):
    ym,mu,sd,beta=model
    return ym+((x-mu)/sd)@beta

def train(old,past,truth):
    x=features(old,past,ANCHOR)[:,(0,1)]
    dz=truth[:,ANCHOR]-old[:,ANCHOR]
    anchor=fit(x,dz)
    innovation=dz-predict(anchor,x)
    base=[fit(features(old,past,k),truth[:,k]) for k in KEEP]
    resid=truth[:,KEEP]-np.column_stack([predict(b,features(old,past,k)) for b,k in zip(base,KEEP)])
    den=np.mean(innovation**2)+.01
    shape=np.mean(innovation[:,None]*resid,axis=0)/den
    direction=old[:,KEEP]*innovation[:,None]
    common=np.mean(direction*resid)/(np.mean(direction**2)+.01)
    return anchor,base,shape,float(common)

def shuffle_map(meta):
    out=np.full(len(meta),-1)
    for a in np.unique(meta[:,0]):
        js=np.unique(meta[meta[:,0]==a,1])
        assert len(js)>=2
        for j,j_next in zip(js,np.roll(js,-1)):
            k=np.flatnonzero((meta[:,0]==a)&(meta[:,1]==j))
            s=np.flatnonzero((meta[:,0]==a)&(meta[:,1]==j_next))
            out[k]=s[np.arange(len(k))%len(s)]
    assert np.all(out>=0) and (meta[:,0]==meta[out,0]).all() and (meta[:,1]!=meta[out,1]).all()
    return out

def score(y,p,t):
    y_grade=(y[:,:,None]>=t[:,None,:]).sum(-1)
    p_grade=(p[:,:,None]>=t[:,None,:]).sum(-1)
    return dict(nmse=float(np.round(np.mean((y-p)**2),12)),bins_correct=int((y_grade==p_grade).sum()),
        panels_correct=int((np.sort(y_grade[:,COLS],axis=-1)==np.sort(p_grade[:,COLS],axis=-1)).all(-1).sum()))

def projections(meta,old,past,future_anchor,model):
    anchor,base,shape,common=model
    innovation=future_anchor-old[:,ANCHOR]-predict(anchor,features(old,past,ANCHOR)[:,(0,1)])
    base_hat=np.column_stack([predict(b,features(old,past,k)) for b,k in zip(base,KEEP)])
    arms={
        "retain":old[:,KEEP],
        "raw_scalar":old[:,KEEP]*(future_anchor/old[:,ANCHOR])[:,None],
        "learned_no_read":base_hat,
        "learned_common_direction":base_hat+common*innovation[:,None]*old[:,KEEP],
        "shaped_real":base_hat+innovation[:,None]*shape[None,:],
        "shaped_mismatched":base_hat+innovation[shuffle_map(meta),None]*shape[None,:],
    }
    return {k:np.maximum(v,0) for k,v in arms.items()}

def evaluate(data,model,ix):
    meta,old,past,targets,t=data
    y=targets[:,ix]
    arms=projections(meta,old,past,y[:,ANCHOR],model)
    return {k:score(y[:,KEEP],v,t) for k,v in arms.items()}

def run(paths):
    groups="ABCDEF"
    data={};counts={}
    for g,p in zip(groups,paths):
        data[g],counts[g]=examples(g,p)
    old,past,targets=(np.concatenate([data[g][i] for g in "BDEF"]) for i in (1,2,3))
    result={}
    params={}
    for i,l in enumerate(LAGS):
        model=train(old,past,targets[:,i])
        params[l]={"shape":model[2].round(12).tolist(),"common":round(model[3],12)}
        result[l]={g:evaluate(data[g],model,i) for g in "AC"}
    return dict(sha256=DIGESTS,counts=counts,fit_groups="BDEF",test_groups="AC",coefficients=params,results=result)

if __name__=="__main__":
    assert len(sys.argv)==7
    print(json.dumps(run(sys.argv[1:]),sort_keys=True,indent=2,allow_nan=False))
