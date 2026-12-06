"""Exact-budget old-only routing in a measured WiAR replay."""
from fractions import Fraction
from pathlib import Path
import json
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"dec06_wiar_shaped_update"))
import shaped as su

TRAIN="BDEF"
TEST="AC"


def X(data):
    _,old,past,_,limits=data
    drift=np.abs(old-past)
    dist=np.abs(old[:,su.KEEP,None]-limits[:,None,:]).min(axis=2)
    edges=np.quantile(dist,[.1,.25,.5,.75],axis=1,method="linear").T
    return np.column_stack((drift[:,su.KEEP].mean(axis=1),drift[:,su.ANCHOR],
                           old[:,su.ANCHOR],edges,
                           np.abs(np.diff(old[:,su.KEEP],axis=1)).mean(axis=1)))


def arrays(data,model,ix):
    meta,old,past,targets,t=data
    truth=targets[:,ix]
    # Same updater and forecast as the parent result. The anchor is only
    # consumed here to score the potential outcomes, not passed to X().
    chosen=su.projections(meta,old,past,truth[:,su.ANCHOR],model)
    def labels(x):
        grades=(x[:,:,None]>=t[:,None,:]).sum(axis=2)
        return np.sort(grades[:,su.COLS],axis=2)
    reference=labels(truth[:,su.KEEP])
    before=labels(chosen["learned_no_read"])
    after=labels(chosen["shaped_real"])
    B=np.all(before==reference,axis=2)
    R=np.all(after==reference,axis=2)
    h=(~B&R).sum(axis=1)
    d=(B&~R).sum(axis=1)
    return B.sum(axis=1),h,d,np.any(before!=after,axis=2).sum(axis=1)


def fit_model(data, names, i):
    old,past,future=(np.concatenate([data[g][j] for g in names]) for j in (1,2,3))
    return su.train(old,past,future[:,i])


def idx(v,k):
    return np.argsort(-v,kind="stable")[:k]


def summarize(packs,B,H,D,C,gain,change,drift):
    n=len(B); k=n//2
    net=H-D
    random=Fraction(int(net.sum())*k,n)
    def score(ii):
        ii=np.asarray(ii,int)
        subset=net[ii]
        result=dict(reads=len(ii), help_panels=int(H[ii].sum()), harm_panels=int(D[ii].sum()),
                    changed_panels=int(C[ii].sum()),net_panels=int(subset.sum()),
                    net_positive=int((subset>0).sum()),net_negative=int((subset<0).sum()),
                    valid_panels_correct=int(B.sum()+subset.sum()))
        assert result["net_panels"]==result["help_panels"]-result["harm_panels"]
        result["vs_random_expected_net"]=str(Fraction(result["net_panels"])-random)
        result["by_activity"]={str(a):dict(reads=int((mask:=packs[ii,0]==a).sum()),
                                           net_panels=int(subset[mask].sum()))
                               for a in np.unique(packs[:,0])}
        return result
    baseline=score(np.arange(n))
    out=dict(opportunities=n,base_correct=int(B.sum()),
             trial_files=len(set(map(tuple,packs))), budget=k,
             random_expected_net=str(random), always_read=baseline,
             fit_gain=score(idx(gain,k)), predict_change=score(idx(change,k)),
             raw_drift=score(idx(drift,k)), oracle=score(idx(net,k)))
    assert all(out[name]["reads"]==k for name in ("fit_gain","predict_change","raw_drift","oracle"))
    return out


def run(paths):
    parsed={}; counts={}
    for g,p in zip("ABCDEF",paths):
        parsed[g], counts[g]=su.examples(g,p)
    x={g:X(parsed[g]) for g in "ABCDEF"}
    data={}
    for i,lag in enumerate(su.LAGS):
        train={}
        for g in TRAIN:
            model=fit_model(parsed,TRAIN.replace(g,""),i)
            train[g]=arrays(parsed[g],model,i)
        Z=np.concatenate([x[g] for g in TRAIN])
        yf=np.concatenate([train[g][1]-train[g][2] for g in TRAIN])
        yc=np.concatenate([train[g][3] for g in TRAIN])
        gain_fit=su.fit(Z,yf)
        change_fit=su.fit(Z,yc)
        base_fit=fit_model(parsed,TRAIN,i)
        data[lag]={}
        for g in TEST:
            B,H,D,C=arrays(parsed[g],base_fit,i)
            gain=su.predict(gain_fit,x[g])
            change=su.predict(change_fit,x[g])
            data[lag][g]=summarize(parsed[g][0],B,H,D,C,gain,change,x[g][:,0])
    return dict(archive_sha256=su.DIGESTS,training=TRAIN,testing=TEST,counts=counts,lags=data)


if __name__=="__main__":
    assert len(sys.argv)==7
    print(json.dumps(run(sys.argv[1:]),sort_keys=True,separators=(",",":")))
