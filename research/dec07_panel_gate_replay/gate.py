"""Two late, binary radio questions with a single offered follow-up window."""
import json
import sys
from collections import defaultdict
import numpy as np
from movement_parent import load, features, DIGEST

K=15
STATES=np.array([[0,0],[1,0],[0,1],[1,1]])

def neighbors(x, xt):
    # Scales fit only from development environments.
    s=np.maximum(x.std(0),.01)
    d=np.sum(((x[None]-xt[:,None])/s)**2,axis=2)
    return np.argsort(d,axis=1,kind="stable")[:,:K]

def output(ix, y):
    z=y[ix]
    c=np.stack([(z==i).sum(1) for i in range(4)],axis=1)
    assert np.all(c.sum(1)==K)
    return c

def decide(c):
    marg=c@STATES
    return (2*marg[:,0]>K).astype(int)+2*(2*marg[:,1]>K)

def record(old, new, ref, counts):
    idx=np.arange(len(ref)); z=(STATES[old]!=STATES[new])
    flips=z.sum(1)
    conf=np.where(STATES[new]==1,counts@STATES,K-counts@STATES)
    d=counts[idx,new]-counts[idx,old]
    p=(conf*z).sum(1)
    q=(conf*~z).sum(1)
    lo=np.where(flips==2,p-K,np.where(flips==1,2*np.maximum(0,p+q-K)-q,0))
    hi=np.where(flips==2,p-K,np.where(flips==1,2*np.minimum(p,q)-q,0))
    assert np.all((lo<=d)&(d<=hi))
    gates={"always_marginal":flips>0,"interval_gate":lo>0,"joint_pair_gate":d>0,
           "one_flip_keep":flips==2}
    actual=(new==ref).astype(int)-(old==ref)
    outcomes={}
    for label,group in [("ALL",np.ones(len(ref),bool))]+[(str(i),flips==i) for i in range(3)]:
        res=dict(n=int(group.sum()),old=int((group&(old==ref)).sum()),
                 predicted_net_num=int(d[group].sum()), observed_net=int(actual[group].sum()),
                 possible_ambiguous=int((group&(lo<0)&(hi>0)).sum()))
        for key, g in gates.items():
            a=group&g; pred=np.where(g,new,old)
            res[key]=dict(accept=int(a.sum()),help=int((a&(actual>0)).sum()),
                          harm=int((a&(actual<0)).sum()),panel=int((group&(pred==ref)).sum()),
                          bits=(STATES[pred[group]]==STATES[ref[group]]).sum(0).tolist())
        res["keep_old_bits"]=(STATES[old[group]]==STATES[ref[group]]).sum(0).tolist()
        outcomes[label]=res
    return outcomes

def run(path):
    rs=load(path)
    packed=[(x[:24],g) for x, _,g in rs if len(x)>=24]
    x=np.stack([x for x,g in packed]); group=np.array([g for x,g in packed])
    # Old window is anchors 1--4, first 16 samples; offered reread is
    # anchor 2 only, next 8. Hidden anchors are 3 and 4, next 8.
    old=features(x[:,:16,:]).reshape(len(x),-1)
    new=np.c_[old,features(x[:,16:24,1:2])[:,0,:]]
    hidden=x[:,16:24,2:4].mean(1)
    folds=[]
    for hold in sorted(set(group)):
        tr=group!=hold; te=~tr
        threshold=np.median(hidden[tr],axis=0)
        truth=((hidden>threshold)@np.array([1,2]))
        co=output(neighbors(old[tr],old[te]),truth[tr])
        cn=output(neighbors(new[tr],new[te]),truth[tr])
        all_out=record(decide(co),decide(cn),truth[te],cn)
        xt=new[te].copy()
        xt[:,-5:]=np.roll(xt[:,-5:],len(xt)//2,axis=0)
        sham=output(neighbors(new[tr],xt),truth[tr])
        sham_out=record(decide(co),decide(sham),truth[te],sham)
        folds.append(dict(held=int(hold),n=int(te.sum()),threshold=threshold.tolist(),groups=all_out,sham_groups=sham_out))
    return dict(data_sha256=DIGEST,neighbors=K,folds=folds)
if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True))
