"""Fixed later-window cross-week prediction from four signed gain bytes."""
import json
import sys
import numpy as np
from scipy.spatial.distance import cdist
from extract import dataset
from prefix import FIRST, END, SHA, payload

def load(folder, week):
    data, h = dataset(folder,week)
    c=data['samples_per_bin']
    keep=np.all(c[FIRST:END]>0,axis=1)
    x=payload(folder,week,c)[keep]
    y=data['pos'][FIRST:END][keep]
    t=data['timestamps'][FIRST:END][keep]
    assert np.isfinite(y).all() and np.isfinite(t).all() and np.all(np.diff(t)>0)
    a=np.abs(x).astype(np.float64).reshape(len(y),4,416)
    assert np.isfinite(a).all() and (a.max(axis=-1)>0).all()
    log=np.log(np.maximum(a,1e-6*a.max(axis=-1,keepdims=True)))
    shape=(log-log.mean(axis=-1,keepdims=True)).reshape(len(y),-1)
    strength=0.5*np.log(np.mean(a*a,axis=-1))
    centered=strength-strength.mean(axis=-1,keepdims=True)
    code=np.rint(4*centered).clip(-127,127).astype(np.int8)
    assert code.shape==(len(y),4) and code.nbytes==4*len(y)
    return {'shape':shape,'gain_float':centered,'gain_byte':code},y,t,keep,data,h

def predict(x,x2,y):
    d=cdist(x2,x,'sqeuclidean')
    # Include all references tied at kth distance. Capped codes can tie
    # often; arbitrary file order must not act as a positioning feature.
    kth=np.partition(d,7,axis=1)[:,7]
    take=(d<=kth[:,None]).astype(np.float64)
    return (take@y)/take.sum(axis=1,keepdims=True),take.sum(axis=1)

def score(pred,y,med):
    e=np.linalg.norm(pred-y,axis=1)
    b=y>=med; p=pred>=med
    ba=[]
    for j in range(2):
        q=b[:,j]
        ba.append(None if (q.all() or (~q).all()) else round(float(
            ((q[q]==p[q,j]).mean()+(q[~q]==p[~q,j]).mean())/2),6))
    return dict(n=len(y),mean=round(float(e.mean()),6),median=round(float(np.median(e)),6),
                balanced_accuracy=ba, positive_rows=np.sum(b,axis=0).tolist())

def main(folder):
    x,y,t,keep,a,h = load(folder,1)
    x2,y2,t2,keep2,b,h2 = load(folder,2)
    for field in ('ap_numbers','ap_pos'):
        assert np.array_equal(a[field],b[field])
    med=np.median(a['pos'],axis=0)
    models={'erased':np.broadcast_to(y.mean(axis=0),y2.shape)}
    ties={}
    for arm in x:
        p,ns=predict(x[arm],x2[arm],y)
        models[arm]=p
        ties[arm]=dict(mean=round(float(ns.mean()),5),max=int(ns.max()))
    def panel(indices):
        return {k:score(v[indices],y2[indices],med) for k,v in models.items()}
    dist=cdist(y2,y).min(axis=1)
    sub=dist<=0.75
    shifts={k:{str(div):score(np.roll(v,len(v)//div,axis=0),y2,med)
           for div in (2,4)} for k,v in models.items() if k!='erased'}
    print(json.dumps(dict(train_rows=len(y),test_rows=len(y2),row_interval=[FIRST,END],
        train_duration_seconds=round(float(t[-1]-t[0]),2),
        test_duration_seconds=round(float(t2[-1]-t2[0]),2),
        tail_sha=[h,h2],prefix_sha=SHA, exact_bytes_gain_arm=4,
        unique_4byte_codes=[len(np.unique(d['gain_byte'],axis=0)) for d in (x,x2)],
        n_selected_neighbors=ties, near_support_count=int(sub.sum()), full=panel(np.arange(len(y2))),
        near_support=panel(sub), by_block=[panel(u) for u in np.array_split(np.arange(len(y2)),4)],
        mismatched_control=shifts),sort_keys=True,indent=2))
if __name__=='__main__':
    main(sys.argv[1])
