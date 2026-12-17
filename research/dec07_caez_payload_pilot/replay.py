"""Matched-presence cross-week waveform / erased / mismatched controls."""
import json
import sys
import numpy as np
from scipy.spatial.distance import cdist
from extract import dataset
from prefix import N, SHA, payload

def load(folder,w):
    data,tail_sha=dataset(folder,w)
    count=data['samples_per_bin']
    x=payload(folder,w,count)
    keep=np.all(count[:N]>0,axis=1)
    y=data['pos'][:N][keep]
    t=data['timestamps'][:N][keep]
    assert np.isfinite(y).all() and np.isfinite(t).all() and np.all(np.diff(t)>0)
    a=np.abs(x[keep]).astype(np.float64).reshape(len(y),4,416)
    assert np.isfinite(a).all() and (a.max(axis=-1)>0).all()
    log=np.log(np.maximum(a,1e-6*a.max(axis=-1,keepdims=True)))
    x=(log-log.mean(axis=-1,keepdims=True)).reshape(len(y),-1)
    return x,y,t,data['ap_numbers'],data['ap_pos'],tail_sha

def score(p,y,med):
    if not len(y): return None
    e=np.linalg.norm(p-y,axis=1)
    a=p>=med; b=y>=med
    bal=[]
    for k in range(2):
        c=b[:,k]
        bal.append(None if(c.all() or (~c).all()) else round(float(
            ((a[c,k]==c[c]).mean()+(a[~c,k]==c[~c]).mean())/2),6))
    return dict(n=len(y),mean=round(float(e.mean()),6),median=round(float(np.median(e)),6),
                balanced_accuracy=bal, positive_rows=np.sum(b,axis=0).tolist())

def main(folder):
    x,y,t,aps,p,h = load(folder,1)
    x2,y2,t2,aps2,p2,h2 = load(folder,2)
    assert np.array_equal(aps,aps2) and np.array_equal(p,p2)
    near_rf=cdist(x2,x,'sqeuclidean').argmin(axis=1)
    near_xy=cdist(y2,y,'sqeuclidean').min(axis=1)**0.5
    med=np.median(y,axis=0)
    models={
        'full_waveform':y[near_rf],
        'erased':np.broadcast_to(y.mean(axis=0),y2.shape),
        'mismatch_half':np.roll(y[near_rf],len(y2)//2,axis=0),
        'mismatch_quarter':np.roll(y[near_rf],len(y2)//4,axis=0),
    }
    def panel(ix):
        return {name:score(pred[ix],y2[ix],med) for name,pred in models.items()}
    full=panel(np.arange(len(y2)))
    chunks=[panel(a) for a in np.array_split(np.arange(len(y2)),4)]
    subset=panel(near_xy<=0.75)
    print(json.dumps(dict(tail_sha=[h,h2],prefix_sha=SHA, prefix_rows_each=N, train_rows=len(y),
        test_rows=len(y2), train_span_seconds=round(float(t[-1]-t[0]),2),
        test_span_seconds=round(float(t2[-1]-t2[0]),2), mean_test_to_train_coordinate_distance=round(float(near_xy.mean()),6),
        full=full, by_contiguous_quarter=chunks, within_075m_train_coordinate=subset),sort_keys=True,indent=2))
if __name__=='__main__':
    main(sys.argv[1])
