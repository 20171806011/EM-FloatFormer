"""Fixed read budget: observe two APs and request one of two others."""
from itertools import combinations
import json
import sys
import numpy as np
from scipy.spatial.distance import cdist
from extract import dataset
from prefix import payload, INTERVAL, SHA, EXTENSION_SHA

def load(folder,w):
    a,h=dataset(folder,w)
    start,end=INTERVAL[w]
    counts=a['samples_per_bin']
    valid=np.all(counts[start:end]>0,axis=1)
    x=payload(folder,w,counts)[valid]
    y=a['pos'][start:end][valid]
    t=a['timestamps'][start:end][valid]
    assert np.isfinite(x).all() and np.isfinite(y).all() and np.isfinite(t).all() and np.all(np.diff(t)>0)
    return x,y,t,a,h

def quantize(a):
    return np.rint(4*a).clip(-127,127).astype(np.int8)

def encode(x, views):
    if x.shape[1]!=4: raise ValueError('input to encoder must be all archive slots')
    z=x[:,views]
    return quantize(z-z.mean(axis=1,keepdims=True))

def predict(train,y,test):
    d=cdist(test,train,'sqeuclidean')
    k=np.partition(d,7,axis=1)[:,7]
    take=(d<=k[:,None]).astype(np.float64)
    return (take@y)/take.sum(axis=1,keepdims=True)

def loss(pred,y):
    return np.linalg.norm(pred-y,axis=1)

def calibrate(x,y,g):
    x=encode(x,g)
    out=np.empty(len(y))
    for held in np.array_split(np.arange(len(y)),4):
        available=np.ones(len(y),bool); available[held]=False
        out[held]=loss(predict(x[available],y[available],x[held]),y[held])
    return out

def decide(old_pair, new_pair, calibration):
    # Runtime takes exactly two columns of the untouched query. Predictions
    # for hidden-view counterfactuals are computed separately in the evaluator.
    assert old_pair.shape[1]==new_pair.shape[1]==calibration.shape[1]==2
    oa=quantize(old_pair[:,0]-old_pair[:,1]).astype(int)+127
    na=quantize(new_pair[:,0]-new_pair[:,1]).astype(int)+127
    pooled=calibration.mean(axis=0)
    n=np.bincount(oa,minlength=255)
    totals=np.column_stack([np.bincount(oa,weights=c,minlength=255) for c in calibration.T])
    stats=(totals+24*pooled)/(n[:,None]+24)
    return stats[na].argmin(axis=1), int(pooled.argmin()), pooled

def mean(xs):
    return round(float(np.mean(xs)),7)

def main(folder):
    a,y,t,m,h=load(folder,1)
    b,z,t2,m2,h2=load(folder,2)
    for k in ('ap_pos','ap_numbers'):
        assert np.array_equal(m[k],m2[k])
    ap=list(map(int,m['ap_numbers']))
    reps={}
    errors={}
    cv={}
    def arm(view):
        return loss(predict(encode(a,view),y,encode(b,view)),z)
    full=arm((0,1,2,3))
    for tri in combinations(range(4),3):
        cv[tri]=calibrate(a,y,tri)
        errors[tri]=arm(tri)
    pair_reports=[]
    for pair in combinations(range(4),2):
        other=tuple(i for i in range(4) if i not in pair)
        triples=[tuple(sorted((*pair,i))) for i in other]
        chosen,fixed,cv_scores=decide(a[:,pair],b[:,pair],np.column_stack([cv[x] for x in triples]))
        c=np.column_stack([errors[x] for x in triples])
        policies={
            'two_only':arm(pair),
            'fixed_3':c[:,fixed],
            'other_fixed_3':c[:,1-fixed],
            'uniform_expected_3':c.mean(axis=1),
            'adaptive_3':c[np.arange(len(b)),chosen],
            'hindsight_oracle_3':c.min(axis=1),
            'four_only':full,
        }
        for k,v in policies.items(): reps.setdefault(k,[]).append(v)
        q=policies['adaptive_3']-policies['fixed_3']
        pair_reports.append(dict(initial_aps=[ap[i] for i in pair],
            candidate_aps=[ap[i] for i in other], fixed_ap=ap[other[fixed]],
            calibration_candidate_mean=[mean([u]) for u in cv_scores],
            adaptive_other_fraction=mean(chosen!=fixed),
            adaptive_wins_ties_losses=[int((q<0).sum()),int((q==0).sum()),int((q>0).sum())],
            mean_errors={k:mean(v) for k,v in policies.items()},
            block_adaptive_minus_fixed=[mean(v) for v in np.array_split(q,4)]))
    print(json.dumps(dict(archives_tail_sha=[h,h2],prefix_sha=SHA,extension_sha=EXTENSION_SHA,
        train_rows=len(y),test_rows=len(z),intervals=INTERVAL, aps=ap,
        spans_seconds=[round(float(t[-1]-t[0]),2),round(float(t2[-1]-t2[0]),2)],
        mean_errors={k:mean(np.concatenate(v)) for k,v in reps.items()},
        pair_reports=pair_reports),sort_keys=True,indent=2))
if __name__=='__main__':
    main(sys.argv[1])
