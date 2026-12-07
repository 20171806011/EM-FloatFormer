"""Matched 4-payload acquisition policies on a disjoint Week 2 test block."""
from itertools import product
import json
import sys
import numpy as np
from scipy.spatial.distance import cdist
from extract import dataset
from prefix import INTERVAL, payload, SHA, EXTENSION_SHA, LAST_SHA
from times import times, SHA as TIMES_SHA

def load(folder,w):
    d,sha=dataset(folder,w)
    a,b=INTERVAL[w]
    c=d['samples_per_bin']
    z=payload(folder,w,c)
    keep=(c[a:b]>0).all(1)
    out=d['pos'][a:b][keep]
    assert np.isfinite(out).all()
    return z[keep],out,keep,d,sha

def code(z):
    z=np.rint(4*(z-z.mean(axis=1,keepdims=True))).clip(-127,127).astype(np.int8)
    assert z.nbytes==4*len(z)
    return z

def predict(train,test,y):
    d=cdist(test,train,'sqeuclidean')
    kth=np.partition(d,7,axis=1)[:,7]
    idx=d<=kth[:,None]
    p=idx.astype(np.float64) @ y / idx.sum(axis=1)[:,None]
    return p,idx

def main(folder):
    r,ry,_,rd,h=load(folder,1)
    z,y,keep,td,h2=load(folder,2)
    assert np.array_equal(rd['ap_numbers'],td['ap_numbers']) and np.array_equal(rd['ap_pos'],td['ap_pos'])
    train=code(r[:,:,0])
    start,end=INTERVAL[2]
    t=times(folder,2,td['samples_per_bin'],td['timestamps'])[start:end][keep]
    assert np.array_equal(np.isfinite(z),np.isfinite(t))
    first=np.zeros((len(y),4),int)
    tight=first.copy()
    best=np.ptp(t[:,:,0],axis=1)
    for i in product((0,1),repeat=4):
        span=np.ptp(t[:,np.arange(4),i],axis=1)  # invalid tuples have NaN, never selected
        good=span<best
        tight[good]=i
        best[good]=span[good]
    change=tight.sum(1)
    priorities=np.random.default_rng(202612070806).random((len(y),4))
    priorities[~np.isfinite(t[:,:,1])]=2
    order=np.argsort(priorities,axis=1)
    sham=np.zeros_like(tight)
    for cnt in range(1,5):
        m=np.flatnonzero(change==cnt)
        sham[m[:,None],order[m,:cnt]]=1
    assert np.array_equal(sham.sum(1),change)
    outputs={}
    for key,opt in [('first',first),('tight',tight),('sham',sham)]:
        ii=np.arange(len(y))[:,None]
        view=z[ii,np.arange(4),opt]
        span=np.ptp(t[ii,np.arange(4),opt],axis=1)*1e3
        assert np.isfinite(view).all()
        c=code(view)
        p,refs=predict(train,c,ry)
        e=np.linalg.norm(p-y,axis=1)
        outputs[key]=dict(span=span,code=c,refs=refs,error=e)
    def average(a):
        return round(float(a.mean()),8)
    def summarize(ix):
        if len(ix)==0: return None
        u=outputs['first']
        return {k:dict(n=len(ix),mean_error_m=average(x['error'][ix]), med_error_m=round(float(np.median(x['error'][ix])),8),
                mean_span_ms=average(x['span'][ix]),same_code_as_first=average((x['code'][ix]==u['code'][ix]).all(1)),
                same_refs_as_first=average((x['refs'][ix]==u['refs'][ix]).all(1)),
                better_tie_worse=[int(np.sum(v)) for v in (x['error'][ix]<u['error'][ix],x['error'][ix]==u['error'][ix],x['error'][ix]>u['error'][ix])])
            for k,x in outputs.items()}
    result=dict(rows=[len(ry),len(y)],intervals=INTERVAL,archive_tail_sha=[h,h2],
        prefix_sha=SHA,ext_sha=[EXTENSION_SHA,LAST_SHA],timestamp_sha=TIMES_SHA[2],
        # Logical selection access, not bytes read by the offline evaluator:
        first_time_reads=4*len(y),choice_time_reads=int(np.isfinite(t).sum()),
        unique_candidate_payloads=int(np.isfinite(z).sum()),payloads_per_arm_per_query=4,
        changed_rows=int(np.sum(change>0)),changed_receivers=int(change.sum()),
        same_tight_sham_on_switched=int(np.sum((change>0)&(tight==sham).all(1))),
        all_rows=summarize(np.arange(len(y))),switched_only=summarize(np.flatnonzero(change)),
        four_quarters=[summarize(q) for q in np.array_split(np.arange(len(y)),4)])
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=='__main__':
    main(sys.argv[1])
