"""Four-byte receiver-relative strength at a second real site."""
import hashlib
import json
import sys
from pathlib import Path
from itertools import product
import numpy as np
from scipy.spatial.distance import cdist
from extract import FILES, CONDITION, records

PIN = Path(__file__).with_name('input.sha256')

def load(root):
    pins={n:h for h,n in (l.split() for l in PIN.read_text().splitlines())}
    out=[]; groups=[]; slices={}
    for run,j in product(FILES,range(1,17)):
        name=f'{run}-{j:02}.bin'
        rows,h=records(root/name)
        assert h==pins[name]
        out.extend(rows); groups.extend([run]*len(rows)); slices[name]=len(rows)
    return np.stack([r['csi'] for r in out]),np.stack([r['pos-tachy'][:2] for r in out]),np.array(groups),slices

def encode(x):
    a=np.abs(x).reshape(len(x),4,-1)
    rms=0.5*np.log(np.mean(a*a,axis=-1))
    rel=rms-rms.mean(axis=-1,keepdims=True)
    code=np.rint(4*rel).clip(-127,127).astype(np.int8)
    assert code.nbytes==4*len(x)
    log=np.log(np.maximum(a,1e-6*a.max(axis=-1,keepdims=True)))
    shape=(log-log.mean(axis=-1,keepdims=True)).reshape(len(x),-1)
    rank=np.argsort(np.argsort(rel,axis=1,kind='stable'),axis=1,kind='stable')
    return dict(four_byte=code,relative_float=rel,within_view_shape=shape,order_only=rank)

def predict(a,b,y):
    d=cdist(b,a,'sqeuclidean')
    q=np.partition(d,7,axis=1)[:,7]
    take=(d<=q[:,None]).astype(np.float64)
    return (take@y)/take.sum(axis=1,keepdims=True)

def score(pred,y):
    if not len(y): return None
    z=np.linalg.norm(pred-y,axis=1)
    return dict(rows=len(z),mean=round(float(np.mean(z)),6),median=round(float(np.median(z)),6))

def main(root):
    x,y,run,ranges=load(Path(root))
    rf=encode(x)
    wall=np.array([CONDITION[a]=='wall' for a in run])
    result={}
    for v in (False,True):
        tr=wall==v
        test=~tr; truth=y[test]
        preds={'erased':np.broadcast_to(y[tr].mean(axis=0),truth.shape)}
        for name,a in rf.items():
            preds[name]=predict(a[tr],a[test],y[tr])
        wrong=preds['four_byte'].copy()
        for f in np.unique(run[test]):
            g=run[test]==f
            wrong[g]=np.roll(wrong[g],g.sum()//2,axis=0)
        preds['wrong_pair']=wrong
        support=cdist(truth,y[tr]).min(axis=1)<=.75
        def panel(i):
            return {k:score(p[i],truth[i]) for k,p in preds.items()}
        result['wall_to_open' if v else 'open_to_wall']=dict(
                   train_rows=int(tr.sum()),test_rows=int(test.sum()),
                   within_075m=int(support.sum()),all=panel(slice(None)),support=panel(support),
                   by_test_file={f:panel(run[test]==f) for f in np.unique(run[test])})
    print(json.dumps(dict(result=result,ranges=ranges,source_sha=hashlib.sha256(PIN.read_bytes()).hexdigest()),
              sort_keys=True,indent=2))

if __name__=='__main__':
    main(sys.argv[1])
