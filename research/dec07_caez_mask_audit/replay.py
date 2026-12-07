"""What does a waveform-erased input still reveal? Whole-week transfer."""
import json
import sys
import numpy as np
from extract import dataset

def encode(c):
    return (c>0) @ (2**np.arange(4)), np.minimum(c,3) @ (4**np.arange(4))

def centroids(codes, y, prior, groups):
    cnt = np.bincount(codes,minlength=groups)
    sums = np.stack([np.bincount(codes,weights=z,minlength=groups) for z in y.T],axis=1)
    return (sums+32*prior)/(cnt[:,None]+32)

def metrics(pred, truth, med):
    e = np.linalg.norm(pred-truth,axis=1)
    correct = (pred>=med)==(truth>=med)
    b=[]
    for d in range(2):
        m=truth[:,d]>=med[d]
        b.append(None if (m.all() or (~m).all()) else round((correct[m,d].mean()+correct[~m,d].mean())/2,6))
    return dict(n=len(e),mean=round(float(np.mean(e)),6),median=round(float(np.median(e)),6),balanced_accuracy_xy=b)

def ceilings(codes, truth, med):
    n=truth>=med
    results=[]
    for cuts in n.T:
        np_,nn=int(cuts.sum()),int((~cuts).sum())
        assert np_>0 and nn>0
        pos=np.bincount(codes[cuts])
        neg=np.bincount(codes[~cuts])
        m=max(len(pos),len(neg))
        score=sum(max(int(p)*nn,int(q)*np_) for p,q in zip(
            np.pad(pos,(0,m-len(pos))), np.pad(neg,(0,m-len(neg)))))
        results.append(dict(numerator=score, denominator=2*np_*nn,
                            balanced_accuracy=round(score/(2*np_*nn),6)))
    return results

def main(folder):
    raw = [dataset(folder,i) for i in (1,2)]
    a,b = [d for d,h in raw]
    assert np.array_equal(a['ap_numbers'],b['ap_numbers']) and len(set(a['ap_numbers']))==4
    assert np.array_equal(a['ap_pos'],b['ap_pos']) and np.isfinite(a['ap_pos']).all()
    for d in (a,b):
        c,y,t = (d[k] for k in ('samples_per_bin','pos','timestamps'))
        assert c.shape==(len(t),4) and y.shape==(len(t),2)
        assert np.issubdtype(c.dtype,np.integer) and c.min()>=0 and np.isfinite(y).all()
        assert np.isfinite(t).all() and np.all(np.diff(t)>0)
        assert float(d['window_len'])==0.05
    ya,yb=a['pos'],b['pos']
    ma,ca=encode(a['samples_per_bin'])
    mb,cb=encode(b['samples_per_bin'])
    mn=ya.mean(axis=0)
    med=np.median(ya,axis=0)
    mask_model=centroids(ma,ya,mn,16)
    bit_index=(np.arange(256)[:,None] // 4**np.arange(4)) % 4
    parent,_=encode(bit_index)
    count_model=centroids(ca,ya,mask_model[parent],256)
    p={
        'constant':np.broadcast_to(mn,yb.shape),
        'mask':mask_model[mb],
        'capped_count':count_model[cb],
        'mask_shift_half':mask_model[np.roll(mb,len(mb)//2)],
        'mask_shift_quarter':mask_model[np.roll(mb,len(mb)//4)],
    }
    block = np.floor((b['timestamps']-b['timestamps'][0])/600).astype(int)
    overall={k:metrics(v,yb,med) for k,v in p.items()}
    byblock={}
    for j in np.unique(block):
        ii=block==j
        byblock[str(j)]={k:metrics(v[ii],yb[ii],med) for k,v in p.items()}
    print(json.dumps(dict(
        archive_tail_sha256=[h for d,h in raw],
        ap_alignment_equal=True, ap_count=len(a['ap_numbers']), slot_seconds=float(a['window_len']),
        train_rows=len(ya), test_rows=len(yb),
        train_nonempty=float(np.mean(ma!=0)), test_nonempty=float(np.mean(mb!=0)),
        test_availability_masks_observed=int(len(np.unique(mb))),
        train_availability_masks_observed=int(len(np.unique(ma))),
        test_duration_seconds=round(float(np.ptp(b['timestamps'])),2),
        oracle_ceiling={
            'mask':ceilings(mb,yb,med),'capped_count':ceilings(cb,yb,med)},
        dominant_mask_fraction=[round(float(np.bincount(x).max()/len(x)),7) for x in (ma,mb)],
        dominant_count_fraction=[round(float(np.bincount(x).max()/len(x)),7) for x in (ca,cb)],
        overall=overall, test_nonempty_only={k:metrics(v[mb!=0],yb[mb!=0],med) for k,v in p.items()},
        ten_minute_blocks=byblock),sort_keys=True,indent=2))
if __name__=='__main__':
    main(sys.argv[1])
