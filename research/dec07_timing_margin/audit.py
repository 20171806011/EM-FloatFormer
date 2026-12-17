"""Empirical range/time-access audit only; does not load CSI or positions."""
from itertools import product
import json
import sys
import numpy as np
from extract import dataset
from times import times, SHA

def stats(a):
    return dict(mean_ms=round(float(a.mean()),6),
                quantiles_ms=[round(float(x),6) for x in np.quantile(a,[.5,.9,.99])],
                at_most=[round(float(np.mean(a<=t)),8) for t in (.25,1,2)])

def audit(folder,w):
    d,h=dataset(folder,w, timing_only=True)
    c=d['samples_per_bin']
    a=times(folder,w,c,d['timestamps'])
    mask=np.isfinite(a[:,:,0]).all(1)
    a=a[mask]
    b=a.copy()
    b[:,:,1]=np.where(np.isfinite(b[:,:,1]),b[:,:,1],b[:,:,0])
    first=np.ptp(a[:,:,0],axis=1)*1e3
    late=np.ptp(b[:,:,1],axis=1)*1e3
    optimum=first.copy()
    for ix in product((0,1),repeat=4):
        span=np.ptp(b[:,np.arange(4),ix],axis=1)*1e3
        optimum=np.minimum(optimum,span)
    assert np.all(optimum<=first) and np.all(optimum<=late)
    n=np.isfinite(a).sum(axis=(1,2))
    return dict(tail_sha=h,time_sha=SHA[w],all_bins=len(c),four_present=len(a),
                first_time_reads=4*len(a),choice_time_reads=int(n.sum()),chosen_payload_reads=0,
                fraction_strictly_tighter=round(float(np.mean(optimum<first)),8),
                first=stats(first),last_control=stats(late),choose=stats(optimum))
print(json.dumps({i:audit(sys.argv[1],i) for i in (1,2)},sort_keys=True,indent=2))
