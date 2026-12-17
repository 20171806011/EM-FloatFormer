#!/usr/bin/env python3
"""One configurable receiver, one old word and its complete edit family.
Sufficient statistics of the independent synthetic Gaussian branches only.
No V39/V42 rows, model, training or hardware. NumPy is for CPU batching.
"""
from math import sqrt
from itertools import combinations,product,islice
from functools import cache
from hashlib import sha256
import json
from iq_syndrome import codes,mul,quad,encode,accepts
from iq_receiver import pack,joint_test
R={10:6,12:5,14:4}
@cache
def columns(b):
    if b not in R:raise ValueError('no such proven operating point')
    out=[]
    for i in range(192):
        x,y,u,v=[(i>>(2*j))&3 for j in range(4)]
        fields=[1,x,y,u,v,quad(x,y),quad(u,v)][:b//2]
        for m in [1,2]:
            out.append(sum(mul(m,q)<<(2*j)for j,q in enumerate(fields)))
    return tuple(out)

def store(statistics,b):
    """The only payload retained across the cut is this b-bit nonnegative integer."""
    assert len(statistics)==384
    val=0
    for v,z in zip(columns(b),statistics):
        if z<0:val^=v
    return val

def read(label,statistics,b):
    """Run at the declared budget. No old statistics accessible to this routine."""
    if b not in R or label<0 or label>=1<<b:raise ValueError('label/budget mismatch')
    if len(statistics)!=384:raise ValueError('expected 384 Gaussian bit statistics')
    hard=0;first=second=float('inf');col=None
    for v,z in zip(columns(b),statistics):
        if z<0:hard^=v
        t=abs(z)
        if t<first:second,first,col=first,t,v
        elif t<second:second=t
    delta=hard^label
    if b<14:return delta==0 and first>=({10:.5,12:.22}[b])
    return (delta==0 and first+second>=.35)or(delta==col and second-first>=.35)

def original(v,b):
    # Reorder the four-valued fields to match the separate certifying scripts.
    order={10:[1,2,3,4,0],12:[1,2,5,3,4,0],14:[1,2,5,3,4,6,0]}[b]
    return sum(((v>>(2*k))&3)<<(2*i) for i,k in enumerate(order))

def shifts():
    # One genuine reference, then every distinct two-symbol change once.
    yield 0,1,0,0
    for i,j in combinations(range(192),2):
        for a,c in product((1,2,3),repeat=2):yield i,j,a,c

def vector_read(labels,stats,b):
    import numpy as np
    v=np.array(columns(b),dtype=np.uint16)
    hard=np.bitwise_xor.reduce(np.where(stats<0,v,np.uint16(0)),axis=1)
    delta=hard^labels
    if b<14:return (delta==0)&(np.abs(stats).min(axis=1)>=({10:.5,12:.22}[b]))
    val=np.abs(stats)
    ix=val.argmin(axis=1)
    first=val[np.arange(len(ix)),ix]
    val[np.arange(len(ix)),ix]=np.inf
    second=val.min(axis=1)
    return ((delta==0)&(first+second>=.35))|((delta==v[ix])&(second-first>=.35))

def exercise():
    import numpy as np
    seed=203118
    rng=np.random.Generator(np.random.PCG64(seed))
    # All 384 binary basis elements of all three linear maps.
    for b in R:
        for i,c in enumerate(columns(b)):
            assert c==columns(14)[i]%(1<<b)
            a=[1.]*384;a[i]=-1.
            assert original(c,b)==(pack(a,b)if b==10 else encode(a,b))
    # Independent adverse inputs for the scalar, vector and separate readers.
    compare=0
    for b in R:
        zz=rng.normal(size=(512,384))
        zz[:,:]=np.where(zz>0,4.,-4.)
        for i,z in enumerate(zz):
            for j in range(1+i%5):z[(i+53*j)%384]=(-1 if i%2 else 1)*[.0,.22,.35,.5,.9,1.5][(i+j)%6]
        labs=[store(x,b) for x in zz]
        for l in [labs,[t^columns(b)[int(np.abs(x).argmin())]for t,x in zip(labs,zz)]]:
            vec=vector_read(np.asarray(l,dtype=np.uint16),zz,b)
            for h,x,y in zip(l,zz,vec):
                assert read(h,x,b)==bool(y)==(joint_test(original(h,b),x)if b==10 else accepts(x,original(h,b),b))
                compare+=1
    word=rng.integers(4,size=192,dtype=np.int8)
    def signs(w):
        return (1-2*((w[:,:,None]>>np.array([0,1],dtype=np.int8))&1)).reshape(-1,384)
    x=signs(word[None,:])[0]*sqrt(24)+rng.standard_normal(384)
    # Three isolated operating points on the same old word.
    labels={b:store(x,b) for b in R}
    assert all(v==labels[14]%(1<<b)for b,v in labels.items())
    del x
    trials=shifts();m=0;fail={b:[]for b in R};cross=0
    tag=sha256()
    while True:
        chunk=list(islice(trials,768))
        if not chunk:break
        z=np.array(chunk,np.int16)
        tag.update(z.astype('<i2').tobytes())
        q=np.tile(word,(len(z),1));rows=np.arange(len(z))
        q[rows,z[:,0]]^=z[:,2].astype(np.int8)
        q[rows,z[:,1]]^=z[:,3].astype(np.int8)
        target=(m+rows==0)
        assert np.all((word!=q).sum(axis=1)==2*(~target))
        s=signs(q)
        for b,r in R.items():
            values=s*(2*sqrt(r))+rng.standard_normal(s.shape)
            decisions=vector_read(labels[b],values,b)
            # Recheck each error and first and last trial of each batch.
            bad=list(map(int,np.flatnonzero(decisions!=target)))
            for j in sorted(set(bad+[0,len(chunk)-1])):
                assert read(labels[b],values[j],b)==bool(decisions[j]);cross+=1
            fail[b].extend(m+j for j in bad)
        m+=len(z)
    assert m==165025
    return dict(scope='ONE synthetic old word. Independent branch statistics for the full edit family at each budget. No population inference, GPU, private rows or host.',
        seed=seed,random_generator='NumPy PCG64',basis_comparisons=384*3,edge_case_comparisons=compare,
        family_scalar_spot_checks=cross,old_labels=labels,R=R,branches_per_budget=m,
        all_branches=3*m,failed_branch_indices_zero_is_true=fail,edit_index_sha256=tag.hexdigest())

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(exercise(),sort_keys=True,indent=2))
