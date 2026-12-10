#!/usr/bin/env python3
"""Exact fixed-width, arbitrary predeclared raw prefix queries. Python 3 stdlib + NumPy."""
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import hashlib, importlib.util, json, os, struct, sys
import numpy as np

@lru_cache(maxsize=32000)
def coeff(ds, t):
    if not ds:
        return int(t == 0)
    if t < 0 or t > sum(ds):
        return 0
    # Inclusion/exclusion of integer upper caps against stars and bars.
    k = len(ds)
    def bin0(z):
        return comb(z,k-1) if z >= k-1 else 0
    return sum((-1)**len(sel)*bin0(t+k-1-sum(d+1 for d in sel))
               for j in range(k+1) for sel in combinations(ds,j))

def rank(ds,t,word):
    if len(ds)!=len(word) or sum(word)!=t or not all(0<=x<=d for d,x in zip(ds,word)):
        raise ValueError("word outside fiber")
    ret=0
    for i,x in enumerate(word):
        if x:
            ret += coeff((x-1,)+ds[i+1:], t)
        t-=x
    return ret

def unrank(ds,t,r):
    if not 0<=r<coeff(ds,t):
        raise ValueError("out-of-range rank")
    out=[]
    for i,d in enumerate(ds):
        lo,hi=0,d
        while lo<hi:
            mid=(lo+hi)//2
            if r < coeff((mid,)+ds[i+1:], t):
                hi=mid
            else:
                lo=mid+1
        x=lo
        out.append(x)
        if x:
            r -= coeff((x-1,)+ds[i+1:],t)
        t-=x
    assert t==0 and r==0
    return tuple(out)

def finite():
    words=0; profiles=0; levels=0; transfers=0
    for k in range(1,5):
        for ds in product(range(4),repeat=k):
            dsum=sum(ds); middle=coeff(ds,dsum//2); hist=[0]*(dsum+1)
            for w in product(*(range(d+1) for d in ds)):
                t=sum(w); r=rank(ds,t,w)
                assert r==hist[t] and unrank(ds,t,r)==w
                hist[t]+=1; words+=1
            assert all(h==coeff(ds,t)==coeff(ds,dsum-t) and h<=middle for t,h in enumerate(hist))
            levels+=len(hist); profiles+=1
            for a in range(k):
                for b in range(k):
                    if ds[a]+2<=ds[b]:
                        moved=list(ds); moved[a]+=1;moved[b]-=1
                        for t,h in enumerate(hist):
                            assert h<=coeff(tuple(moved),t)
                            transfers+=1
    return dict(profiles=profiles,words=words,levels=levels,pointwise_transfers=transfers)

def native():
    path=Path(os.environ['PHYSICAL_REF'])
    b=path.read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
    assert blob=='b358a3359c88e73a2f71247db9d163f68be8c249'
    metadata=path.with_name('SOURCE_MANIFEST.json').read_bytes()
    assert hashlib.sha1(b'blob '+str(len(metadata)).encode()+b'\0'+metadata).hexdigest()=='8bba11db6d48e4adcb18d86acea334dc5863e900'
    spec=importlib.util.spec_from_file_location('q20_frozen_physical',path)
    p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
    h4,h8=p.H
    lows=np.where(h8>0,-32768,-32767); lo=int(lows.sum())
    assert -lo==256*65535//2
    def raws(seg,vec):
        digits=[]; start=0
        for n,y in zip(seg,vec):
            for _ in range(n):
                x=min(y,65535); y-=x;digits.append(x)
            assert y==0
            start+=n
        signed=np.asarray(digits,dtype=np.int64)+lows
        sample=signed*h8
        assert sample.min()>=-32768 and sample.max()<=32767
        return sample.astype(np.float64),signed
    z=np.zeros(256,dtype=np.float64)
    pack=struct.Struct('<8f2B'); runs=0; checks=0
    for seg in [(128,128),(64,64,64,64),(1,1,1,253),(85,85,86)]:
        ds=tuple(n*65535 for n in seg); ends=np.cumsum(seg)[:-1]
        for t in sorted({0,1,-lo-1,-lo,-lo+1,sum(ds)-1,sum(ds)}):
            a=coeff(ds,t); S=t+lo
            for r in sorted({0,a//3,a//2,a-1}):
                w=unrank(ds,t,r)
                assert rank(ds,t,w)==r
                x,signed=raws(seg,w)
                assert int(signed.sum())==S
                for case in p.CASES:
                    raw=(x,z,z,z)
                    pref=p.shape(raw,case)
                    got=bytes.fromhex(p.encode(pref))
                    aidx,bidx,sa,sb,mode=case
                    fields=[float(sa*128 if j==aidx else 0) for j in range(3)]+[
                            float(sb*128 if j==bidx else 0) for j in range(3)]
                    assert got==pack.pack(*fields,128*mode,S/256,0,0)
                    for c in ends:
                        c=int(c)
                        v=int(np.dot(h8[:c],h4[:c]))
                        rawpref=int(signed[:c].sum())
                        shaped=float(np.dot(pref[:c],h8[:c]))
                        assert shaped==rawpref+v*(mode*128-np.dot(x,h4)/256)
                        checks+=1
                    runs+=1
    x=z.copy(); x[1]=1; x[4]=-1
    case=p.CASES[0]; out0=p.shape((z,z,z,z),case);out1=p.shape((x,z,z,z),case)
    assert p.encode(out0)==p.encode(out1) and np.dot(x,h8)==0 and x[0]==0
    assert out1[0]-out0[0]==-1/128
    return dict(blob=blob,complete_wires=runs,raw_edited_cut_identities=checks,
                unaligned_same_wire_same_raw_cut_edited_delta="-1/128")

def main():
    res={}
    for seg in [(128,128),(64,64,64,64),(1,1,1,253),(85,85,86)]:
        ds=tuple(65535*n for n in seg)
        a=coeff(ds,sum(ds)//2)
        res[','.join(map(str,seg))]={'scalar_alphabet':a,'scalar_bits':(a-1).bit_length(),
                                   'two_axis_joint_bits':(a*a-1).bit_length()}
    assert res['64,64,64,64']['scalar_alphabet']==49189100947746157761
    assert res['1,1,1,253']['scalar_alphabet']==2**48
    print(json.dumps(dict(small=finite(),native=native(),examples=res),sort_keys=True,indent=2))
if __name__=='__main__':
    main()
