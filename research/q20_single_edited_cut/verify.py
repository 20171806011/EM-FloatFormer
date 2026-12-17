#!/usr/bin/env python3
"""Exact integer count and source inversions; no recorded radio data are opened."""
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import struct

import numpy as np

B=65535
A=127
C=A*B
D=(A+1)*B
WIDTH=(2*C).bit_length()
PACK=struct.Struct("<8f2B")

def interval(a,b,t,x):
    c=a*b; d=(a+1)*b
    lo=max(0,t-x-d);hi=min(c,t-x)
    assert 0<=x<=b and lo<=hi
    return a*x-hi,a*x-lo

def exact_count(a,b,t):
    c=a*b;d=(a+1)*b
    if not (0<=t<=2*d):
        return 0
    t=min(t,2*d-t)
    r=min(b,t)
    first=max(1,t-a+2)
    h=max(0,r-first+1)
    gap=max(0,a-1-t+r)
    return a*r+min(c,t)+1-h*(2*gap-h+1)//2

def small():
    profiles=0; levels=0; tuples=0; gaps=0
    for a,b in itertools.product(range(1,8),range(7)):
        d=(a+1)*b
        possible=[set() for _ in range(2*d+1)]
        for x,y,z in itertools.product(range(b+1),range(a*b+1),range(d+1)):
            possible[x+y+z].add(a*x-y)
            tuples+=1
        for t,got in enumerate(possible):
            # Completely independent set from interval support.
            first=max(0,t-a*b-d);last=min(b,t)
            assert set().union(*(set(range(lo,hi+1)) for lo,hi in
                (interval(a,b,t,x) for x in range(first,last+1))))==got
            assert got=={-e for e in possible[2*d-t]}
            assert len(got)==exact_count(a,b,t)
            gaps+=max(got)-min(got)+1>len(got)
            levels+=1
        assert max(map(len,possible))==2*a*b+1
        assert possible[d]==set(range(-a*b,a*b+1))
        assert exact_count(a,b,-1)==exact_count(a,b,2*d+1)==0
        profiles+=1
    return dict(profiles=profiles, exhaustive_xyz=tuples,total_levels=levels, levels_with_holes=gaps)

def gitblob(p):
    data=p.read_bytes()
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def upper(x,y):
    j=A*x-y+C
    assert 0<=j<=2*C
    return j

def decode(wire,j):
    assert 0<=j<=2*C
    fields=PACK.unpack(bytes.fromhex(wire))
    t=int(fields[7]*256)+D
    mode=int(fields[6]/128)
    q=t+2*(j-C)-8388608+32768*mode
    return q

def pinned():
    path=Path(os.environ["PHYSICAL_REF"])
    pid=gitblob(path); mid=gitblob(path.with_name("SOURCE_MANIFEST.json"))
    assert pid=="b358a3359c88e73a2f71247db9d163f68be8c249"
    assert mid=="8bba11db6d48e4adcb18d86acea334dc5863e900"
    spec=importlib.util.spec_from_file_location("physical",path)
    p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
    h4,h8=p.H
    gp=np.where(h4*h8==1)[0];gn=np.where(h4*h8==-1)[0]
    lows=np.where(h8==1,-32768,-32767)
    assert len(gp)==len(gn)==128 and gp[0]==0
    assert int(lows[gp].sum())==int(lows[gn].sum())==-64*B
    assert all(np.count_nonzero((h4==u)&(h8==v))==64
               for u,v in itertools.product((-1,1),repeat=2))

    def realize(x,y,z):
        assert 0<=x<=B and 0<=y<=C and 0<=z<=D
        digit=np.zeros(256,dtype=np.int64);digit[0]=x
        for indices,n in ((gp[1:],y),(gn,z)):
            for k in indices:
                digit[k]=min(n,B);n-=int(digit[k])
            assert n==0
        raw=(digit+lows)*h8
        assert raw.min()>=-32768 and raw.max()<=32767
        assert raw[0]+32768==x
        assert int(np.dot(raw,h8))==x+y+z-D
        assert int(np.dot(raw,h4))==x+y-z
        return raw.astype(np.float64)

    others=tuple(np.asarray([(j*i*7919+11)%65536-32768 for i in range(256)],dtype=np.float64)
                 for j in (1,2,3))
    vectors=set(); central=set()
    requested={0,1,126,127,128,C-1,C,C+1,2*C-1,2*C}
    requested.update((q*q*84301+13)%(2*C+1) for q in range(1,101))
    for j in requested:
        e=j-C
        x=max(0,(e+A-1)//A);y=A*x-e;z=D-x-y
        assert upper(x,y)==j
        central.add((x,y,z));vectors.add((x,y,z))
    replay_totals=sorted({q for t in (0,1,2,A-1,A,A+1,B-1,B,B+1,B+A-2,B+A-1,
                                       B+A,C-1,C,C+1,D-1,D) for q in (t,2*D-t)})
    # Merge integer intervals independently at the real bit widths, including both tails.
    large_x=0
    for t in replay_totals:
        first_x=max(0,t-C-D);last_x=min(B,t)
        merged=0;prev=None
        for x in range(first_x,last_x+1):
            left,right=interval(A,B,t,x)
            merged+=right-max(left,prev+1 if prev is not None else left)+1
            prev=right
            large_x+=1
        assert merged==exact_count(A,B,t)
        for x in {first_x,last_x,(first_x+last_x)//2}:
            lo,hi=interval(A,B,t,x)
            for e in {lo,hi,(lo+hi)//2}:
                y=A*x-e;z=t-x-y
                vectors.add((x,y,z))
    central_wires={}; n=0
    for x,y,z in sorted(vectors):
        raw=realize(x,y,z)
        t=x+y+z; S=t-D
        j=upper(x,y)
        for case in p.CASES:
            shaped=p.shape((raw,*others),case)
            wire=p.encode(shaped)
            a,b,sa,sb,mode=case
            expected=PACK.pack(*(float(sa*128 if k==a else 0) for k in range(3)),
                *(float(sb*128 if k==b else 0) for k in range(3)),
                float(128*mode),float(S/256),0,0).hex()
            assert wire==expected
            q=decode(wire,j)
            assert float(shaped[0])*256==q
            assert -2**24<q<2**24
            assert float(np.float32(shaped[0]))==float(shaped[0])
            if t==D:
                wire0, outcomes=central_wires.setdefault(case,(wire,{}))
                assert wire0==wire and outcomes.setdefault(j,q)==q
            n+=1
    assert all(len(set(outcomes.values()))==len(outcomes) and requested <= set(outcomes)
               for _, outcomes in central_wires.values())
    return dict(source_blob=pid,manifest_blob=mid, native_cases=len(central_wires),
                native_wires=n,native_source_vectors=len(vectors),central_constructed_sidecars=len(central),
                full_width_interval_checks=large_x,full_width_total_levels=len(replay_totals),
                selected_total_fiber_sizes={t:exact_count(A,B,t) for t in (0,1,A,B,B+A,D)})

if __name__=="__main__":
    assert 2*C+1==16645891 and WIDTH==24
    print(json.dumps(dict(small=small(),native=pinned(),central_alphabet=2*C+1,
           edited_bits=WIDTH,raw_bits=16),indent=2,sort_keys=True))
