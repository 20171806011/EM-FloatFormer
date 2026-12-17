#!/usr/bin/env python3
"""Exact two-element-field and coherent I/Q fixture; no host or capture."""
from itertools import combinations, product
import json

def pairs(n):
    return list(combinations(range(n),2))

def coalition_mask(edges,S):
    S=set(S)
    return sum(1<<l for l,(i,j) in enumerate(edges) if i in S and j in S)

def cut(edges,colors):
    return sum((colors[i]^colors[j])<<l for l,(i,j) in enumerate(edges))

def rank(rows):
    basis={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in basis:
                basis[i]=x
                break
            x^=basis[i]
    return len(basis)

def dot(x,y):
    return (x&y).bit_count()&1

def known_nulls(n,k,edges):
    even=k%2==0
    extra_one=k%4 in (0,1)
    allone=(1<<len(edges))-1
    tests=[0] if even else range(1<<(n-1))
    for q in tests:
        g=[0]+[(q>>i)&1 for i in range(n-1)]
        v=cut(edges,g)
        yield v
        if extra_one:
            yield v^allone

bounds={}
whole=checks=table_cells=0
for n in range(4,13):
    E=pairs(n)
    M=len(E)
    star=[coalition_mask(E,(0,i)) for i in range(1,n)]
    for k in range(2,n-1):
        cells=[coalition_mask(E,S) for S in combinations(range(n),k)]
        rd=rank(cells)
        d={0:1,1:n,2:0,3:n-1}[k%4]
        assert rd==M-d
        extras={0:star[:1],1:star+[coalition_mask(E,(1,2))],2:[],3:star}[k%4]
        assert len(extras)==d and rank(cells+extras)==M
        for j in range(len(extras)):
            assert rank(cells+extras[:j]+extras[j+1:])==M-1
        if n<=6:
            actual=set(b for b in range(1<<M) if all(dot(b,v)==0 for v in cells))
            predicted=set(known_nulls(n,k,E))
            assert actual==predicted and len(actual)==1<<d
            if k%4==3:
                assert min(b.bit_count() for b in actual if b)==n-1
            whole+=1<<M
        else:
            # A basis is enough here; smaller cubes use every potential table.
            gens=([cut(E,[int(i==j) for i in range(n)]) for j in range(1,n)]
                    if k%2 else [])
            if k%4 in (0,1): gens.append((1<<M)-1)
            assert rank(gens)==d and all(dot(g,v)==0 for g in gens for v in cells)
        bounds[f"{n},{k}"]={"all_equal_width_rows":len(cells), "rank":rd,
                "kernel_dimension":d,"minimal_additional_pair_scores":len(extras)}
        checks+=1
        table_cells+=len(cells)

pilot=(1,1,-1,-1)
gates={}
matched=0
for g in (1,1j,-1,-1j):
    for bits in product((0,1),repeat=6):
        frozen_ref=tuple(g*p for p in pilot)
        blocks=[tuple((-1)**x*z for z in frozen_ref) for x in bits]
        measured=[]
        for B in blocks:
            assert sum(z.real*z.real+z.imag*z.imag for z in B)==4 and sum(B)==0
            P=sum(z*w.conjugate() for z,w in zip(B,frozen_ref))
            assert P.imag==0 and P.real in (-4,4)
            measured.append(int(P.real<0))
        assert tuple(measured)==bits
        dist=sum((z-w).real**2+(z-w).imag**2 for B in blocks for z,w in zip(B,frozen_ref))
        k=sum(bits)
        assert dist==16*k
        truth=measured[0]
        gate=truth*(1^(sum(measured[1:])&1))
        entry=gates.setdefault(str(k),{"packet_count":0,"answers_differ":0})
        entry["packet_count"]+=1
        entry["answers_differ"]+=truth!=gate
        if k in (0,1,3):
            matched+=1
            assert truth==gate
        if k==2:
            assert (truth!=gate)==bool(measured[0])
        # A genuinely higher-order failure cannot be excluded by any of these cells.
        if k<=3:
            assert truth==(truth^int(all(measured[:4])))
assert gates["2"]["answers_differ"]==20 and matched==108

out={"basis_checks":checks,"width_cells":table_cells,
     "exhaustive_quadratic_tables_checked":whole,"benchmarks":{
      s:bounds[s] for s in ["6,3","6,4","7,5","8,6","12,9"]},
     "synthetic_IQ_gate":gates,
     "data":"exact coherent synthetic control, no real waveforms or host"}
print(json.dumps(out,indent=2,sort_keys=True))
