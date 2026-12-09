"""Exact Q10 composition checker: no floating point, RF recording, or model."""
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,lcm
from pathlib import Path
import argparse,json

H=F(1,2)
M=8
DEN=4*lcm(*range(1,M+1))

def stage_rne(num,den):
    q,r=divmod(num,den)
    return q+(2*r>den or (2*r==den and q%2==1))

def desired(x,m):
    # Independent oracle: Python Fraction implementation of round ties to even.
    return round(m*x)

def sig(x,M):
    return tuple(desired(x,m) for m in range(1,M+1))

def breakpoints(M):
    return sorted({F(2*j+1,2*m) for m in range(1,M+1) for j in range(-m,m)
                   if -H<F(2*j+1,2*m)<H})

def phi(k):
    return sum(gcd(i,k)==1 for i in range(1,k+1))

def table(M):
    cs=breakpoints(M)
    borders=[-H,*cs,H]
    open_points=[(a+b)/2 for a,b in zip(borders,borders[1:])]
    opened=[sig(p,M) for p in open_points]
    ties=[sig(c,M) for c in cs]
    extra=[t not in (opened[i],opened[i+1]) for i,t in enumerate(ties)]
    assert all(e==(3*(c.denominator//2)<=M) for c,e in zip(cs,extra))
    vectors=[]
    for i,v in enumerate(opened):
        vectors.append(v)
        if i<len(cs) and extra[i]: vectors.append(ties[i])
    assert len(vectors)==len(set(vectors))
    idx={v:i for i,v in enumerate(vectors)}
    opens=[idx[v] for v in opened]
    cuts=[idx[v] for v in ties]
    def encode(x):
        assert -H<x<H
        j=bisect_left(cs,x)
        return cuts[j] if j<len(cs) and cs[j]==x else opens[j]
    assert len(cs)==sum(phi(2*d) for d in range(2,M+1))
    assert len(vectors)==1+len(cs)+sum(phi(2*d) for d in range(2,M//3+1))
    return cs,opens,cuts,extra,vectors,encode

def main(out):
    total=0
    for m in range(1,33):
        cs,_,_,ex,_,enc=table(m)
        bounds=[-H,*cs,H]
        for j,q in enumerate([*cs,*[(a+b)/2 for a,b in zip(bounds,bounds[1:])]]):
            _=enc(q)
            total+=1
    cs,opens,cuts,extra,vectors,enc=table(M)
    J=range(-DEN//2+1,DEN//2)
    fam={}
    for j in J:
        x=F(j,DEN)
        assert stage_rne(j,DEN)==0==desired(x,1)
        word=tuple(stage_rne(m*j,DEN) for m in range(1,M+1))
        assert word==sig(x,M)==vectors[enc(x)]
        fam[j]=word
    assert len(set(fam.values()))==33
    without={v for j,v in fam.items() if F(j,DEN) not in cs}
    assert len(without)==31
    conflicts=[]
    guard_witnesses=[]
    for p in range(13):
        by_scalar=defaultdict(set); first={}; witness=None
        for j,v in fam.items():
            fine=stage_rne((2**p)*j,DEN)
            by_scalar[fine].add(v)
            if fine in first and witness is None:
                old_j,old_v=first[fine]
                if old_v!=v: witness=(p,old_j,j,fine)
            first.setdefault(fine,(j,v))
        count=sum(len(t)>1 for t in by_scalar.values());conflicts.append(count)
        if witness:guard_witnesses.append(witness)
    assert len(guard_witnesses)==12 and all(c>0 for c in conflicts[:12]) and conflicts[-1]==0
    print(f'{total:,} rational breakpoint/interior cases across M=1..32; M=8 grid {len(fam):,} points × 8 queries, full exact oracle agrees.')
    print(f'M=8: denominator {DEN}, {len(cs)} interior thresholds, {len(without)} open-interval signatures, {len(vectors)} exact signatures; mixed tie thresholds {[str(q) for q,single in zip(cs,extra) if single]}.')
    print('Uniform binary guard-bit conflicting code bins at p=0..12:',conflicts)
    print('Collision witnesses (p, numerator j1, numerator j2, shared fine code):',guard_witnesses)
    for j in (839,840,841):
        print(f'At {j}/{DEN}: (gain 2, gain 6) =', (fam[j][1],fam[j][5]))
    if out:
        out.write_text(json.dumps({"schema":"q10-composed-rne-decoder-v1","max_gain":M,
            "raw_x_grid_denominator":DEN,"coarse_rne_code":0,"minimum_auxiliary_bits":6,
            "breakpoints":[str(c) for c in cs],"interval_ids":opens,"threshold_ids":cuts,
            "decoder_rows_m1_to_m8":vectors},indent=2,sort_keys=True)+"\n")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--table",type=Path)
    a=ap.parse_args();main(a.table)
