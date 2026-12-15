#!/usr/bin/env python3
"""Constructive replay, independent of the optimiser. Python standard library."""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product

X = range(8)
def h(x): return x.bit_count() % 2
def move(x,g): return x ^ ((x&g)*4)
def coin(e): return 7 if e==0 else 1
def read(x,i,e): return (h(x&i)^e) if i else 0
def first(m,g,q,mask,x,e,mode):
    # m is parity of all three old coordinates. After a shear it is
    # parity of the two high coordinates. Only the requested bit is read.
    direction = 6 if g else 7
    if q in (0,direction):
        i = 1 if g else 0
        parity_guess = m if q else 0
        y = read(x,i,e)
    elif g and q in (3,5):
        # Given m, the parity here is fair even after any single read.
        i = {"free":1, "skip":0, "equal":2, "equal_free":1}[mode]
        parity_guess = 0
        y = read(x,i,e)
    else:
        i = next(a for a in (1,2,4) if (q^a) in (0,direction))
        y = read(x,i,e)
        parity_guess = y^(m if q!=i else 0)
    m_next = m ^ (y if g and i==1 else 0)
    # For matched-count comparisons pad a skipped query with a
    # discarded reading. The label and the answer are unchanged.
    if i==0 and mode.startswith('equal'):
        _=read(x,2,e)
        i=2
    return mask^parity_guess,m_next,i

def final_table(counts):
    table={}
    for g,m,q in product(range(2),range(2),X):
        costs=[]
        for addr in (0,1,2,4):
            for a,b in product(range(2),repeat=2):
                wrong=0
                for prev,e in product(X,range(2)):
                    x=move(prev,g)
                    z=read(x,addr,e)
                    wrong+=counts[prev,m]*coin(e)*((a,b)[z]!=h(x&q))
                costs.append((wrong,addr,a,b))
        table[g,m,q]=min(costs)[1:]
    return table

def replay(mode):
    r1=[]; counts=Counter(); blind=Counter()
    for x0,g,q,b,e in product(X,range(2),X,range(2),range(2)):
        x=move(x0,g)
        m=h(x0)
        u=b^h(x&q)
        y,m1,i=first(m,g,q,u,x,e,mode)
        counts[x,m1]+=coin(e)
        r1.append((x,m1,i,coin(e),y!=b))
        if g and q in (3,5):
            for j in (1,2,4):
                blind[m,q,u,j,read(x,j,e),b]+=coin(e)
    # Within each unanswerable row both values of B remain equilikely,
    # even after conditioning on any single receipt and the public mask.
    for m,q,u,j,z in product((0,1),(3,5),(0,1),(1,2,4),(0,1)):
        assert blind[m,q,u,j,z,0]==blind[m,q,u,j,z,1]>0
    for x in X: assert counts[x,0]+counts[x,1]==256
    table=final_table(counts)
    err1=err2=mass=paths=reads1=reads2=0
    for x1,m1,i1,w,wrong1 in r1:
        for g,q,b,e in product(range(2),X,range(2),range(2)):
            x=move(x1,g)
            u=b^h(x&q)
            i,a0,a1=table[g,m1,q]
            ans=u^(a0,a1)[read(x,i,e)]
            if mode.startswith('equal') and not i:
                _=read(x,2,e)
                i=2
            z=w*coin(e)
            err1+=z*wrong1; err2+=z*(ans!=b)
            reads1+=z*bool(i1); reads2+=z*bool(i)
            mass+=z; paths+=1
    assert paths==32768 and mass==524288
    assert F(err1,mass)==F(144,1024)
    assert F(err2,mass)==F(182 if mode in ("skip","equal") else 173,1024)
    if mode.startswith('equal'):assert reads1==reads2==mass
    return dict(mode=mode, paths=paths, weighted_mass=mass,
                phase1_error=F(err1,mass),phase2_error=F(err2,mass),
                mean_error=F(err1+err2,2*mass),sum_errors=F(err1+err2,mass),
                mean_reads_by_round=[F(reads1,mass),F(reads2,mass)],
                next_zero_given_state=[F(counts[x,0],256) for x in X],
                final_rules_address_is_bitmask=[
                    dict(g=g,m=m,q=q,addr=i,parity_if_zero=a,parity_if_one=b)
                    for (g,m,q),(i,a,b) in sorted(table.items())])

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    print(json.dumps([replay(k)for k in ('free','skip','equal_free','equal')],default=str,indent=2))
