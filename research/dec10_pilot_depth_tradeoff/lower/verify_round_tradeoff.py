#!/usr/bin/env python3
"""Regression checks of rational chain geometry and block decisions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

counts = Counter()

def fits(e, drives, word, off, report):
    return all(abs(y - (a*s + off)) <= e for a,s,y in zip(drives,word,report))

def singleton_chain(k):
    return [tuple(-1 if i < j else 1 for i in range(k)) for j in range(k+1)]

# Directly intersect integer intervals for chain x weak cube reports; replay
# every combined word using the one offset associated with its chain rank.
for e in (4,6,8):
    for B in range(1,e+1):
        C = min(B,e//2)
        for k in range(1,4):
            for excess in product(range(1,C+1),repeat=k):
                if sum(excess)>C: continue
                chain=singleton_chain(k)
                off=[-C+2*sum(excess[:i]) for i in range(k+1)]
                assert all(abs(z)<=C<=B for z in off)
                for weak in product(range(e-C+1),repeat=2):
                    a=tuple(e+x for x in excess)+weak+(e+B+1,)
                    candidates=[(p+w+(-1,),z) for p,z in zip(chain,off)
                                for w in product((-1,1),repeat=2)]
                    report=tuple(max(coef*p[i]+z for p,z in candidates)-e
                                 for i,coef in enumerate(a[:k]))+(0,0,-a[-1])
                    assert all(fits(e,a,p,z,report) for p,z in candidates)
                    counts["chain_cube_shared_reports"]+=1
                    counts["chain_cube_worlds"]+=len(candidates)

# A chain can have simultaneous flips, unlike the hard singleton chain.
# First-shot upper uses only the fact that a coordinate never flips twice.
for groups in product((1,2),repeat=5):
    p=[j for j,g in enumerate(groups) for _ in range(g)]
    chain=[tuple(-1 if h<j else 1 for h in p) for j in range(len(groups)+1)]
    for length in range(1,len(chain)+1):
        for j1,j2,j3 in product(range(1,5),repeat=3):
            J=(j1,j2,j3)
            if length>prod(J): continue
            for target in chain[:length]:
                choices=chain[:length]
                for r,j in enumerate(J):
                    K=prod(J[r+1:])
                    cuts=range(K,len(choices),K)
                    reps=[next(i for i,v in enumerate(choices[c])
                               if v!=choices[c-1][i]) for c in cuts]
                    assert len(reps)==len(set(reps))<=j-1
                    choices=[s for s in choices if all(target[i]==s[i] for i in reps)]
                    assert 1<=len(choices)<=K
                    counts["parallel_split_steps"]+=1
                assert choices==[target]
                counts["three_followup_exact_decodes"]+=1

# Check the largest-block lower step with z=0 on every contiguous subchain
# of up to 8 flips, for every possible set of strong axes.
for k in range(1,9):
    chain=singleton_chain(k)
    for i in range(k+1):
        for j in range(i+1,k+2):
            states=chain[i:j]
            for mask in range(1<<k):
                active=[i for i in range(k) if mask>>i&1]
                groups={}
                for w in states:
                    key=tuple(w[i] for i in active)
                    groups.setdefault(key,[]).append(w)
                assert len(groups)<=len(active)+1
                block=max(groups.values(),key=len)
                assert block==states[states.index(block[0]):states.index(block[-1])+1]
                assert len(block)*(len(active)+1)>=len(states)
                a=tuple(2 if i in active else 1 for i in range(k))
                y=tuple(a[i]*block[0][i] if i in active else 0 for i in range(k))
                assert all(fits(1,a,w,0,y) for w in block)
                counts["largest_block_adversary_steps"]+=1

for name,count in sorted(counts.items()): print(f"{name}\t{count}")
