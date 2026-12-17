#!/usr/bin/env python3
"""Independent finite arithmetic fixtures, not natural radio data."""
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from decimal import Decimal, localcontext


def partitions(n):
    """Every partition, without multiplying by permutations of cache labels."""
    blocks = []
    def walk(k):
        if k == n:
            yield tuple(tuple(b) for b in blocks)
            return
        for b in blocks:
            b.append(k)
            yield from walk(k+1)
            b.pop()
        blocks.append([k])
        yield from walk(k+1)
        blocks.pop()
    yield from walk(0)


def zero_miss_slot(world, cells):
    modes = len(world[0])
    alph = max(max(x) for x in world) + 1
    num = sum(len(cell)*sum(len({world[x][i] for x in cell}) for i in range(modes))
              for cell in cells)
    return F(num,len(world)*modes*alph)


def late_archive_slot(world, labels, archive):
    """Independent direct count conditional on the actually requested row."""
    M, Q = len(world[0]), max(max(x) for x in world) + 1
    # supports by mode/true joint observed label, no phantom row read
    supp = defaultdict(set)
    for x in world:
        for i in range(M):
            supp[(labels[x],i,archive(x,i))].add(x[i])
    naccept = sum(len(supp[(labels[x],i,archive(x,i))]) for x in world for i in range(M))
    return F(naccept,len(world)*M*Q)


def binom(n,j,q):
    return F(comb(n,j))*q**j*(1-q)**(n-j)


def np_threshold(n,eta,a):
    """Randomized tie if needed; relation H0 ~ Bin(n,1/2) and H1 ~ Bin(n,eta)."""
    fa,power=F(0),F(0)
    for j in range(n+1):
        n0,n1=binom(n,j,F(1,2)),binom(n,j,eta)
        if fa+n0>a:
            x=(a-fa)/n0
            assert 0 <= x < 1
            return j-1,x,power+x*n1
        fa,power=fa+n0,power+n1
    return n,F(0),power


def dec(x):
    with localcontext() as c:
        c.prec=40
        return format((Decimal(x.numerator)/Decimal(x.denominator)).quantize(Decimal("0.000000001")), "f")


out = {"data":"synthetic finite laws; no receiver measurements"}
summaries={}
cases=0
for M,m in [(1,2),(2,1),(3,1)]:
    X=list(product(range(2**m),repeat=M))
    best={}
    for P in partitions(len(X)):
        q=zero_miss_slot(X,P)
        assert q>=F(1,2**m) and q**M*len(P)>=1
        best[len(P)]=min(best.get(len(P),F(1)),q)
        cases+=1
    summaries[f"M{M}m{m}"]={str(c):str(v) for c,v in sorted(best.items())}
out["exact_small_partitions"]={"count":cases,"best_null_size_by_labels":summaries}

# Exhaust every two-label split of a 16-history source (fix the label of zero).
X=list(product(range(4),repeat=2))
best=F(1)
for mask in range(1 << 15):
    cells=[[],[]]
    for j in range(len(X)):
        c=0 if j==0 else ((mask >> (j-1)) & 1)
        cells[c].append(j)
    cells=[c for c in cells if c]
    q=zero_miss_slot(X,cells)
    assert q>=F(1,4) and q*q*len(cells)>=1
    best=min(best,q)
out["two_label_split"]={"cases":1 << 15, "modes":2,"chips":2,"best_null_size":str(best)}

# Compare actual single-row archive decisions to the hypothetical table reduction
# without assuming fixed-prefix encoders. Here W_i may be any function of the
# whole old input, ensuring the lower bound also covers a true coordinate read.
n=0
strict=0
X=list(product(range(2),repeat=2))
for masks in product(range(16),repeat=3):
    c={x:(masks[0] >> j)&1 for j,x in enumerate(X)}
    W={x:tuple((masks[i+1] >> j)&1 for i in range(2)) for j,x in enumerate(X)}
    fs=defaultdict(list)
    for j,x in enumerate(X):
        fs[c[x],W[x]].append(j)
    q=late_archive_slot(X,c,lambda x,i: W[x][i])
    q_free = zero_miss_slot(X,fs.values())
    assert q >= q_free and q*q*2*2**2>=1
    if q > q_free:
        strict+=1
    accepts=defaultdict(set)
    for x in X:
        for i in range(2):
            accepts[c[x],i,W[x][i]].add(x[i])
    table_same_decoder = F(sum(len(cell)*sum(len(accepts[label,i,t[i]]) for i in range(2))
                        for (label,t),cell in fs.items()),len(X)*2*2)
    assert q == table_same_decoder
    n+=1
out["archive_table_reduction"]={"cases":n,"artificially_granting_all_rows_would_strictly_help":strict}

# Concrete exact cache/rewind frontier, including its finite collision floor.
M,R,m,a=32,64,12,F(1,64)
k=m
assert a==F(R,2**k)
out["dyadic_budget"]={"M":M,"R":R,"m":m,"alpha":str(a),"per_hour_T10":dec(a*3600/10),
      "pairs_archive_bits_cache_bits":[[s,M*max(0,k-s)] for s in [0,4,8,12]],
      "known_mode_cache_bits":k,"external_archive_symbol_count":M*m}
report=[]
for n in (12,32,64,128):
    eta, A=F(1,4),a/R
    t, w, pw=np_threshold(n,eta,A)
    assert (sum(binom(n,j,F(1,2)) for j in range(t+1)) + w*binom(n,t+1,F(1,2)) == A)
    report.append({"chips":n,"max_certain_mismatch":t,"randomized_next":dec(w),"power":dec(pw)})
out["binary_flip_example"]={"eta":"1/4","local_false_size":str(a/R),"cases":report}
print(json.dumps(out,sort_keys=True,indent=2))
