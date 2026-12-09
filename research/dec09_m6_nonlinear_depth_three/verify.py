"""Exact independent replay of all finite ingredients; not an encoder search."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import random

W=512
M=list(range(W))
ORDER=9
FS=[m for m in M if m.bit_count() <=3]
RAD=[0]+[1<<i for i in range(ORDER)]

def char(mask,x): return 1-2*((mask & x).bit_count() & 1)

def parities_as_int(n,masks):
    return [sum((((h&x).bit_count()&1)<<x) for x in range(n)) for h in masks]

def assert_orthogonal(n,masks):
    bits=parities_as_int(n,masks)
    assert all((x^y).bit_count()==n//2 for x,y in combinations(bits,2))
    return comb(len(bits),2)

def fwht(a):
    a=a[:]
    n=len(a); k=1
    while k<n:
        for b in range(0,n,2*k):
            for j in range(b,b+k):
                x,y=a[j],a[j+k]
                a[j],a[j+k]=x+y,x-y
        k*=2
    return a

def int_binom(n,k): return comb(n,k) if 0<=k<=n else 0

def kr(k,d):
    return sum((-1)**j*int_binom(d,j)*int_binom(ORDER-d,k-j) for j in range(k+1))

def tree_value(tree,x):
    while not isinstance(tree,int):
        i,left,right=tree
        tree=right if ((x>>i)&1) else left
    return tree

def arbitrary_tree(rng,depth):
    if depth==0 or not rng.randrange(5):
        return rng.choice((-1,1))
    return rng.randrange(ORDER),arbitrary_tree(rng,depth-1),arbitrary_tree(rng,depth-1)

def main():
    assert len(FS)==130
    assert sum(comb(9,i) for i in range(4))==130
    feature_pairs=assert_orthogonal(W,FS)
    target_pairs=assert_orthogonal(128,list(range(128)))
    independent_g=[sum(kr(k,d) for k in range(4)) for d in range(10)]
    actual=[sum(char(m,d) for m in FS) for d in M]
    assert independent_g==[130,56,14,-4,-6,0,6,4,-14,-56]
    assert all(actual[d]==independent_g[d.bit_count()] for d in M)
    # Overlap with balls centered at 0, independent of support enumeration.
    for d in M:
        assert len(set(RAD) & {d^r for r in RAD})==(10 if d==0 else 2 if d.bit_count()<=2 else 0)
    # Character bit-columns for all codeword pairs, checks Gram entries
    # without relying on a hand-coded distance/combin expression.
    vectors=parities_as_int(W,FS)
    rows=[sum((((v>>x)&1)<<i) for i,v in enumerate(vectors)) for x in M]
    assert all(130-2*(rows[x]^rows[y]).bit_count()==actual[x^y] for x in M for y in M)
    # Independent example panels, including a nonlinear encoder and
    # arbitrary sets, sanity-check the ordered-pair factor of two.
    rng=random.Random(20261209)
    test_codes=[list(range(128)),[x for x in M if x.bit_count()%2==0][:128],
                [x+128*(x.bit_count()%2)+256*int(x.bit_count()>=4) for x in range(128)]]
    test_codes.extend(rng.sample(M,128) for _ in range(64))
    for code in test_codes:
        occupancy=[0]*W
        for x in code:
            for a in RAD: occupancy[x^a]+=1
        near=sum(1 for x in code for y in code if 1<=(x^y).bit_count()<=2)
        assert sum(occupancy)==1280
        assert sum(comb(n,2) for n in occupancy)==near>=1024
        off=sum(actual[x^y]**2 for x in code for y in code if x!=y)
        assert off>=near*14**2>=200704
    trees=640
    for i in range(trees):
        tree=arbitrary_tree(rng,3)
        values=[tree_value(tree,x) for x in M]
        h=fwht(values)
        assert all(z==0 for i,z in enumerate(h) if i.bit_count()>3)
        assert sum(z*z for z in h)==512**2
    floor=Q(128,130)+Q(200704,130**2*512)
    assert floor==Q(4258,4225)>1
    for q in range(128):
        t=q.bit_count()
        assert min(t,8-t)<=4
        for x in range(128):
            plain=char(q,x)
            comp=char(127,x)*char(127^q,x)
            assert comp==plain
    print("Walsh feature/target orthogonality pairs",feature_pairs,target_pairs)
    print("Hamming-distance Gram kernels",*independent_g)
    print("exact full cube Gram pairs",W**2,"translated unit-ball intersections",W)
    print("independent example-code ordered-pair receipts",len(test_codes),"synthetic depth-three tree extensions",trees)
    print("ordered-near bound 1024; off-diagonal energy 200704; necessary trace >= 4258/4225 > 1")
    print("four-read complement identity, exact",128**2,"input/query cases; no encoder search or timing run")

if __name__=="__main__":
    main()
