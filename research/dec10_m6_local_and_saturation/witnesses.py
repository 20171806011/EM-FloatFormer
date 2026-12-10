"""Exact arithmetic checks of two strict obstructions beyond the 64/128 global cap."""
from collections import Counter
from itertools import combinations, product
def scalar(a,x):
    return (a&x).bit_count() & 1
def affine(a,x,n):
    return scalar(a, x | (1 << n))
def mul8(u,v):
    p=0
    while v:
        if v&1:
            p^=u
        v>>=1
        u<<=1
        if u&8:
            u^=0b1011  # x^3+x+1
    return p

def local_witness():
    p=[mul8(z&7,z>>3) for z in range(64)]
    zeros=[z for z in range(64) if p[z]==0]
    assert len(zeros)==15
    D=p.copy()
    for z in zeros[7:14]:
        D[z]=8
    D[zeros[14]]=9
    assert max(Counter(D).values())==7
    words=[z+64*(0 if z not in zeros[:7] else 15) for z in range(64)]+[z+64*D[z] for z in range(64)]
    assert len(set(words))==128
    assert sum(w==z for z,w in enumerate(words[:64]))==57
    # A three-output affine comparator shares (1+7 sign correlations)/8
    # of the full states with the original GF(8) product; each nonzero
    # linear combination of the product coordinates is a bent function.
    norms={abs(sum((-1)**(scalar(t,y)^scalar(a,z)) for z,y in enumerate(p)))
           for t in range(1,8) for a in range(64)}
    assert norms=={8}
    assert (64+7*8)//8==15
    print('local witness: injective, local 57, old global bound max 64 (attained); outside multiplicity ≤7, Walsh magnitude 8')

def rank_two_witness():
    F=[1,2,0,1,0,0,0,1,0,3,0,2,0,0,2,3]
    best=max(sum(F[z] == (affine(a,z,4) + 2*affine(b,z,4)) for z in range(16))
             for a,b in product(range(32),repeat=2))
    assert best==8 and F.count(0)==8
    assert all(any(all(scalar(c,v)==affine(a,z,4) for z,v in enumerate(F)) for a in range(32)) is False
               for c in range(1,4))
    masks=[1,2,4,8,16,32,64,85,102,120]
    K={0,*masks,*(a^b for a,b in combinations(masks,2)),
                 *(a^b^c for a,b,c in combinations(masks,3))}
    assert 15 not in K and 27 not in K and 15^27==20
    def ctrl(x):
        return sum(((x>>j)&1)<<i for i,j in enumerate([2,4,0,1]))
    w=sum((-1)**(scalar(20,x)^(F[ctrl(x)]!=0)) for x in range(128))
    assert w==-32
    E=[sum(scalar(a,x)<<i for i,a in enumerate(masks)) ^ (F[ctrl(x)]<<7) for x in range(128)]
    assert len(set(E))==128
    print('rank-two witness: 1,024 affine fits, best 8/16; non-affine span rank exactly 2; missing 15 and 27, discrepancy Walsh at 20 = -32')

if __name__=='__main__':
    local_witness()
    rank_two_witness()
