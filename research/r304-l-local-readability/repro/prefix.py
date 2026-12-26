"""Exhaustive small-tree verification of the globally optimal-endpoint example."""
from itertools import product
from functools import lru_cache
from certify import I, a,b,theta,c,F

X=tuple(product((0,1),repeat=3))
def prob(x,t):
    r=I(1)
    for bit in x:r*=t if bit else 1-t
    return r
def swap(x):return (x[0],x[2],x[1]) if x[0] else x
assert all(swap(swap(x))==x and sum(swap(x))==sum(x) for x in X)

def kernel(v,u):return prob(tuple(i^j for i,j in zip(v,u)),b)
def bound_min(values):
    values=list(values)
    return I(min(x.l for x in values),min(x.u for x in values))

def run(i,reverse=False):
    table={}
    for v in X:
        for ans in [0,1]:
            table[v,ans]=sum((prob(x,theta)*kernel(v,swap(x) if reverse else x)
                   * ((1-b) if ans==(x if reverse else swap(x))[i] else b) for x in X),I(0))
    total=sum(table.values(),I(0))
    assert total.l<=1<=total.u
    @lru_cache(None)
    def dp(pat,k):
        scores=[sum((table[v,y] for v in X if all(w==u or u==-1 for w,u in zip(v,pat))),I(0)) for y in [0,1]]
        if k:scores.extend(cost(pat,k,j) for j in range(3) if pat[j]==-1)
        return bound_min(scores)
    def cost(pat,k,j):
        return sum((dp(pat[:j]+(z,)+pat[j+1:],k-1) for z in (0,1)),I(0))
    start=(-1,)*3
    return tuple(tuple(cost(start,k,j) for j in range(3)) for k in [1,2,3])

if __name__=='__main__':
    rows=run(1)
    for k,row in enumerate(rows,1):print('depth',k,*map(str,row))
    for direction in [False,True]:
        x=run(0,direction)
        for k,row in enumerate(x,1):
            assert row[0].l<=(2*b*(1-b)).u and row[0].u>=(2*b*(1-b)).l
            for j in [1,2]:
                if k==1:assert row[0].u<row[j].l
                else:
                    # A noisy selector is independent of the other two noisy bits.
                    # At depth >= 2 every first read can include it.
                    assert abs(row[j].u-row[0].l)<F(1,10**12)
        for i in [1,2]:
            A,B,_=run(i,direction)
            assert A[i].u<min(A[0].l,A[3-i].l)
            assert B[0].u<B[i].l<B[3-i].l
            x=bound_min([A[0],A[3-i],a])-A[i]
            y=B[i]-B[0]
            penalty=F(2,3)*x*y/(x+y)
            assert penalty.l>F('0.000246')
            print('reverse',direction,'target',i,'necessary loss',penalty)
    print('PASS')

