from functools import lru_cache
from itertools import product
from math import comb


def bands(n,r):
    return [tuple(range(i-r,i+r+1)) for i in range(n)]


def antichain(n):
    c = 0
    while comb(c,c//2)<n:
        c+=1
    return [a for a in range(1<<c) if a.bit_count()==c//2][:n],c


def exact_min(n,r):
    d=2*r+1
    y=tuple(range(-r,n+r))
    p=bands(n,r)
    args=[(i,j) for i,j in product(range(n),repeat=2) if abs(i-j)>=d]
    cell=[(sum(1<<y.index(z) for z in p[i]),sum(1<<y.index(z) for z in p[j])) for i,j in args]
    scans=set(sum(1<<k for k,(a,b) in enumerate(cell) if m&a==0 and m&b==b)
              for m in range(1<<len(y)))
    maximal=[]
    for m in sorted(scans,key=int.bit_count,reverse=True):
        if m and not any(m&x==m for x in maximal):
            maximal.append(m)
    bybit=[[m for m in maximal if m&(1<<k)] for k in range(len(args))]
    @lru_cache(None)
    def solve(mask):
        if not mask: return 0
        _,i=min((len(ms),i) for i,ms in enumerate(bybit) if (mask>>i)&1)
        return 1+min(solve(mask&~m) for m in bybit[i])
    return solve((1<<len(args))-1),1<<len(y)


def constructive(n,r):
    d=2*r+1
    y=bands(n,r)
    near=n<=2*d
    l=3*d
    if near:
        f=[lambda j,b=b,s=s: (j>b)^s for b in range(r,n-d+r) for s in (False,True)]
    else:
        f=[lambda j,b=b: ((j-(b+1))%(2*l))<l for b in range(2*l)]
        for t in range(3):
            off=t*d
            a=(-r-off)//l
            z=(n-1+r-off)//l
            code,c=antichain(z-a+1)
            f += [lambda j, off=off,a=a,code=code,k=k: bool((code[(j-off)//l-a]>>k)&1) for k in range(c)]
    lookup=[[tuple({h(z) for z in ys}) for ys in y] for h in f]
    oriented=0
    for i,j in product(range(n),repeat=2):
        if abs(i-j)>=d:
            assert any(row[i]==(False,) and row[j]==(True,) for row in lookup),(n,r,i,j)
            oriented+=1
    if near:
        assert len(f)==2*(n-d)
    return oriented


def prefix_bound_example(n,s):
    b=(n+s-1)//s
    code,c=antichain(b)
    demand=0
    for x,z in product(range(n),repeat=2):
        if x==z: continue
        a,bb=x//s,z//s
        if a==bb:
            decode=lambda u: u%s==z%s
        else:
            k=next(k for k in range(c) if ((code[bb]>>k)&1) and not ((code[a]>>k)&1))
            decode=lambda u: bool((code[u//s]>>k)&1)
        assert not decode(x) and decode(z)
        demand+=1
    return demand


if __name__=="__main__":
    finite=[]
    function_count=0
    for r,ns in ((0,range(2,8)),(1,range(4,8)),(2,range(6,10))):
        for n in ns:
            got,seen=exact_min(n,r)
            d=2*r+1
            if r==0:
                assert got==antichain(n)[1]
            if n<=2*d:
                assert got==2*(n-d)
            finite.append((n,r,got))
            function_count+=seen
    print("exact classifier covers",finite,";",function_count,"candidate truth tables")
    total=0
    panels=0
    for r in range(11):
        d=2*r+1
        for n in range(d+1,max(2*d+3,42)+1):
            total+=constructive(n,r)
            panels+=1
    print("universal constructive cases:",panels,";",total,"ordered pair/band guarantees")
    bad=0
    for r in range(1,9):
        for i,j in product(range(20),repeat=2):
            if i<j<=i+2*r:
                assert j-r in bands(20,r)[i] and j-r in bands(20,r)[j]
                bad+=1
    print("distinct-tag ambiguous report instances:",bad)
    q=sum(prefix_bound_example(n,max(2,n.bit_length())) for n in range(2,31))
    print("separate noiseless streaming prefix construction:",q,"ordered exact tag pairs")
    assert dict(((n,r),c) for n,r,c in finite)[6,1]==6
    print("n=4 and n=6 at r=1: exactly 2 and 6 labels; no live RF or native behavior")
