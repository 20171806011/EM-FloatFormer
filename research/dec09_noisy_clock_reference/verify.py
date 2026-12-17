"""Dependency-free exact checks for the circular bridge model (not a Monte Carlo test)."""
from functools import lru_cache
from itertools import combinations_with_replacement

def distance(m,x,y):
    return min((x-y)%m,(y-x)%m)

def masks(m):
    return [[sum(1<<i for i in range(m) if distance(m,i,c)<=r)
             for c in range(m)] for r in range(m//2+1)]

def contained(a,b):
    return a & b == a

def feasible(reports, good, q, f, m):
    # Build mask of points covered by at least q-f reports (i.e. plausible truths).
    counts=[0]*m
    for z in reports:
        for i in range(m):
            counts[i]+=(good[z]>>i)&1
    return sum(1<<i for i,n in enumerate(counts) if n>=q-f)

def geometry():
    cases=nonempty=regime=boundary=0
    for m in range(3,19):
        balls=masks(m)
        @lru_cache(None)
        def enclosing(s):
            return next(r for r,bs in enumerate(balls) if any(contained(s,b) for b in bs))
        for e in range((m-1)//4+1):
            good=balls[e]
            for q in range(1,6):
                for f in range((q-1)//2+1):
                    worst=0
                    # Every tuple is represented up to common rotation and permutation
                    # since at least one report can be rotated to zero.
                    for tail in combinations_with_replacement(range(m),q-1):
                        s=feasible((0,)+tail,good,q,f,m)
                        cases+=1
                        if s:
                            nonempty+=1
                            w=enclosing(s)
                            assert w<=2*e,(m,q,f,e,s,w)
                            worst=max(worst,w)
                    if m>6*e or q>3*f:
                        assert worst==e,(m,q,f,e,worst)
                        regime+=1
                    if m==6*e and q<=3*f:
                        assert worst==2*e,(m,q,f,e,worst)
                        boundary+=1
    print(f'Geometry: {cases:,} symmetry-reduced input/parameter cases; {nonempty:,} nonempty feasible sets; {regime} exact radius-e parameter cases, {boundary} exact radius-2e boundary cases.')

def parts(m):
    # Enumerate all unlabelled, nonempty-cell partitions of old inputs.
    groups=[]
    def rec(i):
        if i==m:
            yield tuple(groups)
            return
        for j in range(len(groups)):
            groups[j]|=1<<i
            yield from rec(i+1)
            groups[j]^=1<<i
        groups.append(1<<i)
        yield from rec(i+1)
        groups.pop()
    yield from rec(0)

def maximal(ss):
    ss=sorted(set(ss),key=int.bit_count,reverse=True)
    out=[]
    for s in ss:
        if not any(contained(s,t) for t in out): out.append(s)
    return out

def direct_frontier(m,e,q,f,r,pp):
    # No noise-floor theorem, span arithmetic, or bin geometry used by this oracle.
    # Each bridge message corresponds to the union of all feasible-truth sets assigned
    # to it; each old cell plus this union must be coverable by one radius-r ball.
    bs=masks(m)
    tests=maximal(feasible(z,bs[e],q,f,m) for z in
                  combinations_with_replacement(range(m),q))
    cover={}
    for b in range(1,1<<m):
        c=sum(1<<j for j,s in enumerate(tests) if contained(s,b))
        if c: cover[b]=c
    def bits(a): return [i for i in range(m) if a>>i&1]
    @lru_cache(None)
    def works(a,b):
        s=0
        for i in bits(a):
            for j in bits(b): s|=1<<((i+j)%m)
        return any(contained(s,t) for t in bs[r])
    target=(1<<len(tests))-1
    @lru_cache(None)
    def mincover(choices):
        @lru_cache(None)
        def visit(rem):
            if not rem: return 0
            need=rem&-rem
            return min((1+visit(rem&~d) for d in choices if d&need), default=10**6)
        return visit(target)
    result=[10**6]*(m+1)
    for p in pp:
        ds=tuple(sorted(maximal(v for b,v in cover.items() if all(works(a,b) for a in p))))
        value=mincover(ds)
        result[len(p)]=min(result[len(p)],value)
    return [min(result[1:c+1]) for c in range(1,m+1)]

def ceilings(m,c): return (m+c-1)//c

def programs():
    total=nparam=0; critical=None
    for m,e in ((5,1),(6,1),(7,1)):
        pp=list(parts(m))
        for q,f in ((1,0),(3,1),(4,1)):
            for r in range((m-2)//2+1):
                seen=direct_frontier(m,e,q,f,r,pp)
                total+=len(pp); nparam+=1
                if m>6*e or q>3*f:
                    # D has no a priori cap: above M cannot improve the oracle in the
                    # theorem's regimes because the raw estimator itself has M states.
                    pred=[next((d for d in range(1,m+1) if
                        r>=e and ceilings(m,c)+ceilings(m,d)<=2*(r-e)+2),10**6)
                        for c in range(1,m+1)]
                    assert seen==pred,(m,e,q,f,r,seen,pred)
                if (m,e,q,f,r)==(6,1,3,1,2): critical=seen
                if (m,e,q,f,r)==(6,1,3,1,1): assert min(seen)>=10**6
    print(f'Direct communication oracle: {total:,} old partitions across {nparam} parameter settings (M=5,6,7); unrestricted bridge-message unions solved by exact minimum set cover.')
    print('Boundary example M=6,e=f=1,q=3,r=2; minimum D at C=1..6:', ['impossible' if x>=10**6 else x for x in critical])

def split():
    def frontier(e):
        pairs=[(a,b) for a in range(9) for b in range(9) if ceilings(256,1<<a)+ceilings(256,1<<b)<=2*(4-e)+2]
        k=min(a+b for a,b in pairs)
        return [ab for ab in pairs if sum(ab)==k]
    assert frontier(0)==[(5,7),(6,6),(7,5)] and frontier(1)==[(6,6)]
    print('256 ticks, target ±4: e=0 minimum splits', frontier(0),'; e=1 minimum splits',frontier(1))

if __name__=='__main__':
    geometry()
    programs()
    split()
