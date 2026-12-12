"""Independent finite cross-checks for a single arbitrary *pre*-write probe."""
from itertools import product, combinations
from functools import lru_cache
from math import prod
import json

if not __debug__:
    raise RuntimeError("need active assertions")


def members(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x^=y


def replace(x,i,b):
    return x&~(1<<i) | b<<i


def small(d):
    """Enumerate all collections of candidate nonempty fibers up to the first success."""
    raw=range(1<<d)
    universe=(1<<len(raw))-1
    slots=[sum(1<<x for x in raw if x>>j&1) for j in range(d)]
    @lru_cache(None)
    def depth(t):
        if not (t&1) or t==1:return 0
        return 1+min(max(depth(t&s),depth(t&~s)) for s in slots if t&s and t&~s)
    @lru_cache(None)
    def options(t):
        def image(X):
            u=0
            for x in members(X):u|=1<<replace(x,i,b)
            return u
        out=[]
        for i,b in product(range(d),range(2)):
            out.append(tuple((image(t&s),image(t&~s)) for s in slots))
        return tuple(out)
    def closes(C):
        g=0
        for t in C:g|=t
        if g!=universe:return False
        def holds(X):return any(X&~t==0 for t in C)
        return all(any(holds(a) and holds(b) for a,b in row) for t in C for row in options(t))
    rows=[]
    for r in range(d+1):
        eligible=[t for t in range(1,universe+1) if depth(t)<=r]
        def find(k):
            count=0
            for C in combinations(eligible,k):
                count+=1
                if closes(C):return C,count
            return None,count
        work=[]
        for k in range(1,len(raw)+1):
            C,n=find(k)
            work.append(n)
            if C is not None:break
        assert C and len(C)==k
        # Validate each reported witness using raw loops, not the image function.
        for t in C:
            for i,b in product(range(d),range(2)):
                assert any(all(any(all((z>>replace(x,i,b))&1 for x in members(t)
                                         if x>>j&1==a) for z in C) for a in (0,1))
                           for j in range(d))
        assert k==[1,2,2,4][d-r]
        rows.append(dict(r=r,width=k,checked_per_width=work,
                         witness=[list(members(t)) for t in C]))
    return dict(d=d,rows=rows)


def count_two():
    """Two names, two raw slots, r=0: all labels are forced by OR (zero name fixed).
    Count all selectors and next-label maps, including unreachable answer branches."""
    ans={}
    for scheme in ['target_only','other_only','free','free_independent_of_new']:
        cells=[]
        for u,i in product(range(2),range(2)):
            cells.append(sum(
                all(answer[b][x>>addr[b]&1]==bool(replace(x,i,b))
                    for b,x in product(range(2),range(4)) if bool(x)==u)
                for addr in product(range(2),repeat=2)
                if ((scheme=='target_only' and addr==(i,i)) or
                    (scheme=='other_only' and addr==(1-i,1-i)) or
                    scheme=='free' or
                    (scheme=='free_independent_of_new' and addr[0]==addr[1]))
                for answer in product(tuple(product(range(2),repeat=2)),repeat=2)))
        ans[scheme]=prod(cells)
    assert ans==dict(target_only=0,other_only=16,free=1024,free_independent_of_new=64)
    return ans


def four_one(paths):
    """All three-label machines for d=4, r=1 at a fixed zero-fiber mask pattern.
    Each nonzero-only label may be unused, so this tests <=3, not just exactly 3.
    Bits of a mask here encode raw vectors, not addresses, except in paths."""
    d,k=4,3
    raw=range(1<<d)
    full=(1<<len(raw))-1
    slot=[sum(1<<x for x in raw if x>>j&1) for j in range(d)]
    # A label containing zero can only also contain vectors hitting its one query slot.
    lim=tuple(sum(1<<x for x in raw if x==0 or x&p) for p in paths)+(full-1,)*(k-len(paths))
    def addrs(t):
        return tuple(j for j,X in enumerate(lim) if t&~X==0)
    @lru_cache(None)
    def rows(t,i,b):
        def image(y):
            m=slot[i]
            if b:return (y&m)|((y&~m)<<(1<<i))
            return (y&~m)|((y&m)>>(1<<i))
        pairs=sorted({(image(t&m),image(t&~m)) for m in slot})
        return tuple((a,c,addrs(a),addrs(c)) for a,c in pairs)
    actions=tuple(product(range(k),range(d),range(2)))
    @lru_cache(None)
    def visit(C):
        # In any successful extension U of C, each requirement has some repair
        # C' with C < C' <= U. Branch on a requirement with fewest repairs.
        def requirements():
            unc=full
            for t in C:unc&=~t
            for x in members(unc):
                s=1<<x
                yield {C[:j]+(C[j]|s,)+C[j+1:] for j in addrs(s)}
            for t,i,b in actions:
                if not C[t]:continue
                choices=rows(C[t],i,b)
                if any(any(a&~C[l]==0 for l in I) and any(c&~C[l]==0 for l in J)
                       for a,c,I,J in choices):continue
                repairs=set()
                for a,c,I,J in choices:
                    for y,z in product(I,J):
                        nxt=list(C)
                        nxt[y]|=a
                        nxt[z]|=c
                        repairs.add(tuple(nxt))
                # If a smaller repair is available, its search also covers this one.
                yield {x for x in repairs if not any(
                    y!=x and all(a&~b==0 for a,b in zip(y,x)) for y in repairs)}
        best=None
        for R in requirements():
            if not R:return False
            if best is None or len(R)<len(best):best=R
        if best is None:return True
        assert C not in best
        return any(visit(z) for z in sorted(best))
    origin=tuple(int(i<len(paths)) for i in range(k))
    result=visit(origin)
    assert not result
    return dict(zero_paths=paths,partial_covers=visit.cache_info().currsize,possible=result)


def upper():
    writes=queries=0
    for d in range(9):
        for k in range(d+1):
            mask=(1<<k)-1
            def paired(x):
                return sum((int(bool(x&(3<<(2*j))&mask))<<j) for j in range((k+1)//2))
            for x in range(1<<d):
                z=paired(x)
                weight=(x&mask).bit_count()
                rest=x&~mask
                assert bool(z or rest)==bool(weight or rest)==bool(x)
                queries+=1
                for i,b in product(range(d),range(2)):
                    y=replace(x,i,b)
                    if i>=k:
                        u=z
                        new=weight
                    else:
                        j=i^1
                        a=(x>>j)&1 if j<k else 0
                        u=replace(z,i//2,b|a)
                        new=weight-((x>>i)&1)+b
                    assert u==paired(y) and new==(y&mask).bit_count()
                    writes+=1
    return dict(all_write_checks=writes,query_checks=queries)


if __name__=='__main__':
    print(json.dumps(dict(all_fiber_search=[small(d) for d in range(4)],
                          two_slot_two_label_maps=count_two(),
                          three_labels_d4_r1=[four_one(p) for p in
                              [(1,),(1,1),(1,2),(1,1,1),(1,1,2),(1,2,4)]],
                          constructions=upper()),indent=2,sort_keys=True))
