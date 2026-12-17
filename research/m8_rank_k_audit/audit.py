from itertools import combinations, product
from functools import lru_cache
from random import Random

def depth(edges):
    @lru_cache(None)
    def rec(e):
        if not e or not e[0]:
            return 0
        return min(1 + max(rec(tuple(x for x in e if v not in x)),
                           rec(tuple(sorted(x[:x.index(v)] + x[x.index(v)+1:]
                                            for x in e if v in x))))
                   for v in set().union(*map(set,e)))
    return rec(tuple(sorted(set(edges))))

def predicted(y, t, q, k):
    n = len(y)
    supp = [tuple(i for i,r in enumerate(y) if r >> j & 1) for j in range(t)]
    h = next((j for j,s in enumerate(supp) if len(s)<q), t)
    margins = [(len(supp[j])-q+1, supp[j]) for j in range(h)]
    if h < t:
        margins.append((q-len(supp[h]),tuple(i for i in range(n) if i not in supp[h])))
    if any(m<k for m,_ in margins):
        return n,n
    edges = set().union(*(set(combinations(a,k)) for m,a in margins if m==k))
    return len(set().union(*map(set,edges))), depth(edges)

def exact(y,t,q,k):
    n = len(y)
    def label(x):
        return next((j for j in range(t) if sum(r>>j&1 for r in x)<q),t)
    x = []
    for changes in range(min(n,k)+1):
        for ids in combinations(range(n),changes):
            for ms in product(range(1,1<<t),repeat=changes):
                w = list(y)
                for i,m in zip(ids,ms):
                    w[i] ^= m
                w = tuple(w)
                x.append((w,label(w)))
    pairs = {}
    for w,h in x:
        for i in range(n):
            key = i,w[:i]+w[i+1:]
            pairs.setdefault(key,h)
    fixed = {i for w,h in x for i in range(n) if pairs[i,w[:i]+w[i+1:]]!=h}
    @lru_cache(None)
    def rec(ids, mask):
        if all(x[i][1]==x[ids[0]][1] for i in ids):
            return 0
        best = mask.bit_count()
        for v in range(n):
            if mask>>v & 1:
                groups = {}
                for i in ids:
                    groups.setdefault(x[i][0][v],[]).append(i)
                if len(groups)>1:
                    best = min(best,1+max(rec(tuple(g),mask^(1<<v)) for g in groups.values()))
        return best
    return (len(fixed),rec(tuple(range(len(x))), (1<<n)-1)),len(x)

if __name__ == '__main__':
    rnd = Random(160331)
    cases = [(y,n,t,q,k) for n in range(1,5) for t in (1,2) for y in product(range(1<<t),repeat=n)
             for q in range(1,n+1) for k in range(1,n+1)]
    cases += [(tuple(rnd.randrange(8) for _ in range(n)),n,3,rnd.randint(1,n),rnd.randint(1,min(3,n)))
              for n in range(3,7) for _ in range(20)]
    worlds=0
    for y,n,t,q,k in cases:
        actual,m=exact(y,t,q,k)
        prediction=predicted(y,t,q,k)
        assert actual==prediction,(y,n,t,q,k,actual,prediction)
        worlds += m
    print(f'{len(cases)} panels, {worlds} complete feasible truth tables: exact match')

    # Uniform extremizers by recursive disjoint union plus coning.
    def extremizer(k,d,lo=0):
        if k==1: return [(i,) for i in range(lo,lo+d)],lo+d
        if d<k: return [],lo
        a,mid=extremizer(k,d-1,lo)
        b,hi=extremizer(k-1,d-1,mid)
        return a+[e+(hi,) for e in b],hi+1
    from math import comb
    for k in range(2,5):
        for d in range(k,min(k+4,7)):
            a,n=extremizer(k,d)
            assert n==comb(d+1,k)-1 and depth(a)==d
    print('11 exact cone extremizers (ranks 2–4)')
