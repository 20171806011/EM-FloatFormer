from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter


def bayes(rows, labels, weights, d):
    @lru_cache(None)
    def f(worlds, used, depth):
        tally=Counter()
        for w in worlds:
            tally[labels[w]]+=weights[w]
        best=max(tally.values())
        if depth:
            for i in range(len(rows[0])):
                if used>>i&1:
                    continue
                groups={}
                for w in worlds:
                    groups.setdefault(rows[w][i],[]).append(w)
                best=max(best,sum(f(tuple(g),used|(1<<i),depth-1) for g in groups.values()))
        return best
    return Fraction(f(tuple(range(len(rows))),0,d),sum(weights))


def full(k,n,d):
    words=list(product(range(n),repeat=k))
    rows=[tuple(sum(1<<j for j,x in enumerate(words) if x[i]==a[i])
                for i in range(k)) for a in words]
    for j,row in enumerate(rows):
        common=(1<<len(words))-1
        for mask in row:
            common &= mask
        assert common==1<<j
    return bayes(rows,list(range(len(words))),[1]*len(words),d)


def and_checks(k,d):
    rows=[(1,)*k]+[tuple(int(j!=i) for j in range(k)) for i in range(k)]
    err=Fraction(k-d,2*k-d)
    low=1-bayes(rows,[1]+[0]*k,[k-d]+[1]*k,d)
    assert low==err
    queries=list(combinations(range(k),d))
    p=Fraction(k,2*k-d)
    worst=0
    for bits in product((0,1),repeat=k):
        pos=all(bits)
        likely_yes=p*Fraction(sum(all(bits[i] for i in q) for q in queries),len(queries))
        worst=max(worst,1-likely_yes if pos else likely_yes)
    assert worst==err
    return err


if __name__=="__main__":
    for k,n in ((2,2),(3,2),(4,2),(3,3),(5,2)):
        for d in range(k+1):
            p=full(k,n,d)
            assert p==Fraction(n**d,n**k)
            q=and_checks(k,d)
            if d==k-1:
                print(f"k={k}, n={n}, d={d}: exact-on-family lifetime error={1-p}; AND minimax error={q}")
    print("22 depth/instance checks, all Bayes leaf counts and AND worst cases exact")
