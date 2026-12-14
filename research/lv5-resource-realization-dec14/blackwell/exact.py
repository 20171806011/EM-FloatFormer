"""Independent finite tests; there is no measured physics or trained model here."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
import json


def tv(p, q):
    assert sum(p) == sum(q) == 1 and min(p+q) >= 0
    return sum(abs(a-b) for a,b in zip(p, q))/2


def frontier():
    w = [F(1,8), F(1,4), F(1,8), F(1,2)]
    p = [F(1,10), F(2,5), F(1,4), F(3,10)]
    a = [v*(1-2*q) for v,q in zip(w,p)]
    n = len(w)
    kept = sorted(range(n), key=lambda i: -a[i])
    rows, vals = 0, []
    for r in range(1,n+1):
        expected = sum((a[j] for j in kept[r:]), F())/2
        T = kept[:r]
        for x in product((0,1), repeat=n):
            v = [v0*(1-q if x[j]==y else q) for j,(v0,q) in enumerate(zip(w,p))
                 for y in (0,1)]
            s = [F()]*(2*n)
            for u in T:
                group = [j for j in range(n) if (j if j in T else T[0]) == u]
                pr = sum(w[j] for j in group)
                m = x[u]
                for j in group:
                    for b in (0,1):
                        for y in (0,1):
                            pb = int(m==b) if u==j else F(1,2)
                            s[2*j+y] += pr*(w[j]/pr)*pb*(1-p[j] if b==y else p[j])
            assert tv(v,s)==expected
            rows += 1
        vals.append(str(expected))
    assert vals==["17/160","9/160","1/40","0"]
    return dict(tv=vals, rows=rows, protected_order=kept)


def rigidity():
    # All four-row senders on grid {0,1/2,1} and all ordered pair decoders.
    words = list(product((0,1), repeat=2))
    signed = [tuple(x[j]^o for x in words) for j,o in product((0,1),repeat=2)]
    assert len(signed)==4
    d = F(1,2)
    cases=sharp=0
    for pp in product((F(),F(1,2),F(1)),repeat=len(words)):
        errs=[sum(1-p if z else p for p,z in zip(pp,i))/len(words) for i in signed]
        k=errs.index(min(errs))
        for a,b in product(range(4),repeat=2):
            e=miss=F()
            for r,p in enumerate(pp):
                for m,i,prob in ((0,a,1-p),(1,b,p)):
                    e+=prob*(signed[i][r]!=m)/4
                    miss+=prob*(i!=k or m!=signed[k][r])/4
            u=F((a!=k)+(b!=k),2)
            assert e==(errs[a]+errs[b])/2
            assert d*max(u,miss)<=2*e
            if 6*e<=d:
                assert d*max(u,miss)<=e
                sharp+=1
            cases+=1
    # Mixed decoder nearest-neighbour substitution attains sharp local slope.
    for a in (F(1,100),F(1,8),F(1,6)):
        total=F()
        for x in words:
            total+=a*(x[1]!=x[0])/4
        assert total==a*d and 6*total<=d
    return dict(grid=cases, grid_in_local_range=sharp, sharp_nonzero_mixtures=3)


def dictionaries():
    rows = []
    for t in range(2,6):
        A = tuple(range(2*t))
        full = set(A)
        D = [frozenset(s) for s in combinations(A,t)]
        assert len(D)==comb(2*t,t)
        # Signed predicates are all t-subsets; complement defines orientation.
        gap = min(F(len(s^q),len(A)) for s,q in combinations(D,2))
        assert gap==F(1,t)
        for s in D:
            alt = [(s-{k})|{l} for k in s for l in full-s]
            assert len(alt)==t*t and all(z!=s and z!=full-s for z in alt)
            for x in A:
                assert F(sum((x in s)!=(x in z) for z in alt),len(alt))==gap
        rows.append(dict(addresses=len(D)//2,t=t,d=str(gap)))
    return rows


def latent():
    # A reused uniform address and iid fresh addresses have the same one-round
    # law. The contrast is on the entire history and includes the noise.
    out=[]
    n=2
    p=F(1,5)
    for h in range(1,6):
        iid=[]; reused=[]
        for js in product(range(n), repeat=h):
            for ys in product(range(2), repeat=h):
                prob=F(1)
                prev=0
                for j,y in zip(js,ys):
                    x=(prev,1-prev)  # adaptive
                    prob*=p if x[j]!=y else 1-p
                    prev=y
                iid.append(prob/n**h)
                reused.append(prob/n if len(set(js))==1 else F())
        dist=tv(iid,reused)
        assert dist==1-F(1,n**(h-1))
        out.append(str(dist))
    return dict(two_address_tv=out)


def missing_interface():
    # Decoder knows T; encoder knows S. Z externally visible. Optimize exact
    # common address synthesis via deterministic maps (not all simulators).
    examples={}
    for tag,raw in [
        ("private_matched",[(0,0,0,F(1,2)),(1,1,0,F(1,2))]),
        ("matched_but_leaked",[(0,0,0,F(1,2)),(1,1,1,F(1,2))]),
        ("independent",[(s,t,0,F(1,4)) for s,t in product(range(2),repeat=2)])]:
        def cost(f,g):
            miss=sum(q for s,t,z,q in raw if f[s]!=g[t])
            p=[sum((q for s,t,z,q in raw if z==k and f[s]==j),F())
               for k,j in product(range(2),repeat=2)]
            r=[sum((q for s,t,z,q in raw if z==k),F())/2
               for k,j in product(range(2),repeat=2)]
            return miss+tv(p,r)
        maps=list(product((0,1),repeat=2))
        examples[tag]=str(min(cost(f,g) for f,g in product(maps,repeat=2)))
    assert list(examples.values())==["0","1/2","1/2"]
    return examples


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("requires enabled assertions")
    print(json.dumps(dict(frontier=frontier(),rigidity=rigidity(),latent=latent(),
                          dictionaries=dictionaries(), missing_interface=missing_interface()),
                     sort_keys=True,indent=2))
