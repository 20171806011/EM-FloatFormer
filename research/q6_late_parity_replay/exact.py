#!/usr/bin/env python3
"""Independent exact enumeration of arbitrary codes, and finite LP support check."""
from fractions import Fraction as F
from itertools import combinations, product
import json

STATES = tuple(product((0,1),repeat=2))
TRUTH = tuple((a,b,a^b) for a,b in STATES)


def pareto(points):
    return sorted(x for x in points if not any(x != y and all(j>=k for j,k in zip(x,y,strict=True)) for y in points))


def solve(A, y):
    m=[list(a)+[b] for a,b in zip(A,y,strict=True)]
    n=len(m)
    for j in range(n):
        u=next((i for i in range(j,n) if m[i][j]),None)
        if u is None:
            return None
        m[j],m[u]=m[u],m[j]
        a=m[j][j]
        m[j]=[u/a for u in m[j]]
        for i in range(n):
            if i!=j:
                t=m[i][j]
                m[i]=[a-t*b for a,b in zip(m[i],m[j],strict=True)]
    return tuple(row[-1] for row in m)


def exact_min_mixture(points):
    # At a basic feasible optimum, at most three nonzero policy weights.
    best=F(1)
    checked=0
    for k in range(1,min(3,len(points))+1):
        for S in combinations(points,k):
            for A in combinations(range(3),k):
                mat=[[F(1)]*k+[F(0)]]+[[u[a] for u in S]+[F(-1)] for a in A]
                sol=solve(mat,[F(1)]+[F(0)]*k)
                if sol is None:
                    continue
                w,r=sol[:-1],sol[-1]
                if min(w)<0 or max(sum(v*p[i] for v,p in zip(w,S,strict=True)) for i in range(3))>r:
                    continue
                best=min(best,r)
                checked+=1
    return best,checked


def main():
    counts=set()
    n=0
    for f in product((0,1),repeat=4):
        for d in product(product((0,1),repeat=3),repeat=2):
            e=tuple(sum(d[f[k]][i]!=TRUTH[k][i] for k in range(4)) for i in range(3))
            assert e[0]+e[1]+2*e[2]>=4
            counts.add(e)
            n+=1
    frontier=pareto(counts)
    checked=0
    for k in range(33):
        p=F(k,64)
        alpha=1-2*p
        if k==0:
            assert frontier==[(0,2,2),(1,1,1),(2,0,2),(2,2,0)]
        raw=[(x/4,y/4,p+alpha*z/4) for x,y,z in ((F(a),F(b),F(c)) for a,b,c in frontier)]
        v,nlp=exact_min_mixture(raw)
        checked+=nlp
        assert v==1/(4*(1-p))
        assert min(max(t) for t in raw)==F(1,4)+p/2
        private=[(F(0),F(1,2),F(1,2)),(F(1,2),F(0),F(1,2)),(F(1,2),F(1,2),p)]
        vr,nlp=exact_min_mixture(private)
        checked+=nlp
        assert vr==(1-p)/(3-4*p)
        assert (v<vr)==(p<F(1,2))
    for flip in (0,1):
        truth = [(u,v,u^v^flip) for u,v in STATES]
        for i,j in combinations(range(3),2):
            assert sorted((x[i],x[j]) for x in truth)==list(STATES)
    print(json.dumps({'one_bit_tables':n,'distinct_error_triples':len(counts),
                      'nondominated_error_counts_out_of_four':frontier,'distinct_flip_probabilities':33,
                      'feasible_exact_LP_vertices_checked':checked,'pair_law_cases':6},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
