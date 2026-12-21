#!/usr/bin/env python3
"""R304 star bounds. Python >= 3.10, standard library, integer comparisons.
Run 'python3 star.py', or 'python3 star.py --all' for diagnostic relaxations.
Indices 0 (center), 1..J (leaves touched by F0), J+1..J+k (external G0 leaves).
For J=3 all four strict bounds prove an inequality. J<3 is diagnostic only.
"""
import argparse
from itertools import combinations, permutations, product
from math import prod
from functools import lru_cache

# Upper corners of a coarsened rational box and lower bound on P.
D=10**8
q=45263570
r=28361792
p=127769830
assert q*10**7>=452635694308432 and r*10**7>=283617917258445
Q0,R0,D0=452635694306432,283617917258245,10**15
assert p*D0**3<D*(D0**3+Q0*Q0*D0+2*Q0*R0*R0)
wt=int.bit_count

@lru_cache(None)
def trees(n):
    """Only truth tables essentially using every one of n inputs."""
    a=range(1<<n)
    if n==0: return ((0,),(1,))
    v=[tuple(x>>j&1 for x in a) for j in range(n)]
    one=v+[tuple(1-y for y in col) for col in v]+[(0,)*len(a),(1,)*len(a)]
    raw={tuple((b if y else c)[x] for x,y in enumerate(mask))
         for mask,b,c in product(v,one,one)}
    T=sorted(t for t in raw if all(any(t[x]!=t[x^(1<<j)] for x in a) for j in range(n)))
    assert len(T)==[2,2,10,24][n]
    return tuple(T)

def project(x,I):
    return sum(((x>>j)&1)<<h for h,j in enumerate(I))

def centers(J):
    """Truth tables indexed by b + 2*vJ, up to permutation of leaves only."""
    n=J+1
    A=range(1<<n)
    perms=[tuple(project(x,(0,)+w) for x in A) for w in permutations(range(1,n))]
    output=set()
    for t in trees(J):
        output.add(tuple(t[x>>1] for x in A))
    if J<3: output.update(trees(n))
    return sorted(t for t in output if all(t<=tuple(t[i] for i in pi) for pi in perms))

def payoff(n):
    # n variables in this group. Use common denominator D^(2n).
    return [[q**i*r**j*D**(2*n-i-j) for j in range(n+1)] for i in range(n+1)]
def unary(a,v):
    return (a>>v)&1

@lru_cache(None)
def core(t):
    """Rows over x=(u0,u_J), one for each unary choice tuple at fixed b."""
    J=len(t).bit_length()-1
    n=J*2+1
    W=payoff(n)
    V=range(1<<J)
    rows=[]
    for a in product(range(4),repeat=J):
        F=[t[v]+sum(unary(label,(v>>j)&1)<<(j+1) for j,label in enumerate(a)) for v in V]
        row=tuple(max(sum(W[wt(x)+wt(v)][wt(x^F[v])+wt(v^g)] for v in V)
                      for g in V) for x in range(2<<J))
        rows.append(row)
    return tuple(rows)

@lru_cache(None)
def external(k):
    W=payoff(2)
    A=[[max(sum(W[x+v][(x^unary(label,v))+(v^g)] for v in (0,1))
             for g in (0,1)) for x in (0,1)] for label in range(4)]
    return tuple(tuple(prod(A[label][x>>j&1] for j,label in enumerate(a)) for x in range(1<<k))
                 for a in product(range(4),repeat=k))

@lru_cache(None)
def projected(t,I):
    """Core marginal on exactly those core coordinates read by G0."""
    sets=[[x for x in range(2*len(t)) if project(x,I)==u] for u in range(1<<len(I))]
    rows={tuple(sum(row[x] for x in X) for X in sets) for row in core(t)}
    # If one row is componentwise dominated, all possible external rewards
    # are nonnegative, hence it cannot increase the maximum.
    return tuple(a for a in rows if not any(a!=b and all(i<=j for i,j in zip(a,b)) for b in rows))

@lru_cache(None)
def rewards(k,g,b):
    """Weight of G0 correct/incorrect at phase b after external leaves."""
    nx=len(g)>>k
    return tuple(tuple(sum((D if g[h+nx*y]==b else r)*val for y,val in enumerate(row))
                       for h in range(nx)) for row in external(k))

def dotmax(a,b):
    return max(sum(x*y for x,y in zip(r1,r2)) for r1 in a for r2 in b)

def scan(J,k):
    n=1+J+k
    # Sum over the two phases AFTER optimizing the unary leaf maps
    # and granting all noncenter reverse decisions the phase bit.
    for f in centers(J):
        for d in range(min(3-k,J+1)+1):
            for I in combinations(range(J+1),d):
                rows=[projected(f[b::2],I) for b in (0,1)]
                for g in trees(d+k):
                    scores=tuple(dotmax(rows[b],rewards(k,g,b)) for b in (0,1))
                    # Core denominator D^(4J+2), external D^(4k),
                    # q^phase and G0 each D, hence D^(4n).
                    yield (D*scores[0]+q*scores[1],D**(3*n)*p**n,f,I,g,scores)

def main(full=False):
    # Pre-check for unused leaves. The upper box is approximate at copy,
    # so compare copy symbolically with P and all others at rational corners.
    W=payoff(2)
    for a in range(4):
        if a==2: continue  # copy: (1+qr²) + q(q+r²) = P
        total=sum(max(sum(W[x+v][(x^unary(a,v))+(v^g)] for v in (0,1))
                      for g in (0,1)) for x in (0,1))
        assert total < p*D**3
    for J in (range(4) if full else [3]):
        for k in range(4):
            best=0
            count=0
            for z,den,f,I,g,_ in scan(J,k):
                count+=1
                best=max(best,z)
            print('J',J,'k',k,'cases',count,'strict upper (rounded up)',(10**8*best//den+1)/10**8)
            if J==3:
                margin=[99568,99650,99450,98304][k]
                assert 100000*best < margin*den
    print('All J=3 bounds verified. Non-J=3 rows, if printed, are relaxed diagnostics.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--all',action='store_true')
    main(ap.parse_args().all)
