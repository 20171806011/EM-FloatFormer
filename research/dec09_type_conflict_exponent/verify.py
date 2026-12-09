"""Exact integer checks for the reference-conflict exponent example."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial, log, prod, sqrt

M=6
U=tuple(range(M))
W=(60,2,15,2,15,2)
P=tuple(tuple(W[(z-y)%M] for z in U) for y in U)
OK=tuple({y for y in U if (y-c+1)%M<=2} for c in U)
GROUPS=tuple(g for k in range(1,7) for g in map(set,combinations(U,k)))

def conflicts(menu):
    bad=[g for g in GROUPS if all(not g<=OK[d] for d in menu)]
    return [g for g in bad if not any(f<g for f in bad)]

def check_groups():
    expected=[{0,3},{1,4},{2,5},{0,2,4},{1,3,5}]
    assert conflicts(U)==expected
    checks=0; total=0
    same=[{a,b} for a,b in combinations(U,2) if a%2==b%2]
    for k in range(1,7):
        for menu in combinations(U,k):
            groups=conflicts(menu)
            largest=0
            for w in product(range(3),repeat=M):
                w1=max(min((w[y] for y in U if y not in OK[c]),default=999) for c in menu)
                w2=min((max(w[y] for y in g) for g in groups),default=999)
                assert w1==w2
                checks+=1
            if k<6: assert any(s in groups or any(g<s for g in groups) for s in same)
            if all(any(y in OK[c] for c in menu) for y in U):
                total+=1
                assert k>1 and all(len(g)>=2 for g in groups)
    print(f'Minimal groups: {checks:,} threshold-identity checks over 63 center menus; {total} menus cover every singleton.')

def types(q,k):
    if k==1:
        yield (q,)
    else:
        for a in range(q+1):
            for tail in types(q-a,k-1):
                yield (a,)+tail

def fail_given(p,menu=U):
    return min(sum(p[y] for y in U if y not in OK[c]) for c in menu)

def by_types(q):
    f=[factorial(k) for k in range(q+1)]
    powtab={w:tuple(w**k for k in range(q+1)) for w in set(W)}
    s=count=0
    for row in types(q,M):
        p=[prod(powtab[w][k] for w,k in zip(pr,row)) for pr in P]
        s+=f[q]//prod(f[k] for k in row)*fail_given(p)
        count+=1
    return Fraction(s,6*96**q),count

def ordered(q):
    return Fraction(sum(fail_given([prod(pr[z] for z in row) for pr in P])
                        for row in product(U,repeat=q)),6*96**q)

def direct():
    counts=0
    for q in (1,2,3,4,6,12,18,24):
        risk,n=by_types(q); counts+=n
        if q<=4: assert risk==ordered(q)
        print(f'q={q:2d}: Bayes/minimax error {float(risk):.10f}; -log(error)/q {-log(float(risk))/q:.9f}'
              + (f'; exact {risk}' if q<=4 else ''))
    print(f'Exact finite-q probability evaluated over {counts:,} types, and independently all ordered transcripts for q≤4.')
    a=1/16+(15/16)*2**(-1/3)
    w=27/32
    b=sqrt(30)/12
    assert b<sqrt(15)/8 < 3/4 < a < w
    print(f'Exponents in nats/read: full conflict {-log(a):.9f}; best 2-5 labels {-log(w):.9f}; incompatible-pairs-only {-log(b):.9f}.')

if __name__=='__main__':
    check_groups()
    direct()
