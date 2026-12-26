"""Independent rational checks of the two-coordinate count and label argument.
Exhaustively enumerates signed partial bijections for three coordinates.
Only the algebraic identities are tested in finite dimension. The entropy
and asymptotic counting inequalities are proved in the accompanying text.
"""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import prod
from certify import a,b,ln,I

def ell(x):
    return I(ln((1-x.u)/x.u).l, ln((1-x.l)/x.l).u)

def constants():
    A=ell(a); B=ell(b)
    assert 0<A.l<A.u<B.l<B.u<2*A.l
    slopes=[A-B,A,-A-B,-A]
    for s in slopes:
        assert s.l>0 or s.u<0
    sep=[]
    for x in slopes[:2]:
        for y in slopes[2:]:
            assert (x-y).l>0
            sep.append((x-y).l)
    assert min(sep)>F('0.42')
    print('A',A,'B',B)
    print('two distinct rows, slope separation > 0.42: PASS')
    print('joint and separate constants (tau/epsilon >= 1)',1/(2*(A+B)),1/(A+B))
    print('joint and separate constants (tau=0)',1/(2*A),1/A)

def templates(n):
    indices=range(n)
    for r in range(n+1):
        for ii in combinations(indices,r):
            for jj in permutations(indices,r):
                for signs in product((0,1),repeat=r):
                    for bits in product((0,1),repeat=2*(n-r)):
                        it=iter(bits)
                        u=[None if i in ii else next(it) for i in indices]
                        v=[None if j in jj else next(it) for j in indices]
                        for i,j,z in zip(ii,jj,signs):
                            u[i]=(j,z)
                            v[j]=(i,z)
                        yield u,v

def centers(t,y):
    return tuple(y[r[0]]^r[1] if isinstance(r,tuple) else r for r in t)

def marginal(t,x,b):
    return prod(F(1,2) if isinstance(d,tuple) else
                (1-b if d==q else b) for d,q in zip(t,x))

def bsc(x,y,b):
    return prod(1-b if i==j else b for i,j in zip(x,y))

def check_tables():
    n=3
    a=F(7,40); b=F(1,16)
    vv=list(product((0,1),repeat=n))
    prior={x:bsc(x,(0,)*n,a) for x in vv}
    total=0
    for f,g in templates(n):
        left={x:marginal(f,x,b) for x in vv}
        right={x:marginal(g,x,b) for x in vv}
        assert sum(left.values())==sum(right.values())==1
        for u in vv:
            gu=centers(g,u)
            for v in vv:
                fv=centers(f,v)
                p=bsc(v,gu,b);q=bsc(u,fv,b)
                assert left[u]*p==right[v]*q
                x=left[u]/prior[u];y=right[v]/prior[v]
                # exp(2 E0) = exp(2 Z1) exp(y_log - x_log)
                assert 1/(prior[u]*prior[v]*p*q)==y/x/(prior[u]*p)**2
            for j,c in enumerate(gu):
                v=list(gu)
                v[j]^=1
                v=tuple(v)
                jump=right[v]/prior[v]/(right[gu]/prior[gu])
                ref=(1-a)/a if c==0 else a/(1-a)
                if isinstance(g[j],int):ref*=b/(1-b)
                assert jump==ref
        total+=1
    assert total==688
    print('verified',total,'signed matching/constant plans,',total*len(vv)**2,'two-sided table entries')

if __name__=='__main__':
    constants()
    check_tables()
    print('PASS')
