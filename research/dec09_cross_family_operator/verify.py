#!/usr/bin/env python3
"""Exact finite covariance-bank, projection, risk and kernel-selection audit."""
from fractions import Fraction as F
from itertools import product
from random import Random


def sign_cube(n):
    return tuple(product((-1,1),repeat=n))


def full_op(x,y):
    return tuple(t for i in range(len(x)//2)
                 for a,b,c,d in ((x[2*i],x[2*i+1],y[2*i],y[2*i+1]),)
                 for t in (a*c-b*d,a*d+b*c,a*c+b*d,b*c-a*d))


def gauss(a,b,c,d):
    p=a*c
    q=b*d
    r=(a+b)*(c+d)
    return p-q,r-p-q


def rotated(x,y):
    return tuple(t for i in range(len(x)//2)
                 for a,b,c,d in ((x[2*i],x[2*i+1],y[2*i],y[2*i+1]),)
                 for t in (a*(c+d),a*(c-d),b*(c+d),b*(c-d)))


R=(
    (1,1,-1,1),
    (1,-1,1,1),
    (1,1,1,-1),
    (-1,1,1,1),
)


def twice_fitted(r,g,mask):
    return sum(r[j]*g[j] for j in range(4) if (mask>>j)&1)


def observed_readout():
    total_worlds=0
    risk_checks=0
    for m in range(1,4):
        # Each rotated bank is a rank-one signal-product basis. For any
        # size r, retain the first r ordered terms for mean risk.
        # For capacity 3m, separately retain 3 in EVERY mode.
        bank_masks=[tuple((1<<max(0,min(4,r-4*i)))-1 for i in range(m))
                    for r in range(4*m+1)]
        balanced=[tuple((1<<k)-1 for _ in range(m)) for k in range(5)]
        all_banks=bank_masks+balanced
        risks=[[0]*(4*m) for _ in all_banks]
        covariance_gram=[[0]*(4*m) for _ in range(4*m)]
        mixed_feature_gram=[[0]*(4*m) for _ in range(4*m)]
        X=sign_cube(2*m)
        samples=len(X)**2
        total_worlds+=samples
        for x,y in product(X,X):
            args=[(x[2*i],x[2*i+1],y[2*i],y[2*i+1]) for i in range(m)]
            targets=full_op(x,y)
            fast=tuple(t for a,b,c,d in args for t in (gauss(a,b,c,d)+gauss(a,b,c,-d)))
            assert targets==fast
            rg=rotated(x,y)
            for i,a in enumerate(targets):
                for j,b in enumerate(targets):
                    covariance_gram[i][j]+=a*b
                    mixed_feature_gram[i][j]+=rg[i]*rg[j]
            for k,masks in enumerate(all_banks):
                for i in range(m):
                    uv=rg[4*i:4*i+4]
                    for j,coeff in enumerate(R):
                        target=targets[4*i+j]
                        fitted=twice_fitted(coeff,uv,masks[i])
                        diff=2*target-fitted
                        if masks[i]==15: assert diff==0
                        risks[k][4*i+j]+=diff*diff
        for i in range(4*m):
            for j in range(4*m):
                expected=2*samples*int(i==j)
                assert covariance_gram[i][j]==mixed_feature_gram[i][j]==expected
        for r,SSE in enumerate(risks[:4*m+1]):
            assert F(sum(SSE),8*samples*4*m)==F(4*m-r,4*m)
            risk_checks+=1
        for kept,SSE in enumerate(risks[4*m+1:]):
            assert all(F(s,8*samples)==F(4-kept,4) for s in SSE)
            risk_checks+=4*m
        print(f"m={m}: {samples} exact input pairs; all normalized means, and every component at {.25} MSE for 3m frozen gates")
    print(f"{total_worlds} input pairs, {risk_checks} exact bank/per-component risk equalities")


def sample_nonlinearies():
    tests=0
    for n in (2,4,6):
        D=sign_cube(n)
        fs=(lambda x: int(sum(x)>=0), lambda x: abs(sum(x)) + x[0],
            lambda x: x[0]*x[1] + 3*x[-1], lambda x: -2+x[0]-x[-1])
        gs=(lambda y: int(y[0]==y[1]) + sum(y), lambda y: y[1]*y[-1] - 2*y[-1],
            lambda y: (1 if sum(y)<0 else -2), lambda y: abs(sum(y)) - y[-1])
        for f,g in zip(fs,gs):
            L=[sum(f(x)*x[i] for x in D) for i in range(n)]
            H=[sum(g(y)*y[j] for y in D) for j in range(n)]
            for i,j in product(range(n),repeat=2):
                v=sum(f(x)*g(y)*x[i]*y[j] for x,y in product(D,D))
                assert v==L[i]*H[j]
                tests+=1
    print(f"{tests} exact Walsh coefficients of nonlinear separable gates factor as scalar outer products")


def inverse(a):
    n=len(a)
    A=[[F(x) for x in row]+[F(j==i) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        i=next(i for i in range(j,n) if A[i][j])
        A[j],A[i]=A[i],A[j]
        b=A[j][j]
        A[j]=[x/b for x in A[j]]
        for i in range(n):
            if i!=j:
                c=A[i][j]
                A[i]=[x-c*y for x,y in zip(A[i],A[j])]
    assert all(A[i][j]==int(i==j) for i in range(n) for j in range(n))
    return [row[n:] for row in A]


def matvec(A,x):
    return [sum(a*u for a,u in zip(row,x)) for row in A]


def simulate_select_zero(m,A):
    W=inverse(A)
    marks=set()
    for g in range(m):
        row=W[2*g]  # mark a nonzero coefficient of the real basis functional
        j=next(j for j,v in enumerate(row) if v)
        marks.add(j)
    chosen=tuple(j for j in range(2*m) if j not in marks)[:m]
    free=tuple(j for j in range(2*m) if j not in chosen)
    assert len(chosen)==len(free)==m
    assert all(any(W[2*g][j]!=0 for j in free) for g in range(m))
    n_tests=0
    for z in range(m*(m-1)+1):
        Y=[0]*(2*m)
        for k,j in enumerate(free):
            Y[j]=z**k
        X=matvec(W,Y)
        assert matvec(A,X)==Y
        n_tests+=1
        if all(X[2*g] for g in range(m)):
            B=[]
            for g in range(m):
                a,b=X[2*g:2*g+2]
                p=[F(0)]*(2*m)
                q=[F(0)]*(2*m)
                p[2*g:2*g+2]=[a,-b]
                q[2*g:2*g+2]=[b,a]
                B.extend((p,q))
            inverse(B)
            assert all(matvec(A,X)[i]==0 for i in chosen)
            return n_tests
    raise AssertionError("each marked coordinate is a nonzero polynomial; union root bound broken")


def basis_selection_controls():
    rand=Random(28163)
    controls=tries=0
    for m in (1,2,3,4,6):
        for _ in range(18):
            n=2*m
            A=[[int(i==j) for j in range(n)] for i in range(n)]
            for _ in range(6*n):
                i,j=rand.sample(range(n),2)
                k=rand.choice((-2,-1,1,2))
                if rand.randrange(7)==0:
                    A[i],A[j]=A[j],A[i]
                else:
                    A[i]=[x+k*y for x,y in zip(A[i],A[j])]
            tries+=simulate_select_zero(m,A)
            controls+=1
    print(f"{controls} rational active-form bases: kill m gates with every complex block invertible ({tries} parameter trials)")


if __name__=="__main__":
    observed_readout()
    sample_nonlinearies()
    basis_selection_controls()

