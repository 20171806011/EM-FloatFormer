#!/usr/bin/env python3
"""Check arbitrary convex mixtures of normalized indicator two-point spectra."""
from pathlib import Path
from fractions import Fraction as F
from runpy import run_path
import sys
if not __debug__:raise RuntimeError('Assertions required')
def load(name):return run_path(str(Path(__file__).with_name(name+'.py')))
base=load('verify')
sparse=load('sparse')
p,lam,rho,n,h,r,A=(base[k]for k in ('p','lam','rho','n','h','r','A'))
I=list(p)
zero=[(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(3,0),(1,3)]
assert all(A(*z)==0 for z in zero)
# Density + normalization + the eight zero shells. Solve for direction z in
# spectrum p' = p + (rho' - rho) z. Nonzero pivots also prove uniqueness.
mat=[[F(k==(0,0))for k in I]+[F(1)]]
for d in [(0,0)]+zero:
    mat.append([F(lam(*k,*d)) for k in I]+[F(0)])
assert len(mat)==len(I)==10
for col in range(10):
    j=next(k for k in range(col,10) if mat[k][col])
    mat[col],mat[j]=mat[j],mat[col]
    mat[col]=[a/mat[col][col] for a in mat[col]]
    for i in range(10):
        if i!=col:mat[i]=[a-mat[i][col]*b for a,b in zip(mat[i],mat[col])]
assert all(row[j]==int(i==j)for i,row in enumerate(mat) for j in range(10))
z={k:t[-1] for k,t in zip(I,mat)}
assert z[0,0]==1 and sum(z.values())==0
assert all(sum(z[k]*lam(*k,*d)for k in I)==0 for d in zero)
lo,klo=max((rho-p[k]/z[k],k)for k in I if z[k]>0)
hi,khi=min((rho-p[k]/z[k],k)for k in I if z[k]<0)
assert klo==(142,1) and khi==(6,113)
assert F(1,2053)<lo<rho<hi<F(1,2038)
bound=2053+2038-2053*2038*rho
assert bound==2048+F(50,2048)
def check(out=False):
    coefs=sparse['coefs'](n,h)
    mass=sparse['total'](n,h)
    norm=sum(c*A(*k)for k,c in coefs.items())-2*h*mass+h*h/rho
    left,right=base['test'](h,r)
    assert norm==left
    gap=right-left-h*h*(bound-1/rho)
    assert gap>139236
    if out:
        print('u\tv\tA_uv\tKstarK')
        for d,t in coefs.items():print(*d,A(*d),t,sep='\t')
    else:
        print('density elimination rank 10. Endpoints constrained by',klo,khi)
        print('lower density >=',lo,'> 1/2053')
        print('upper density <=',hi,'< 1/2038')
        print('mixture inverse density <=',bound)
        print('independent radius-two convolution agrees:',norm)
        print('gap after any allowed mixing >=',gap,'> 139236')
        print('PASS: no convex mixture of normalized indicator shell spectra equals the pinned solution.')
if __name__=='__main__':
    if sys.argv[1:]==['--slope']:
        print('i\tj\tp\tdirection')
        for k in I:print(*k,p[k],z[k],sep='\t')
    elif sys.argv[1:]==['--kernel']:check(True)
    else:
        assert len(sys.argv)==1
        check()
