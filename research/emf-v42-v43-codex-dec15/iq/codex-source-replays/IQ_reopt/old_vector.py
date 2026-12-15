#!/usr/bin/env python3
"""Independent reconstruction of the old IQ_11 ten-point vector. No files."""
from fractions import Fraction as F
from math import comb as C
if not __debug__:raise RuntimeError("Enable assertions")
R=[(192,0,0),(74,2,116),(73,6,113),(49,92,51),(48,96,48),
   (48,98,46),(0,118,74),(0,120,72),(50,142,0),(49,142,1)]
Z=[(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(3,0),(1,3)]
def row(u,v):
    return [2**u*sum((-1)**k*C(c,k)*C(a,u-k)for k in range(u+1))*
            sum((-1)**k*C(b,k)*C(192-b-u,v-k)for k in range(v+1))for a,b,c in R]
M=[[1]+[0]*9,row(0,0)]+[row(*g)for g in Z]
def solve(M):
    B=[list(map(F,line))+[F(i==1)+F(i==0,2048),F(i==0)]for i,line in enumerate(M)]
    determinant=1
    for i in range(10):
        j=next(j for j in range(i,10)if B[j][i])
        if i!=j:
            B[i],B[j]=B[j],B[i]
            determinant=-determinant
        determinant*=B[i][i]
        B[i]=[x/B[i][i]for x in B[i]]
        for j in range(10):
            if i!=j:B[j]=[a-B[j][i]*b for a,b in zip(B[j],B[i])]
    assert determinant!=0
    p,z=zip(*(r[-2:]for r in B))
    return determinant,p,z
det,p,z=solve(M)
def A(u,v):
    return sum(x*y for x,y in zip(p,row(u,v)))
assert all(A(*g)==0 for g in Z)
assert all(y>0 for y in p) and p[0]==F(1,2048) and sum(p)==1
assert z[0]==1 and sum(z)==0 and all(sum(x*y for x,y in zip(z,row(*g)))==0 for g in Z)
L=max(p[0]-x/y for x,y in zip(p,z)if y>0)
H=min(p[0]-x/y for x,y in zip(p,z)if y<0)
assert L==p[0]-p[9]/z[9] and H==p[0]-p[2]/z[2]
assert F(1,2053)<L<H<F(1,2038)
deficit=50288612-(232*A(1,2)-1392*A(0,3)+54*A(4,0)+18*A(3,1)-2*A(2,2)+6*A(0,4))
assert deficit==F(1197764101961302607,8548237707529)
assert deficit-36100*F(50,2048)>139236
print('determinant =',det)
print('r0,r1,r2; mass; derivative against rho')
for index,x,y in zip(R,p,z):print(index,x,y)
print('A_12',A(1,2),'A_03',A(0,3))
print('density range',L,H)
print('original cut deficit',deficit,'mixture deficit at least',deficit-36100*F(50,2048))
