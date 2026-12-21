"""R304 working note. Row-polytope enumeration and constants for the long ring."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import prod
if not __debug__: raise RuntimeError("enable assertions")
q=Q('.452635694308432');c=Q('1.1303531785')
H=[(1,783),(2,355),(4,355),(8,161),(3,885),(5,885),(10,401),(12,401),(15,1000)]
for m,t in H[:4]:assert 1000*q**((m.bit_length()-1).bit_count())<t*c**2
assert 1000<885*c and 1000*q<401*c and 783+161==944
rows=[tuple((m>>i)&1 for i in range(4))+(t,)for m,t in H]+[tuple(-int(i==j)for i in range(4))+(0,)for j in range(4)]
def detk(M,J):
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(len(J)),2))*prod(x[h] for x,h in zip(M,p)) for p in permutations(J))
V=set()
for z in combinations(rows,4):
    d=detk(z,range(4))
    if not d:continue
    assert abs(d)==1
    x=tuple(detk([r[:i]+(r[4],)+r[i+1:] for r in z],range(4))//d for i in range(4))
    if all(sum(a*b for a,b in zip(x,r))<=r[4]for r in rows):V.add(x)
assert len(V)==37
for k in (2,3):
    T=list(combinations(range(4),k))
    u=max(sum(abs(detk(M,J)) for J in T) for M in combinations(V,k))
    print(k,u)
    assert u<1000**k*(Q(724,1000) if k==2 else Q(45,100)**2)
K=17; z=Q(724,1000)**18; w=Q(45,100)**18
d=Q(31,10000);v=Q(102,100)
assert 4*z+4*w<Q(15,1000)
assert v*z+2*v*w<d
assert 1/(1-d)<v and Q(944,1000)/(1-d)<Q(95,100)
assert 1+40*d<Q(12,10)
assert d<Q(56,1000)**2
assert 80<9**2
assert 122+2*(9+40*Q(56,1000))**2+2*40**2*d<400
B=Q(80,24); A=400*Q(56,1000)+Q(24,10)*24
F=B+A*v/K
assert F*Q(56,1000)<1 and 2+B*Q(56,1000)<3
assert 3**2*F**(2*K)*d**(K-4)<1
