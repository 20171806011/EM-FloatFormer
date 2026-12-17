from functools import reduce
from itertools import product, combinations
from math import gcd,lcm,acos,sin,sqrt,isclose
from fractions import Fraction as F
import json

def chars(D,K):
    h=tuple((k-K[0])%D for k in K[1:])
    g=reduce(gcd,h,D)
    return h,D//g

def shift(D,z,h,s):return tuple((a+b*s)%D for a,b in zip(z,h))
def stats(D,KS):
    inv=0; ray=0; ls=[]; checks=0
    for K in KS:
        h,L=chars(D,K);ls.append(L)
        codes=list(product(range(D),repeat=len(K)-1))
        seen=set()
        for z in codes:
            orbit={shift(D,z,h,s) for s in range(D)}
            assert len(orbit)==L
            if z in seen:continue
            assert not seen.intersection(orbit)
            seen|=orbit
            for s in range(D):
                assert shift(D,shift(D,z,h,s),h,-s)==z
                checks+=1
        assert len(seen)==len(codes)
        inv+=len(codes)//L; ray+=len(codes)
    return dict(D=D,supports=KS,orbits=ls,invariant=inv,named=ray,timing=lcm(*ls),recovery_checks=checks)
u=stats(8,[(1,),(1,5),(0,2,4,6),(0,1,3)])
assert [u["invariant"],u["named"],u["timing"]]==[141,585,8]
v=stats(12,[(1,7),(2,6)])
assert [v["orbits"],v["invariant"],v["named"],v["timing"]]==[[2,3],10,24,6]
assert (1*2)%8==(5*2)%8!=0
h,L=chars(8,(1,5))
ref=(0,);true0=ref;true1=shift(8,ref,h,1)
assert true0!=true1 and shift(8,true1,h,-1)==true0
assert L==2 and shift(8,true0,h,L)==true0

roots=[(1,0),(0,1),(-1,0),(0,-1)]
def corr2(K,z,J,w,s):
    z=(0,)+z;w=(0,)+w
    left=dict(zip(K,z));right=dict(zip(J,w))
    vals=[roots[(left[k]-right[k]+s*k)%4] for k in sorted(set(K)&set(J))]
    x=sum(a for a,b in vals);y=sum(b for a,b in vals)
    return F(x*x+y*y,len(K)*len(J))
KS=[(0,1),(0,2),(0,1,2),(0,1,2,3),(0,3)]
within=[];cross=[];ct=0
for K in KS:
    h,L=chars(4,K);p=len(K);maxi=F(-1)
    # Translation symmetry sets reference exponents to zero.
    zeros=(0,)*(p-1)
    orb={shift(4,zeros,h,t) for t in range(4)}
    ray=F(-1)
    for z in product(range(4),repeat=p-1):
        if z!=zeros:ray=max(ray,corr2(K,z,K,zeros,0))
        if z not in orb:
            maxi=max(maxi,max(corr2(K,z,K,zeros,t) for t in range(4)));ct+=4
    formula=1-F(2*(p-1),p*p)
    assert ray==formula
    if 4**(p-1)>L:assert maxi==formula
    else:assert maxi==F(-1)
    within.append([K,L,None if maxi<0 else str(maxi)])
for K,J in combinations(KS,2):
    z=(0,)*(len(K)-1);w=(0,)*(len(J)-1)
    val=corr2(K,z,J,w,0)
    assert val==F(len(set(K)&set(J))**2,len(K)*len(J))
    cross.append([K,J,str(val)])
p=3; best=F(5,9); angle=acos(sqrt(float(best)))
assert isclose(sin(angle/2)**2,(1-sqrt(float(best)))/2,abs_tol=1e-12)
print(json.dumps(dict(mixed=u,universal_tag=v,within_D4=within,cross_D4=cross,
    exact_D4_shift_scores=ct,D4_p3_ceiling=sin(angle/2),phase_only_collision=True),indent=2))
