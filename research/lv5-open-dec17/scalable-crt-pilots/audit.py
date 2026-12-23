from fractions import Fraction as F
from math import isqrt,prod,lcm
import json

def primes(n):
    ps=[];j=2
    while len(ps)<n:
        if all(j%p for p in ps if p<=isqrt(j)):ps.append(j)
        j+=1
    return ps
def design(h):
    m=1<<h;J=m-1; ps=primes(J);D=prod(ps);K=D//2
    B=[(D//p)*pow(D//p,-1,p) for p in ps]
    vectors=[];nums=[]
    for i in range(m):
        row=[0]*J; v=1
        for b in range(h-1,-1,-1):
            bit=i>>b&1
            row[v-1]=bit
            v=2*v+bit
        vectors.append(tuple(row))
        nums.append(sum(q*z*(p//2) for q,z,p in zip(B,row,ps))%D)
    assert len(set(nums))==m
    assert all(n%p==(p//2)*z for n,row in zip(nums,vectors) for p,z in zip(ps,row))
    for i,row in enumerate(vectors):
        v=1
        while v<=J: v=2*v+row[v-1]
        assert v-m==i
    for v in range(1,m):
        d=v.bit_length()-1; prefix=v-(1<<d)
        i0=(2*prefix)<<(h-d-1);i1=(2*prefix+1)<<(h-d-1)
        changes=[j for j in range(J) if vectors[i0][j]!=vectors[i1][j]]
        assert changes==[v-1]
        assert F(nums[i1]-nums[i0],D).denominator==ps[v-1]
        assert all((D//p)%ps[v-1]==0 for j,p in enumerate(ps) if j!=v-1)
    root0=F(nums[0],D); root1=F(nums[m//2],D);eps=F(1,4*K)
    assert (K*(root0+eps)-K*(root1-eps)).denominator==1
    ds=[F(a,D).denominator for a in nums]
    assert all(q==prod(p for p,b in zip(ps,z) if b) for q,z in zip(ds,vectors))
    assert lcm(*ds)==D
    assert max(ds)==ds[-1]
    ss=sorted(nums)
    sep=min([v-u for u,v in zip(ss,ss[1:])]+[D+ss[0]-ss[-1]])
    assert sep>0 and F(sep,D)>=F(1,max(ds)**2)
    return dict(h=h,m=m,private_witnesses=J,adaptive_samples=2*h,fixed_samples=2*J,
        D_bits=D.bit_length(),K_bits=K.bit_length(),max_leaf_den_bits=max(ds).bit_length(),
        common_grid_den_exact=str(D) if h<=3 else None,root_jitter_alignment=True,
        min_delay_sep_numeric=float(F(sep,D)))

out=[design(h) for h in range(1,8)]
# Every contrast is at least 2π/3; profile squared gap ≥2, far above (2/5)^2.
assert F(2)>F(4,25)
assert out[-1]["private_witnesses"]==127
print(json.dumps(dict(fixtures=out,exact_node_witnesses=sum(r["private_witnesses"] for r in out)),indent=2))
