#!/usr/bin/env python3
"""All-q, rational certificate. Both BSCs independent; 4 old states and one shared late read."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

H=range(8)
O=tuple(product(range(3),repeat=4))
def row(h):
    a,b,s=(h>>k&1 for k in range(3))
    return (1+s if a==0 else 0,1+s if a==1 else 0,
            2-s if b==0 else 0,2-s if b==1 else 0)
T=tuple(row(h) for h in H);assert len(set(T))==8
W=tuple(tuple(9**(3-(y^h).bit_count()) for h in H) for y in H)
assert all(sum(z)==1000 for z in W)
COEFF=tuple(tuple(tuple(
          (sum(a==b for a,b in zip(out,T[h])) if objective!=1 else 0) +
          (int(out==T[h]) if objective!=0 else 0)
          for h in H) for out in O) for objective in range(3))

def envelope(lines):
    slopes={}
    for a,b in lines:
        if b not in slopes or a>slopes[b]:slopes[b]=a
    assert slopes
    hull=[];starts=[]
    for b,a in sorted(slopes.items()):
        while hull:
            c,d=hull[-1]
            x=F(c-a,b-d)
            if starts[-1] is None or x>starts[-1]:break
            hull.pop();starts.pop()
        starts.append(x if hull else None)
        hull.append((a,b))
    return tuple(line for i,line in enumerate(hull)
                 if (starts[i] is None or starts[i]<F(1,2)) and (i+1==len(hull) or starts[i+1]>0))

def plus(x,y):return ((a+c,b+d) for a,b in x for c,d in y)
def iter_cells(mask):
    first=mask&-mask
    rem=mask^first
    sub=rem
    while True:
        yield sub|first
        if sub==0:break
        sub=(sub-1)&rem
def masses(mask):return [sum(W[y][h] for y in H if mask>>y&1) for h in H]
@lru_cache(None)
def branch(mask,k,x,objective):
    z=masses(mask)
    def aff(coef):
        m=[a*b for a,b in zip(z,coef)]
        a=sum(m[h] for h in H if (h>>k)&1==x)
        b=sum(m)-2*a
        return a,b
    return envelope(map(aff,COEFF[objective]))
@lru_cache(None)
def state(mask,objective):
    return envelope(line for k in range(3) for line in
                  plus(branch(mask,k,0,objective),branch(mask,k,1,objective)))
@lru_cache(None)
def all_labels(mask,k,objective):
    if k==1:return state(mask,objective)
    return envelope(line for cell in iter_cells(mask) if (mask^cell).bit_count()>=k-1
                  for line in plus(state(cell,objective),all_labels(mask^cell,k-1,objective)))
def optimal(obj):return envelope(line for k in range(1,5) for line in all_labels(255,k,obj))
def at(lines,p):return max(a+b*p for a,b in lines)
def intervals(lines):
    times=[F(0)]+[F(a-c,d-b) for (a,b),(c,d) in zip(lines,lines[1:])]+[F(1,2)]
    return [[str(x),str(y),a,b] for (x,y),(a,b) in zip(zip(times,times[1:]),lines)]
def affine_policy(omit):
    # code the other two *old* bits; late coordinate always omitted; complete physical four-answer vector
    ans=[(0,0),(0,0)]
    keep=7^(1<<omit)
    for y,h,x in product(H,H,range(2)):
        ht=(y&keep)|(x<<omit)
        for obj in (0,1):
            c=COEFF[obj][O.index(T[ht])][h]*W[y][h]
            a,b=ans[obj]
            ans[obj]=(a+c,b-c) if h>>omit&1==x else (a,b+c)
    return ans
def joint_at_m(t):
    # A separate point solver via lexicographic DP. Scores remain in integer weights.
    n,d=t.numerator,t.denominator
    @lru_cache(None)
    def cell(mask,k):
        ans=[]
        mass=masses(mask)
        for x in (0,1):
            z=[v*(d-n if h>>k&1==x else n) for h,v in enumerate(mass)]
            ans.append(max(tuple(sum(a*b for a,b in zip(z,coeff)) for coeff in (cm,cj))
                          for cm,cj in zip(COEFF[0],COEFF[1])))
        return tuple(map(sum,zip(*ans)))
    @lru_cache(None)
    def dp(mask,k):
        if k==1:return max(cell(mask,r) for r in range(3))
        return max(tuple(map(sum,zip(cell(g,r),dp(mask^g,k-1))))
                   for g in iter_cells(mask) if (mask^g).bit_count()>=k-1 for r in range(3))
    m,j=max(dp(255,k) for k in range(1,5))
    return m,j,d

if __name__=="__main__":
    names=("M","J","M_plus_J")
    ans=tuple(optimal(i) for i in range(3))
    print(json.dumps({
      "objectives":{name:intervals(hull) for name,hull in zip(names,ans)},
      "fixed_coordinate_policies":{str(k):affine_policy(k) for k in range(3)},
      "points":{str(t):{
        "M":str(at(ans[0],t)/32000),"J":str(at(ans[1],t)/8000),
        "J_at_max_M":str(F(joint_at_m(t)[1],8000*t.denominator)),
        "all_joint":at(ans[2],t)==at(ans[0],t)+at(ans[1],t)}
        for t in (F(0),F(1,10),F(2,5),F(89,180),F(99,200),F(1,2))}
    },indent=2,sort_keys=True))
