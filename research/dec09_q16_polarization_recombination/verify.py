#!/usr/bin/env python3
"""Exact phase-schedule and coherent-vector replay (synthetic, no RF inputs)."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

@dataclass(frozen=True)
class C:
    """Q(zeta_6), zeta_6^2 - zeta_6 + 1 = 0."""
    a: F = F(0)
    b: F = F(0)
    def __add__(self, x):
        return C(self.a+x.a,self.b+x.b)
    def __neg__(self):
        return C(-self.a,-self.b)
    def __sub__(self, x):
        return self+-x
    def __mul__(self,x):
        return C(self.a*x.a-self.b*x.b,self.a*x.b+self.b*x.a+self.b*x.b)
    def conjugate(self):
        return C(self.a+self.b,-self.b)
    def power(self):
        return (self*self.conjugate()).a
    def __truediv__(self,x):
        y=self*x.conjugate()
        n=x.power()
        return C(y.a/n,y.b/n)
    def __pow__(self,n):
        if n < 0:
            return (ONE/self)**(-n)
        y=ONE
        for _ in range(n):
            y=y*self
        return y

ZERO,ONE,U = C(), C(F(1)), C(F(0),F(1))
A,B=(ONE,ZERO),(ZERO,ONE)
W=(ONE,ONE)
NEG=-ONE

def vs(z,w):
    return tuple(z*x for x in w)

def plus_power(w):
    return (w[0]+w[1]).power()/(2*(w[0].power()+w[1].power()))

def det(w,y):
    return w[0]*y[1]-w[1]*y[0]

def ray_eq(w,y):
    return det(w,y)==ZERO

def cross_ratio(a,b,c,d):
    return (det(a,c)*det(b,d))/(det(a,d)*det(b,c))


def diag(z,w):
    return (w[0],z*w[1])

def field(z,k,second=1):
    # Two path coefficients h0 and h1, chosen so h(0)=A, h(1)=B.
    def channel(a,b):
        h1=(a-b)/(ONE-z**second)
        h0=a-h1
        return h0+(z**k)*h1
    return tuple(channel(a,b) for a,b in zip(A,B))

def schedule_code(batch):
    """0=arbitrary complex, -1=unit circle, d>0=d-th roots."""
    left=[k for k,c in batch if c==0]
    right=[k for k,c in batch if c==1]
    if not left or not right:
        return 0
    d=gcd(*(abs(i-j) for rows in (left,right) for i,j in combinations(rows,2)))
    return d//gcd(d,right[0]-left[0]) if d else -1

def grid(code,Q=60):
    return {j for j in range(Q) if code<=0 or (j*code)%Q==0}

def direct(batch,Q=60):
    left=[k for k,c in batch if c==0]
    right=[k for k,c in batch if c==1]
    if not left or not right:
        return set(range(Q)), True
    k0,k1=left[0],right[0]
    m=k1-k0
    # Probe rational phase lattice refined enough that every required
    # Q-th root has all its m-th-root candidates on the lattice.
    D=Q*abs(m)
    valid=set()
    for slope in range(D):
        common=((k1-k0)*slope)%D
        if (common*Q)%D:
            continue
        if all(((k-k0)*slope)%D==(c*common)%D for k,c in batch):
            valid.add(common*Q//D)
    return valid, False

def shared(codes):
    n=0
    for c in codes:
        if c==-1 and n==0:
            n=-1
        elif c>0:
            n=gcd(c,n) if n>0 else c
    return n

def subgroup(h,g):
    if g==0:
        return True
    if h==0:
        return False
    if g==-1:
        return True
    return h>0 and g%h==0

def check():
    panels=[]
    for shape in product((-1,0,1),repeat=6):
        batch=tuple((k,c) for k,c in zip(range(-2,4),shape) if c!=-1)
        c=schedule_code(batch)
        valid,nonunit=direct(batch)
        assert valid==grid(c) and nonunit==(c==0)
        panels.append((c, frozenset(valid),nonunit))
    classes=sorted(set(panels),key=lambda x:x[0])
    pair_count = 0
    for (c,valid,one),(d,other,two) in product(panels,repeat=2):
        assert valid & other == grid(shared((c,d)))
        assert (one and two) == (shared((c,d))==0)
        pair_count+=1
    target_count=0
    for (c,valid,one),(d,other,two) in product(classes,repeat=2):
        assert subgroup(c,d) == (valid <= other and (not one or two))
        # Including a third target ray forces z=1, unlike pure-ray target.
        assert subgroup(c,1) == (valid<={0} and not one)
        target_count+=1
    # All on-grid tones in the legal two-path shape fail to resolve the
    # sign even with infinite repeated noiseless reads of these tones.
    count=0
    for k in range(-30,31):
        h=field(NEG,k)
        assert h==(A if k%2==0 else B)
        assert vs(NEG**k,diag(NEG,h))==h
        count+=1
    assert field(U**2,0)==A and field(U**2,1)==B and field(U**2,3)==A
    assert not ray_eq(field(U**2,2),A) and not ray_eq(field(U**2,2),B)
    for world in (ONE,NEG):
        assert ray_eq(diag(world,W),W)==(world==ONE)
    assert [plus_power(diag(z,W)) for z in (ONE,NEG)]==[F(1),F(0)]
    # Compensating arbitrary per-batch common gain doesn't change polarimetry.
    for factor in (C(F(2),F(3)), U, ONE/U):
        for world in (ONE,NEG):
            assert plus_power(vs(factor,diag(world,W)))==plus_power(diag(world,W))
    # One off-grid tone of the alternating two-path design does help IF
    # measured as a legal third Jones ray at the common delay grid.
    zin=U # period 6 after refining index: old k=1 is new index 3.
    probe=field(zin,1,3)
    assert not ray_eq(probe,A) and not ray_eq(probe,B)
    assert not ray_eq(probe,diag(NEG,probe))
    # Exact once a shared reference fixes relative delay: q=1 cannot hide sign
    # when both distinct rays occur inside the same coherent batch.
    assert diag(NEG,field(NEG,1)) != field(NEG,1)
    quad=(ONE,U+U-ONE)
    assert not ray_eq(quad,diag(NEG,quad))
    assert plus_power(quad)==plus_power(diag(NEG,quad))==F(1,2)
    z0=(ONE,C(F(2)))
    xs=[A,B,W,z0]
    ys=[vs(factor, (v[0]+v[1],v[0]+U*v[1]))
        for factor,v in zip((U,C(F(2)),NEG,C(F(1),F(2))),xs)]
    assert cross_ratio(*xs)==cross_ratio(*ys)
    bad=ys[:3]+[(ONE,ONE+U)]
    assert cross_ratio(*xs)!=cross_ratio(*bad)
    print(f"PASS direct exhaustive signed-index schedules: {len(panels):,}")
    print(f"PASS independent-batch intersections: {pair_count:,}")
    print(f"PASS target-equivalence decisions on all distinct tested subgroup pairs: {target_count:,}")
    print(f"PASS exact two-path raw tone aliases in Q(zeta_6): {count}")
    print("PASS shared independent third-ray, period-3, refined-grid, and relative-timing controls, scalar-analyzer blind quadrature, held cross-ratio; held normalized analyzer powers 1 versus 0")

if __name__=='__main__':
    check()
