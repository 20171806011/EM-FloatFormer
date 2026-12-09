#!/usr/bin/env python3
"""Exact complex calibration, raw reports, analyst losses, and Bloch geometry."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

@dataclass(frozen=True)
class C:
    a: Q = Q(0)
    b: Q = Q(0)
    def __add__(self,z):
        return C(self.a+z.a,self.b+z.b)
    def __neg__(self):
        return C(-self.a,-self.b)
    def __sub__(self,z):
        return self+-z
    def __mul__(self,z):
        return C(self.a*z.a-self.b*z.b,self.a*z.b+self.b*z.a)
    def conj(self):
        return C(self.a,-self.b)
    def abs2(self):
        return self.a*self.a+self.b*self.b
    def __truediv__(self,z):
        m=z.abs2(); v=self*z.conj()
        return C(v.a/m,v.b/m)

zero,one,ii=C(),C(Q(1)),C(Q(0),Q(1))
e1,e2=(one,zero),(zero,one)

def dot(x,y):
    return x[0].conj()*y[0]+x[1].conj()*y[1]
def det(x,y):
    return x[0]*y[1]-x[1]*y[0]
def dotnorm(x):
    return x[0].abs2()+x[1].abs2()
def dsq(x,y):
    return det(x,y).abs2()/(dotnorm(x)*dotnorm(y))
def power(x,q):
    return dot(q,x).abs2()/(dotnorm(x)*dotnorm(q))
def apply(M,x):
    return tuple(row[0]*x[0]+row[1]*x[1] for row in M)
def mult(z,x):
    return tuple(z*a for a in x)
def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))
def scale(x,y):
    return tuple(x*a for a in y)
def shear(s):
    return ((one,C(s)),(zero,one))

def wdot(u,v):
    return u[0]*v[0]+3*u[1]*v[1]+u[2]*v[2]
def distance(u,v):
    return (1-wdot(u,v))/2
def ellipsoid(u,v):
    den=1+u*u+3*v*v
    return (2*u/den,2*v/den,(1-u*u-3*v*v)/den)
def cross(u,v):
    return (u[1]*v[2]-u[2]*v[1],
            u[2]*v[0]-u[0]*v[2],
            u[0]*v[1]-u[1]*v[0])

def check():
    rng=Random(0x2714)
    def rscalar():
        return C(Q(rng.randrange(-4,5)),Q(rng.randrange(-4,5)))
    def rvector():
        return (rscalar(),rscalar())
    for _ in range(1800):
        while True:
            M,N=(rvector(),rvector()),(rvector(),rvector())
            a=tuple(rvector() for _ in range(3))
            x=rvector()
            if all(det(a[i],a[j])!=zero for i,j in combinations(range(3),2)) and x!=(zero,zero):
                break
        def polynomial(x):
            return det(apply(M,x),apply(N,x))
        inf=zero
        for i in range(3):
            j,k=(v for v in range(3) if v!=i)
            part=det(a[j],x)*det(a[k],x)/(det(a[j],a[i])*det(a[k],a[i]))
            inf=inf+part*polynomial(a[i])
        assert inf==polynomial(x)

    lower_count=0
    for h,c in product((Q(1,d) for d in range(8,65)),(Q(j,32) for j in range(33))):
        xweak,qweak=(one,one),(one,ii)
        phase=(one+ii*C(c))/(one-ii*C(c))
        bu,bv=((one,zero),(zero,phase)),((one,zero),(zero,phase.conj()))
        assert phase.abs2()==1
        aw=(one,C(h))
        assert dsq(aw,apply(bu,aw)) <= (2*h*c)**2
        assert dsq(aw,apply(bv,aw)) <= (2*h*c)**2
        assert power(apply(bu,xweak),qweak)-power(apply(bv,xweak),qweak) == 2*c/(1+c*c)
        assert dsq(aw,e1)==h*h/(1+h*h)
        # Three independent batches: supply gain phase^-1 only in the e2 batch.
        assert mult(phase.conj(),apply(bu,e2))==e2
        assert mult(phase,apply(bv,e2))==e2
        assert dotnorm(minus(apply(bu,aw),aw)) <= (2*h*c)**2
        assert dotnorm(minus(apply(bv,aw),aw)) <= (2*h*c)**2
        xcluster,qcluster=(one,-one),(one,one)
        ya,yb=(apply(shear(1+c),xcluster),apply(shear(1-c),xcluster))
        assert power(ya,qcluster)-power(yb,qcluster)==2*c/(1+c*c)
        for s,t in product((1-c,1+c),(-h,Q(0),h)):
            a=(one,C(t))
            yup=apply(shear(s),a)
            center=apply(shear(Q(1)),a)
            assert dsq(yup,center) <= (2*c*h*h)**2
            factor=(1+t)/(1+s*t)
            assert Q(2,3) <= factor <= Q(3,2)
            assert dotnorm(minus(mult(C(factor/3),yup),mult(C(Q(1,3)),center))) <= (Q(4,9)*c*h*h)**2
            assert dotnorm(apply(shear(s),xcluster))==1+c*c
        lower_count+=1

    trine=((Q(1),Q(0),Q(0)),(-Q(1,2),Q(1,2),Q(0)),(-Q(1,2),-Q(1,2),Q(0)))
    assert all(distance(a,b)==Q(3,4) for a,b in combinations(trine,2))
    candidates=[ellipsoid(Q(i,7),Q(j,7)) for i,j in product(range(-12,13),repeat=2)]
    candidates += [(Q(0),Q(0),Q(-1))]
    for x in candidates:
        assert wdot(x,x)==1
        a,b,c=(distance(y,x) for y in trine)
        assert min(a,b,c)>=0 and a+b+c==Q(3,2)
        assert all(4*p*q <= (p+q)**2 for p,q in ((a,b),(a,c),(b,c)))
    assert [distance(a,(Q(0),Q(0),Q(1))) for a in trine]==[Q(1,2)]*3
    for _ in range(1800):
        a,b,c=rng.sample(candidates,3)
        # Exact target normal to the rays' affine plane, with inner product diag(1,3,1).
        g=cross(minus(a,b),minus(a,c))
        n=(g[0],g[1]/3,g[2])
        assert wdot(n,n)>0
        if wdot(n,a)>0:
            n=scale(-1,n)
        assert wdot(n,a)==wdot(n,b)==wdot(n,c)<=0
        sa,sb,sc=(distance(p,q) for p,q in ((a,b),(a,c),(b,c)))
        assert min(sa,sb,sc)>0 and sa+sb+sc<=Q(9,4)
    print("PASS exact complex quadratic interpolation: 1,800")
    print(f"PASS two matching lower families (chordal/raw/analyzer): {lower_count:,}")
    print(f"PASS exact optimal-trine distance identities: {len(candidates)}")
    print("PASS perpendicular-side construction for arbitrary distinct rational Bloch triples: 1,800")

if __name__=='__main__':
    check()
