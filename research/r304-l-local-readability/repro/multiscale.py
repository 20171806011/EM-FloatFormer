"""Exact checks of the constants, simulation kernels, and identities of §8.
The general statements use the proofs in the manuscript; finite examples here
are independent consistency tests. Fractions only. No floating point decisions.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from certify import a,b,c,v as s,w,ln

def proof_constants():
    assert (s+w).l>F(1,5) and s.l>F(3,100)
    assert w.u<F(6,100) and (w/s).l>F(2,5)
    # e > 8/3 and e < 17/6; verified by the same rational logarithm bounds.
    assert ln(F(8,3)).u<1<ln(F(17,6)).l
    assert ((a*F(5,3))**2).l>w.u
    x=F(6,11)
    assert (4*x*(1-x))**10*x**2 < F(7,9)**5
    assert 64*F(9,17)**8 < F(2,5)
    assert 9*ln(64*17**8).u<242
    assert 9*ln(F(9,7)).l>F(226,100)
    print('all interpolation and integral constants: PASS')

def kernel(q):return (1-q,q)
def paired(a,b,t,u,z,obs):
    x=a+t*(obs-a);y=a+u*(obs-a)
    return ((1-x)*(1-y)+z,(1-x)*y-z,x*(1-y)-z,x*y+z)
def expected_kernel(a,b,p,t,u,z):
    x=a+t*(p-a);y=a+u*(p-a)
    rho=t*u*b*(1-b)+z
    return ((1-x)*(1-y)+rho,(1-x)*y-rho,x*(1-y)-rho,x*y+rho)

def examples():
    # Rational test parameters, chosen independently of the entropy root boxes.
    a=F(7,40);b=F(1,16);w=b*(1-b)
    for p,t,u,z in product([b,1-b],[F(1),F(1,4),F(7,8)],
                            [F(1),F(2,7),F(5,6)],[-w,F(0),F(1,200)]):
        rows=[paired(a,b,t,u,z,v) for v in [0,1]]
        mix=tuple((1-p)*l+p*r for l,r in zip(*rows))
        assert mix==expected_kernel(a,b,p,t,u,z)
        if t==u==1 and z==-w:
            assert rows[0]==(1-w,w,w,-w)
            assert rows[1]==(-w,w,w,1-w)
    print('signed/positive pair identities: PASS')

    # Two adaptive trees can read opposite branches and reuse a common address.
    n=4;states=list(product(range(2),repeat=n))
    def tree(v):
        return (v[2] if v[1] else v[3]) if v[0] else (1-v[1] if v[3] else v[2])
    def mass(v,qs):
        out=F(1)
        for x,q in zip(v,qs):out*=q if x else 1-q
        return out
    def prodmean(qs):return sum(mass(v,qs)*tree(v) for v in states)
    for center in [(1,0,1,0),(0,1,1,1)]:
        p=[b+(1-2*b)*x for x in center]
        t=F(1,4);u=F(1,3);z=-w*t*u
        rows=[paired(a,b,t,u,z,v) for v in [0,1]]
        assert min(rows[0]+rows[1])>0
        ans=0
        for v in states:
            for x in states:
                for y in states:
                    if not (tree(x) and tree(y)):continue
                    q=mass(v,p)
                    for j in range(n):q*=rows[v[j]][2*x[j]+y[j]]
                    ans+=q
        target=prodmean([a+t*(q-a) for q in p])*prodmean([a+u*(q-a) for q in p])
        assert ans==target
    print('two correlated adaptive paths, independent output conditional on center: PASS')
    # Check the filtering polynomial on every scalar degree, including degree 0.
    for r in range(1,8):
        for d in range(12):
            z=F(5,6)**d
            assert 4**r*sum((-1)**j*comb(r,j)*z**(r+j) for j in range(r+1))==(4*z*(1-z))**r
    print('degree multiplication: PASS')
if __name__=='__main__':proof_constants();examples();print('PASS')
