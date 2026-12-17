"""Independent exact finite and Gaussian diagnostic checks, not the continuum M2 proof."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import pi,sqrt

def permutation_check():
    def a(t,J):
        if (J*t).denominator==1:
            return 1-t
        j=(J*t).numerator//(J*t).denominator
        return t+Q(J-1-2*j,J)
    count=0
    for J in range(1,129):
        grid=[Q(j,6*J) for j in range(6*J+1)]
        img=[a(t,J) for t in grid]
        assert sorted(img)==grid
        for t,u in zip(grid,img):
            assert a(u,J)==t and abs(u-(1-t))<=Q(1,J)
            if (J*t).denominator not in (1,6):
                eps=Q(1,12*J)
                assert a(t+eps,J)-u==eps
            count+=1
    print(f"Reverse-chart test: {count} exact times, 128 permutations, exact bijections including knots.")

def covariance_check():
    # Toy exact mixture, not a claimed Gaussian model: centered unit-variance G
    # with five atoms, centered symmetric E, and finite latent X.
    G=list(zip([-2,-1,0,1,2],map(lambda n:Q(n,12),[1,2,6,2,1])))
    assert sum(g*w for g,w in G)==0
    assert sum(g*g*w for g,w in G)==1
    g=d=Q(2)
    r=Q(1,2)
    sig,ell=r/4,r/2
    xs=[Q(x,8) for x in range(9)]
    groups=defaultdict(list)
    for X,(Gv,pg),E in product(xs,G,[-1,1]):
        T=-d*X
        Y=X+sig*Gv
        oracle=T-g*X+ell*E
        U=oracle+(g+d)*Y
        assert U/r==Gv+Q(E,2)
        groups[(oracle,Y)].append((pg/Q(2*len(xs)), Gv, U))
    projected=raw=Q(0)
    mix=0
    for group in groups.values():
        p=sum(pg for pg,Gv,U in group)
        score=sum(pg*Gv for pg,Gv,U in group)/p
        mix+=len({Gv for pg,Gv,U in group})>1
        raw+=sum(pg*Gv*U/r for pg,Gv,U in group)
        projected+=sum(pg*score*U/r for pg,Gv,U in group)
    assert mix>0 and raw==projected==(g+d)*sig/r
    print(f"Signed covariance: {len(groups)} conditioning fibers ({mix} genuinely ambiguous); projected and raw covariance both {raw}.")

def gaussian_shape():
    # Independent idealized geometry test: X~N(0,1), (Q,Y)=(-4X+lambda E,X+sigma G).
    # Neither this 1D latent source nor its evaluated energy is an M2 proof.
    vals=[]
    for k in (6,12,24):
        r=2.0**(-k)
        sigma=r/sqrt(19/3)
        ell=r**(26/25)
        vq=16+ell**2
        det=16*sigma**2+ell**2*(1+sigma**2)
        norm2=vq/(8*pi*det**1.5)
        vals.append(r**3*norm2)
    assert all(0.08<x<0.17 for x in vals)
    assert Q(3)-Q(12,7)==Q(9,7)
    assert Q(8)-3*Q(26,25)-3==Q(47,25)
    print("Toy continuous Gaussian tube, r^3 times derivative energy at three resolutions:",
          ", ".join(f"{x:.8f}" for x in vals))

if __name__=='__main__':
    permutation_check()
    covariance_check()
    gaussian_shape()
