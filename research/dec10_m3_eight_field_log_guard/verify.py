#!/usr/bin/env python3
"""Exact audit of all eight fields and both positive-volume coupling maps.
Finite rational test in local physical coordinates u=F(s), D=2 at u_A=1.
Not Monte Carlo evidence for asymptotic risk. No network or third party code."""
from fractions import Fraction as F
import random
def fl(x): return x.numerator//x.denominator
def rem(x,m): return x-m*fl(x/m)

def fields(u,z,V,K,h,sig):
    # V=Dv, u is measured from physical anchor u_A=1 for the first tile;
    # the same routine includes all integer anchors in u and z.
    d=F(1,100*K); de=h/d; H=4*K*de; T=16*H
    g=de*(1-sig); b1=de*(d-sig); fine=sig**2/64; b=h/1536
    I=fl(u/H); J=fl(z/H); up=rem(u,H); zp=rem(z,H); vp=rem(V,T)
    X=up-zp; Y=vp-zp
    L=fl(X/g); P=fl(Y/b1); p=P%K; W=fl(zp/de-sig*p)
    return ((I,J,L//K,P//K,W//K,fl((X-g*L)/fine),fl((Y-b1*P)/b),
            fl((zp-de*(W+sig*p))/fine)),(L%K,p,W%K,P))
def main():
    rng=random.Random(246801)
    safe=[0,0]; fail_at_seam=[0,0]; negsafe=0; total=0
    for K in [6,9,12,19]:
      h=F(96,(2048*K)**3); d=F(1,100*K); de=h/d; H=4*K*de; T=16*H
      for sig in [h/4,h,3*h,2*de,min(K*de/4,d/4)]:
        assert 0<sig<d/2
        for _ in range(290):
          # Many nonterminal as well as intentionally crossing states of the sawtooth.
          u=F(rng.randrange(2**16),2**16)*H
          z=(rng.randrange(5)+F(rng.randrange(2**16),2**16))*H
          V=(rng.randrange(5)+F(rng.randrange(2**16),2**16))*T
          old,(ell,p,w,P)=fields(u,z,V,K,h,sig); total+=1
          for t in range(2):
            if t==0:
                q=sig*de; vstep=h; digits=(ell,p+1,w); nc=p+1<K
            else:
                j=max(1,K//4); q=j*de; vstep=q;digits=(ell,p,w+j); nc=w+j<K
            A=(rem(u,H)+q<H and rem(z,H)+q<H and rem(V,T)+vstep<T)
            new,nd=fields(u+q,z+q,V+vstep,K,h,sig)
            if nc and A:
                assert new==old and nd[:3]==digits
                if P<0: negsafe+=1
                safe[t]+=1
            elif not nc and A:
                assert new!=old; fail_at_seam[t]+=1
    assert min(safe)>1000 and min(fail_at_seam)>100 and negsafe>0
    print("Exact paired interior and rejected digit-carry controls")
    print("source triples:",total,"safe p,w:",*safe,"carry p,w:",*fail_at_seam,"negative-P interiors:",negsafe)
    for K in [2,3,7,19,127]:
        h=F(7,37); r=F(1,341); de=100*K*h; b=h/1536; T=64*K*de
        assert K**3*(r/64)**2*b/T==K*r*r/40265318400
    print("five exact cell-volume identities; four digit counts, five noise scales")
if __name__=="__main__": main()
