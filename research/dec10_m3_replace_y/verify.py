#!/usr/bin/env python3
"""Exact geometry for the replacement Y coordinate; no Gaussian simulation."""
from fractions import Fraction as Q
from itertools import product
import random

def F(x):
    return x.numerator//x.denominator

def length(l,u,a,b):
    return max(Q(0),min(u,b)-max(l,a))

def stripes():
    rng=random.Random(9876)
    checks=0
    for K,b in product((1,2,4,7,17,23),(Q(1,9),Q(3,17),Q(41,123))):
      for _ in range(130):
        p=rng.randrange(K); c=Q(rng.randrange(-24,36),5)
        bbin=Q(rng.randrange(1,150),63); lo=Q(rng.randrange(-120,180),7)
        den=K*b; off=b*p+c
        j0=F((lo-off-b)/den)-1; j1=F((lo+bbin-off)/den)+1
        occupied=sum(length(lo,lo+bbin,off+j*den,off+j*den+b)
                     for j in range(j0,j1+1))
        assert occupied<=min(bbin,2*b+bbin/K)
        checks+=1
    return checks

def main():
    print("Exact signed stripe/window length checks:",stripes())
    rows=pairtests=labels_with_two_quotients=labels_with_two_remainders=0
    for K in (3,5,8):
      h=Q(1,12000*K**3); d=Q(1,100*K); de=h/d; H=4*K*de; T=16*H
      for sig in (h, min(h*50,d/4), d/4):
        f=sig**2/64; b1=(d-sig)*de; r=sig**2; g=de*(1-sig)
        ex=f/4; ez=f/3; a0=Q(2,5); a1=Q(4,5)
        for kind in (0,1,2):
          tags={}
          for l,p,w,q,B in product(range(K),range(K),range(K),(1,2,3,5),range(4)):
            X=g*l+ex; Z=de*(w+sig*p)+ez
            Dv=Y=b1*(K*q+p)+b1*Q(B,4)
            Dv+=Z; u=X+Z; z=Z
            assert 0<=u<H and 0<=z<H and 0<=Dv<T
            assert F(X/g)==l and F(Z/de-sig*p)==w
            assert F(Y/b1)//K==q and F(Y/b1)%K==p
            assert F((X-g*l)/f)==F((Z-de*(w+sig*p))/f)==0
            # Change the observation side, not the six fixed X/Z fields.
            if kind==0: tag=q%2
            if kind==1: tag=(q+B+p)%5
            if kind==2: tag=(q+p*w+3*B+l)%7
            # Rational monotone inverse surrogate, derivative in [1/3,1/2].
            s=u/2-u*u/30
            read0=Dv-2*a0*s; read1=Dv-2*a1*s
            assert -T<=read0<=T and -T<=read1<=T
            tagme=tags.setdefault(tag,[set(),set(),{}])
            tagme[0].add(q);tagme[1].add(F((Y-b1*(K*q+p))/(h/1536)))
            # Group by synthetic target windows ONLY to exercise the joint
            # geometry under the assumed retained-point risk consequence.
            key=(F(read0/sig),F(read1/sig),F(z/(2*r)),F(-X/(2*r)))
            tagme[2].setdefault(key,set()).add((l,w,p))
            rows+=1
          for qs,bs,groups in tags.values():
            labels_with_two_quotients+=len(qs)>1
            labels_with_two_remainders+=len(bs)>1
            for ds in groups.values():
              ls,ws={l for l,w,p in ds},{w for l,w,p in ds}
              assert len(ls)<=1+F(2*r/g)
              assert len(ws)<=2+F(2*r/de+Q(1,200))
              for w in ws:
                assert len({p for _,ww,p in ds if ww==w})<=1+F(2*sig/de)
              pairtests+=1
    print("Physically interior rational chart states under replacement tags:",rows)
    print("Non-refinement tag controls, crossing old quotients / old remainders:",
          labels_with_two_quotients,labels_with_two_remainders)
    print("Joint sensor/target windows under rational inverse surrogate:",pairtests)
if __name__=="__main__": main()
