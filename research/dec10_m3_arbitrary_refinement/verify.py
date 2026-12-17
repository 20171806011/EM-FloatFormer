#!/usr/bin/env python3
"""Exact source-chart, window and packing checks; no Gaussian simulation."""
from fractions import Fraction as Q
from itertools import product

def fl(x): return x.numerator//x.denominator

def fields(u,z,V,K,h,sig):
    d=Q(1,100*K); de=h/d; H=4*K*de; T=16*H
    X=u-H*fl(u/H)-(z-H*fl(z/H)); Z=z-H*fl(z/H)
    Y=V-T*fl(V/T)-Z; b1=de*(d-sig); g=de*(1-sig); f=sig**2/64
    L=fl(X/g); P=fl(Y/b1); p=P%K; W=fl(Z/de-sig*p)
    return (fl(u/H),fl(z/H),L//K,P//K,W//K,fl((X-g*L)/f),
            fl((Y-b1*P)/(h/1536)),fl((Z-de*(W+sig*p))/f))

def main():
    # Exhaustive miniature separator lemma, arbitrary pair-compatible subsets.
    subsets=0
    for K in range(1,10):
      for B in range(1,2*K+1):
        for chosen in range(2**K):
          points=[a for a in range(K) if (1<<a)&chosen]
          if all(y-x>=B for x,y in zip(points,points[1:])):
            assert len({p//B for p in points})==len(points)<=(K-1)//B+1
            subsets+=1

    triples=pair_count=slot_tests=0
    for K in (3,6,11,18):
      h=Q(1,40000*K**3); d=Q(1,100*K); de=h/d; H=4*K*de; T=16*H
      for sig in (h, de/10, de, min(10*de,d/3)):
        r=sig**2; f=r/64; b=h/1536; assert 200*K*sig<1
        assert Q(1,1000)*r<=de and K*de>=Q(1,1000)*sig
        for period, eq in product(range(2), range(3)):
          ex=f*Q(eq,3); ey=b*Q(eq,3); ez=f*Q(2-eq,3)
          # Both Q_P=0 and Q_P=-1; the latter has signed floor aliases.
          for QP in (0,-1):
            base=(0,0,0,QP,0,0,0,0)
            for l in range(K):
              tab={}
              for p,w in product(range(K),repeat=2):
                u=ex+ez+de*((1-sig)*l+sig*p+w)
                z=ez+de*(w+sig*p)
                V=ey+ez+K*QP*de*(d-sig)+de*(w+d*p)
                if not (0<=V<T and 0<=z<H and 0<=u<H):
                    continue
                assert fields(u,z,V+period*T,K,h,sig)==base
                # Exact rational surrogate S inverse. S'= 1/2-u/15 on [0,1],
                # rather than attempting floating evaluation of the physical inverse.
                S=u/2-u*u/30; v=(V+period*T)/2
                tab[p,w]=z,S,v
                triples+=1
              for a in (Q(0),Q(1,4),Q(1)):
                bins={}
                for (p,w),(z,S,v) in tab.items():
                  mean=v-a*S
                  # z-bin floor is solely a test of the assumed target diameter
                  # in each sensor-bin slice. The written theorem does not cache it.
                  bins.setdefault((fl(mean/sig),fl(z/(4*r))),[]).append((p,w))
                  if (p+1,w) in tab:
                    z1,S1,v1=tab[p+1,w]
                    assert z1-z==sig*de and v1-v==h/2
                    assert 0<S1-S<=h/2 and abs((v1-a*S1)-mean)<=h/2
                    pair_count+=1
                for subset in bins.values():
                  assert len({w for _,w in subset})<=2+fl(4*r/de+Q(1,200))
                  for w in {w for _,w in subset}:
                    assert len([p for p,w1 in subset if w==w1])<=1+fl(4*sig/de)
                  slot_tests+=1
    print("Exact arbitrary separated digit subsets:",subsets)
    print("Literal eight-field source charts, including negative P quotients:",triples)
    print("Physical-action checks under rational inverse surrogate:",pair_count)
    print("Joint sensor/target window occupancy checks:",slot_tests)
if __name__=="__main__": main()
