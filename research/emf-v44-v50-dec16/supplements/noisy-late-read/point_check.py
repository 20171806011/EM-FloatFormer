#!/usr/bin/env python3
"""Independent rational point certificate: explicit partitions × read axes, column-vote scoring."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json

X=range(8)
T=[]
for h in X:
    a=h&1;b=(h>>1)&1;s=h>>2
    ans=[0]*4;ans[a]=1+s;ans[2+b]=2-s
    T.append(ans)
W=[[9**(3-(h^y).bit_count()) for h in X] for y in X]

def partitions(ys):
    if not ys:
        yield ()
        return
    h,*tail=ys
    for z in partitions(tail):
        if len(z)<4:yield ((h,),*z)
        for j,cell in enumerate(z):
            yield (*z[:j],(h,*cell),*z[j+1:])
def canonical(z):return tuple(sorted(z))
Scanned=tuple(canonical(z) for z in partitions(list(X)))
assert len(set(Scanned))==len(Scanned)==2795
assert Counter(map(len,Scanned))=={1:1,2:127,3:966,4:1701}
plans=tuple((part,k) for part in Scanned for k in product(range(3),repeat=len(part)))
assert len(plans)==165009

def run(t):
    n,d=t.numerator,t.denominator
    scores={}
    for mask in range(1,256):
        c=tuple(y for y in X if mask>>y&1)
        mass=[sum(W[y][h] for y in c) for h in X]
        for read in range(3):
            md=jd=jmd=0
            for x in (0,1):
                f=[m*(d-n if (h>>read)&1==x else n) for h,m in enumerate(mass)]
                bins=[[sum(f[h] for h in X if T[h][col]==a) for a in range(3)] for col in range(4)]
                best=[max(c) for c in bins]
                md+=sum(best);jd+=max(f)
                jmd+=max([f[h] for h in X if all(bins[col][T[h][col]]==best[col] for col in range(4))]+[0])
            scores[c,read]=(md,jd,jmd)
    best_m,best_j,j_at_m=0,0,0
    for part,reads in plans:
        m,j,jm=map(sum,zip(*(scores[key] for key in zip(part,reads))))
        best_j=max(j,best_j)
        best_m,j_at_m=max((best_m,j_at_m),(m,jm))
    return (Fraction(best_m,32000*d),Fraction(best_j,8000*d),Fraction(j_at_m,8000*d))
if __name__=="__main__":
    expected={
      Fraction(0):("361/400","81/100","81/100"),
      Fraction(1,10):("171/200","729/1000","729/1000"),
      Fraction(2,5):("18/25","243/500","243/500"),
      Fraction(89,180):("271/400","819/2000","819/2000"),
      Fraction(99,200):("271/400","8181/20000","0"),
      Fraction(1,2):("271/400","81/200","0"),
    }
    values={str(t):list(map(str,run(t))) for t in expected}
    assert values=={str(t):list(v) for t,v in expected.items()}
    print(json.dumps({"setting":"p_old=1/10","n_plans":len(plans),"columns":["M*","J*","max J among M*"],
                      "values":values},indent=2,sort_keys=True))
