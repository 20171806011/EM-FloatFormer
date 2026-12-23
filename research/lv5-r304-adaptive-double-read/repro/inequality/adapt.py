from functools import lru_cache
from itertools import product
from math import prod,comb
import sys
sys.path.append("../search")
from star import trees
q,r=.452635694307432,.283617917258345
P=1+q*q+2*q*r*r
B=1+q*r
c=B*B/P
delta=(q+r)/B
H=5
def group(t,s,h,l):
    # s: mask of queried negative copies, h positives, l negatives extras
    k=t+h+l
    A=[]
    for x in range(1<<t):
        a=(x^s).bit_count()
        if h+l<H:
            z=sum(comb(h,i)*comb(l,j)*q**(i+j)*max(r**(a+i+l-j+g)+q*r**(k-a-i-l+j+1-g) for g in [0,1])
                  for i in range(h+1) for j in range(l+1))/B**(h+l)
        else:z=r**a*delta**l +q*r**(t-a)*delta**h
        A.append(z*q**x.bit_count()/P/B**(t-1))
    return tuple(A)
@lru_cache(None)
def options(t):
    A=[]
    if t==1:
        for y in (0,1):A.append((1,f"const{y}",(r**y/B,q*r**(1-y)/B)))
    for s in range(1<<t):
        for h in range(H+1):
            for l in range(H+1-h):
                z=group(t,s,h,l)
                A.append((h+l+t-1,(t,s,h,l),z))
    return [a for a in A if not any(a!=b and a[0]>=b[0] and all(y>=x for x,y in zip(a[2],b[2])) for b in A)]
def parts(I):
    if not I:yield ();return
    for t in range(0,1<<(len(I)-1)):
        X=(I[0],)+tuple(u for j,u in enumerate(I[1:]) if t>>j&1)
        for Y in parts(tuple(u for u in I if u not in X)):yield (X,)+Y
def proj(x,I):return sum((x>>j&1)<<i for i,j in enumerate(I))
@lru_cache(None)
def tab(d):
    A=[]
    for I in parts(tuple(range(d))):
      for W in product(*(options(len(J)) for J in I)):
        E=max(0,sum(w[0] for w in W)-1)
        T=tuple(B/P*c**E*prod(w[2][proj(x,J)] for J,w in zip(I,W)) for x in range(1<<d))
        A.append(((I,tuple(w[1] for w in W)),T))
    return A
def scores(g,b):
    d=len(g).bit_length()-1
    return sorted(((q**b*sum(r**(b^j)*v for j,v in zip(g,W)),k) for k,W in tab(d)),reverse=True,key=lambda x:x[0])
if __name__=='__main__':
 for d in range(4):
  print(d,len(options(d)) if d else '-',len(tab(d)))
  for g in trees(d):
   a=scores(g,0)
   b=scores(g,1)
   z=a[0][0]+b[0][0]
   if z>=.998:
    print(g,z,a[0],b[0])
    print('   near',sum(x[0]+b[0][0]>=1 for x in a),sum(x[0]+a[0][0]>=1 for x in b))


