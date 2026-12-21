from itertools import permutations,product
from functools import lru_cache
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("assertions required")
ql,qh=map(Q,(".452635694306432",".452635694308432"))
rl,rh=map(Q,(".283617917258245",".283617917258445"))
cl,ch=map(Q,("1.1303531785","1.1303531790"))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
assert cl>1+qh*rh
def bits(i,j):return (i>>j)&1
def table(v):return sum(z<<i for i,z in enumerate(v))
@lru_cache(None)
def gates(d):
    n=1<<d
    b=[tuple(bits(i,j) for i in range(n)) for j in range(d)]
    w=[(0,)*n,(1,)*n]+b+[tuple(1-z for z in a) for a in b]
    h=set(w)
    for a,x,y in product(b,w,w):
        h.add(tuple(y[i] if a[i] else x[i] for i in range(n)))
    return [table(v) for v in sorted(h)]
from itertools import combinations_with_replacement as combs
@lru_cache(None)
def filters(n):
 return [m for m in gates(n) if all(any(bits(m,t)!=bits(m,t^(1<<j))for t in range(1<<n))for j in range(n))]
def skeleton(k,d):
 for a in combs(range(1,1<<k),d):
    if any(not any(v&i and v&~i for v in a) for i in range(1,(1<<k)-1)):continue
    if any(not 1<=sum(bits(v,j)for v in a)<=3 for j in range(k)):continue
    if any(tuple(sorted(table(bits(v,j)for j in p)for v in a))<a for p in permutations(range(k))):continue
    yield a
def masks(a,i,filt=True):
 u=[v for v in a if bits(v,i)]
 n=len(u);lst=[]
 for m in filters(n):
    if filt and any(table(bits(m,table(bits(z,j)for j in p))for z in range(1<<n))<m for p in permutations(range(n)) if all(j==t or u[j]==u[t]==1<<i for j,t in enumerate(p))):continue
    lst.append(m)
 return lst
def family(k,d):
 for a in skeleton(k,d):
    v=[masks(a,i)for i in range(k)]
    for f in product(*v):
        if any(f[j]<f[i] and all(bits(u,i)==bits(u,j)for u in a)for i in range(k)for j in range(i+1,k)):continue
        yield a,f

from collections import defaultdict
from math import prod
import numpy as np
I=np.int64
S=10**9;B=10**6;H=5000
def up(x):return -((-x.numerator)//x.denominator)
def pi0(t):
 return ((1+ql*rl*rl) if t==0 else ql*(ql+rl*rl))/(1+qh*qh+2*qh*rh*rh)
def pa(x,y,lo=True):
 q,r,c=(ql,rl,ch) if lo else (qh,rh,cl)
 return q**(x.bit_count()+y.bit_count())*r**((x^(3 if y==3 else 0)).bit_count()+(y^(3 if x==3 else 0)).bit_count())/c**4
a0=[sum(pa(x,y)for y in range(4))for x in range(4)]
@lru_cache(None)
def ref(k,u):
 def entry(x):
    p=prod(pi0(bits(x,j))for j in range(k)if j not in u)
    return p*a0[table(bits(x,j)for j in u)] if u else p
 return tuple(entry(x)for x in range(1<<k))
@lru_cache(None)
def grid(w):
 return np.array([S*w.numerator*t**15//(w.denominator*H**15)for t in range(2*H+1)],I)
def root(T,pi):
 out=np.empty_like(T)
 h=defaultdict(list)
 for i,w in enumerate(pi):h[w].append(i)
 for w,j in h.items():out[:,j]=np.searchsorted(grid(w),T[:,j])
 assert out.max()<=2*H and out.min()>=0
 return out
def br(t,q,p=15):
 a=0;b=2*q
 while a+1<b:
    m=(a+b)//2
    if Q(m,q)**p<t:a=m
    else:b=m
 assert Q(b,q)**p>=t
 return b
def mats(k,d):
 n=k+d
 Z=[np.array([br(rh**(p*j),B)for j in range(d+1)],I)for p in (15,16)]
 J=np.array([[[up(S*qh**i*rh**j*Q(br(1/rl**h,B),B)/cl**n)
     for h in range(d+1)]for j in range(k+1)]for i in range(n+1)],I)
 assert J.max()<2*S and min(A.min()for A in Z)>0 and max(A.max()for A in Z)<=B
 x=np.arange(1<<k);y=np.arange(1<<d)
 vx=np.array([i.bit_count()for i in range(1<<k)],I)
 vy=np.array([i.bit_count()for i in range(1<<d)],I)
 i=vx[:,None]+vy
 dist=vy[y[:,None]^y]
 M,T=(Z0[dist]for Z0 in Z)
 def run(F,sx,sy):
    j=vx[x[None,:,None]^F[:,None,:]]
    W=J[i,j,0]
    R=W@M
    g=R.argmax(2)
    A=(R.max(2)+B-1)//B
    X=(A*root(A,ref(k,sx))).sum(1)
    D=dist[g]
    P=((W*M[g]).sum(1)+B-1)//B
    H0=(J[i,j,D]*root(P,ref(d,sy))[:,None,:]+H-1)//H
    Y=(H0@T).max(2).sum(1)
    assert X.max()<S*H and Y.max()<S*B,(k,d,sx,sy,X.max(),Y.max(),F[X.argmax()],F[Y.argmax()])
    return int(X.max()),int(Y.max())
 return run
@lru_cache(None)
def lift(mask,index,d):
 return np.array([bits(mask,table(bits(t,j)for j in index))for t in range(1<<d)],I)
def exact(k):
 n=1<<k
 h=lambda x:x if k==1 else (3 if x==3 else 0)
 def J(x,y,g,high):
    q,r,c=(qh,rh,cl)if high else(ql,rl,ch)
    return q**(x.bit_count()+y.bit_count())*r**((x^h(y)).bit_count()+(y^g).bit_count())/c**(2*k)
 for x in range(n):
    v=[J(x,y,h(x),False)for y in range(n)]
    for g in range(n):
        if g==h(x):continue
        w=[J(x,y,g,True)for y in range(n)]
        assert sum(w)<sum(v)
        assert sum(br(a**16/b,10**11)for a,b in zip(w,v))<sum(v)*10**11
def check(k,d):
 run=mats(k,d)
 pending=defaultdict(list);mx=my=count=other=0
 def flush(tag):
    nonlocal mx,my
    u=pending[tag]
    if not u:return
    a,b=run(np.stack(u,0),*tag)
    mx=max(mx,a);my=max(my,b)
    u.clear()
 for a,f in family(k,d):
    count+=1
    if (k,d,f)in ((1,1,(2,)),(2,2,(8,8))):continue
    pos=[tuple(j for j,x in enumerate(a)if bits(x,i))for i in range(k)]
    tmp=sum(lift(f[i],pos[i],d)<<i for i in range(k))
    tags=[((),())]
    for i in range(k):
      for j in range(i+1,k):
        if f[i]in(8,11,13)and f[j]in(8,11,13)and len(pos[i])==2 and pos[i]==pos[j]:
            tags.append(((i,j),pos[i]));other+=1
    for tag in tags:
        pending[tag].append(tmp)
        if len(pending[tag])==256:flush(tag)
 for tag in pending:flush(tag)
 print(k,d,count,other,mx*10**9//(S*H),my*10**9//(S*B),flush=True)
 return count,other
if __name__=="__main__":
 exact(1);exact(2)
 tot=extra=0
 for k in (1,2,3):
    for d in range(1,2*k+2):
        n,o=check(k,d);tot+=n;extra+=o
 assert (tot,extra)==(181758,365)
 print("PASS",tot,extra)
