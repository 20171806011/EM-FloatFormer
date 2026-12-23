from itertools import product
import numpy as np
from math import log
from scipy.optimize import linprog
q,r=.452635694307432,.283617917258345
T=(1+q*q+2*q*r*r)**.5
def truth(k):
  V=np.arange(1<<k)
  a=[tuple((V>>j)&1) for j in range(k)]
  B=[(0,)*(1<<k),(1,)*(1<<k)] + a+[tuple(1-i for i in x) for x in a]
  if not k:return B
  return sorted({tuple((h if z else l)[i] for i,z in enumerate(u)) for u,l,h in product(a,B,B)})
def model(k,f,lits=False,gate=False):
  m=1<<k
  x,y,g=np.indices((2,m,m)).reshape(3,-1)
  wt=np.array([i.bit_count() for i in range(m)])
  f=np.array(f)
  W=q**(x+wt[y])*r**((x^f[y])+wt[y^g])
  B=[x]+[g>>j&1 for j in range(k)]
  C=[0*x,1+0*x]+B+[1-b for b in B]
  rows=[]
  for dx in [-1,0,1]:
   for dy in product([-1,0,1],repeat=k):
    I=tuple(j for j in range(k) if dy[j]<0)
    L=tuple(j for j in range(k) if dy[j]>=0)
    nz=sum(1<<j for j in L)+0*y
    z=sum(dy[j]<<j for j in L)+0*y
    ok=(y&nz)==z
    if dx>=0:ok &= x==dx
    yy=sum(((y>>j)&1)<<i for i,j in enumerate(I))+0*y
    u=(x if dx<0 else 0*x)
    a=T**(len(L)+(dx>=0))*ok*q**(u+wt[yy])/W
    Fx=np.stack([r**(x^np.array(h)[yy]) if dx<0 else 1+0*x for h in (truth(len(I)) if dx<0 else [0])])
    G=np.stack([r**wt[yy^sum(v<<j for j,v in enumerate(s))] for s in product(C,repeat=len(I))])
    mat=((Fx[:,None,:]*G[None,:,:])*a).reshape(-1,len(x))
    rows.append(mat)
  Q=np.unique(np.round(np.concatenate(rows),12),axis=0)
  L=(x*log(q)+(x^f[y])*log(r))
  return Q,L,x,y,g
def evalmodel(k,f,pr=False):
 m=1<<k
 Q,L,x,y,g=model(k,f)
 Q=Q[np.max(Q,axis=1)>1+1e-8]
 print('rows',Q.shape,flush=True)
 M=len(x)
 A=np.column_stack([Q,np.zeros(len(Q))]);B=np.ones(len(Q))
 def tangent(p):
   W=p.reshape(2,m,m).sum(2)+1e-12
   a=W.sum(1)/W.sum()
   b=W/W.sum(0)
   return -np.log(a[x]*b[x,y])/2+L
 Ls=[tangent(np.full(M,1/M))]
 for it in range(80):
   Z=np.column_stack([-np.array(Ls),np.ones(len(Ls))])
   sol=linprog(np.r_[np.zeros(M),-1],np.vstack([A,Z]),np.r_[B,np.zeros(len(Ls))],A_eq=[np.r_[np.ones(M),0]],b_eq=[1],bounds=[(0,None)]*M+[(None,None)],method='highs',options={'primal_feasibility_tolerance':1e-9})
   if not sol.success:print("failed",sol.message);return
   s=sol.x[:-1]
   z=sol.x[-1]
   h=tangent(s)
   v=h@s
   if it%10==0 or z-v<1e-8:print(it, v-log(T), z-log(T),s@x,s@(x^np.array(f)[y]),flush=True)
   if z-v<1e-8:break
   Ls.append(h)
 if pr:print(s.reshape(2,m,m))
 return z
if __name__=="__main__":
 for k,f in [(1,(0,1)),(2,(0,0,0,1)),(2,(0,1,0,0)),(2,(1,0,0,0)),(2,(0,1,1,0))]:
  print('case',k,f);evalmodel(k,f,True)

