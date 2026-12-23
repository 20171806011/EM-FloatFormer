import numpy as np
from scipy.optimize import linprog
import itertools as it
import math,json
from functools import lru_cache
from pathlib import Path
import forest as c
q,r,h=[x/c.D for x in (c.q,c.r,c.h)]
U=np.array(json.loads(Path("forest.json").read_text())["U"])/c.E
v=np.array(c.V)/c.L
V=np.array(c.raw)/c.den0
tt=np.array(c.ts)/c.L
n,m=len(v),len(U)
p=c.J/c.H
F=[(1,f) for f in c.F]
T=[(2,c.mux(j,s,t)) for j,s,t in it.product(range(3),range(2),range(2))]
D=np.array([U,np.array([])],dtype=object) if False else [None,U,np.einsum('ia,jb->ijab',U,U).reshape(m*m,n*n)]
base=33 # root zero terminal
@lru_cache(None)
def branch(k,f):
 z=np.empty((2,2**k,n**k,2))
 for x,g,y in it.product(range(2),range(2**k),range(2)):
  t=np.array([q**x*r**((u^g).bit_count()+(x^((f>>(2*u+y))&1)))/h for u in range(2**k)])
  z[x,g,:,y]=(V if k==1 else np.kron(V,V))@t
 return z
def combine(f,g):
 A=branch(*f)
 B=branch(*g)
 out=[]
 for a,b in it.product(A,B):
  W=np.zeros((2,a.shape[1],b.shape[1]))
  for u,w in it.product(a,b):
   t=np.outer(u[:,0],w[:,0])/h
   s=np.outer(u[:,1],w[:,1])*q/h
   W[0]=np.maximum(W[0],t+p*s)
   W[1]=np.maximum(W[1],s+p*t)
  w=W.sum(0)
  part=W[1]/w
  t=tt.searchsorted(part)
  assert t.min()>0 and t.max()<n
  v=(part-tt[t-1])/(tt[t]-tt[t-1])
  out.append((t,w*(1-v),w*v))
 return out
def compute(t,f):
 return sum(a*f[k-1]+b*f[k] for k,a,b in t)
def single(A,w):
 ids=np.arange(len(A))
 for i in np.argsort(w/A.max(0))[::-1]:
  ids=ids[A[ids,i]>w[i]]
  if not len(ids):return False
  if len(ids)<30:
   return (A[ids]>w).all(1).any()
 return True
def multiple(A,B,Z):
 l=(Z/B[base]).max(1)
 r=(Z/A[base,:,None]).max(0)
 if (A[base]>=l).all():return 0
 if single(A,l):return 1
 if single(B,r):return 2
 return 3
def simple_scan(I):
 for f,g in I:
  cols=combine(f,g)
  A=D[f[0]];B=D[g[0]]
  ii=base*m+base if f[0]==2 else base
  jj=base*m+base if g[0]==2 else base
  cuts=[[],[],[],[]];mx=0
  for i,x in enumerate(U):
   Z=compute(cols,x)*1.000008
   l=(Z/B[jj]).max(1)
   r=(Z/A[ii,:,None]).max(0)
   mx=max(mx,(l/A[ii]).max())
   if (A[ii]>=l).all():cuts[0].append(i)
   elif single(A,l):cuts[1].append(i)
   elif single(B,r):cuts[2].append(i)
   else:cuts[3].append(i)
  print(f,g,[len(c) for c in cuts],cuts[-1],mx,flush=True)

if __name__=='__main__':
 simple_scan(it.chain(it.product(T,F),it.combinations_with_replacement(T,2)))

