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

def pure(A,B,Z):
 am=A.max(0);bm=B.max(0)
 score=Z/(am[:,None]*bm)
 i,j=np.unravel_index(score.argmax(),Z.shape)
 # viable individual rows/columns on all extreme cuts
 P=np.arange(len(A))
 Q=np.arange(len(B))
 row=(Z/bm).max(1)
 col=(Z/am[:,None]).max(0)
 for v in np.argsort(row/am)[::-1][:15]:P=P[A[P,v]>row[v]]
 for w in np.argsort(col/bm)[::-1][:15]:Q=Q[B[Q,w]>col[w]]
 if not len(P)*len(Q):return None
 # try a small number of most binding constraints.
 ii,jj=np.where(A[P,i,None]*B[Q,j]>Z[i,j])
 a,b=P[ii],Q[jj]
 for k in range(40):
  if not len(a):return None
  h=len(a)//2
  u,v=A[a[h]],B[b[h]]
  d=Z/(u[:,None]*v)
  i,j=np.unravel_index(d.argmax(),Z.shape)
  if d[i,j]<1:return a[h],b[h]
  t=A[a,i]*B[b,j]>Z[i,j]
  a,b=a[t],b[t]
 return None
def ranklp(A,B,Z):
 # Cutting plane outer approximation of product-epigraph feasibility.
 n,m=len(A),len(B)
 obj=np.r_[np.zeros(n+m),1.]
 rows=[np.r_[np.ones(n),np.zeros(m),-1.],np.r_[np.zeros(n),np.ones(m),-1.]]
 target=[0.,0.]
 av=A.max(0)
 bv=B.max(0)
 for k in range(45):
  error=Z/(av[:,None]*bv)
  best=np.unravel_index(error.argmax(),Z.shape)
  # several cuts on distinct rows or columns
  hits=set([best])
  for i in np.argsort(error.max(1))[::-1][:4]:
   j=error[i].argmax()
   if error[i,j]>1.0000001:hits.add((i,j))
  for j in np.argsort(error.max(0))[::-1][:4]:
   i=error[:,j].argmax()
   if error[i,j]>1.0000001:hits.add((i,j))
  if k and (error[best]<1.00000005 or sol.fun<.999 and error[best]*sol.fun**2<.99995 or sol.fun>1.0001):
   return k,sol.fun,error[best]*sol.fun**2,sol.x[:n],sol.x[n:n+m]
  for i,j in hits:
   rows.append(np.r_[-Z[i,j]/av[i]**2*A[:,i],-B[:,j],0.])
   target.append(-2*Z[i,j]/av[i])
  sol=linprog(obj,A_ub=np.array(rows),b_ub=np.array(target),bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  assert sol.success
  av=sol.x[:n]@A; bv=sol.x[n:n+m]@B
 return k,sol.fun,error[best]*sol.fun**2,sol.x[:n],sol.x[n:n+m]

E=10**10
def cover(A,B,Z,a,b):
 # Full tensor, alternating generation of violated cells and dual atoms.
 ea=np.where(a>1e-10)[0];eb=np.where(b>1e-10)[0]
 cols=set(it.product(ea,eb))
 if not cols:cols.add((0,0))
 rows=set()
 M=(a@A)[:,None]*(b@B)
 if M.min()==0:M=A.max(0)[:,None]*B.max(0)
 # Seed several promising primal and dual constraints.
 for k in range(90):
  err=Z/M
  i=err.argmax(0)
  for j in np.argsort(err.max(0))[::-1][:5]:rows.add((i[j],j))
  j=err.argmax(1)
  for i in np.argsort(err.max(1))[::-1][:5]:rows.add((i,j[i]))
  u,v=np.array(sorted(rows)).T
  l,r=np.array(sorted(cols)).T
  cost=A[l[:,None],u]*B[r[:,None],v]
  sol=linprog(np.ones(len(l)),A_ub=-cost.T,b_ub=-Z[u,v],bounds=(0,None),method='highs',
        options=dict(primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9))
  assert sol.success
  keep=sol.x>1e-12
  M=(A[l[keep]].T*sol.x[keep])@B[r[keep]]
  ub=(Z/M).max()*sol.fun
  if ub<=1:
   return [(int(i),int(j),float(w)) for i,j,w in zip(l,r,sol.x) if w>0],ub
  y=-sol.ineqlin.marginals
  positive=y>1e-10
  W=(A[:,u[positive]]*y[positive])@B[:,v[positive]].T
  lb=sol.fun/W.max()
  if lb>=1:return [],lb
  i=W.argmax(0)
  for j in np.argsort(W.max(0))[::-1][:10]:
   if W[i[j],j]>1+1e-9:cols.add((i[j],j))
  j=W.argmax(1)
  for i in np.argsort(W.max(1))[::-1][:10]:
   if W[i,j[i]]>1+1e-9:cols.add((i,j[i]))
 return [],ub
def sparse(w):
 return [[i,math.ceil(v*E*.99999799/w.sum())] for i,v in enumerate(w) if v>1e-13]
def solve(A,B,Z):
 z=Z*1.000008
 s=pure(A,B,z)
 if s is not None:
  return [[[int(i),9999980000]] for i in s],0,0
 k,lb,ub,a,b=ranklp(A,B,z)
 actual=(z/((a@A)[:,None]*(b@B))).max()*a.sum()*b.sum()
 if actual<=1:return [sparse(a),sparse(b)],1,actual
 ans,score=cover(A,B,z,a,b)
 if not ans:return [],3,score
 total=sum(w for i,j,w in ans)
 return [[[i,j,math.ceil(w*E*.99999698/total)] for i,j,w in ans]],2,score
if __name__=='__main__':
 import sys
 ident=int(sys.argv[1])
 items=list(it.chain(it.product(T,F),it.combinations_with_replacement(T,2)))
 file=Path('mixed_'+str(ident)+'.jsonl')
 done=set()
 if file.exists():
  done={json.loads(x)[0] for x in file.read_text().splitlines()}
 with file.open('a') as output:
  for k,(f,g) in enumerate(items):
   if k%3!=ident or k in done:continue
   cols=combine(f,g)
   A=D[f[0]];B=D[g[0]]
   rows=[];flags=[0,0,0,0]
   for i,x in enumerate(U):
    z=compute(cols,x)
    wit,step,score=solve(A,B,z)
    flags[step]+=1
    rows.append(wit)
    if step==3:print("fail",k,f,g,i,score,flush=True)
   print(k,f,g,flags,flush=True)
   print(json.dumps([k,rows],separators=(',',':')),file=output,flush=True)

