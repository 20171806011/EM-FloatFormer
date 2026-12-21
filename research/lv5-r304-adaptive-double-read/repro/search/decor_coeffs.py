#!/usr/bin/env python3
"""Optional search for certificates on short segments with unary decorations."""
import numpy as np
import itertools as it
from scipy.optimize import linprog
from scipy.sparse import kron,eye,csr_matrix,vstack,hstack
import json,collections
from pathlib import Path
import forest as c
# Adapt fixed endpoint lifts to an arbitrary unary leaf at each variable.
U=np.array(json.loads(Path("forest.json").read_text())["U"])/c.E
V=np.array(c.V)/c.L
n,m=len(V),len(U)
A=np.einsum('ia,jb->abij',U,U).reshape(n*n,m*m).T.copy()
q,r,h=[a/c.D for a in (c.q,c.r,c.h)]
C=np.array([[1,c.J/c.H],[c.J/c.H,1]])
R=np.array([np.diag([1,r]),np.diag([r,1])])
def K(f,x):
 return np.array([[q**x*r**(x^((f>>(2*i+j))&1))/h for j in range(2)] for i in range(2)])
def fields(u):
 a=np.array([1,q])/h
 if u==0:return [np.diag(a)]
 return [np.diag(a*np.array([q**x*r**(x^((u>>y)&1))/h for y in (0,1)])) for x in (0,1)]
def op(w):
 if len(w)==3:
  l,f,r=w
  return [np.array([a@K(f,x)@b]) for x,a,b in it.product((0,1),fields(l),fields(r))]
 f,u=w[-2:]
 return [(p[:,None]@R@K(f,x)@a).reshape(-1,2,2) for p,x,a in it.product(op(w[:-2]),(0,1),fields(u))]
def opening(w):
 return [(C@z@C).max(0) for z in op(w)]

R0=np.einsum('ia,jb->abij',V,V).reshape(4,-1)
def fastsplit(Z,target=.99999):
 sz=len(Z)
 A0=-kron(eye(sz),csr_matrix(R0))
 b0=-np.array(Z).ravel()
 inds=[33*m+33]
 for _ in range(60):
  B=csr_matrix(np.tile(A[inds],(1,sz)))
  T=vstack([A0,B])
  T=hstack([T,np.r_[np.zeros(4*sz),-np.ones(len(inds))][:,None]],format='csr')
  g=linprog(np.r_[np.zeros(sz*n*n),1.],A_ub=T,b_ub=np.r_[b0,np.zeros(len(inds))],bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-8))
  assert g.success
  D=g.x[:-1].reshape(sz,-1)
  err=A@D.sum(0)
  if err.max()<=target or err.max()<=g.fun+1e-6 or g.fun>target:
   return err.max(),g.fun,D
  for j in np.argsort(err)[::-1][:6]:
   if err[j]>target and j not in inds:inds.append(j)
 raise AssertionError('iterations')

def reverse(w):
 return tuple(x if j%2==0 else ((x&9)|((x&4)>>1)|((x&2)<<1)) for j,x in enumerate(w[::-1]))
def generate(w):
 Z=np.array(opening(w))
 upper,_,W=fastsplit(Z,target=.99998)
 if upper>.99998:return None
 need=Z.reshape(-1,4)/(W@R0.T)
 mul=1.0000001*need.max()
 wit=[[[int(t//n),int(t%n),int(np.ceil(x*mul*c.E))]
       for t,x in enumerate(w) if x>0] for w in W]
 return wit
if __name__=="__main__":
 data=[]
 branch=list(it.product((0,1,2),c.F,(0,1,2)))
 for k in range(1,5):
  good=set()
  fail=set()
  skipped=0
  for w in branch:
   if w>reverse(w):continue
   if not any(w[::2]):
    if any(tuple(w[1::2])==tuple(t[0]) for t in json.loads(Path("cuts.json").read_text())):good.add(w);good.add(reverse(w));continue
   wit=generate(w)
   if wit:
    good.add(w);good.add(reverse(w));data.append([w,wit])
   else:fail.add(w);fail.add(reverse(w))
  print(k,len(branch),len(good),len(fail),len(data),flush=True)
  print('failed',sorted(fail)[:15],flush=True)
  Path('decor_trial.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
  if not fail:break
  branch=[w+(f,u) for w in sorted(fail) for f,u in it.product(c.F,(0,1,2)) if w[2:]+(f,u) in fail]

