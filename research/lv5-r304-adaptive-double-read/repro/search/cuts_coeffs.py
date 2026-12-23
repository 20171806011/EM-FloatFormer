#!/usr/bin/env python3
"""Optional candidate generation. Run once with NumPy and SciPy.
The code in cuts.py checks the integer output without an optimizer.
"""
import cuts as c
from itertools import product
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import kron,eye,csr_matrix,vstack,hstack
V=np.array(c.c.V)/c.L
U=np.array(c.U)/c.E
n,m=len(V),len(U)
A=np.einsum('ia,jb->ijab',U,U).reshape(m*m,n*n)

R0=np.einsum('ia,jb->abij',V,V).reshape(4,-1)
def fastsplit(Z,target=.99999):
 sz=len(Z)
 A0=-kron(eye(sz),csr_matrix(R0))
 b0=-np.array(Z).ravel()
 inds=[0]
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

def tryword(f):
    den,rows=c.area(f)
    Z=np.array([[a/den for a in row] for row in rows])
    upper,_,W=fastsplit(Z,target=.99996)
    if upper>.99996:return None
    need=Z/(W@R0.T)
    mul=1.0000001*need.max()
    wit=[[[int(t//n),int(t%n),int(np.ceil(x*mul*c.E))]
          for t,x in enumerate(w) if x>0] for w in W]
    c.check(f,wit)
    return wit
if __name__=="__main__":
    data=[]
    good=set()
    for k in range(1,4):
        for f in product(c.c.F,repeat=k):
            if c.contained(f,good):continue
            witness=tryword(f)
            if witness:
                good.add(f)
                data.append([f,witness])
    assert all(c.contained(f,good) for f in product(c.c.F,repeat=3))
    (c.directory/"cuts_new.json").write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(len(good),"valid witnesses in cuts_new.json")

