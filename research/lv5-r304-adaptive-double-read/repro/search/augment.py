from mixed_coeffs import *

def table(fs):
 vals=c.array(fs)
 Y=np.zeros((len(vals),n))
 for i,row in enumerate(vals):
  for j,t in row:Y[i,j]=t/c.E
 return Y
L0=np.vstack([table(fs) for fs in c.cases() if not sum(k for k,_ in fs)])
L1=np.vstack([L0@table(fs) for fs in c.cases() if sum(k for k,_ in fs)==1])
L2=np.vstack([np.kron(L0,L0)@table(fs) for fs in c.cases() if sum(k for k,_ in fs)==2])
guard=np.vstack((L0,L1,L2))
# remove irrelevant lex/deep partial actions for rank fit
guard=guard[(guard@U.T).max(1)>.960]
print('guard size',guard.shape,flush=True)
def logfit(Z,L=guard,smooth=True,symmetric=False):
 k=Z.ndim
 d=k*n+1
 W=np.eye(d)
 diag=np.diff(np.eye(n),axis=0)/np.diff(tt)[:,None]
 Sm=np.concatenate((-np.diff(diag,axis=0),diag[[0,-1]]*np.array([[-1],[1]])),axis=0)
 rhs=np.r_[np.zeros(n-2),1.,1.]
 A=[];B=[]
 for j in range(k):
  A.append(np.pad(L,((0,0),(n*j,n*(k-1-j)+1))))
  A[-1][:,-1]=-1
  B.append(np.zeros(len(L)))
  if smooth:
   A.append(np.pad(Sm,((0,0),(n*j,n*(k-1-j)+1))))
   B.append(rhs)
 if symmetric:
  for j in range(k//2):
   S=W[j*n:j*n+n]-W[(j+k//2)*n:(j+k//2+1)*n]
   A.extend([S,-S]);B.extend([np.zeros(n)]*2)
 A=np.vstack(A)
 B=np.concatenate(B)
 u=np.array([U[33]]*k)
 for step in range(60):
  denom=u[0]
  for j in range(1,k):denom=np.multiply.outer(denom,u[j])
  err=Z/denom
  if step and (err.max()<1.0000001 or err.max()*sol.fun**k<.99995 or sol.fun>1.005):
   a=u*err.max()**(1/k)
   return step,err.max()*sol.fun**k,a
  hits=set()
  for j in range(k):
   z=np.moveaxis(err,j,0).reshape(n,-1)
   ids=z.argmax(1)
   for i in range(n):
    if z[i,ids[i]]<1:continue
    idx=list(np.unravel_index(ids[i],(n,)*(k-1)))
    idx.insert(j,i)
    hits.add(tuple(idx))
  if not hits: raise AssertionError('round')
  new=np.zeros((len(hits),d))
  for t,row in enumerate(hits):
   for l,i in enumerate(row):new[t,n*l+i]=-1/u[l,i]
  A=np.vstack((A,new))
  B=np.r_[B,[-k-np.log(err[row]) for row in hits]]
  sol=linprog(W[-1],A_ub=A,b_ub=B,bounds=(.3,1.5),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  assert sol.success
  u=sol.x[:-1].reshape(k,n)
 return step,err.max()*sol.fun**k,u
items=list(it.chain(it.product(T,F),it.combinations_with_replacement(T,2)))

import forest_coeffs as fc
from functools import lru_cache
@lru_cache(None)
def cols(k):
 f,g=items[k]
 return combine(f,g)
def new(k,i,L=guard):
 f,g=items[k]
 Z=compute(cols(k),U[i]).reshape((n,)*(f[0]+g[0]))
 step,val,a=logfit(Z,L,symmetric=(k==188))
 print('new',k,i,step,val,flush=True)
 if k==188:a=a[:2]
 return a*1.00001
def test(V,full=False):
 M=len(V); A=[None,V,np.einsum('ai,bj->abij',V,V).reshape(M*M,-1)]
 for fs in c.cases():
  k=sum(l for l,f in fs)
  t=table(fs)
  for i in range(m,M):
   v=V[i]
   if k==0:h=(t@v).max()
   else:h=sum(a for _,a in fc.dual(A[k],t@v))/c.E
   if h>.999995:print('local fail',fs,i,h,flush=True)
 print('local done',flush=True)
 for k in [188,81,166,82,125,120,85,52]:
  f,g=items[k]
  failures={188:[7,9,13,15,19,20,21,33],81:[7,9],166:[9]}
  for i in failures.get(k,[])+list(range(m,M)):
   z=compute(cols(k),V[i])
   wit,l,sc=solve(A[f[0]],A[g[0]],z)
   if l==3:print('mix fail',k,i,sc,flush=True)
  print('mix done',k,flush=True)
if __name__=="__main__":
 V=np.vstack((U,new(188,21),new(81,9)))
 print('SHAPE',V.shape,flush=True)
 print('ROWS',V[m:].tolist(),flush=True)
 test(V)

