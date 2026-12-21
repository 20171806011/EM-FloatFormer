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
def coverguard(A,B,Z,a,b):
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
   return None
  y=-sol.ineqlin.marginals
  positive=y>1e-10
  W=(A[:,u[positive]]*y[positive])@B[:,v[positive]].T
  lb=sol.fun/W.max()
  if lb>=1: return u,v,y/W.max(),lb
  i=W.argmax(0)
  for j in np.argsort(W.max(0))[::-1][:10]:
   if W[i[j],j]>1+1e-9:cols.add((i[j],j))
  j=W.argmax(1)
  for i in np.argsort(W.max(1))[::-1][:10]:
   if W[i,j[i]]>1+1e-9:cols.add((i,j[i]))
 return None

def sep2(A,target):
 H=A.max(0)
 sel=[(target/H).argmax()]
 for _ in range(60):
  sol=linprog(np.ones(len(A)),A_ub=-A[:,sel].T,b_ub=-target[sel],bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  assert sol.success
  if sol.fun>1:
   y=-sol.ineqlin.marginals
   return sel,y/(A[:,sel]@y).max(),sol.fun
  r=target/(sol.x@A)
  if r.max()*sol.fun<1:return None
  sel.append(r.argmax())
 return None
@lru_cache(None)
def tab(fs):return table(fs)
def cuts(V,ids,localonly=False):
 M=len(V)
 H=np.einsum('ai,bj->abij',V,V).reshape(M*M,-1)
 A=[None,V,H]
 L=[]
 relevant=[((1,2),(1,4)),((2,172),),((1,4),(1,4)),((1,2),(1,2)),((2,202),)]
 for fs in relevant:
  t=tab(fs)
  for i in ids:
   sol=sep2(H,t@V[i]*1.000014)
   if sol is None:continue
   s,y,lb=sol
   row=y@t[s]
   print('sep2',fs,i,lb,flush=True)
   L.append(row)
 if localonly:return L
 for k in [188,81,82,166]:
  f,g=items[k]
  B=A[g[0]]
  for i in ids:
   z=compute(cols(k),V[i])*1.000014
   if pure(H,B,z) is not None:continue
   _,_,_,a,b=ranklp(H,B,z)
   actual=(z/((a@H)[:,None]*(b@B))).max()*a.sum()*b.sum()
   if actual<1:continue
   sol=coverguard(H,B,z,a,b)
   if sol is None:continue
   s,t,y,lb=sol
   row=np.array([compute(cols(k),x)[s,t]@y for x in np.eye(n)])
   print('sep4',k,i,lb,flush=True)
   L.append(row)
 return L
def iterate(L=guard,withaux=False):
 for step in range(10):
  P=new(188,21,L)
  Q=new(81,9,L)
  V=np.vstack((U,P,Q))
  print('guard maxima', (L@V[m:].T).max(0),flush=True)
  if (L@V[m:].T).max()>1.00001: break
  print('try',step,'ROWS',V[m:].tolist(),flush=True)
  add=cuts(U if False else V,range(m,len(V)))
  if not add:
   print('SUCCESS',flush=True)
   test(V)
   return V
  L=np.vstack((L,add))
 return V
if __name__=="__main__":iterate()

