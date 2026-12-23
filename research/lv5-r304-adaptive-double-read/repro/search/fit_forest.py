import numpy as np,itertools as it
q=.452635694307432;r=.283617917258345;p=1+q*q+2*q*r*r; h=p**.5
c=.0804
C=np.array([[1,c],[c,1]]); CI=np.linalg.inv(C)
F=[1,2,4,6,7,8,9,11,13,14]
end=CI@np.array([[1,r],[r,1]])
mat=np.zeros((16,2,2,2,2))
for f,x,g,u,v in it.product(range(16),*[range(2)]*4):mat[f,x,g,u,v]=q**x*r**((x^(f>>(2*u+v)&1))+(u^g))/h
mat=CI@mat
def branch(f,Z=None):
 if Z is None:
  return np.array([[[q**x*r**(x^(f>>v&1))/h for v in (0,1)]] for x in (0,1)])
 z=np.einsum('ij,xgjk->ixgk',Z,mat[f])
 return z.reshape(-1,2,2)
def merge(As):
 B=np.ones((1,1,2))
 for A in As:B=(B[:,None,:,None]*A[None,:,None,:]).reshape(len(A)*len(B),A.shape[1]*B.shape[1],2)
 return (B*[1/h,q/h]@C).max(1)
def cost(Z):
 return (Z@end).max(1).sum()

from scipy.optimize import linprog
U=[None,1,2]
def update(X,f,k):
 # branch input X[ray,:]
 z=np.einsum('li,xgij->lxgj',X,mat[f])
 if k is not None:
  z=(z[:,:,None,:,:]*branch(k)[None,None,:,:,:]).reshape(len(X),4,2,2)
 return (z*[1/h,q/h]@C).max(2)
def prune(allrows,names):
 V=np.array(allrows)
 order=np.argsort(-V.sum(1))
 selected=[]
 def pass_lp(A,b):
  if not len(A):return False
  if np.any((A>=b-1e-10).all(1)):return True
  sol=linprog(np.ones(len(A)),A_ub=-A.T,b_ub=-b,bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  return sol.success and sol.fun<1+1e-8
 for i in order:
  if not pass_lp(V[selected],V[i]): selected.append(i)
 for i in selected[:]:
  if pass_lp(V[[j for j in selected if j!=i]],V[i]): selected.remove(i)
 return [allrows[i] for i in selected],[names[i] for i in selected]
tt=np.sort(np.unique(np.r_[np.linspace(.1,.8,15),.17,.18,.335,.34,.4,.59,.595,.66,.75]))
V=np.stack([1-tt,tt],1)
U0=(V@end).max(1)
er=merge([])
def val(y,f):
 z=y.sum(-1)
 return z*np.interp(y[...,1]/z,tt,f)
def look(Y):
 return max(val(merge([branch(f) for f in fs]),v).sum() for k in (0,1,2) for fs in it.product([1,2],repeat=k) for v in Y)
def step(Y,N):
 vals=Y[:];names=N[:]
 for f,k in it.product(F,U):
  z=update(V,f,k)
  for i,v in enumerate(Y):
   vals.append(val(z,v).sum(1));names.append((f,k,N[i]))
 return prune(vals,names)

def dual(U,V,Z):
 pairs=[]
 i,j=np.unravel_index((Z/(np.max(U,0)[:,None]*np.max(V,0)[None,:])).argmax(),Z.shape)
 for k in range(100):
  pairs.append((i,j))
  ii,jj=zip(*pairs)
  A=(U[:,None,ii]*V[None,:,jj]).reshape(len(U)*len(V),-1).T
  sol=linprog(np.ones(len(U)*len(V)),A_ub=-A,b_ub=-Z[ii,jj],bounds=(0,None),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  assert sol.success
  x=sol.x.reshape(len(U),len(V))
  bound=U.T@x@V
  i,j=np.unravel_index((Z/bound).argmax(),Z.shape)
  if Z[i,j]<bound[i,j]+2e-9 or sol.fun>1.001:return sol.fun
 raise ValueError('iteration')
def mergeop(f,g,V):
 a=np.einsum('li,xgij->lxgj',V,mat[f])
 b=np.einsum('li,xgij->lxgj',V,mat[g])
 X=a[:,None,:,None,:,None,:]*b[None,:,None,:,None,:,:]
 return (X*[1/h,q/h]@C).max((4,5))

def ok(y):
 return max(val(d,y).sum() for d in leaves)
leaves=[merge([branch(f) for f in fs]) for k in (0,1,2) for fs in it.product([1,2],repeat=k)]
def fit(Z,U):
 # candidate A(y) = max or convex combination of Z columns
 W0=np.array([z/ok(z) for z in Z.T])
 A=np.vstack((U,W0))
 # optimize over first-part normalized potentials through linear programming
 # Rather than LP use candidate anchors, may add more if needed.
 B=(Z[None,:,:]/A[:,:,None]).max(1)
 X=np.array([ok(row) for row in B])
 i=X.argmin()
 return X[i],A[i],B[i]
def sym(Z,U):
 f,a,b=fit(Z,U);g,c,d=fit(Z.T,U)
 if f<=g:return f,a*f**.5,b/f**.5
 return g,d/g**.5,c*g**.5
eps=.00001
Y=[U0];N=['root']
def pull(Y,N):
 vals=Y[:];names=N[:]
 for f,k in it.product(F,U):
  z=update(V,f,k)
  for i,v in enumerate(Y):
   vals.append((1+eps)*val(z,v).sum(1));names.append((f,k,N[i]))
 return prune(vals,names)
def joint(Y,N):
 U=np.array(Y);out=[];vals=Y[:];names=N[:]
 for f,g in it.combinations_with_replacement(F,2):
  X=mergeop(f,g,V)
  for i,y in enumerate(Y):
   Z=val(X,y).sum((2,3))
   if np.all(Z<=np.outer(Y[0],Y[0])-1e-8):continue
   score=dual(U,U,Z)
   if score<1-1e-7:continue
   z,a,b=sym(Z,U)
   out.append((z,score,f,g,i))
   if z<1-2*eps:
    vals.extend([a*(1+eps),b*(1+eps)])
    names.extend([(f,g,i,'a'),(f,g,i,'b')])
 print('over',len(out),'feasible',sum(v[0]<1-2*eps for v in out),'top',sorted(out,reverse=True)[:5],flush=True)
 return prune(vals,names)
for j in range(6):
 for k in range(10):
  H,P= pull(Y,N)
  print('one',j,k,len(H),'maxleaf',look(H),flush=True)
  if len(H)>100:break
  if all(x in N for x in P):break
  Y,N=H,P
  if look(H)>1+1e-8:break
 if len(H)>100 or look(H)>1+1e-8:break
 H,P=joint(Y,N)
 print('joint',len(H),'maxleaf',look(H),flush=True)
 if all(x in N for x in P):break
 Y,N=H,P
print('final',N)
print('VALUES',np.array(Y).tolist())
