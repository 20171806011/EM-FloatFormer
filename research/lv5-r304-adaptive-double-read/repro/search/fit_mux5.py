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
 # Fast pure atom test before LP
 av=np.max(U,axis=0); bv=np.max(V,axis=0)
 ids=np.argsort((Z/(av[:,None]*bv)).ravel())[::-1]
 ii,jj=np.unravel_index(ids,Z.shape)
 l,r=np.where(U[:,None,ii[0]]*V[None,:,jj[0]]>=Z[ii[0],jj[0]]*1.000006)
 for a,b in zip(ii[1:50],jj[1:50]):
  keep=U[l,a]*V[r,b]>=Z[a,b]*1.000006
  l=l[keep];r=r[keep]
  if len(l)==0:break
 if len(l):
  ok=(U[l,:,None]*V[r,None,:]>=Z*1.000006).all((1,2))
  if np.any(ok):return .999994
 pairs=[]
 i,j=ii[0],jj[0]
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
 return np.max(Lguard@y)
leaves=[merge([branch(f) for f in fs]) for k in (0,1,2) for fs in it.product([1,2],repeat=k)]

LE=np.eye(len(V))
L0=np.array([[val(d,y).sum() for y in LE] for d in leaves])
L1=np.vstack([L0@np.stack([val(update(V,f,k),y).sum(1) for y in LE],1) for f,k in it.product(F,U)])
L2=np.vstack([np.einsum('ai,bj,ijk->abk',L0,L0,np.stack([val(mergeop(f,g,V),y).sum((2,3)) for y in LE],2)).reshape(-1,len(V)) for f,g in it.combinations_with_replacement(F,2)])
Lguard=np.vstack((L0,L1,L2))
print('guards',Lguard.shape,flush=True)
def fit(Z,U):
 # candidate A(y) = max or convex combination of Z columns
 W0=np.array([z/ok(z) for z in Z.T])
 A=np.vstack((U,W0))
 # optimize over first-part normalized potentials through linear programming
 # Rather than LP use candidate anchors, may add more if needed.
 B=(Z[None,:,:]/A[:,:,None]).max(1)
 X=(Lguard@B.T).max(0)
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
   if score<1-5e-6:continue
   z,a,b=sym(Z,U)
   out.append((z,score,f,g,i))
   if z<1-2*eps:
    vals.extend([a*(1+eps),b*(1+eps)])
    names.extend([(f,g,i,'a'),(f,g,i,'b')])
 print('over',len(out),'feasible',sum(v[0]<1-2*eps for v in out),'top',sorted(out,reverse=True)[:5],flush=True)
 return prune(vals,names)

import ast
Y=np.array(ast.literal_eval(open('forest_fit.out').read().split('VALUES ')[1]))
def rootA(f):
 B=branch(f)[:,0,:]
 return ((V@CI)[:,None,:]*B@np.array([[1,r],[r,1]])).max(2).sum(1)
def d1(v):
 sol=linprog(np.ones(len(Y)),A_ub=-Y.T,b_ub=-v,bounds=(0,None),method='highs')
 return sol.fun,sol.x

Y=np.vstack((Y,rootA(2),rootA(1)))

def tern(j,s,t,x,g1,g2):
 def R(u,v,y):
  z=[y,u,v] if j==0 else [u,y,v] if j==1 else [u,v,y]
  f=(z[1]^s) if z[0]==0 else (z[2]^t)
  return q**x*r**((x^f)+(u^g1)+(v^g2))/h
 A=np.stack([CI@np.array([[R(u,v,y) for v in (0,1)] for u in (0,1)])@CI for y in [0,1]],2)
 return A
def f3(j,s,t):
 A=np.array([[tern(j,s,t,x,g1,g2) for g1,g2 in it.product(range(2),repeat=2)] for x in range(2)])
 return A

def muxop(j,s,t):
 A=f3(j,s,t)
 cols=A*[1/h,q/h]@C
 x=np.einsum('ai,bj,xgijk->abxgk',V,V,cols).max(3)
 return x
print(tt,V.shape,Y.shape)


def rankfit(Z):
 n=Z.shape[0]
 L=np.vstack((np.c_[Lguard,np.zeros_like(Lguard)],np.c_[np.zeros_like(Lguard),Lguard]))
 A=np.c_[L,-np.ones(len(L))]
 delta=np.diff(np.eye(n),axis=0)/np.diff(tt)[:,None]
 S=np.concatenate((-np.diff(delta,axis=0),delta[[0,-1]]*np.array([[-1],[1]])),axis=0)
 R=np.r_[np.zeros(n-2),.95,.95]
 B=np.r_[np.zeros(len(A)),R,R]
 A=np.vstack((A,np.c_[S,np.zeros_like(S),np.zeros(n)],np.c_[np.zeros_like(S),S,np.zeros(n)]))
 J=np.r_[np.zeros(2*n),1.]
 for k in range(25):
  sol=linprog(J,A_ub=A,b_ub=B,bounds=(.25,2),method='highs',options=dict(primal_feasibility_tolerance=1e-9))
  assert sol.success
  a,b=sol.x[:n],sol.x[n:2*n]
  error=Z/(a[:,None]*b)
  if error.max()<1.0000001 or k==24:
   t=max(ok(a),ok(b))
   score=error.max()*t*t
   return score,a*error.max()**.5,b*error.max()**.5
  i,j=np.where(error>1.00000001)
  W=np.zeros((len(i),2*n+1))
  W[np.arange(len(i)),i]=-Z[i,j]/a[i]**2
  W[np.arange(len(i)),n+j]=-1
  A=np.vstack((A,W))
  B=np.r_[B,-2*Z[i,j]/a[i]]

def augmux(Y,N):
 U=np.array(Y);fails=[];vals=list(Y);names=list(N)
 for j,s,t,v in it.product(range(3),range(2),range(2),[None,1,2]):
  if v is None: X=muxop(j,s,t)
  else:
   A=f3(j,s,t)
   cols=A[:,None,:,:,:,:]*branch(v)[None,:,None,None,:,:]*[1/h,q/h]@C
   X=np.einsum('ai,bj,xygijk->abxygk',V,V,cols).max(4).reshape(len(V),len(V),4,2)
  for i,y in enumerate(Y):
   Z=val(X,y).sum(2)
   if np.all(Z<=np.outer(Y[0],Y[0])-1e-8):continue
   score=dual(U,U,Z)
   if score<1-5e-6:continue
   z,a,b=sym(Z,U)
   if z>=1-2*eps and len(Y)>22:
    z,a,b=rankfit(Z)
    print('rankfit',j,s,t,i,z,flush=True)
   fails.append((float(z),score,j,s,t,i))
   if z<1-2*eps:
    vals.extend([a*(1+eps),b*(1+eps)])
    names.extend([('mux',j,s,t,v,i,'a'),('mux',j,s,t,v,i,'b')])
 print('mux',len(fails),'bad',sum(v[0]>=1-2*eps for v in fails),'top',sorted(fails,reverse=True)[:3],flush=True)
 return prune(vals,names)
def close(Y,N):
 for j in range(8):
  for k in range(15):
   H,P=pull(Y,N)
   print('one',j,k,len(H),'maxleaf',look(H),flush=True)
   if len(H)>100 or look(H)>1+1e-8:return Y,N
   if all(x in N for x in P):break
   Y,N=H,P
  H,P=augmux(Y,N)
  print('mux',len(H),'maxleaf',look(H),flush=True)
  if all(x in N for x in P):
   H,P=joint(Y,N)
   print('joint',len(H),'maxleaf',look(H),flush=True)
   if all(x in N for x in P):break
  Y,N=H,P
 return Y,N
Y=np.array(ast.literal_eval(open('mux_fit3.out').read().split('VALUES ')[1])) if False else Y
Y,N=close(list(Y),list(range(len(Y))))
print('final',N,flush=True)
print('VALUES',np.array(Y).tolist(),flush=True)
