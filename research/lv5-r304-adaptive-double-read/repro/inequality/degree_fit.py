import numpy as np,itertools as it
q,r=.452635694307432,.283617917258345
p=1+q*q+2*q*r*r
h=p**.5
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
 return np.einsum('ij,xgjk->ixgk',Z,mat[f]).reshape(-1,2,2)
def merge(As):
 B=np.ones((1,1,2))
 for A in As:B=(B[:,None,:,None]*A[None,:,None,:]).reshape(len(A)*len(B),A.shape[1]*B.shape[1],2)
 return (B*[1/h,q/h]@C).max(1)
tt=np.array([.075,.13,.17,.18,.26,.335,.34,.39,.47,.5,.55,.59,.595,.66,.74,.85,.925])
V=np.stack([1-tt,tt],1)
U0=(V@end).max(1)
def val(y,f):
 z=y.sum(-1)
 return z*np.interp(y[...,1]/z,tt,f)
def stars(d=4):
 return {fs:merge([branch(f) for f in fs]) for k in range(d) for fs in it.combinations_with_replacement([1,2],k)}
def O(d):
 X={}
 for f in F:
  b=branch(f,V)
  for k,leaf in stars(d-1).items():
   kraw=leaf@CI/[1/h,q/h]
   xi=merge([b,kraw[:,None,:]]).reshape(len(V),2*len(leaf),2)
   X[f,k]=xi
 return X

from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
def dominated(A,b,slack=1e-8):
 if not len(A):return False
 A=np.array(A)
 if (A>b).all(1).any():return True
 X=linprog(np.ones(len(A)),-A.T,-b,options=dict(threads=1,dual_feasibility_tolerance=1e-9,primal_feasibility_tolerance=1e-9))
 return X.success and X.fun<1+slack
def prune(A):
 A=sorted(A,key=lambda t:-t.sum())
 V=[]
 for a in A:
  if not dominated(V,a):V.append(a)
 for i in range(len(V)-1,-1,-1):
  if dominated(V[:i]+V[i+1:],V[i]):del V[i]
 return np.array(V)
def pull(d,U=None,eps=1e-5):
 if U is None:U=np.array([U0])
 X=O(d)
 leaves=stars(d)
 for i in range(8):
  Z=prune(list(U)+[(1+eps)*val(x,u).sum(1) for x in X.values() for u in U])
  worst=max((val(t,z).sum(),k) for k,t in leaves.items() for z in Z)
  if len(Z)==len(U) and np.allclose(np.sort(U[:,0]),np.sort(Z[:,0])):break
  print("pull",i,len(Z),worst,flush=True)
  if worst[0]>1.000001:break
  U=Z
 return U

from functools import lru_cache
def starprobes(d):
 Y=[]
 for key in stars(d):
  z=stars(d)[key]
  m=z.sum(1);t=z[:,1]/m
  idx=np.searchsorted(tt,t)
  a=m*(t-tt[idx-1])/(tt[idx]-tt[idx-1])
  Y.append(np.bincount(idx,weights=a,minlength=len(tt))+np.bincount(idx-1,weights=m-a,minlength=len(tt)))
 return np.stack(Y,axis=0)
@lru_cache(maxsize=None)
def powers(fs,ls=()):
 n=len(tt);k=len(fs)
 M=np.ones((1,1,1,2))
 for f in fs:
  A=branch(f,V).reshape(n,2,2,2)
  M=(M[:,None,:,None,:,None,:]*A[None,:,None,:,None,:,:]).reshape(-1,M.shape[1]*2,M.shape[2]*2,2)
 for z in ls:
  A=branch(z)
  M=(M[:,:,None,:,:]*A[None,None,:,:,:]).reshape(-1,M.shape[1]*2,M.shape[2],2)
 U=(M*[1/h,q/h]@C).max(2)
 m=U.sum(-1);z=U[:,:,1]/m
 assert tt[0]<=z.min() and tt[-1]>=z.max()
 j=np.searchsorted(tt,z)
 a=m*(z-tt[j-1])/(tt[j]-tt[j-1])
 im=np.arange(len(U))[:,None]*n
 H=np.bincount((im+j).ravel(),weights=a.ravel(),minlength=n*len(U))+np.bincount((im+j-1).ravel(),weights=(m-a).ravel(),minlength=n*len(U))
 return H.reshape(-1,n)
def prod(x):
 b=x[0]
 for u in x[1:]:b=np.multiply.outer(b,u)
 return b
def plus(x):
 b=x[0]
 for u in x[1:]:b=np.add.outer(b,u)
 return b
def blend(L,z,tol=-1e-6):
 # modified cutting-plane rank 1
 n=len(tt); l=len(L); k=z.ndim;best=L.max(0)
 z=np.log(z)
 a=z-plus([best]*k)
 if a.max()>1e-7:return a.max(),None,0
 j=a.argmax()
 A=[];B=[]
 for i in range(60):
  p=np.unravel_index(j,z.shape)
  A.append(np.r_[-np.concatenate([L[:,h] for h in p]),-1])
  B.append(-z[p])
  res=linprog(np.r_[np.zeros(k*l),1],np.array(A),np.array(B),np.c_[np.kron(np.eye(k),np.ones((1,l))),np.zeros(k)],np.ones(k),bounds=[(0,None)]*(k*l)+[(None,None)],options={'threads':1,'primal_feasibility_tolerance':3e-9,'dual_feasibility_tolerance':3e-9})
  if res.fun>1e-7:return res.fun,None,i+1
  X=res.x[:-1].reshape(k,l)
  b=z-plus(X@L)
  j=b.argmax()
  if b.ravel()[j]<tol or b.ravel()[j]<=res.fun+1e-7:return b.ravel()[j],X,i+1
 raise ValueError('too many cuts')
def tests(d,U,k=None):
 L=np.log(U);n=len(tt)
 named=[];gaps=[];its=[]
 if k is None:k=d-1
 for fs in it.combinations_with_replacement(F,k):
  for ls in stars(d-k):
   W=(powers(fs,ls)@U.T).T
   A=W/prod([U0]*k).ravel()
   for i in np.where(A.max(1)>1-1e-7)[0]:
    z=W[i].reshape((n,)*k)
    gap,X,steps=blend(L,z)
    named.append((gap,fs,ls,i))
    its.append(steps)
    if gap>-1e-7:gaps.append((gap,fs,ls,i))
 print("test",d,k,"solved",len(named),"steps",sum(its),"bad",len(gaps),"families",len({x[1] for x in gaps}),sorted(gaps,reverse=True)[:5],flush=True)
 return sorted(gaps,reverse=True)


def terminal():
 raw=V@CI
 A=[U0]
 for f in [1,2]:
  W=branch(f)
  B=raw[:,None,:]*W[:,0,:][None,:,:]
  A.append((B@np.array([[1,r],[r,1]])).max(-1).sum(-1))
 return np.array(A)
def probes(d):
 n=len(tt)
 L=starprobes(d)
 P=np.vstack([v@powers((f,),ell) for f in F for ell in stars(d-1) for v in L])
 Q=np.vstack([p@powers((f,),()) for f in [1,2,4,8] for p in P])
 R=np.vstack([np.kron(v,u)@powers((f,g),()) for v in L[:3] for u in L[:3] for f in [1,2,4,8] for g in [1,2,4,8]])
 return np.vstack([L[:3],P[:0],R[:0]]) if False else prune(np.vstack([L,P,R]))

def pair(z,H,U,cheap=False):
 # z:n*n
 def eval(Z):
  A=np.vstack([U,Z.T])
  A=A/(A@H.T).max(1)[:,None]
  B=(Z[None,:,:]/A[:,:,None]).max(1)
  score=(B@H.T).max(1)
  i=score.argmin()
  return score[i],A[i],B[i]
 f,a,b=eval(z)
 g,c,d=eval(z.T)
 if f<g:return f,np.array([a,b/f])*f**.5
 return g,np.array([d/g,c])*g**.5
def triple(z,H,U):
 best=np.inf
 m=len(U);n=len(tt)
 left=list(range(m))
 for k in range(3):
  Z=np.rollaxis(z,k,0)
  A=np.vstack([U,Z.reshape(n,-1).T])
  A=A/(A@H.T).max(1)[:,None]
  # pre-screen all candidates by testing their peak values at observed leaf coordinates
  B=(Z[None,:,:,:]/A[:,:,None,None]).max(1)
  weights=(H[:15]@B@H[:15].T).max((1,2))
  ii=np.r_[np.arange(m),m+np.argsort(weights[m:])[:10]]
  B=B[ii]
  A=A[ii]
  for W in [B,B.transpose((0,2,1))]:
   Y=np.concatenate([np.tile(U[None,:,:],(len(ii),1,1)),W.transpose((0,2,1))],1)
   a=(Y@H.T).max(-1)
   Z2=(W[:,None,:,:]/Y[:,:,:,None]).max(2)
   b=(Z2@H.T).max(-1)
   sc=a*b
   i,j=np.unravel_index(sc.argmin(),sc.shape)
   if sc[i,j]<best:
    best=sc[i,j]
    p=Y[i,j]/a[i,j];v=Z2[i,j]/b[i,j]
    arr=[p,v] if W is B else [v,p]
    arr.insert(k,A[i]);u=np.array(arr)*best**(1/3)
  if best<.998:break
 return best,u
def scan(d,k,U,H,maxnew=100,eps=1e-5):
 L=np.log(U);n=len(tt)
 bad=[];good=[];new=[];count=0;fast=0;hits=0
 for fs in it.combinations_with_replacement(F,k):
  for ls in stars(d-k):
   W=(powers(fs,ls)@U.T).T
   A=W/prod([U0]*k).ravel()
   for i in np.where(A.max(1)>1-1e-6)[0]:
    z=W[i].reshape((n,)*k);count+=1
    if (z<=prod([U.max(0)]*k)).all():
     gap,X,steps=blend(L,z)
     if gap<-1.e-7:fast+=1;continue
    score,x=(pair if k==2 else triple)(z,H,U)
    assert (z/prod(x)).max()<1+1e-7
    if score<1-k*eps*8:
     new.extend([v*(1+eps) for v in x]);good.append((score,fs,ls,i))
    else:bad.append((score,fs,ls,i))
    if len(new)>maxnew:break
   if len(new)>maxnew:break
  if len(new)>maxnew:break
 print("scan",d,k,count,"fast",fast,"new",len(good),"bad",len(bad),sorted(bad or good,reverse=True)[:4],flush=True)
 return new,bad
def improve(d,U=None):
 H=probes(d)
 if U is None:U=terminal()
 U=pull(d,U)
 print('start',len(U),'probe',len(H),'cap',np.max(H@U.T),flush=True)
 for j in range(14):
  k=2
  while k<d:
   more,bad=scan(d,k,U,H)
   if more:
    Z=prune(list(U)+more)
    print('prune',len(U),'to',len(Z),'cap',np.max(H@Z.T),flush=True)
    U=pull(d,Z);break
   k+=1
  if k==d:break
 return U

if __name__=='__main__':
 U=improve(4)
 print(U.tolist())

