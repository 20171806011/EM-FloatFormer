import sys
sys.path.append('../audit')
sys.path.append("../.numlib")
import profiles
from itertools import product
import numpy as np
from scipy.special import expit,softmax
from scipy.optimize import nnls
glob=[0.03055812210767176,0.29258407230335415,0.0,0.8730770174578104,1.5613073645350162,1.7962711629129073,0.0]
spec={}
np.set_printoptions(precision=6,suppress=True)
A,B,k,l,P,R,gamma=glob
rho=1-A-B
J=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
def support(key):
 if key not in spec:spec[key]=profiles.solve_profile(key,glob,tol=1.e-10)
 f=spec[key]
 a=f.primal()
 mu=a.sum(2)
 idx=np.where(mu>1e-9)
 Z=a[idx]/mu[idx][:,None]
 x=idx[1];g=np.array(f.pairs)[idx[0],idx[1]]
 return x,g,mu[idx],Z
def allf(n):
 L=[(0,)*n,(1,)*n]+[tuple((j>>i&1)^s for j in range(n)) for i in range(n.bit_length()-1)for s in (0,1)]
 return sorted({tuple((a if y else b)[j]for j,y in enumerate(c))for a,b,c in product(L,repeat=3)})
def tests(key):
 x,g,mu,Z=support(key)
 f=spec[key]; n=f.n;m=f.m
 Y=np.arange(n)
 out=[]
 for T in range(n):
  prev=[i for i in range(m)if not(T>>i&1)]
  valsT=list(range(m)) 
  keep=[i for i in range(m)if T>>i&1]
  W=Y&(~T)
  B=np.array([(Y>>i&1)^s for i in prev for s in (0,1)]+[0*Y,0*Y+1])
  M=np.exp(P*f.pc[Y&T]+R*f.pc[(g[:,None]^Y)&T]+J*len(keep))
  for substs in product(range(len(B)),repeat=len(keep)):
    target=sum(B[a]<<j for a,j in zip(substs,keep))
    hit=(Y&T)==target
    s=Z@hit
    msk=(Z*hit)/np.maximum(1.e-12,s[:,None])
    v1=np.exp(msk@np.log(M).T).diagonal()*s**(1+rho)
    diff=np.zeros(len(x))
    for i in prev:
      p=(msk@(Y>>i&1))
      q=np.where(g>>i&1,1-p,p)
      diff+=R*(q-np.minimum(p,1-p))
    subV=sum((Y>>v&1)<<i for i,v in enumerate(prev))+0*Y
    for F in allf(1<<len(prev)):
      X=np.array(F)[subV]
      gain=np.sum(l*msk*(f.err[x]-(x[:,None]^X[None,:])),axis=1)
      s1=(mu*v1)@np.exp(diff+gain);s0=(mu*v1)@np.exp(gain)
      out.append((s1,s0,T,substs,F))
 return out
if __name__=="__main__":
 for key in ['P','AND','andnot','mux00','mux01']:
  z=tests(key);zz=sorted(z,reverse=True)
  print(key,len(z),len([a for a in z if a[0]>1.005]))
  print(*[(round(float(a),7),round(float(b),7),w,s,h) for a,b,w,s,h in zz[:15]],sep='\n')

