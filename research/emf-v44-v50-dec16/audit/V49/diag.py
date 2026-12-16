import math, numpy as np
from collections import defaultdict
def need(x,m):
 if not x:raise ValueError(m)
def derivative(L,Y,t):
 terms=[]
 for l,y in zip(L,Y):
  v=[t*x for x in l];s=max(v);a=[math.exp(x-s) for x in v]
  terms.append(math.fsum(q*x for q,x in zip(a,l))/math.fsum(a)-l[y])
 return math.fsum(terms)/len(terms)
def audit(U,A,L,H,J,Y):
 need(U.shape==(18,24) and A.shape==(18,2,24) and L.shape==(18,3),'published shapes')
 need(all(x.dtype==np.float32 and np.isfinite(x).all() for x in (U,A,L)) and np.all(L[:,2]==0),'actual dtype/logits')
 eps=np.finfo(np.float32).eps
 need(np.all(A>=0) and np.max(np.abs(A.astype(float).sum(-1)-1))<=8*eps,'pool convex weights')
 lhat=(A.astype(float)*U[:,None,:].astype(float)).sum(-1)
 err=np.abs(lhat-L[:,:2])
 bound=26*eps*np.sum(np.abs(A.astype(float)*U[:,None,:].astype(float)),axis=-1)
 need(np.all(err<=bound),'actual pooling reconstruction mismatch')
 by=defaultdict(dict)
 for i,(h,j,y) in enumerate(zip(H,J,Y)):
  h=tuple(h)
  need(len(h)==2 and h[0]!=h[1] and (h.index(j) if j in h else 2)==y and y not in by[h],'truth relation')
  by[h][y]=i
 need(len(by)==6 and all(g.keys()=={0,1,2} for g in by.values()),'full root crossed roster')
 groups=[]
 for g in by.values():
  p,q,n=(g[s] for s in range(3))
  need(A[p].tobytes()==A[q].tobytes()==A[n].tobytes(),'late dependent pooling')
  du=U[p].astype(float)-U[q].astype(float)
  da=A[p,0].astype(float)-A[p,1].astype(float)
  tv=float(np.abs(da).sum()/2);ran=float(np.ptp(du));D=float(da@du)
  # The observed float32 weights may sum to slightly different values.
  # Subtract the midpoint so identity gives the exact finite-weight residual.
  mid=float((max(du)+min(du))/2);res=float(da.sum())*mid
  need(abs(D-res)<=tv*ran+1e-14,'TV range inequality')
  groups.append(dict(B_P=float(np.max(U[p].astype(float)-U[n].astype(float))),
                     B_Q=float(np.max(U[q].astype(float)-U[n].astype(float))),
                     D=D,TV=tv,range_b=ran,TV_range=tv*ran,observed_mass_roundoff=res,
                     ranks=[float(L[p,0])-float(L[p,1]),float(L[q,1])-float(L[q,0])]))
 L=[[float(v) for v in r] for r in L];Y=list(map(int,Y))
 m=min(r[y]-max(v for k,v in enumerate(r) if k!=y) for r,y in zip(L,Y))
 ce0=derivative(L,Y,0);ce1=derivative(L,Y,1)
 bounds=(min(r[y] for r,y in zip(L,Y) if y!=2),max(max(r[:2]) for r,y in zip(L,Y) if y==2))
 return dict(groups=groups,pooling_max_abs_error=float(err.max()),T_min=bounds[0],F_max=bounds[1],
  common_threshold_exists=all(min(g['ranks'])>0 for g in groups) and bounds[1]<bounds[0],
  mstar=m,g_CE_0_right=ce0,g_total_0_right=ce0-.5*m,
  g_CE_1=ce1,g_total_1_left=ce1-(.5*m if m<=1 else 0),g_total_1_right=ce1-(.5*m if m<1 else 0))
