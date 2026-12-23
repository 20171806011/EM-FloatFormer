"""Numerical candidate generator. Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0."""
import os,sys,hashlib
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[var]="1"
import numpy as np
from scipy.optimize import linprog
import multiprocessing as mp
D=10**13
import base64,zlib,json
from itertools import product,permutations
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:raise RuntimeError("assertions required")
S=10**17
ql,qh=map(Q,(".452635694306432",".452635694308432"))
rl,rh=map(Q,(".283617917258245",".283617917258445"))
cl,ch=map(Q,("1.1303531785","1.1303531790"))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
pc=int.bit_count
def bit(z,j):return z>>j&1
def view(z,J):return sum(bit(z,j)<<i for i,j in enumerate(J))
def val(F,y):return sum(bit(f,view(y,J))<<i for i,(f,*J)in enumerate(F))
def word(n):return range(1<<n)
def freeze(z):return tuple(map(freeze,z))if type(z)==list else z
@lru_cache(None)
def gates(d):
    b={sum(bit(x,i)<<x for x in word(d))for i in range(d)}
    u=(1<<(1<<d))-1
    a=b|{0};a=a|{x^u for x in a}
    return a|{((~m)&x)|(m&y)for m,x,y in product(b,a,a)}
dmap={}
for d in range(4):
 for m in ((0,1)if d==0 else(2,1)if d==1 else(2,8,6,14,13,7,9,1)if d==2 else(228,78,27,177)):
    for p in permutations(range(d)):
        h=sum(((m>>sum((x>>i&1)<<j for i,j in enumerate(p)))&1)<<x for x in range(1<<d))
        dmap[d,h]=(d,m)
def canon(d,m):
    js=[j for j in range(d)if any(((m>>t)^(m>>(t^(1<<j))))&1 for t in range(1<<d))]
    h=sum(((m>>sum((x>>i&1)<<j for i,j in enumerate(js)))&1)<<x for x in range(1<<len(js)))
    return dmap[len(js),h]
def patterns():
 for d in range(4):
  for m in sorted(set(v[1]for v in dmap.values()if v[0]==d)):
   for roles in product(range(3),repeat=d): # 0 low, 1 other control, 2 own
    if roles.count(2)>1:continue
    L=roles.count(0);D=roles.count(1)
    rows=[]
    for high in range(1<<D):
      stack=[]
      for b in (0,1):
        pos=lambda x:sum(([x,high,b][j]>>roles[:i].count(j)&1)<<i for i,j in enumerate(roles))
        h=sum((m>>pos(x)&1)<<x for x in range(1<<L))
        stack.append(canon(L,h))
      rows.append(tuple(stack))
    yield d,m,roles,rows
def sub1(d,m):
    for i in range(d):
        for b in (0,1):
            yield canon(d-1,sum(((m>>((t%(1<<i))+(b<<i)+((t>>i)<<(i+1))))&1)<<t for t in range(1<<(d-1))))


q=float(qh);r=float(rh);c=float(cl)

# For a fixed production gate, t=(external assignment of z, old x, old guess g, old y).
@lru_cache(None)
def layout640(d,delta=.981):
    n=1<<d
    labels=[];W=[]
    for modes in product((-1,0,1),repeat=d):
        ids=[i for i,a in enumerate(modes) if a==-1]
        m=sum(1<<i for i in ids)
        v=sum(1<<i for i,a in enumerate(modes) if a==1)
        live=len(ids);nn=1<<live
        z0=np.array([v+sum(bit(u,j)<<i for j,i in enumerate(ids))for u in range(nn)])
        A=q**np.array([pc(i)for i in range(nn)])[None,:]*r**np.array([[pc(g^j)for j in range(nn)]for g in range(nn)])/c**live
        D=np.zeros((n,n));D[:nn,z0]=A*delta**(d-live)
        W.append(np.stack([D,D*0]))
        labels.append((m,v,()))
        for f in gates(live):
            E=D.copy();E[:,z0]*=r**np.array([bit(f,u)for u in range(nn)])/c
            R=D.copy();R[:,z0]*=(q/c)*r**np.array([1-bit(f,u)for u in range(nn)])
            labels.append((m,v,((f,*range(live)),)))
            W.append(np.stack([E,R]))
    return n,np.stack(W),labels
@lru_cache(None)
def base640(d,m):
    n=1<<d
    A=q**np.array([pc(i)for i in range(n)])[None,:]*r**np.array([[pc(g^j)for j in range(n)]for g in range(n)])/c**(d+1)
    G=np.array([bit(m,i)for i in range(n)])
    X=np.stack([A*r**G,A*q*r**(1-G)])
    flags=[];cols=[]
    for x,g in product(word(1),word(d)):
        for z in word(d):
            if z==g:continue
            v=np.zeros_like(X);v[x,g]=X[x,z]-X[x,g]
            flags.append(("obs",x,g,z));cols.append(v)
        for y,j in product(word(d),range(d)):
            v=np.zeros_like(X);v[x,g,y]=r;v[x,g,y^(1<<j)]=-1
            flags.append(("odds",x,g,y,j));cols.append(v)
    return X,flags,np.array(cols).reshape(len(cols),X.size)
def price640(t,W):
    l,x,n,_=t.shape;h=len(W)
    P=(W.reshape(-1,n)@t.reshape(-1,n).T).reshape(h,2,n,l,2,n)
    Q=P.max(axis=2).sum(axis=-1)
    v=Q.max(-1).sum(1)
    return v,Q,P
def cut640(data,k,weights,B,meta):
    n,W,labels=B;M,V,P=data
    L=np.zeros((len(weights),2,n,n))
    desc=[]
    for s,w in enumerate(weights):
        j0=[]
        for b in range(len(labels[k][-1])+1):
            i=int(V[k,b,s].argmax())
            g=np.argmax(P[k,b,:,s,i,:],axis=0)
            L[s,i]+=w*W[k,b,g]
            j0.append((i,tuple(map(int,g))))
        desc.append(tuple(j0))
    return L.ravel(),(k,meta,tuple(desc))
def joint646(f,g,weights,tabs,targets,delta=.981,verbose=0,eps=5e-7,limit=30,cutmax=15,stops=None,maxcross=True):
    import scipy.optimize._highspy._core as C
    import scipy.sparse as ss
    H=C._Highs()
    for k,v in dict(output_flag=False,threads=1,solver="simplex",presolve="off",primal_feasibility_tolerance=3.e-8,dual_feasibility_tolerance=5.e-9).items():H.setOptionValue(k,v)
    T=[tabs[g],tabs[f]]
    N=[1<<d for d,m in (f,g)]
    D=sum(4*n*n for n in N)
    H.addVars(D,np.zeros(D),np.full(D,np.inf))
    def addrows(A,b,lower=None):
        A=ss.csr_matrix(A)
        H.addRows(len(b),np.full(len(b),-np.inf) if lower is None else lower,b,A.nnz,A.indptr,A.indices,A.data)
    all0=[]
    split=4*N[0]**2
    slices=[slice(0,split),slice(split,None)]
    cols=[];rhs=[];maps=[]
    def put(i,row,y,op):
        V=np.zeros(D);V[slices[i]]=row
        cols.append(V);rhs.append(y);maps.append((i,*op))
    F=[f,g]
    Pmat=np.zeros((4,D))
    for i,(d,m)in enumerate(F):
        n=N[i]
        n,W,labels=B=layout640(d,delta)
        X,flags,B0=base640(d,m)
        for h,row in enumerate(np.kron(np.eye(2),B0)):
            put(i,row,0,('base',h//len(flags),flags[h%len(flags)]))
        k=labels.index((n-1,0,((m,*range(d)),)))
        idsc=tuple((x,tuple(range(n)))for x in range(2))
        for j,w in enumerate(weights):
            put(i,(X[None]*w[:,None,None,None]).ravel(),T[i][j],('rule',labels[k],j,(idsc,)*2))
        J=Pmat[:,slices[i]].reshape(4,2,2,n,n)
        for s,x in product(range(2),repeat=2):
            J[x+2*s if i==0 else 2*x+s,s,x]=X[x] if i==0 else -X[x]
        all0.append((X,k,B))
    for j,a in enumerate(weights):
        for k,b in enumerate(weights):
            row=np.outer(b,a).ravel()@Pmat
            put(0,row[:split],T[1][j]*T[0][k],('outer',j,k))
    addrows(Pmat,np.zeros(4),np.zeros(4))
    nc=0
    result=[]
    for it,target in enumerate(targets):
        obj=target.ravel()@Pmat
        obj[split:]=0
        H.changeColsCost(D,np.arange(D,dtype=np.int32),-obj)
        for step in range(limit):
            if len(cols)>nc:
                addrows(np.stack(cols[nc:]),np.asarray(rhs[nc:]))
                nc=len(cols)
            H.run()
            for tol0 in [1.e-7,5.e-7,1e-6]:
                if H.getModelStatus()==C.HighsModelStatus.kOptimal:break
                H.clearSolver()
                H.setOptionValue("primal_feasibility_tolerance",tol0)
                H.run()
            assert H.getModelStatus()==C.HighsModelStatus.kOptimal,(it,step,H.getModelStatus())
            sol=H.getSolution()
            value=-H.getObjectiveValue()
            vec=np.array(sol.col_value)
            err=0.
            if stops is not None and value<=stops[it]:break
            for i,(X,k,B)in enumerate(all0):
                n,W,labels=B
                t=vec[slices[i]].reshape(2,2,n,n)
                P=price640(t,W)
                viol=P[0]@weights.T-T[i]
                e=float(viol.max())
                err=max(err,e)
                K=np.argsort(-viol.ravel())[:cutmax]
                for y in K:
                    if viol.flat[y]<=max(eps,e*.25):break
                    a,b=divmod(int(y),len(T[i]))
                    row,op=cut640(P,a,weights[b],B,b)
                    assert abs(row@t.ravel()-T[i][b]-viol[a,b])<1.e-8
                    put(i,row,T[i][b],('rule',labels[a],b,op[-1]))
                if maxcross:
                    for s,x in product(range(2),repeat=2):
                        b=1-x
                        new=np.argmax(P[2][k,b,:,s,x,:],axis=0)
                        M=np.zeros_like(t)
                        M[s,x]=X[b,new]
                        M[s,b]=-X[b]
                        e=float((M*t).sum())
                        err=max(err,e)
                        if e>eps:put(i,M.ravel(),0,('other',s,x,tuple(map(int,new))))
            if verbose:print('cut',it,step,len(cols),value,err,flush=True)
            if err<=eps:break
        lam=-np.array(sol.row_dual)
        LL=[(maps[j],float(w)) for j,w in enumerate(lam[4:])if w>1.e-10]
        result.append((value,err,step,len(cols),LL,list(lam[:4]),(Pmat[:,:split]@vec[:split]).tolist()))
    return result
def master640(d,m,weights,T,targets,delta=.981,verbose=0,eps=5e-8,limit=90,cutmax=28):
    # weights[mark,context] , targets[item,context,bit]
    n,W,labels=B=layout640(d,delta);l=weights.shape[1]
    X,flags,B0=base640(d,m)
    U=np.kron(np.eye(l),B0)
    D0=len(U)
    cols=[];rhs=[];maps=[]
    # baseline identity on the original gate
    k=labels.index((n-1,0,((m,*range(d)),)))
    idsc=tuple((x,tuple(range(n)))for x in range(2))
    for i,w in enumerate(weights):
        cols.append((X[None]*w[:,None,None,None]).ravel())
        rhs.append(T[i]);maps.append((k,i,(idsc,)*l))
    result=[]
    for it,target in enumerate(targets):
        obj=(np.array(target)[:,:,None,None]*X[None]).ravel()
        for step in range(limit):
            import scipy.sparse as ss
            AA=ss.vstack([ss.csr_matrix(U),ss.csr_matrix(np.stack(cols))],format='csc')
            options={'primal_feasibility_tolerance':1.e-9,'dual_feasibility_tolerance':1.e-9}
            res=linprog(-obj,AA,np.r_[np.zeros(D0),rhs],method='highs-ds',options=options)
            if not res.success:raise ArithmeticError(res.message)
            t=res.x.reshape(l,2,n,n)
            P=price640(t,W)
            viol=P[0]@weights.T-T
            err=float(viol.max())
            if verbose:print('cut',d,m,it,step,len(cols),-res.fun,err,flush=True)
            if err<eps or step+1==limit:break
            K=np.argsort(-viol.ravel())[:cutmax]
            for y in K:
                if viol.flat[y]<=max(eps,err*.25):break
                a,b=divmod(int(y),len(T))
                row,op=cut640(P,a,weights[b],B,b)
                assert abs(row@res.x-T[b]-viol[a,b])<1.e-8
                cols.append(row);rhs.append(T[b]);maps.append(op)
        lam=-res.ineqlin.marginals
        LL=[(labels[maps[j][0]],maps[j][1],maps[j][2],float(w)) for j,w in enumerate(lam[D0:])if w>1.e-10]
        UU=[(j//len(flags),flags[j%len(flags)],float(w))for j,w in enumerate(lam[:D0])if w>1.e-10]if flags else []
        result.append((-res.fun,err,step,len(cols),LL,UU))
    return result

def solve642(args):
    d,m,T=args
    G=master640(d,m,np.array([[1.]]),[1.],T[:,None,:],verbose=0,eps=4.e-7,limit=60)
    return (d,m),G
def curve642(V,workers=1):
    import multiprocessing as mp
    args=[(d,m,V)for d,m in sorted(set(dmap.values())) if d>0]
    if workers>1:
        with mp.get_context("fork").Pool(workers)as pool:
            return dict(pool.imap_unordered(solve642,args))
    return dict(map(solve642,args))
VV=np.array([[1.,0.],[0.,1.],[1.,.28361790],[.28361790,1.],[1.,.67],[.67,1.],[1.,.90],[.90,1.]])
def dict644(items):
    R={k:np.array([row[0]+.000002 for row in data])for k,data in items}
    tabs={}
    for b in (0,1):
        R[0,b]=(VV@np.array([r**b,q*r**(1-b)]))/c
    for j in sorted(R):
        z=np.max(np.stack([R[j]]+[.981*tabs[p]for p in sub1(*j)]),axis=0)
        z[0]=min(z[0],1/c);z[1]=min(z[1],q/c)
        tabs[j]=z
    return {k: np.r_[1. if k[0]!=0 else (r**k[-1]+q*r**(1-k[-1]))/c,v] for k,v in tabs.items()},np.vstack([[1.,1.],VV])

def array654(F,w,k=0):
    L=len(F);d=w+k;n=1<<d
    ys=range(n)
    X=np.array([[pc(x^val(F,y)) for y in ys]for x in word(L)])
    A=np.array([[pc(g^y) for y in ys]for g in ys])
    v=np.array([pc(x)for x in word(L)])
    u=np.array([pc(y)for y in ys])
    W=(q**(v[:,None,None]+u[None,None,:])*r**(X[:,None,:]+A[None,:,:])/c**(L+d))
    return W.reshape(1<<L,n,1<<w,1<<k).sum(3)
def perms654(F,w,k=0):
    d=w+k
    X=np.array([val(F,y)for y in word(d)])
    seen=[]
    n=1<<d;m=1<<w
    sh=np.arange(4*n*m).reshape(4,n,m)
    for a0 in permutations(range(k)):
     for b0 in permutations(range(k,d)):
        p=a0+b0
        gp=np.array([view(y,p) for y in word(d)])
        yp=gp[::1<<k]>>k
        for xp in [[0,1,2,3],[0,2,1,3]]:
            if np.array_equal(np.array(xp)[X],X[gp]):
                seen.append(sh[np.ix_(xp,gp,yp)].ravel())
    mins=np.stack(seen).min(0)
    uniq,rev,cnt=np.unique(mins,return_inverse=True,return_counts=True)
    return uniq,rev,cnt
def base654(F,w,k):
    W=array654(F,w,k)
    ids,rev,cnt=perms654(F,w,k)
    shape=W.shape;d=w+k
    scale=1/cnt[rev];M=len(cnt)
    def avg(row):
        return np.bincount(rev,weights=row.ravel()*scale,minlength=M)
    labels=[];rows=[];se=set()
    for x,g in product(word(2),word(d)):
        for h in word(d):
            if g==h:continue
            u=np.zeros_like(W)
            u[x,g]=W[x,h]-W[x,g]
            z=avg(u)
            key=np.round(z,12).tobytes()
            if key not in se:se.add(key);rows.append(z);labels.append(('obs',x,g,h))
        for y,j in product(word(w),range(w)):
            a=rev[(x<<d|g)<<w|y]
            b=rev[(x<<d|g)<<w|y^(1<<j)]
            if (a,b)in se or a==b:continue
            se.add((a,b))
            z=np.zeros(M);z[a]=r/cnt[a];z[b]=-1/cnt[b]
            rows.append(z);labels.append(('odds',x,g,y,j))
    return W,rev,cnt,avg,rows,labels
def rules654(F,w,k,extra=0):
    yield k,(1<<w)-1,0,F
    for mv in product((-1,0,1),repeat=w):
        L=tuple(j for j,s in enumerate(mv)if s==-1)
        m=sum(1<<j for j in L);v=sum(1<<j for j,a in enumerate(mv)if a==1)
        d=len(L)
        yield 0,m,v,()
        for u in range(d):
            yield 0,m,v,((2,u),)
            if d>=2:
                for j in range(u+1,d):
                    for a in (8,14,2):
                        yield 0,m,v,((a,u,j),)
                    yield 0,m,v,((2,u),(2,j))
        if d>=3:
            for a,b,h in permutations(range(d),3):
                if a>b:continue
                for m0 in [8,14]:
                    yield 0,m,v,((2,h),(m0,a,b))
        if d==4:
            for a,b,h,l in permutations(range(d),4):
                if a>b or h>l:continue
                for m0,m1 in product([8,14],repeat=2):
                    yield 0,m,v,((m0,a,b),(m1,h,l))
def W654(w,h,delta=.981):
    e,m,v,F=h
    d=pc(m)
    W=array654(F,d,e)
    ids=tuple(j for j in range(w) if bit(m,j))
    zz=[v|sum(bit(z,i)<<j for i,j in enumerate(ids))for z in word(d)]
    V=np.zeros((W.shape[0],W.shape[1],1<<w))
    V[:,:,zz]=W*delta**(w-d)
    return V

def solve654(F,w,k,mask=6,off=1,stop=.622,limit=50,cutmax=8,verbose=0,extra=0):
    import scipy.optimize._highspy._core as C
    import scipy.sparse as ss
    import time
    t0=time.time()
    W,rev,cnt,avg,rows,labels=base654(F,w,k)
    ids=list(dict.fromkeys(rules654(F,w,k,extra)))
    allW=[W654(w,h)for h in ids]
    table=np.concatenate([b.reshape(-1,1<<w)for b in allW])
    splits=np.cumsum([b.shape[0]*b.shape[1]for b in allW])
    H=C._Highs()
    for k0,v in dict(output_flag=False,threads=1,solver="simplex",presolve="off",primal_feasibility_tolerance=3.e-8,dual_feasibility_tolerance=5.e-9).items():H.setOptionValue(k0,v)
    D=len(cnt)
    H.addVars(D,np.zeros(D),np.full(D,np.inf))
    def addrows(A,b):
        A=ss.csr_matrix(A)
        H.addRows(len(b),np.full(len(b),-np.inf),b,A.nnz,A.indptr,A.indices,A.data)
    obj=avg(W*r**np.array([off^bit(mask,x)for x in word(2)])[:,None,None])
    H.changeColsCost(D,np.arange(D,dtype=np.int32),-obj)
    idop=tuple((b,tuple(word(w+k)))for b in word(2))
    rhs=[0.]*len(rows)+[1.]
    rows.append(avg(W));labels.append(('op',ids[0],idop))
    nc=0
    if verbose:print('dims',W.shape,D,len(rows),len(allW),table.shape,round(time.time()-t0,2),flush=True)
    for step in range(limit):
        if len(rows)>nc:
            addrows(np.stack(rows[nc:]),np.asarray(rhs[nc:]))
            nc=len(rows)
        H.run()
        for tol0 in [1.e-7,5.e-7,1e-6]:
            if H.getModelStatus()==C.HighsModelStatus.kOptimal:break
            H.clearSolver()
            H.setOptionValue("primal_feasibility_tolerance",tol0)
            H.run()
        assert H.getModelStatus()==C.HighsModelStatus.kOptimal,(step,H.getModelStatus())
        sol=H.getSolution()
        value=-H.getObjectiveValue()
        if value<stop:break
        vec=np.array(sol.col_value)
        t=(vec[rev]/cnt[rev]).reshape(W.shape)
        P=table@t.reshape(-1,1<<w).T
        scores=[]
        def get(A,B,start):
            Z=P[start:start+A*B].reshape(A,B,4,-1)
            G=Z.max(axis=1).sum(axis=-1)
            return G.max(axis=-1).sum(),Z,G
        for L,h in enumerate(allW):
            sc,_,_=get(*h.shape[:2],splits[L-1] if L else 0)
            scores.append(sc)
        e=max(scores)-1
        if verbose:print(step,value,e,round(time.time()-t0,2),flush=True)
        if e<=2.e-6:break
        for L in np.argsort(-np.array(scores))[:cutmax]:
            if scores[L]-1<e*.20:break
            A=allW[L]
            sc,Z,G=get(*A.shape[:2],splits[L-1]if L else 0)
            op=[]
            row=np.zeros_like(W)
            for b,x in enumerate(G.argmax(1)):
                phi=Z[b,:,x,:].argmax(0)
                row[x]+=A[b,phi]
                op.append((int(x),tuple(map(int,phi))))
            assert abs(avg(row)@vec-sc)<1.e-7
            rows.append(avg(row));rhs.append(1.);labels.append(('op',ids[L],tuple(op)))
        for u in word(2):
            for x in word(2):
                if u==x:continue
                phi=(W[u]@t[x].T).argmax(0)
                row=np.zeros_like(W)
                row[x]=W[u,phi]
                row[u]=-W[u]
                if (row*t).sum()>2.e-7:
                    rows.append(avg(row));rhs.append(0.);labels.append(('other',x,u,tuple(map(int,phi))))
    return value,[(labels[i],-a)for i,a in enumerate(sol.row_dual)if a<0],round(time.time()-t0,2)
def lam650(w):
    return max(0,round(float(w)*D))
def single650(G):
    return [([(norm652((0,'rule',h,0,a)),lam650(w))for h,j,a,w in l if lam650(w)]+[
              ((0,'base',s,z),lam650(w))for s,z,w in u if lam650(w)],[])for val,err,step,t,l,u in G]
def norm652(a):
    i,tag,*seq=a
    if tag!='rule':return a
    entry,j,desc=seq
    n=1<<pc(entry[0])
    return (i,tag,entry,j,tuple(tuple((x,tuple(b%n for b in M))for x,M in choices)for choices in desc))
def pair650(row):
    return ([(norm652(a),lam650(w))for a,w in row[4]if lam650(w)],[round(e*D)for e in row[5]])
def mkdirect():
    out=[]
    for F,w,k in [(((14,0,1),(14,0,2)),2,1),(((14,0,1),(14,2,3)),4,0)]:
        val,items,cost=solve654(F,w,k,off=1,limit=55,stop=.0001)
        out.append([(op,lam650(a))for op,a in items if lam650(a)])
    return out

HVAL=(2,4,8,6,14)
targets=[np.array([[r**(s^bit(h,x+2*z))for x in range(2)]for z in range(2)])for h in HVAL for s in range(2)]
def task657(pair):
    f,g=pair
    R=joint646(f,g,w,tabs,targets,limit=24,cutmax=14)
    return f,g,[pair650(row)for row in R]
def main657(workers):
    global tabs,w
    items=sorted(curve642(VV,workers).items())
    tabs,w=dict644(items)
    unary=[[f,single650(a)]for f,a in items]
    direct=mkdirect()
    todo=[(f,g)for f in sorted(tabs)for g in sorted(tabs)if f<=g]
    todo.sort(key=lambda u:(-sum(v[0]for v in u),u))
    print('pair count',len(todo),file=sys.stderr,flush=True)
    if workers==1:
        pairs=list(map(task657,todo))
    else:
        with mp.get_context("fork").Pool(workers)as pool:
            pairs=list(pool.imap_unordered(task657,todo))
    raw=json.dumps([unary,sorted(pairs),direct],sort_keys=True,separators=(',',':')).encode()
    print('witness',len(raw),hashlib.sha256(raw).hexdigest(),file=sys.stderr)
    sys.stdout.buffer.write(raw)
if __name__=="__main__":
    main657(int(sys.argv[1])if len(sys.argv)>1 else 1)
