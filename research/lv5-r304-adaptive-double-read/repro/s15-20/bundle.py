"""Two-terminal reduction certificate. Keep assertions. Python 3.10+, NumPy."""
import sys,math,json,hashlib
import numpy as np
from itertools import product
import cactus_verify as cv
from cactus_verify import (hullpoints,transfer,units,vertices,constraints,
                            bit,rule_masks,lower,upper,truth,mul,ceildiv)
from parallel import (S,endpoint_slice,scaled,ceilprod,shared_pool,
                      direct73,pool,alphabet)
if not __debug__:raise RuntimeError('enable assertions')

def base_rows(tags,passed,e):
    # Each column block is input, output. Constant rows in hullpoints are allowed.
    B=hullpoints()
    T=[[x*y//units for x in A for y in D]for A in B for D in B]
    L=tags[1][:2]+tags[2][:10]+tags[1][2:]+tags[2][10:]
    n=2+e
    for w,_ in passed:
        if len(w)!=n:continue
        D=np.eye(4,dtype=int).tolist()
        for i in w:D=mul(D,transfer(L[i],False))
        H=scaled([[x//(units**(n-1))for x in r]for r in D])
        M=H.reshape(4,2,2).swapaxes(1,2).reshape(4,4)
        T.extend([M.ravel().tolist(),M.T.ravel().tolist()])
    return scaled(T)
def mats85(U,D,k,a,b,s,t,i,j):
    # L(A,B,Y,I),R(B,A,Z,J); product M(A,B,Y,Z)
    X=endpoint_slice(D[k+a+i,s],k+i,a)
    L=X.reshape(len(X),2,2,1<<i,1<<k)
    Z=endpoint_slice(D[k+b+j,t],k+j,b)
    R=Z.reshape(len(Z),2,2,1<<j,1<<k)
    if i==0:L=np.broadcast_to(L,(len(L),2,2,2,1<<k))
    if j==0:R=np.broadcast_to(R,(len(R),2,2,2,1<<k))
    if min(len(L),len(R))==0:return
    A=ceilprod(L[:,None,:,:,:,None,:,None],R.transpose(0,2,1,3,4)[None,:,:,:,None,:,None,:])
    assert 0<=A.min() and A.max()<=4*S
    A=A.transpose(2,3,6,7,0,1,4,5).reshape(4,4**k,-1).copy()
    B=np.concatenate(list(shared_pool(U,k)),axis=0).reshape(-1,4,4**k)
    assert k<=2 and B.min()>=0 and B.max()<=S and 512*S*S<2**63
    C=max(1,40000//(len(L)*len(R)))
    for u in range(0,len(B),C):
        Y=(B[u:u+C].transpose(1,0,2)@A+S-1)//S
        Q=Y.reshape(2,2,-1,2,2).transpose(2,3,0,4,1).reshape(-1,4,4)
        assert 0<=Q.min() and Q.max()<=64*S<2**31
        yield Q
def elements85(e,minimum=2,maximum=2):
    for k in (0,1,2,3):
        for a,b in product(range(2-e),repeat=2):
            for i,j in product(range(2),repeat=2):
                for s,t in product(range(int(k+a+i==0),4-k-a-i),range(int(k+b+j==0),4-k-b-j)):
                    if (i,a,s)<(j,b,t)or not minimum<=k+max(a,b)+s+t<=maximum:continue
                    yield k,a,b,s,t,i,j
def simple85(Q):
    return Q.reshape(-1,2,2,2,2).max((1,3)).sum((1,2))
def safe86(cols,h,allow):
    q,r,c=lower
    t=len(cols)
    rows=set()
    for s in range(0 if allow else 1,1<<t):
        if s and not s&((1<<h)-1):continue
        drop=[i for i in range(t) if bit(s,i)]
        keep=[i for i in range(t) if i not in drop]
        L=[[(-1,b) for b in (0,1)]+[(j,b) for j in keep if cols[i]==cols[j] for b in (0,1)] for i in drop]
        live=[i for i in keep if i<h]
        opts=[rule_masks([j for j in keep if cols[i]!=cols[j]]) for i in live]
        if cols[1]==0 and len(live)==2:continue # same color: skip joint retention
        for sub in product(*L):
            if any(i>=h and j>=0 for i,(j,b) in zip(drop,sub)):continue
            if cols[1]==1 and any(j>=h for j,b in sub) and (live or sum(j>=h for j,b in sub)>1):continue
            zs=[]
            for a in range(1<<t):
                z=[bit(a,i) for i in range(t)]
                if any(z[i]!=(b^(0 if j<0 else z[j])) for i,(j,b) in zip(drop,sub)):continue
                bonus=math.prod(upper[2]/upper[0]**z[i] for i in drop if i>=h)
                zs.append((a,z,bonus))
            for choices in product(*opts):
                out=[0]*(1<<t)
                for a,z,b in zs:
                    for i,(J,m) in zip(live,choices):
                        b*=q**z[i]*r**(z[i]^truth(m,[z[j] for j in J]))/c
                    out[a]=int(units*b)
                rows.add(tuple(out))
    return sorted(rows)

def dictionary(e,tied,tags,passed):
    Z=base_rows(tags,passed,e)
    if tied:
        assert e==1
        A=scaled(constraints((0,0,1),2,True))
        I=[a+2*b+4*y for y,a,b in product(range(2),repeat=3)]
        return np.r_[A[:,I],diagonal(Z)]
    P=scaled(safe86((0,1-e,1,e),2,True))
    I=[a+2*b+4*y+8*z for y,a,z,b in product(range(2),repeat=4)]
    return np.r_[P[:,I],Z]
def diagonal(Z):
    j=[8*y+4*a+2*y+b for y,a,b in product(range(2),repeat=3)]
    return Z[:,j]

def collect86(e,tags,passed,r75):
    minimum,maximum=2,6
    M,U,W=direct73(tags,passed,e)
    D,_=pool(M,W,r75[e])
    T=[]
    counts=[0,0,0]
    V=polar84().T
    assert 0<=V.min() and V.max()<=S
    for arg in elements85(e,minimum,maximum):
        if arg[-2]==0:continue
        for Q in mats85(U,D,*arg):
            counts[0]+=len(Q)
            G=Q[simple85(Q)>=S]
            counts[1]+=len(G)
            if len(G):
                for j in [0,1]:
                    A=G if j==0 else G.swapaxes(1,2)
                    # K0 applied independently after taking max by v j when v is fixed
                    D0=A.reshape(-1,4,2,2).max(2).transpose(0,2,1)
                    mx=((D0.reshape(-1,4)@V.T).max(1).reshape(-1,2)).sum(1)
                    G=G[mx>=S*S]
                    if not len(G):break
            counts[2]+=len(G)
            if len(G):T.append(G.reshape(-1,16).astype(np.int32))
    C=np.concatenate(T,axis=0)
    assert counts==([23383596,2986697,324925]if e else[9095282,1917539,224308])
    print("survivors",e,minimum,maximum,counts,flush=True)
    return C
def polar84():
    return np.array([[ceildiv(x*units*S,d) for x in t] for t,d in vertices()],dtype=np.int64).T.copy()

DENO=10**8
def certify(Q,M,tree=None):
    # Each internal node splits a finite set. A leaf dominates the coordinatewise maximum.
    if tree is None:
        from scipy.optimize import linprog
        B=M.astype(float)/units
        H=np.ones(len(M))
    else:assert isinstance(tree,list)
    nbox=0;peak=0;out=[];seen=nco=0
    rows=M.tolist()
    d=Q.shape[1]
    assert d==M.shape[1] and d in (8,16) and units%S==0
    def walk(X):
        nonlocal nbox,peak,seen,nco
        assert len(X)
        h=X.max(0)
        if tree is None:
            sol=linprog(-h.astype(float)/S,B,H,method='highs-ds')
            assert sol.success
            v=sol.x
            witness=[[j,round(-z.item()*DENO)] for j,z in enumerate(sol.ineqlin.marginals)
                     if round(-z.item()*DENO)>0]
            instr=witness
        else:instr=tree[len(out)]
        assert type(instr)==list
        if not instr or type(instr[0])==list:
            assert all(type(j)==type(p)==int and 0<=j<len(M) and p>0 for j,p in instr)
            extra=sum(max(0,int(y)*(units//S)*DENO-sum(p*rows[j][i] for j,p in instr))
                      for i,y in enumerate(h))
            cost=sum(p for j,p in instr)*units+extra
            if cost<DENO*units:
                peak=max(peak,cost)
                out.append(instr)
                nbox+=1;seen+=len(X);nco+=len(instr)
                return
            assert tree is None and len(X)>1
            avg=X.mean(0)
            j=int(np.argmax((h-avg)*v))
            if h[j]==X[:,j].min():j=int(np.argmax(h-avg))
            assert h[j]>X[:,j].min()
            s=int(math.ceil(.4*h[j]+.6*avg[j]))
            if s<=X[:,j].min():s=int(h[j])
            instr=[j,s]
        j,s=instr
        assert type(j)==type(s)==int and 0<=j<d
        out.append(instr)
        high=X[:,j]>=s
        assert np.any(high) and not np.all(high)
        walk(X[high]);walk(X[~high])
    walk(Q)
    assert seen==len(Q)
    if tree is not None:assert tree==out
    print('rows,target,boxes,coefficients,peak',len(M),seen,nbox,nco,peak,DENO*units,flush=True)
    return out

def reduce_pairs(raw,r75,cert=None):
    tags,passed=alphabet(raw)
    out=[]
    for e in (0,1):
        Q=collect86(e,tags,passed,r75)
        for tied in range(1+e):
            A=dictionary(e,tied,tags,passed)
            if tied:
                Q=diagonal(Q)
                Q=Q[Q.reshape(-1,2,4).max(1).sum(1)>=S]
                assert len(Q)==75527
            out.append(certify(Q,A,None if cert is None else cert[len(out)]))
    if cert is not None:assert out==cert
    C=json.dumps(out,separators=(',',':')).encode()
    print('bytes + SHA-256',len(C),hashlib.sha256(C).hexdigest(),flush=True)
    return C

def main():
    if len(sys.argv)!=5 or sys.argv[1] not in ('--save','--read'):
        raise SystemExit("usage: bundle.py --read cactus.json parallel.json bundle.json")
    raw=open(sys.argv[2],"rb").read()
    r75=open(sys.argv[3],"rb").read()
    assert hashlib.sha256(raw).hexdigest()=="5b90e09fb9be461d51ff43976a294a6cdb23dd5c409060a03b43c0aa2e4ccb53"
    assert hashlib.sha256(r75).hexdigest()=="05e709a269f551a368fd26dacb07807a537a90d9002d2a13516a3881011d7c88"
    cv.run(raw)
    cert=None if sys.argv[1]=='--save' else json.loads(open(sys.argv[4],"rb").read())
    data=reduce_pairs(raw,json.loads(r75),cert)
    if cert is None:open(sys.argv[4],"xb").write(data)
if __name__=='__main__':main()
