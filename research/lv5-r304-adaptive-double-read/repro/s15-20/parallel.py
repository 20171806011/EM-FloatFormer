
"""R304 reduced instances with two branching vertices. Python 3.10+, NumPy."""
import numpy as np,sys,hashlib,json
from itertools import product,combinations_with_replacement as combi
import cactus_verify as cv
from cactus_verify import stages,chain,units,kernel,ceildiv,F,vertices,constraints,gates
if not __debug__: raise RuntimeError("enable assertions")
S=10**7
def ceilprod(A,B):
    # before every multiply operands are nonnegative; caller checks their bounds
    return (A*B+S-1)//S
def ub(tag):
    return [[-(-a.numerator*S//a.denominator) for a in row] for row in kernel(*tag)]
def scaled(X):
    return np.array(X,dtype=np.int64)
def direct73(tags,passed,e):
    W=[[]]+[scaled([ub(t) for t in tags[d]]) for d in (1,2,3)]
    ms=[];ps=[]
    for w,Q in passed:
        if len(w)%2!=e:continue
        n=len(w)
        R=scaled([[ceildiv(z*S,units**n) for z in r] for r in Q])
        J=R.reshape(2,2,2,2) # a, y, z, b
        M=J.transpose(0,3,1,2) # a, b, y, z
        ms.extend([M,M.transpose(1,0,3,2)])
        ps.append(M.sum(3))
    # Keep both orientations for shared paths and the forward orientation for one-way paths
    W1=np.unique(scaled(ps),axis=0)
    W2=np.unique(scaled(ms),axis=0)
    assert all(0<=Z.min() and Z.max()<=S for Z in [*W[1:],W1,W2])
    return W1,W2,W
def endpoint(M,W,h,ids):
    # free slot bits first, unilateral slots last
    n,s=ids.shape
    d=h+s
    R=np.ones((n,2,2,1),dtype=np.int64)*S
    for j in range(s):
        R=ceilprod(M[ids[:,j],:,:,:,None],R[:,:,:,None,:]).reshape(n,2,2,-1)
    A=W[d].reshape(len(W[d]),1<<s,1<<h,2)
    Z=np.einsum('naby,fyia->nfabi',R,A,optimize=False)
    Z=(Z+S-1)//S
    assert 0<=Z.min() and Z.max()<=2*S
    return Z.reshape(-1,2,2,1<<h)
def slab(A,h):
    return A.max(2).swapaxes(1,2).reshape(len(A),-1)
def rules2():
    # Rows from strict-size reduction of a center and two external slots.
    H=list(constraints((0,1,1),1,True))
    return sorted(set(tuple(x*S//units for x in row) for row in H))
def cover2(A,Z,cert=None):
    if cert is None:
        from scipy.optimize import linprog
        M=np.array(A,dtype=float)/S
    out=[];keep=[];peak=0
    for k,z in enumerate(Z):
        if cert is None:
            sol=linprog(-z.astype(float)/S,A_ub=M,b_ub=np.ones(len(A)),method="highs-ds")
            assert sol.success
            w=None if -sol.fun>.99997 else [[j,round(-v.item()*S)]for j,v in enumerate(sol.ineqlin.marginals) if round(-v.item()*S)>0]
        else:w=cert[k]
        if w is not None:
            assert all(type(i)==type(t)==int and 0<=i<len(A) and t>0 for i,t in w)
            cost=sum(t for i,t in w)*S+sum(max(0,int(y)*S-sum(t*A[i][j] for i,t in w)) for j,y in enumerate(z))
            if cert is None and cost>=S*S:w=None
            else:
                assert cost<S*S
                peak=max(peak,cost)
        out.append(w)
        if w is None:keep.append(k)
    if cert is not None:assert len(out)==len(cert)
    print('two slots',len(Z),len(keep),peak,flush=True)
    return np.array(keep,dtype=int),out
def prune1(A,V):
    # K_0 with columns indexed by endpoint truth
    U=slab(A,1)
    # Each integer test equals (units*d^-1)*dot(t,u)/S.
    extreme=np.array([[ceildiv(x*units*S,d) for x in t] for t,d in V],dtype=np.int64)
    assert extreme.min()>=0 and extreme.max()<=S
    return np.max(U@extreme.T,axis=1)>=S*S
def pool(M,W,cert=None):
    V=vertices();A=rules2()
    out={}
    for h in range(4):
        for s in range(int(h==0),4-h):
            D=list(combi(range(len(M)),s))
            Z=[]
            for j in range(0,len(D),500):
                E=endpoint(M,W,h,scaled(D[j:j+500]))
                if s>0:
                    if h==0:E=E[slab(E,0).sum(1)>=S]
                    elif h==1:E=E[prune1(E,V)]
                Z.append(E)
            X=np.unique(np.concatenate(Z),axis=0)
            if h==2 and s==1:
                inds,pack=cover2(A,slab(X,2),cert)
                X=X[inds]
            out[h,s]=X
            print('endpoint',h,s,len(D)*len(W[h+s]),len(X),flush=True)
    return out,pack


def alphabet(raw):
    raw=json.loads(raw)
    letters,adj,_=stages(raw[0])
    E=chain(letters,adj);I=np.eye(4,dtype=int).tolist();paths=[((),I,I)];passed=[]
    o=0
    for n in range(1,7):
        tmp=[]
        for p in paths:
            for w,P,Q in E(*p):
                if n>1 and w[1:] not in bad:continue
                if raw[1][o] is None:tmp.append((w,P,Q))
                o+=1
        bad={w for w,P,Q in tmp}
        passed.extend((w,Q) for w,P,Q in tmp)
        paths=tmp
    letters.extend((3,(),m) for m in gates(3))
    tags={d:[] for d in (1,2,3)}
    for tag in letters:tags[tag[0]].append(tag)
    assert [len(tags[i]) for i in (1,2,3)]==[4,16,24]
    assert [sum(len(w)==j for w,A in passed) for j in range(1,7)]==[20,27,44,20,6,4]
    return tags,passed

def shared_pool(U,k):
    masks=list(combi(range(len(U)),k))
    for i in range(0,len(masks),1024):
        codes=scaled(masks[i:i+1024])
        A=np.ones((len(codes),2,2,1,1),dtype=np.int64)*S
        for j in range(k):
            B=U[codes[:,j]]
            A=ceilprod(B[:,:,:,:,None,:,None],A[:,:,:,None,:,None,:]).reshape(len(codes),2,2,2<<j,2<<j)
        yield A.reshape(len(codes),-1)
def endpoint_slice(T,k,flag):
    if not flag:return T
    n=1<<k
    return np.stack([T[:,:,b,b*n:(b+1)*n] for b in (0,1)],axis=2)
def center_pair(L,R,k):
    # endpoint order left truth a, right truth b, then both local observation words
    v=ceilprod(L[:,None,:,:,:,None],R.transpose(0,2,1,3)[None,:,:,:,None,:])
    return v.reshape(len(L)*len(R),4*(4**k))
def audit(U,pool,e):
    total=0
    best=0;key=None
    for k in range(4):
        # non-direct paths read by both endpoints
        B=np.concatenate(list(shared_pool(U,k)),axis=0)
        assert 0<=B.min() and B.max()<=S
        C=[];keys=[]
        for a,b in product(range(2-e),repeat=2):
            if k+max(a,b)>3:continue
            for s,t in product(range(int(k+a==0),4-k-a),range(int(k+b==0),4-k-b)):
                if (a,s)<(b,t) or k+max(a,b)+s+t<3:continue
                L=endpoint_slice(pool[k+a,s],k,a)
                R=endpoint_slice(pool[k+b,t],k,b)
                if not len(L) or not len(R):continue
                A=center_pair(L,R,k)
                keys.extend([(a,b,s,t)]*len(A));C.append(A)
        if not C:continue
        M=np.concatenate(C,axis=0)
        assert 0<=M.min() and M.max()<=4*S
        assert B.shape[1]==M.shape[1]<=256 and (S*4*S)*256<2**63
        n=len(M)*len(B)
        total+=n
        peak=0
        print('testing',e,k,len(B),len(M),n,flush=True)
        for i in range(0,len(B),512):
            A=B[i:i+512]@M.T
            v=int(A.max())
            if v>peak:
                x,y=np.unravel_index(np.argmax(A),A.shape)
                peak=v;arg=(e,k,keys[y],int(x)+i,int(y))
        if peak>best:best=peak;key=arg
        print('max',peak,S*S,arg,flush=True)
    print('total and max',e,total,best,key,flush=True)
    return best
def verify_parallel(raw,cert=None):
    import time
    tags,passed=alphabet(raw)
    out=[];peak=0
    for e in range(2):
        start=time.time()
        M,U,W=direct73(tags,passed,e)
        print('parity, directed, shared',e,len(M),len(U),flush=True)
        sets,p=pool(M,W,None if cert is None else cert[e])
        out.append(p)
        peak=max(peak,audit(U,sets,e))
        print('elapsed',round(time.time()-start,3),flush=True)
    assert 0<peak<S*S
    print('peak',peak,'scale',S*S)
    return out

def main():
    if len(sys.argv)!=4 or sys.argv[1] not in ('--read','--save'):
        raise SystemExit("Usage: python3 -B parallel.py --read cactus.json parallel.json")
    raw=open(sys.argv[2],"rb").read()
    assert hashlib.sha256(raw).hexdigest()=="5b90e09fb9be461d51ff43976a294a6cdb23dd5c409060a03b43c0aa2e4ccb53"
    cv.run(raw)
    obj=None if sys.argv[1]=='--save' else json.loads(open(sys.argv[3],"rb").read())
    checked=verify_parallel(raw,obj)
    data=json.dumps(checked,separators=(',',':')).encode()
    print('bytes',len(data),hashlib.sha256(data).hexdigest())
    if obj is None:open(sys.argv[3],"xb").write(data)
if __name__=='__main__':main()
