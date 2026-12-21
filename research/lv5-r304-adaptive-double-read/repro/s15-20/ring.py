"""Oriented ring certificate. Python 3.10+, NumPy, assertions enabled."""
from itertools import product,combinations
import sys,hashlib,json,math
import numpy as np
from cactus_verify import det3,dot,ceildiv
from parallel import S,scaled,endpoint_slice,alphabet,direct73,pool
if not __debug__:raise RuntimeError('enable assertions')

def Ts89(U,M,D,e):
    # Q left indices previous observation, u; right indices next observation, v
    for i in [0,1]:
        for k,alpha,beta,t in product(range(2),range(2-e),range(2-e),range(2)):
            j=k+beta+t
            if j>1:continue
            for s in range(4):
                if not 2<=k+alpha+s<=3-i:continue
                if k+max(alpha,beta)+s+t<2:continue
                X=endpoint_slice(D[k+alpha+i,s],k+i,alpha)
                if not len(X):continue
                L=X.reshape(len(X),2,2,1<<i,1<<k).transpose(0,3,1,2,4)
                if not i:L=np.repeat(L,2,axis=1)
                # R(a,b,y,z) where z is data received at v and y used at u
                if k:R=U
                elif beta:R=np.broadcast_to(S*np.eye(2,dtype=np.int64).reshape(1,2,1,1,2),(1,2,2,1,2))
                elif t:R=M.transpose(0,2,1,3)[:,:,:,None,:]
                else:R=np.broadcast_to(scaled([S,0]),(1,2,2,1,2))
                assert L.min()>=0 and L.max()<=2*S and R.min()>=0 and R.max()<=S
                Y=np.einsum("liaby,rabyz->lriazb",L,R)
                Q=((Y+S-1)//S).reshape(-1,4,4)
                assert 0<=Q.min() and Q.max()<=4*S
                yield (e,i,j,k,alpha,beta,s,t),Q

D=10**6
B=((73974,883131,188846,811154),
(108700,881586,167745,799849),
(108700,884679,362040,370596),
(113571,884679,400437,250911),
(129239,870761,358689,312039),
(167745,799849,108700,881586),
(188846,811154,73974,883131),
(250911,400437,884679,113571),
(312039,358689,870761,129239),
(358203,356570,874048,125930),
(358689,312039,129239,870761),
(360656,258957,815895,188441),
(362040,370596,108700,884679),
(370596,362040,884679,108700),
(400437,250911,113571,884679),
(708929,224651,829024,173142),
(775722,120397,815895,188441),
(799849,167745,881586,108700),
(811154,188846,883131,73974),
(815895,188441,360656,258957),
(815895,188441,775722,120397),
(829024,173142,708929,224651),
(829024,173142,829024,173142),
(870761,129239,312039,358689),
(874048,125930,358203,356570),
(874048,125930,358203,356570),
(874048,125930,874048,125930),
(879843,113786,879843,113786),
(881586,108700,799849,167745),
(883131,73974,811154,188846),
(884679,108700,370596,362040),
(884679,113571,250911,400437))
H=[[1208467,-60558,-359733,430841,238543,105927],[0,659647,306467,297160,137749,144841],[0,0,792834,-53682,178506,-321248],[0,0,0,778425,371740,188626],[0,0,0,0,976318,-24609],[0,0,0,0,0,583115]]

def dual():
    rows=[(r,D) for r in B]
    rows.extend((tuple(-int(i==j) for j in range(4)),0) for i in range(4))
    V=set()
    for sub in combinations(rows,4):
        a,d=sub[0]
        if d==0:continue
        L=[tuple(x-y for x,y in zip(r,a)) if b else r for r,b in sub[1:]]
        v=tuple((-1)**i*det3(*(r[:i]+r[i+1:] for r in L)) for i in range(4))
        if max(v)<=0:v=tuple(-x for x in v)
        z=dot(a,v)
        if min(v)<0 or z<=0 or any(dot(u,v)>z for u in B):continue
        V.add(tuple(ceildiv(x*D*D,z) for x in v))
    A=scaled(sorted(V))
    assert 0<=A.min() and A.max()<=2*D
    return A

def norms(T):
    V=dual()
    assert 0<=T.min() and T.max()<=4*S and 0<scaled(B).min() and scaled(B).max()<=D
    assert 16*S*D<2**63 and 128*D*D<2**63
    out=[]
    for j in range(0,len(T),160):
        U=(T[j:j+160]@scaled(B).T+S-1)//S
        r=U.transpose(0,2,1)@V.T
        out.extend(((r.max((1,2))+D-1)//D).tolist())
    assert len(out)==len(T) and max(out)<D
    print('polar, max norm',len(V),max(out),D,flush=True)
    return out

def determinant(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**i*x*determinant([r[:i]+r[i+1:] for r in A[1:]]) for i,x in enumerate(A[0]))
def minor(A,i,j):
    return [r[:j]+r[j+1:] for r in A[:i]+A[i+1:]]
def wedge_bounds(T):
    det=determinant(H)
    assert det>0
    P=np.array(H,dtype=object)
    R=np.array([[(-1)**(i+j)*determinant(minor(H,j,i)) for j in range(6)]for i in range(6)],dtype=object)
    assert np.all(P@R==np.eye(6,dtype=object)*det)
    a,b=np.triu_indices(4,1)
    den=S*S*det
    def root(x,n):
        y=math.isqrt(x*D**n)
        if n==4:y=math.isqrt(y)
        j=y//den+1
        assert (j*den)**n>=x*D**n
        return j
    G=[]
    for j in range(0,len(T),256):
        A=T[j:j+256]
        W=A[:,a[:,None],a]*A[:,b[:,None],b]-A[:,a[:,None],b]*A[:,b[:,None],a]
        X=P@W.astype(object)@R
        N=X.transpose(0,2,1)@X
        s2=N.trace(axis1=1,axis2=2)
        s4=(N*N).sum((1,2))
        for u,v in zip(s2,s4):
            assert type(u)==type(v)==int
            G.append((root(u,2),root(v,4)))
    print('S2, S4 max',max(x for x,y in G),max(y for x,y in G),D,flush=True)
    return G


def fees(J,R,W,k):
    width=10**5
    out=[]
    for (e,i,j,*_),a,(g,h) in zip(J,R,W,strict=True):
        b=g if k==3 and e==1 else h
        a=max(a,{3:794000,4:841000,5:871000}[k])
        r=a**k
        assert 2*r>=D**k and r<D**k
        out.append(ceildiv((b*D)**k*width,r*(D**k-r)))
    return out,width
def short(J,T,k,F,C):
    order=sorted(range(len(F)),key=lambda i:-F[i])
    W=[[i for i in order if J[i][1]==a] for a in (0,1)]
    best=count=0;goal=C**k
    assert 8192*S*S<2**63
    def check(word,Q,score,parity):
        nonlocal best,count
        e,_,b,*_=J[word[-1]]
        need=k-len(word)
        if score*F[order[0]]**need<goal:return
        if need==1:
            good=[]
            for v in W[b]:
                if score*F[v]<goal:break
                if J[v][2]==J[word[0]][1] and J[v][0]==parity:good.append(v)
            if good:
                assert 0<=Q.min() and Q.max()<=128*S
                values=T[good].reshape(-1,16)@Q.T.ravel()
                best=max(best,int(values.max()))
                count+=len(good)
            return
        assert 0<=Q.min() and Q.max()<=128*S
        for v in W[b]:
            if score*F[v]*F[order[0]]**(need-1)<goal:break
            M=(Q@T[v]+S-1)//S
            check(word+[v],M,score*F[v],parity^(1-J[v][0]))
    for v in order:
        if F[v]**k<goal:break # start at a largest fee in cyclic order
        # parity is the required final e so that total number of e=0 is even
        check([v],T[v],F[v],J[v][0])
    print('short',k,count,best,S*S,flush=True)
    assert best<S*S
def verify(raw,cert):
    tags,passed=alphabet(raw)
    J=[];words=[]
    for e in (0,1):
        M,U,W=direct73(tags,passed,e)
        G,_=pool(M,W,cert[e])
        for arg,T in Ts89(U,M,G,e):
            J.extend([arg]*len(T))
            words.append(T)
    T=np.concatenate(words)
    assert T.shape==(46769,4,4)
    R=norms(T)
    W=wedge_bounds(T)
    for k in (3,4,5):
        F,C=fees(J,R,W,k)
        print('fees',k,max(F),C,flush=True)
        if k==5:assert max(F)<C
        else:short(J,T,k,F,C)
def main():
    if len(sys.argv)!=3:raise SystemExit("usage: ring.py cactus.json parallel.json")
    x=open(sys.argv[1],"rb").read()
    y=open(sys.argv[2],"rb").read()
    assert hashlib.sha256(x).hexdigest()=="5b90e09fb9be461d51ff43976a294a6cdb23dd5c409060a03b43c0aa2e4ccb53"
    assert hashlib.sha256(y).hexdigest()=="05e709a269f551a368fd26dacb07807a537a90d9002d2a13516a3881011d7c88"
    verify(x,json.loads(y))
if __name__=='__main__':main()
