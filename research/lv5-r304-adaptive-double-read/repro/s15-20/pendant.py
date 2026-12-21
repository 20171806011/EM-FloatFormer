"""Pendant block certificate. NumPy, Python 3.10+, assertions enabled."""
from itertools import product
import hashlib,json,sys
import numpy as np
from cactus_verify import vertices,ceildiv,units,q0,q1,r0,r1
from parallel import (S,alphabet,direct73,pool,endpoint_slice,endpoint,scaled,
                      shared_pool,ceilprod)
if not __debug__:raise RuntimeError('enable assertions')

def check_ties(tags,passed,M,U,W,D,hits):
    assert sorted(hits)==[(40,41),(40,42)]
    letters=tags[1][:2]+tags[2][:10]+tags[1][2:]+tags[2][10:]
    X=endpoint(M,W,2,np.arange(len(M))[:,None])
    seen1=[];seen2=[]
    for k in (41,42):
        # All preimages, including exact duplicates before the unique operation.
        ids=np.flatnonzero(np.all(X==D[2,1][k],axis=(1,2,3)))
        seen1.extend((int(i//24),tags[3][i%24])for i in ids)
    assert sorted(seen1)==[(14,(3,(),46)),(14,(3,(),226))]
    for word,Q in passed:
        n=len(word)
        if n%2:continue
        Z=scaled([[ceildiv(x*S,units**n)for x in row]for row in Q])
        Z=Z.reshape(2,2,2,2).transpose(0,3,1,2)
        lab=tuple(letters[i]for i in word)
        if np.array_equal(M[14],Z.sum(3)):seen2.append(('one',lab))
        if np.array_equal(U[40],Z):seen2.append(('forward',lab))
        if np.array_equal(U[40],Z.transpose(1,0,3,2)):seen2.append(('reverse',lab))
    assert sorted(seen2)==[('one',((1,(),0),(2,(),2))),
                           ('reverse',((2,(0,),216),(1,(),0)))]
    P=1+q1*q1+2*q1*r1*r1
    assert 1000*(1+q0*r0*r0)>811*P and 1000*(q0*q0+q0*r0*r0)>188*P
    for x,y,z,t in product((0,1),repeat=4):
        assert ((216>>(x+2*y+4*z))&1)==(y if x else z)
        for m in (46,226):assert ((m>>(t+4*x))&1)==t

def block(tags,passed,cert,e,V):
    M,U,W=direct73(tags,passed,e)
    D,_=pool(M,W,cert)
    seen=peak=0;hits=[]
    for k,alpha,beta in product(range(2),range(2-e),range(2-e)):
        t=1-k-beta
        if t<0:continue
        B=np.concatenate(list(shared_pool(U,k))).reshape(-1,2,2,1<<k,1<<k)
        if k:R=np.broadcast_to(S*np.eye(2,dtype=np.int64),(1,2,2,2,2))
        elif beta:
            R=np.broadcast_to((S*np.eye(2,dtype=np.int64)).reshape(1,1,2,1,2),(1,2,2,1,2))
        else:R=M[:,:,:,None,:]
        assert R.min()>=0 and R.max()<=S and B.min()>=0 and B.max()<=S
        for s in range(int(k+alpha==0),4-k-alpha):
            if k+max(alpha,beta)+s+t<3:continue
            L=endpoint_slice(D[k+alpha,s],k,alpha)
            if not len(L):continue
            assert 0<=L.min() and L.max()<=2*S
            # L(a,b,y) R(b,a,z,o) B(a,b,y,z). Sum a,y,z; keep b,o.
            C=ceilprod(L[:,None,:,:,:,None,None],R.transpose(0,2,1,3,4)[None,:,:,:,None,:,:])
            assert 0<=C.min() and C.max()<=2*S and 128*S*S<2**63
            F=(np.einsum('lmabyzo,nabyz->nlmbo',C,B)+S-1)//S
            A=F.reshape(-1,4)
            assert 0<=A.min() and A.max()<=16*S
            vals=(A@V).max(1)
            seen+=len(vals)
            peak=max(peak,int(np.max(vals[vals<S*S],initial=0)))
            for j in np.flatnonzero(vals>=S*S):
                assert (e,k,alpha,beta,s,t,len(R))==(0,1,1,0,1,0,1)
                i,h=divmod(int(j),len(L))
                hits.append((i,h))
                assert A[j,2]<811*S//1000 and A[j,3]<188*S//1000
                print('exact P row',e,i,h,A[j].tolist())
    if e:assert not hits
    else:check_ties(tags,passed,M,U,W,D,hits)
    print('e, cases, exact, max strict, denominator',e,seen,len(hits),peak,S*S)
    return seen

def main():
    if len(sys.argv)!=3:raise SystemExit('Usage: python3 -B pendant.py cactus.json parallel.json')
    a,b=[open(u,'rb').read()for u in sys.argv[1:]]
    assert hashlib.sha256(a).hexdigest()=='5b90e09fb9be461d51ff43976a294a6cdb23dd5c409060a03b43c0aa2e4ccb53'
    assert hashlib.sha256(b).hexdigest()=='05e709a269f551a368fd26dacb07807a537a90d9002d2a13516a3881011d7c88'
    tags,passed=alphabet(a)
    V=scaled([[ceildiv(x*units*S,d) for x in t]for t,d in vertices()]).T
    assert V.shape==(4,82) and 0<=V.min() and V.max()<=S
    print('total',sum(block(tags,passed,json.loads(b)[e],e,V) for e in (0,1)))
if __name__=='__main__':main()
