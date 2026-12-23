"""Two-control projective relaxation experiments. No statement relies on floating point."""
import sys,os
sys.path.insert(0,'../inequality')
import pivot as pv
import numpy as np
from itertools import combinations,permutations,product
from functools import lru_cache
from math import comb,prod
q=.452635694307432016913
r=.283617917258344563
P=1+q*q+2*q*r*r
B=1+q*r
c=B*B/P
delta=(q+r)/B
@lru_cache(None)
def group(t,s,h,l):
    k=t+h+l
    a=np.array([(x^s).bit_count() for x in range(1<<t)])
    u=np.array([x.bit_count() for x in range(1<<t)])
    if h+l==5:
        return q**u*(r**a*delta**l+q*r**(t-a)*delta**h)/(P*B**(t-1))
    z=np.zeros_like(a,float)
    for i in range(h+1):
        for j in range(l+1):
            d=a+i+l-j
            z+=comb(h,i)*comb(l,j)*q**(i+j)*np.maximum(r**d+q*r**(k-d+1),r**(d+1)+q*r**(k-d))
    return q**u*z/(P*B**(k-1))
@lru_cache(None)
def options(t):
    out=[]
    if t==1:
        out+=[(1,'z',np.array([1,q*r])/B),(1,'o',np.array([r,q])/B)]
    for s in range(1<<t):
        for h in range(6):
            for l in range(6-h):
                out.append((t+h+l-1,f'{s}/{h}/{l}',group(t,s,h,l)))
    keep=[]
    for v in sorted(out,key=lambda a:(a[0],-sum(a[2]))):
        if any(np.all(w[2]>=v[2]-1e-14) for w in keep):continue
        keep.append(v)
    return keep
def unique_g(a,b,c0):
    n=a+b-c0
    I=tuple(range(a-c0))
    J=tuple(range(a-c0,a))
    K=tuple(range(a,n))
    actions=[]
    for s,t,u in product(permutations(I),permutations(J),permutations(K)):
        for sw in range(1+(a==b)):
            h=s+t+u if not sw else u+t+s
            h=np.array([pv.proj(x,h) for x in range(1<<n)])
            actions.append((h,sw))
    seen=set()
    for f,g in product(pv.trees(a),pv.trees(b)):
        v=np.array([f[x&((1<<a)-1)]+2*g[x>>(a-c0)] for x in range(1<<n)])
        if tuple(v) in seen:continue
        for h,sw in actions:
            vv=v[h]
            if sw:vv=(vv>>1)+((vv&1)<<1)
            seen.add(tuple(vv))
        yield ((a,b,c0),sum(v<<i for i,v in enumerate(f)),sum(v<<i for i,v in enumerate(g))),v
def all_g(n):
    for a in range(4):
        for b in range(a+1):
            c0=a+b-n
            if 0<=c0<=b:yield from unique_g(a,b,c0)
def profiles(n,sig=False):
    X=np.arange(1<<n)
    for groups in pv.partitions(tuple(range(n))):
        vec=np.ones((1,len(X)))
        cost=np.zeros(1,int)
        labels=[[]]
        vset=[options(len(G)) for G in groups]
        size=prod(len(opt) for opt in vset)
        for G,opt in zip(groups,vset):
            idx=[pv.proj(x,G) for x in X]
            W=np.array([w[2] for w in opt])[:,idx]
            vec=(vec[:,None,:]*W[None,:,:]).reshape(-1,len(X))
            cost=(cost[:,None]+np.array([w[0] for w in opt])).ravel()
            if sig: labels=[z+[(G,w[1])] for z in labels for w in opt]
        yield vec*c**np.maximum(0,cost[:,None]-2),groups,labels
def examine(n,pr=1):
    cand=list(all_g(n))
    nm=np.array([e[1] for e in cand])
    v=np.stack([q**b.bit_count()*r**((nm^b)%2+((nm^b)>>1)) for b in range(4)],axis=1)
    best=np.zeros((len(cand),4))
    lb=np.array([s for s,x in cand],object)
    count=0
    for a,grp,labels in profiles(n):
        count+=len(a)
        high=(a@v.reshape(-1,1<<n).T).max(axis=0).reshape(-1,4)
        best=np.maximum(best,high)
    best*=(B/P)**2
    scores=best.sum(axis=1)
    print('n',n,len(cand),'configs',count,'survive',sum(scores>=1-1e-10),'max',max(scores),flush=True)
    for j in np.argsort(-scores):
        if pr and scores[j]>0.99999:
            print(' high',cand[j][0],scores[j],best[j],flush=True)
    for key in sorted(set(c[0][0] for c in cand)):
        inds=[j for j,(s,t) in enumerate(cand) if s[0]==key]
        v0=scores[inds]
        hi=inds[np.argmax(v0)]
        print('  group',key,len(inds),'keep',sum(v0>=1-1e-10),'max',max(v0),cand[hi][0][1:],flush=True)
    return cand,best
if __name__=='__main__':
    for n in range(7):examine(n)

