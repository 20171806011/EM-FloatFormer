from pivot2 import *
from band import truth
def valid_rows():
    allf=truth(3)
    return sorted(set(tuple(((f>>i)&1)+2*((f>>(i+4))&1) for i in range(4)) for f in allf))
TYPES=valid_rows()
def typ(g):
    if g=='z':return [0]
    if g=='o':return [3]
    raise ValueError()
def opt2(t):
    out=[]
    if t==1:
        out+=[(1,0,np.array([1,q*r])/B),(1,3,np.array([r,q])/B)]
    for s in range(1<<t):
        tt=sum((2-(s>>j&1))<<(2*j) for j in range(t))
        for h in range(6):
            for l in range(6-h):
                out.append((t+h+l-1,tt,group(t,s,h,l)))
    keep=[]
    for v in sorted(out,key=lambda a:(a[0],-sum(a[2]))):
        if any(w[1]==v[1] and np.all(w[2]>=v[2]-1e-14) for w in keep):continue
        keep.append(v)
    return keep
opt2=lru_cache(None)(opt2)
def profiles2(n,sig=False):
    X=np.arange(1<<n)
    for groups in pv.partitions(tuple(range(n))):
        vec=np.ones((1,len(X)))
        cost=np.zeros(1,int)
        tps=np.zeros(1,int)
        vset=[opt2(len(G)) for G in groups]
        for G,opt in zip(groups,vset):
            idx=[pv.proj(x,G) for x in X]
            W=np.array([w[2] for w in opt])[:,idx]
            vec=(vec[:,None,:]*W[None,:,:]).reshape(-1,len(X))
            cost=(cost[:,None]+np.array([w[0] for w in opt])).ravel()
            tps=(tps[:,None]+np.array([sum((w[1]>>(2*i)&3)<<(2*j) for i,j in enumerate(G)) for w in opt])).ravel()
        yield vec*c**np.maximum(0,cost[:,None]-2),tps,groups
def gettop(n,include=None):
    cand=[(s,v) for s,v in all_g(n) if not include or include(s)]
    nm=np.array([e[1] for e in cand])
    v=np.stack([q**b.bit_count()*r**((nm^b)%2+((nm^b)>>1)) for b in range(4)],axis=1)
    maxs=np.zeros((4**n,4*len(cand)),float)
    count=0
    for a,y,grp in profiles2(n):
        count+=len(y)
        high=a@v.reshape(-1,1<<n).T
        np.maximum.at(maxs,y,high)
    maxs*=(B/P)**2
    best=maxs.max(axis=0).reshape(-1,4)
    scores=best.sum(axis=1)
    print('n',n,len(cand),'configs',count,'survive',sum(scores>=1-1e-10),'max',max(scores),flush=True)
    return [(cand[j],maxs[:,4*j:4*j+4]) for j in np.argsort(-scores) if scores[j]>1-1.e-10]
def dp(maxs,n,cut=1,rows=TYPES):
    levels=[maxs]
    while levels[-1].shape[0]>1:levels.append(levels[-1].reshape(4,-1,4).max(axis=0))
    node=np.zeros((1,4),int)
    for t in range(n):
        idx=4**t*np.array(rows)
        out=[]
        for j in range(0,len(node),8000):
            new=(node[j:j+8000,None]+idx).reshape(-1,4)
            val=levels[n-1-t][new,np.arange(4)].sum(axis=1)
            out.append(new[val>=cut-1e-10])
        node=np.concatenate(out)
        if not len(node):break
    vals=maxs[node,np.arange(4)].sum(axis=1)
    return node,vals
def tps(x,n):
    return tuple(''.join('0-+1'[a>>(2*j)&3] for a in x) for j in range(n))
def test():
    print('rows',len(TYPES),'option count',[len(opt2(k)) for k in range(1,7)],flush=True)
    for n in range(1,6):
        for (s,v),u in gettop(n):
            nd,vv=dp(u,n)
            print(s,len(nd),np.max(vv) if len(nd) else '-', 'top',tps(nd[np.argmax(vv)],n) if len(nd) else '-',flush=True)
if __name__=='__main__':test()

