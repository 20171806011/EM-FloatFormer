from pv2hold import *
from functools import lru_cache
from itertools import product,combinations
@lru_cache(None)
def pcatalog(n):
    # 3 unmarked positions, truth tables indexed z from 0 to 7
    fs=np.array(truth(3))
    idx={int(v):j for j,v in enumerate(fs)}
    rows0=sorted(truth(n+3))
    X=np.arange(1<<n)
    rows=[]
    for f in rows0:
        out=[idx[(f>>(8*i))&255] for i in X.tolist()]
        rows.append(out)
    # Lexico orbits under the 3 unmarked positions.
    acts=[]
    for p0 in permutations(range(3)):
        ids=[pv.proj(x,p0) for x in range(8)]
        acts.append([idx[sum((int(t)>>u&1)<<j for j,u in enumerate(ids))] for t in fs])
    rows=np.array([v for v in rows if all(v<=[act[u] for u in v] for act in acts)])
    def truncate(f,i,z):
        return sum(((f>>((t&~(1<<i))|(z<<i)))&1)<<t for t in range(8))
    @lru_cache(None)
    def bound(f,cap):
        if f==0 or f==255:return f/255,f/255
        i=next(i for i in range(3) if truncate(f,i,0)!=truncate(f,i,1))
        a,b=bound(truncate(f,i,0),cap)
        c0,d=bound(truncate(f,i,1),cap)
        return min((1-v0)*a+v0*c0,(1-cap)*a+cap*c0),max((1-v0)*b+v0*d,(1-cap)*b+cap*d)
    rate=np.empty((2,4,2,2,len(fs)),float)
    for u,cap in enumerate([v1,omega]):
        for i,z in product(range(4),range(2)):
            rate[u,i,z]=np.array([bound(truncate(int(f),i,z) if i<3 else int(f),cap) for f in fs]).T
    return rows,rate,fs
def scorephase(g,b,p0,op,j,k):
    # upper-bound weighted penalty on an actual common reverse guess G_j
    Z,extras,wx=op
    n=len(g).bit_length()-1
    pol,rate,fs=pcatalog(n)
    X=np.arange(1<<n)
    I,s=p0[2][j]
    t=len(I)
    h,l=extras[j]
    if h+l:
        return np.zeros(len(pol))
    tight=not any(a+y for a,y in extras)
    def apply(v):return v[pol,X]@wx
    def base(a,b):
        # a,b weighted guesses 0,1 per marked x
        M=np.maximum(a,b)
        d0=1-(a/M)**k;d1=1-(b/M)**k
        vals=[]
        for mode in (0,1) if tight else (1,):
            lo,hi=rate[mode,3,0]
            v=d0[None,:]*(1-hi[:,None])+d1[None,:]*lo[:,None]
            z=apply(v)
            if mode==1 and tight:z=(1-alpha)*Z+alpha*z
            vals.append(z)
        return np.min(vals,axis=0)
    if t:
        z=np.array([(pv.proj(u,I)^s).bit_count() for u in X])
        a=r**z+q*r**(t-z+1)
        b=r**(z+1)+q*r**(t-z)
        return base(a,b)
    vals=[]
    # True private address unused
    aa=base(np.ones(len(X)),delta*np.ones(len(X)))
    e=p0[3]+sum(sum(z) for z in extras)
    if e<=2:aa=(1-c)*Z+c*aa
    vals.append(aa)
    # True private address single regular unseen positive.
    a0=(r+q*r)/(1+q*r*r)
    a1=(r+q*r)/(q+r*r)
    costs=np.array([(1-v1)*(1-a0**k),v1*(1-a1**k)])
    for i in range(4):
        sw=[]
        for mode in (0,1) if tight else (1,):
            v=costs[0]*rate[mode,i,0,0]+costs[1]*(1-rate[mode,i,1,1])
            z=v[pol]@wx
            if mode==1 and tight:z=(1-alpha)*Z+alpha*z
            sw.append(z)
        vals.append(np.min(sw,axis=0))
    # other private group of unmarked positions
    vals.append((1-alpha)*Z*np.ones(len(pol)))
    return np.min(vals,axis=0)
def power_ub(loss,n,J,S,force=(),verbose=False):
    # loss[b][j][k-1,p] ; each phase each coordinate p
    if not J:return 0
    vals=np.array(loss)
    N=vals.shape[-1]
    for j,truthid in force:
        vals[:,j,:,truthid]=1.0
    def get(x):return np.min(x,axis=-1)
    out=0.
    for j in range(J):
        out=max(out,min(vals[:,j,0,:].sum(axis=0)))
    if out>S-1+1.e-8:return out
    for i,j in combinations(range(J),2):
        a,b=vals[:,i,0,:],vals[:,j,0,:]
        c,d=vals[:,i,1,:]/2,vals[:,j,1,:]/2
        # each phase solely choose i, j, or mix equally
        C=np.array(list(product([0,1,2],repeat=4)))
        li=(C==0)@a+(C==2)@c
        lj=(C==1)@b+(C==2)@d
        out=max(out,max(get(li)+get(lj)))
        if out>S-1+1e-8:return out
    for sel in combinations(range(J),3):
        out=max(out,sum(min(vals[:,i,2,:].sum(axis=0)) for i in sel)/3)
    return out
def candidates(maxn=5,exact_g=True):
    for s,g,rows,l,terms,best in candlist(nmax=maxn):
        n=len(rows);J=len(terms[0][2])
        pol,tag=policies(n)
        X=np.arange(len(g))
        opts=[]
        for b,p0 in enumerate(terms):
            vals=phase_values(g,b,p0,pad=2)
            opts.append([op for op in vals if op[0]+sum(best)-best[b]>=1-1e-10])
        memo={}
        for ix in product(*(range(len(o)) for o in opts)):
            S=sum(opts[b][k][0] for b,k in enumerate(ix))
            if S<1-1e-10:continue
            if exact_g:
                losses=[]
                for b,k in enumerate(ix):
                    tot,ext,wx=opts[b][k]
                    strict=not any(sum(z) for z in ext) and S-(1-alpha)*tot<1-1e-10
                    key=b,k,strict
                    if key not in memo:
                        score=[]
                        for j in range(J):
                            val=robust(g,b,terms[b],j,ext,strict)
                            score.append((1-val[pol,X])@wx)
                        memo[key]=np.array(score)
                    losses.append(memo[key])
                if S-best_loss(losses)<1-1e-9:continue
            yield s,g,rows,l,terms,ix,[opts[b][k] for b,k in enumerate(ix)],S
def main():
    count=0;bad=Counter()
    for s,g,rows,l,terms,ix,opts,S in candidates():
        n=len(rows)
        J=len(terms[0][2])
        count+=1
        vals=[[[scorephase(g,b,terms[b],op,j,k) for k in range(1,4)] for j in range(J)] for b,op in enumerate(opts)]
        loss=power_ub(vals,n,J,S)
        if S-loss>1-1e-9:
            bad[s]+=1
            if bad[s]<=5:print('bad',s,fmt(rows,l),ix,S,loss,S-loss,flush=True)
    print('phase2',count,'bad',sum(bad.values()),bad)
if __name__=='__main__':main()

