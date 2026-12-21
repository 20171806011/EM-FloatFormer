"""One or several retained private predictions under two adaptive control bits."""
from pv2labels import *
from collections import Counter
from scipy.optimize import linprog
omega=q/(q+r);alpha=group(0,0,2,0)[0]
v0=q*r/B;v1=q*(q+r*r)/P
@lru_cache(None)
def policies(n):
    # Enumerate read shapes on n marked plus three extra bits.
    N=1<<n;vals=range(N)
    ls=[]
    low=[(0.,1.)]
    for cap in [v1,omega]:
        low.append((v0,cap))
    signals=[tuple((x>>i)&1 for x in vals) for i in range(n)]
    tables=[tuple([0]*N),tuple([1]*N)]+signals+[tuple(1-y for y in t) for t in signals]
    # Unmarked literal 2,3. The unmarked decision can involve arbitrary new bits.
    tables.extend([tuple([2]*N),tuple([3]*N)])
    tags=[]
    for i in range(2):
        a,h=low[i+1]
        tags.append([(0.,0.),(1.,1.),(a,h),(1-h,1-a)])
    tags=list(zip(*tags));classes={z:j for j,z in enumerate(tags)}
    def combine(l,r0):
        vec=[]
        for k,((a,b),(y,z)) in enumerate(zip(tags[l],tags[r0])):
            L,H=low[k+1]
            vec.append((min(a+(y-a)*L,a+(y-a)*H),max(b+(z-b)*L,b+(z-b)*H)))
        z=tuple(vec)
        if z not in classes:classes[z]=len(tags);tags.append(z)
        return classes[z]
    rows=[]
    for a,b in product(tables,repeat=2):
        rows.append(tuple(combine(x,y) for x,y in zip(a,b)))
        for s in signals:
            rows.append(tuple(b[i] if z else a[i] for i,z in enumerate(s)))
    return np.unique(np.array(rows),axis=0),np.array(tags).transpose(1,0,2)
def optimistic(g,b,p0,j,h,l,strict=True):
    # normalized target j rank scores before multiplying other groups.
    n=len(g).bit_length()-1
    T=p0[2]
    I,s=T[j]
    t=len(I)
    z=np.array([(pv.proj(u,I)^s).bit_count() for u in range(len(g))])
    hi=h+l
    if t+hi>0:
        F=q**np.array([pv.proj(u,I).bit_count() for u in range(len(g))])/(P*B**(t-1))
        grouped=group(t,s,h,l)[[pv.proj(u,I) for u in range(len(g))]]
    else:
        F=np.ones_like(g,float)/B
        grouped=np.ones_like(g,float)
    # after giving up guesses of other private components, their per-coordinate
    # conditional probabilities are in [v0,omega]; if all simple: [v0,v1].
    T,tag=policies(n)
    if not hi:
        lo,up=tag[0 if strict else 1].T[:,:,None]
        h0=F*r**z
        h1=F*q*r**(t-z)
        a=h0+h1*r;b2=h0*r+h1
        V=np.maximum(a+(b2-a)*lo,a+(b2-a)*up)
    else:
        lo,up=tag[1].T[:,:,None]
        h0=F*r**z*delta**l
        h1=F*q*r**(t-z)*delta**h
        V=h0*(1-(1-r)*lo)+h1*(r+(1-r)*up)
    return np.minimum(1.,V/grouped)
def robust(g,b,p0,j,extras,strict=True):
    I,s=p0[2][j]
    h,l=extras[j]
    if I:
        return optimistic(g,b,p0,j,h,l,strict)
    base=optimistic(g,b,p0,j,0,0,strict)
    e=p0[3]+sum(sum(z) for z in extras)
    if e<=2:base*=c
    other=optimistic(g,b,p0,j,1,0,strict)
    val=np.maximum(base,other)
    if not strict:
        for h,l in [(0,1),(2,0),(0,2),(1,1)]:
            val=np.maximum(val,optimistic(g,b,p0,j,h,l,strict)*group(0,0,h,l)[0])
    return val
def best_loss(hits,maylp=False,threshold=1.):
    # hits[phase][target,policy] losses in the phase
    if not len(hits[0]):return 0
    J,N=hits[0].shape
    if not J:return 0
    masks=np.arange(1,16)
    co=(masks[:,None]>>np.arange(4))&1
    vals=(co@np.stack(hits).reshape(4,-1)).reshape(15,J,N).min(axis=2)
    v=np.r_[0,vals.max(axis=1)]
    score=max(v+v[::-1])
    if maylp and score<=threshold+1.e-10:
        # fallback on LP
        a=np.stack(hits,axis=-1)
        ids=[]
        for mat in a:
            picks=[j for j in range(N) if not np.any(np.all(mat<mat[j]-1.e-12,axis=1))]
            ids.append(np.unique(mat[picks],axis=0))
        A=np.zeros((sum(map(len,ids))+4,J*5));b=np.zeros(len(A))
        A[:4,:4*J]=np.tile(np.eye(4),(1,J));b[:4]=1.
        k=4
        for j,m in enumerate(ids):
            A[k:k+len(m),4*j:4*j+4]=-m
            A[k:k+len(m),4*J+j]=1
            k+=len(m)
        sol=linprog(np.r_[np.zeros(J*4),-np.ones(J)],A,b,bounds=(0,None))
        if sol.success:score=max(score,-sol.fun)
    return score
def run(only_primary=False,maylp=False,show=1):
    bad=Counter();allcnt=Counter()
    for s,g,rows,l,terms,best in candlist():
        n=len(rows)
        J=len(terms[0][2]);pol,tag=policies(n)
        X=np.arange(len(g))
        opts=[]
        for b,p0 in enumerate(terms):
            vals=phase_values(g,b,p0,pad=2)
            opts.append([op for op in vals if op[0]+sum(best)-best[b]>=1-1e-10])
        worst=-5
        cnt=allc=0
        memo={}
        for ix in product(*(range(len(o)) for o in opts)):
            if only_primary and sum(ix)>0:continue
            S=sum(opts[b][k][0] for b,k in enumerate(ix))
            if S<1-1e-10:continue
            losses=[]
            for b,k in enumerate(ix):
                tot,ext,wx=opts[b][k]
                strict=not any(sum(z) for z in ext) and S-(1-alpha)*tot<1-1e-10
                key=b,k,strict
                if key not in memo:
                    score=[]
                    for j in range(J):
                        val=robust(g,b,terms[b],j,ext,strict)
                        loss=(1-val[pol,X])@wx
                        score.append(loss)
                    memo[key]=np.array(score)
                losses.append(memo[key])
            sol=best_loss(losses,maylp,S-1)
            allc+=1
            if S-sol>=1-1e-9:
                cnt+=1
                if S-sol>worst:
                    worst=S-sol
                    sig=ix,S,sol
        allcnt[s]+=allc
        if cnt:
            bad[s]+=cnt
            if show and (bad[s]==cnt or s[0][0]==3):print('bad',s,fmt(rows,l),cnt,allc,worst,sig,flush=True)
    print('cnt',sum(allcnt.values()),'bad',sum(bad.values()),bad,flush=True)
if __name__=='__main__':
    for t in (True,False):run(t)

