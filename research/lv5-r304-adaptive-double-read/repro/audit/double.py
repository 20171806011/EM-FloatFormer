#!/usr/bin/env python3
"""Integer certificate for the two-control theorem (see DOUBLE.md).
Python >=3.10, NumPy int64 only. Needs ../inequality/pivot.py.
Run without -O. All probability and cost upper bounds are rounded out.
"""
import sys
from pathlib import Path
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import defaultdict,Counter
from math import prod
from fractions import Fraction as F
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'inequality'))
import pivot as p
assert __debug__
U=10**8
D=p.D
I64=np.int64
assert 128*U**2<2**63
def ceil(n,d):return (n+d-1)//d
def up(x):return ceil(x.numerator*U,x.denominator)
def dn(x):return x.numerator*U//x.denominator
def coarse(a):return ceil(a*U,D)
def arr(a):return np.array(a,dtype=I64)
C=coarse(p.C)
alpha=coarse(p.alpha)
q,r,ql,rl=p.q,p.r,p.ql,p.rl
assert 0<C<U and 0<alpha<U
def truth(d):
    # exact masks, index x = sum_i x_i 2^i
    N=1<<d;full=(1<<N)-1
    mask=[sum(1<<x for x in range(N) if x>>i&1) for i in range(d)]
    L=[0]+mask
    L+=[full^a for a in L]
    return sorted({a&v|(full^a)&u for a in mask for u,v in product(L,repeat=2)})
def all_g(n):
    for a in range(4):
        for b in range(a+1):
            j=a+b-n
            if not 0<=j<=b:continue
            # first a-j private marks, j shared marks, b-j private marks.
            X=tuple(range(a-j));Y=tuple(range(a-j,a));Z=tuple(range(a,n))
            actions=[]
            for x,y,z in product(permutations(X),permutations(Y),permutations(Z)):
                for sw in range(1+(a==b)):
                    w=(z+y+x) if sw else (x+y+z)
                    actions.append(([p.proj(t,w) for t in range(1<<n)],sw))
            seen=set()
            for f,g in product(p.trees(a),p.trees(b)):
                v=tuple(f[x%len(f)]+2*g[x>>(a-j)] for x in range(1<<n))
                if v in seen:continue
                for ids,sw in actions:
                    seen.add(tuple([0,2,1,3][v[i]] if sw else v[i] for i in ids))
                yield v
@lru_cache(None)
def base(g,b):
    return tuple(p.upper((p.bh/p.pl)**2*q**b.bit_count()*r**(y^b).bit_count()) for y in g)
@lru_cache(None)
def const(sign):
    return (p.upper(r**sign/p.bl),p.upper(q*r**(1-sign)/p.bl))
@lru_cache(None)
def simple(t):
    # Dominance is used only for coarse screening, with the same column type.
    A=[]
    if t==1:A+=[(1,0,const(0)),(1,3,const(1))]
    for s in range(1<<t):
        tag=sum((2-(s>>i&1))<<(2*i) for i in range(t))
        for h in range(p.H+1):
            for l in range(p.H+1-h):
                A.append((t+h+l-1,tag,p.group(t,s,h,l)))
    keep=[]
    for a,b,v in sorted(A,key=lambda z:(z[0],-sum(z[-1]))):
        if any(d==b and c<=a and all(x<=y for x,y in zip(v,w)) for c,d,w in keep):continue
        keep.append((a,b,v))
    assert all(0<z<=D for a,b,v in keep for z in v)
    return keep

def coarse_profiles(n):
    N=1<<n
    powers=arr([ceil(p.C**k*U,D**k) for k in range(6*n+1)])
    assert powers.max()<=U
    for partition in p.partitions(tuple(range(n))):
        vec=np.full((1,N),U,dtype=I64)
        cost=arr([0]);tag=arr([0])
        for J in partition:
            options=simple(len(J))
            W=arr([[coarse(u) for u in v] for a,b,v in options])[:,[p.proj(x,J) for x in range(N)]]
            vec=ceil(vec[:,None,:]*W[None,:,:],U).reshape(-1,N)
            cost=(cost[:,None]+arr([a for a,b,v in options])).ravel()
            inc=arr([sum((b>>(2*i)&3)<<(2*j) for i,j in enumerate(J)) for a,b,v in options])
            tag=(tag[:,None]+inc).ravel()
        vec=ceil(vec*powers[np.maximum(0,cost-2),None],U)
        assert vec.max()<=U
        yield vec,tag

def top(n):
    gs=list(all_g(n))
    W=arr([[coarse(u) for u in base(g,b)] for g in gs for b in range(4)]).T.copy()
    assert 0<W.min() and W.max()<=U
    best=np.zeros((4**n,len(gs)*4),dtype=I64)
    count=0
    for V,t in coarse_profiles(n):
        # Each entry of V@W sums <=64 products of size <=U^2.
        count+=len(V)
        np.maximum.at(best,t,ceil(V@W,U))
    scores=best.max(axis=0).reshape(-1,4).sum(axis=1)
    print('screen: d forms profiles surviving upper/U',n,len(gs),count,int(sum(scores>=U)),int(max(scores)),flush=True)
    return [(g,best[:,4*j:4*j+4]) for j,g in enumerate(gs) if scores[j]>=U]

def catalog():
    # A control-dependent depth-two tree has <=2 noncontrol addresses.
    valid=defaultdict(set)
    for f in truth(4):
        row=[];ids=[];seen={}
        for b in range(4):
            code=sum((f>>(b+4*z)&1)<<z for z in range(4))
            if code not in (0,15,10,5,12,3):break
            row.append({0:0,15:3,10:2,5:1,12:2,3:1}[code])
            if code in (0,15):ids.append(0)
            else:
                t=seen.setdefault(min(code,15-code),len(seen)+1)
                ids.append(t if code in (10,12) else -t)
        else:valid[tuple(row)].add(tuple(ids))
    assert len(valid)==62
    return valid
CAT=catalog()
def compatible(prof,n):
    # First enumerate the constant/sign types of the four columns jointly.
    levels=[prof]
    while len(levels[-1])>1:levels.append(levels[-1].reshape(4,-1,4).max(axis=0))
    nodes=np.zeros((1,4),dtype=I64)
    for i in range(n):
        a=(nodes[:,None]+arr(sorted(CAT))[None,:,:]*4**i).reshape(-1,4)
        totals=levels[n-1-i][a,np.arange(4)].sum(axis=1)
        nodes=a[totals>=U]
    for v in nodes:
        yield tuple(tuple((int(x)>>(2*i))&3 for x in v) for i in range(n))

def labels(rows,used=0):
    if not rows:
        yield ()
        return
    for ls in sorted(CAT[rows[0]]):
        k=max(map(abs,ls))
        for s in range(k+1):
            for w in permutations(range(1,used+s+1),k):
                if [i for i in w if i>used]!=list(range(used+1,used+s+1)):continue
                a=tuple((1 if z>0 else -1)*w[abs(z)-1] if z else 0 for z in ls)
                for rest in labels(rows[1:],used+s):yield (a,)+rest

def layout(rows,l,b):
    n=len(rows)
    J=max(max(map(abs,r0)) for r0 in l)
    fixed=tuple((i,int(rows[i][b]==3)) for i in range(n) if not l[i][b])
    T=[]
    for j in range(1,J+1):
        I=tuple(i for i in range(n) if abs(l[i][b])==j)
        s=sum(int(l[i][b]<0)<<h for h,i in enumerate(I))
        T.append((I,s))
    e=len(fixed)+sum(max(0,len(I)-1) for I,s in T)
    return fixed,tuple(T),e

@lru_cache(None)
def full_column(g,b,shape,cut=-1):
    fixed,T,e=shape
    X=range(len(g))
    v=[a*prod(const(s)[x>>i&1] for i,s in fixed) for x,a in enumerate(base(g,b))]
    lists=[]
    for I,s in T:
        if not I:
            lists.append([(0,0,[D]*len(g))])
            continue
        items=[];idx=[p.proj(x,I) for x in X]
        for h in range(p.H+1):
            for l in range(p.H+1-h):
                w=p.group(len(I),s,h,l)
                items.append((h,l,[w[i] for i in idx]))
        if cut<0: # Upper bound at a prescribed set partition.
            tag=sum((2-(s>>j&1))<<(2*j) for j in range(len(I)))
            allowed={tuple(w[i] for i in idx) for a,b0,w in simple(len(I)) if b0==tag}
            items=[a for a in items if tuple(a[2]) in allowed]
            assert items
        lists.append(items)
    out=[]
    # With a nonnegative cutoff, include every extension. The envelopes are
    # only used to prune subtrees whose total is already too small.
    envelope=[[1]*len(g)]
    for items in lists[::-1]:
        envelope.append([z*max(w[x] for h,l,w in items) for x,z in enumerate(envelope[-1])])
    def visit(i,v,e,ext):
        k=max(0,e-2)
        numer=U*p.C**k
        den=D**(k+1+len(fixed)+len(T))
        bounds=[ceil(z*numer*w,den) for z,w in zip(v,envelope[len(T)-i])]
        total=sum(bounds)
        if total<cut:return
        if i==len(T):
            assert 0<total<=2*U
            out.append((total,ext,arr(bounds)))
            return
        for h,l,w in lists[i]:
            visit(i+1,[x*y for x,y in zip(v,w)],e+h+l,ext+((h,l),))
    visit(0,v,e,())
    return sorted(out,key=lambda z:-z[0])

# Conditional probabilities over unseen inputs to a retained private guess.
vmin=ql*rl/p.bh
vmax=q*(q+r*r)/p.pl
vsmall=ql*(ql+rl*rl)/(1+q*q+2*q*r*r)
vwide=q/(ql+rl)
assert 0<vmin<vsmall<=vmax<vwide<1
def restrict(f,i,z):
    return sum((f>>((u&~(1<<i))|(z<<i))&1)<<u for u in range(8))
@lru_cache(None)
def interval(f,v):
    if f in (0,255):return F(f//255),F(f//255)
    i=next(i for i in range(3) if restrict(f,i,0)!=restrict(f,i,1))
    a,b=interval(restrict(f,i,0),v)
    c,d=interval(restrict(f,i,1),v)
    return min(a+(c-a)*t for t in (vmin,v)),max(b+(d-b)*t for t in (vmin,v))
@lru_cache(None)
def catalog_g(n):
    fs=truth(3)
    index={f:j for j,f in enumerate(fs)}
    # A retained prediction has at most three unseen arguments. Quotient
    # their permutations, always relabeling all marked assignments at once.
    acts=[]
    for z in permutations(range(3)):
        ids=[p.proj(x,z) for x in range(8)]
        acts.append([index[sum((t>>u&1)<<j for j,u in enumerate(ids))] for t in fs])
    pol=[]
    for f in truth(n+3):
        vec=[index[(f>>(8*x))&255] for x in range(1<<n)]
        if all(vec<=[a[t] for t in vec] for a in acts):pol.append(vec)
    rate=np.empty((2,4,2,2,len(fs)),dtype=I64)
    for mode,cap in enumerate((vmax,vwide)):
        for i,z in product(range(4),range(2)):
            for j,f in enumerate(fs):
                lo,hi=interval(restrict(f,i,z) if i<3 else f,cap)
                # Lower bounds on Pr(1),Pr(0), respectively.
                rate[mode,i,z,:,j]=[dn(lo),dn(1-hi)]
    assert rate.min()>=0 and rate.max()<=U
    return arr(pol),rate,arr(fs)

def direct_core(g,rows):
    # Remove a closed copy pair, or a closed AND using both controls.
    for t in (0,1):
        for i,row in enumerate(rows):
            if all(z==(b>>t&1)*3 for b,z in enumerate(row)) and all((y>>t&1)==(x>>i&1) for x,y in enumerate(g)):return 'P'
    if len(rows)==2 and g==(0,0,0,3) and all(z==(0,0,0,3) for z in rows):return 'A'
    return ''
@lru_cache(None)
def locks(g,rows,l):
    # A retained prediction completing an AND is already covered by peeling.
    n=len(rows)
    pol,_,fs=catalog_g(n)
    bans=[]
    for t in range(2):
        for i,k in combinations(range(n),2):
            if not all((y>>t&1)==((x>>i&1)&(x>>k&1)) for x,y in enumerate(g)):continue
            tag=tuple(2*(b>>t&1) for b in range(4))
            if rows[i]!=tag or rows[k]!=tag:continue
            j=l[i][1<<t]
            if j<=0 or any(l[v][b]!=j*(b>>t&1) for v in (i,k) for b in range(4)):continue
            idx=np.flatnonzero(np.all(fs[pol]==255*((arr(g)>>t)&1)[None,:],axis=1))
            assert len(idx)==1
            bans.append((j-1,int(idx[0])))
    return tuple(bans)

# Loss of keeping one common, legal guess. Every entry is rounded down.
def trim(z):return max(0,U-up(z))
@lru_cache(None)
def wrong(t,a,k):
    if not t:return 0,trim(p.delta**k)
    def w(qq,rr,g):
        return rr**(a+g)+qq*rr**(t-a+1-g)
    return tuple(trim((w(q,r,g)/w(ql,rl,1-g))**k) for g in (0,1))
@lru_cache(None)
def singleton_loss(k):
    # singleton optimal raw bit has distribution Bern(v1)
    c0=(r+q*r)/(1+ql*rl**2)
    c1=(r+q*r)/(ql+rl**2)
    assert max(c0,c1)<1
    return dn((1-vmax)*(1-c0**k)),dn(vsmall*(1-c1**k))
def charge(Z,z,a):
    # Z - a/U * (Z-z), with a an upper bound.
    return Z-ceil(a*(Z-z),U)

def score(n,shape,op,j,k):
    Z,extras,wx=op
    pol,rate,fs=catalog_g(n)
    assert int(wx.sum())==Z and min(wx)>=0 and Z<=2*U
    I,s=shape[1][j]
    if sum(extras[j]):return np.zeros(len(pol),dtype=I64)
    normal=not any(h+l for h,l in extras)
    modes=[0,1] if normal else [1]
    t=len(I)
    # Constant or marked argument group. All unseen bits are nuisance.
    costs=arr([wrong(t,(p.proj(x,I)^s).bit_count(),k) for x in range(1<<n)])
    assert costs.min()>=0 and costs.max()<=U
    vals=[]
    for mode in modes:
        lo,co=rate[mode,3,0]
        d=(costs[:,0]*co[:,None]+costs[:,1]*lo[:,None])//U
        z=(d[pol,np.arange(1<<n)]@wx)//U
        if mode==1 and normal:z=charge(Z,z,alpha)
        vals.append(z)
    loss=np.minimum.reduce(vals)
    if t:return loss
    # t=0. Address j is unused, a positive singleton or a nonstandard group.
    e=shape[2]+sum(h+l for h,l in extras)
    if e<=2:loss=charge(Z,loss,C)
    c0,c1=singleton_loss(k)
    for i in range(4): # possible alias of the singleton with the unseen inputs
        for mode in modes:
            d=(c0*rate[mode,i,0,0]+c1*rate[mode,i,1,1])//U
            z=(d[pol]@wx)//U
            if mode==1 and normal:z=charge(Z,z,alpha)
            loss=np.minimum(loss,z)
    return np.minimum(loss,((U-alpha)*Z)//U)

CHOICES=arr(list(product([0,1,2],repeat=4)))
AL=arr(CHOICES==0);AR=arr(CHOICES==1);AB=arr(CHOICES==2)
def joint_loss(table,ban,total):
    # Minimise separately over each coordinate's complete legal truth tables.
    if not table[0].size:return 0
    losses=np.stack(table)
    assert losses.min()>=0 and losses.max()<=2*U
    J=losses.shape[1]
    cols=[]
    for j in range(J):
        skip=[k for i,k in ban if i==j]
        cols.append(np.delete(losses[:,j,:,:],skip,axis=2))
    def get(a):return int(a.sum(axis=0).min())
    out=max(get(a[:,0]) for a in cols)
    if total-out<U-100:return out
    # Each column can use j, l, or both with exponent two.
    for x,y in combinations(cols,2):
        A=2*(AL@x[:,0])+AB@x[:,1]
        B=2*(AR@y[:,0])+AB@y[:,1]
        z=int((A.min(axis=1)+B.min(axis=1)).max())//2
        out=max(out,z)
        if total-out<U-100:return out
    for sel in combinations(cols,3):
        out=max(out,sum(get(x[:,2]) for x in sel)//3)
    return out

def main():
    p.check_unmarked()
    totals=Counter()
    worst=0
    for n in range(7):
        forms=top(n)
        stage=Counter()
        for g,prof in forms:
            for rows in compatible(prof,n):
                stage['type']+=1
                for l in labels(rows):
                    stage['label']+=1
                    terms=[layout(rows,l,b) for b in range(4)]
                    best=[full_column(g,b,T)[0][0] for b,T in enumerate(terms)]
                    S=sum(best)
                    if S<U:continue
                    stage['near']+=1
                    assert min(best)>=S-U
                    opts=[full_column(g,b,T,max(0,U-S+best[b])) for b,T in enumerate(terms)]
                    core=direct_core(g,rows)
                    ban=locks(g,rows,l)
                    memo={}
                    for ix in product(*(range(len(o)) for o in opts)):
                        total=sum(o[i][0] for o,i in zip(opts,ix))
                        if total<U:continue
                        stage['config']+=1
                        if core:
                            stage[core]+=1
                            continue
                        vals=[]
                        for b,i in enumerate(ix):
                            if (b,i) not in memo:
                                memo[b,i]=arr([[score(n,terms[b],opts[b][i],j,k) for k in (1,2,3)]
                                              for j in range(len(terms[b][1]))])
                            vals.append(memo[b,i])
                        out=total-joint_loss(vals,ban,total)
                        assert out<U,(n,g,rows,l,ix,total,out,ban)
                        worst=max(worst,out)
                        stage['penalty']+=1
                        stage['with_A_option']+=bool(ban)
        print(' d',n,dict(stage),flush=True)
        totals+=stage
        full_column.cache_clear()
    print('all',dict(totals),'worst integer upper after penalty',worst,'/',U)
    assert 0<worst<U
    print('PASS assuming the certified one-control lemma in ../inequality/pivot.py')
if __name__=='__main__':main()
