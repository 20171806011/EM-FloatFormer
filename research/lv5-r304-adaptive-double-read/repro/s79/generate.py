"""R304 Supplement 79. Updated from Supplement 77. Search for local certificates with the published master.
Run with Python 3.12 and NumPy/SciPy. The CPU solver may vary across builds.
The verifier uses only the Python standard library and the mathematical tables.
"""
import os
from pathlib import Path
for thread_count in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[thread_count] = '1'
import sys, math, json, time, lzma, base64, hashlib, itertools, types, copy
import numpy as np
import scipy.sparse as sp
from fractions import Fraction as Q
from collections import defaultdict
import verify as v

# Use the menu and entropy optimizer from Supplement 51 with the new constants.
def attach51(src):
    src = src.replace('.11575', '.115').replace('1.1308', '1.13035').replace('.694,', '.697,')
    lib = types.ModuleType('numeric51')
    sys.modules['numeric51'] = lib
    exec(compile(src, 'joint_generate.py', 'exec'), lib.__dict__)
    lib.pair = lib.Pair168(lib.meta['pairs'], q=q, r=r)
    lib.gen162=gen72
    return lib
q, r, c = map(float, v.PARAMS)
gamma = (math.log(c) - 0.5 * math.log(2) - 0.110027864438 * math.log(q)) / math.log(q * r)

# Layer pairs of Supplement 51 are indexed before splitting the two orders.
def order_indices(L):
    start, end, t = (L.onlinelen, L.tra, L.tagN)
    ns = end + (L.k << L.d)
    own = set(range(start + 1, end, 2))
    if L.split == 1:
        own.update(range(ns + 1, ns + end - start, 2))
    if L.split in (-1, 2):
        own.add(ns + 1)
    nt = t + (L.tag.bit_count() << L.d)
    if L.DK[8] == 1 and L.k >= 2:
        own.add(nt + 1)
        if L.split == 1:
            own.add(nt + 3)
    return sorted(own)

def base(name):
    L = g.init188((name, [], q, r, gamma, 99))
    L.f0 = L.x * np.log(q) + (L.x ^ L.f) * np.log(r) - np.log(c)
    L.DK = groupkey(name)
    g.field188(L, Z[:805])
    return L

def add_fees(L, rev, host, blocked):
    d, m, u, t, h, s, recv, tag, var, mask, inc, mode = L.DK
    key = L.DK[:6]
    gate = v.FORMS[d, m]
    delayed = v.is_delayed(key, recv, mask)
    for j, w in enumerate(gate):
        a = m >> (L.y & ~(1 << j)) & 1
        b = m >> (L.y | 1 << j) & 1
        if u >> j & 1:
            left = L.x + 2 * a + 4 * b
            right = L.Y[j] + 2 * L.B[j] + 4 * L.E[j]
            table = np.zeros((8, 8))
            for l in v.TOKENS[w]:
                for k in v.TOKENS[rev[j]]:
                    table[l, k] = v.signed(Z, (w, l), (rev[j], k))
            L.C += table[left, right]
            if delayed:
                L.C += Z[1523 + 8 * left + right]
            if host and j == (0 if d == 2 else 1):
                L.C -= Z[1523 + 8 * right + left]
        if inc >> j & 1 and (delayed or (host and j == (1 if d == 2 else 0))):
            i = 3 * (2 * L.Y[j] + L.G[j]) + 1 + (a ^ b) * (1 - 2 * (L.x ^ a))
            L.C += Z[1587 + i]
    if blocked:
        f = L.f[::2]
        for k in range(3):
            L.price[k] += L.P[k] * Z[1587 + 3 * f + k] + (1 - L.P[k]) * Z[1593 + 3 * f + k]

# Freely choose rates at individual roles. Delayed and blocked are separate flags.
def update_rates(L, rev, host, blocked):
    d, m, u, t, h, s, recv, tag, var, mask, inc, mode = L.DK
    key = L.DK[:6]
    own = order_indices(L)
    pars = np.r_[Z[:31], Z[1599:1702]]
    A, B = map(np.array, zip(*(v.fractions67(key, pars, recv, mode, y) for y in range(1 << d))))
    factor = facA76(L)
    early, _ = v.rank_rates(pars,v.stage_rates(pars,Z),Z)
    early = np.array(early)
    earlyA = np.array([v.fractions67(key, early, recv, mode, y)[0] for y in range(1 << d)])
    for i in own:
        j = i - 1
        if np.max(abs(L.ng[j, 1, :])) > 1e-15:
            L.lam[j] = -L.ng[j, 1] * (1.0 - pars[0] - A[L.y] - factor[j]*(earlyA[L.y]-A[L.y]) - (pars[31] if s != 0 else 0.0))
        else:
            L.lam[j] *= pars[31] / 0.158
        L.lam[i] = 0.0
    for j in range(d):
        if u >> j & 1:
            w = rev[j]
            offset = L.tra + list(L.mt).index(j) * (1 << d)
            p = v.rate67(pars, w)
            p0 = v.rate67(early, w)
            t0 = L.x + 2 * L.B[j] + 4 * L.E[j]
            b = np.array([v.rate67(pars, w, 1 + k) for k in range(8)])[t0]
        elif tag >> j & 1:
            offset = L.tagN + [l for l in range(d) if tag >> l & 1].index(j) * (1 << d)
            unit = inc >> j & 1
            p = (pars[28] + unit * pars[32]) / (2 - unit)
            p0 = (early[28] + unit * early[32]) / (2 - unit)
            b = (pars[29 + L.B[j]] + unit * pars[33 + L.B[j]]) / (2 - unit)
        else:
            continue
        for i, y0 in enumerate((k for k in range(1 << d) if not k >> j & 1)):
            k = offset + i * 2
            coef = 0.5 / (d * math.comb(d - 1, y0.bit_count()))
            L.lam[k] = coef * (p + (p0-p)*factor[k])
            L.lam[k + 1] = coef * b
            if host:
                g0 = 0 if d == 2 else 1
                yy = (1 << d) - 1 if g0 == j else y0
                ctx = (L.y & (yy & ~(1 << g0))) + (L.x << d) + (L.b << d + 1) + (L.e << 2 * d + 1)
                L.subsets[k + 1] = (L.Y[j], np.unique(ctx, return_inverse=True)[1])
    L.lam=L.lam.clip(0.)

def u76(n):return .5**(n+1)/(n+1.)
def s76(n,k):
    return sum((-1)**a*math.comb(n-k,a)*u76(k+a) for a in range(n-k+1))
def facA76(L):
    d,m,u,t,h,split,recv,tag,var,mask,inc,mode=L.DK
    out=np.zeros_like(L.lam)
    n=np.zeros(L.n,dtype=int)
    ix=L.onlinelen
    def add(i,a,b):
        den=1./(1.+a)-1./(1.+b)
        out[i]=np.divide(u76(a)-u76(b),den,out=np.zeros(L.n),where=den>1.e-14)
    for j in sorted(range(d),key=lambda j:(1-(u>>j&1),d==3 and j!=1)):
        k=n+2-(L.B[j]^L.E[j])*(L.typ[j]!=2)
        if u>>j&1:
            add(ix,n,n+1)
            add(ix+2,n+1,k)
            ix+=4
        else:
            add(ix,n,k)
            ix+=2
        n=k
    out[ix]=.5**(n+1)
    assert ix+2==L.tra
    if var==1:
        out[L.onlinelen]=3*s76(2,0)
        out[L.tagN+(L.tag.bit_count()<<d)]=6*s76(2,1)
    for j in range(d):
        if u>>j&1:
            offset=L.tra+list(L.mt).index(j)*(1<<d)
        elif tag>>j&1:
            offset=L.tagN+[i for i in range(d) if tag>>i&1].index(j)*(1<<d)
        else:continue
        for i,a in enumerate(k for k in range(1<<d) if not k>>j&1):
            p=a.bit_count()
            out[offset+2*i]=d*math.comb(d-1,p)*s76(d-1,p)
    return out

def noisy76_list(target,ctx,main,aux,seq=(1.,.35,.08,0.),exact=0.):
 # Each entry encodes H(p0,p1) - H(r*p0,p1), weighted by rate over states.
 n=len(main)
 assert n<=2 and seq[0]==1 and seq[-1]==0
 old=1.
 for j0,new in enumerate(seq[1:]):
    cd=new/old
    drop=np.where(target==0,old,1.)
    if n==0 and new:
        yield target,ctx,drop,cd,.5
        old=new;continue
    for j in range(1<<n):
        rate=1./((1+n)*math.comb(n,j.bit_count()))
        er=s76(n,j.bit_count())
        given=ctx.copy()
        qs=[]
        for i,h in enumerate(main):
            if j>>i&1 and new==0:
                given=2*given+h
            else:
                a=1.-(new if j>>i&1 else old)
                if a>0:qs.append((h,a,i))
        if j+1==1<<n and new==0:
            for y in aux:
                next0=rate/(1+rate)
                er2=u76(int(round(1./rate)))
                yield target,given,drop*(rate-next0),0.,(er-er2)/(rate-next0)
                er=er2
                given=given*2+y;rate=next0
            if rate>exact+1.e-12:yield target,given,drop*(rate-exact),0.,(er-(exact*.5**int(round(1./exact)) if exact else 0.))/(rate-exact)
            continue
        for sa in range(1<<len(qs)):
            w=drop*rate
            code=0
            for i,(h,p,l) in enumerate(qs):
                w=w*(p*(1-h)if sa>>i&1 else 1-p*(1-h))
                if sa>>i&1:code+=1<<l
            if np.any(w>0):yield target,given,w,cd,er/rate
    old=new

def add_signal_layers(L, rev, host, blocked):
    d,m,u,t,h,s,rc,tag,var,mask,inc,mode=L.DK
    key=L.DK[:6]
    delayed=v.is_delayed(key,rc,mask)
    pars=np.r_[Z[:31],Z[1599:1702]]
    ok=L.ok
    x,y,b,e=[a[ok] for a in (L.x,L.y,L.b,L.e)]
    Y,B,E=[a[:,ok] for a in (L.Y,L.B,L.E)]
    fixed=set(range(len(L.lam)))
    fees=[]
    exact=v.exact67(key,rc,mask,var,mode,blocked)/v.R0
    stages=v.stage_rates(pars,Z)
    stages+=v.rank_rates(pars,stages,Z)[1]
    shares=np.array([[v.fractions67(key,p,rc,mode,j)[1] for j in range(1<<d)] for p in stages])
    coef=.5*(1.-pars[0]-shares[:,y])
    def add(entries,weight):
        for bit,ctx,scale,channel,early in entries:
            stage=0 if channel>.3 else 1 if channel>0 else 2
            fees.append((bit,np.unique(ctx,return_inverse=True)[1],(weight[stage]*(1-early)+weight[stage+3]*early)*scale,channel))
    if not delayed:
        head=[];extra=[]
        for j in v.guards(key):
            if t>>j&1:
                head.append(B[j])
                extra.append(E[j]^int(rev[j]=='U'))
            elif h>>j&1:
                head.append(1-(1-B[j])*E[j])
            else:
                head.append(B[j]^E[j])
        cut=1
        if var and len(head)>1:
            if var==2:
                assert np.array_equal(head[0],head[1])
                del head[1]
            else:cut=2
        elif len(head)==1 and extra:cut=2
        seq=head+extra
        add(noisy76_list(x,y,seq[:cut],seq[cut:],exact=exact),coef)
    if exact:
        P=L.P
        a=P*(1. if delayed else v.SURVIVAL[-2]/100.)
        z=1.-P
        assert np.min(a)>0 and np.min(z)>0
        logp=a*np.log(a/(a+z))+z*np.log(z/(a+z))
        earlier=0. if delayed else .5**int(round(1./exact))
        total=coef[2]*(1.-earlier)+coef[5]*earlier
        L.price+=exact*logp*total[None,::2]
    skip=int(d==3) if host else -1
    for j in range(d):
        if j==skip:continue
        if u>>j&1:
            offset=L.tra+list(L.mt).index(j)*(1<<d)
        elif tag>>j&1:
            offset=L.tagN+[l for l in range(d) if tag>>l&1].index(j)*(1<<d)
        else:continue
        fixed.difference_update(range(offset+1,offset+(1<<d),2))
        main=[Y[i] for i in range(d) if i!=j and i!=skip]
        ctx=x+2*b+(e<<(d+1))
        if u>>j&1:
            tok=x+2*B[j]+4*E[j]
            transfer=np.array([[v.rate67(p,rev[j],1+k) for k in range(8)] for p in stages])[:,tok]
        else:
            unit=inc>>j&1
            transfer=np.array([(np.asarray(p)[29+B[j]]+unit*np.asarray(p)[33+B[j]])/(2-unit) for p in stages])
        assert np.max(abs(.5*transfer[2]-L.lam[offset+1]*d))<1.e-10
        add(noisy76_list(Y[j],ctx,main,[]),.5*transfer)
    ix=sorted(fixed)
    L.subsets=[L.subsets[i] for i in ix]+[(a,b) for a,b,c,r in fees]
    L.lam=np.vstack([L.lam[ix]]+[c for a,b,c,r in fees]).clip(0.)
    L.channel=np.r_[np.zeros(len(ix)),np.array([r for a,b,c,r in fees])]

from scipy.linalg.blas import dsyrk
def gen72(L):
    n=L.n; a=np.stack([x for x,b in L.subsets]);b=np.stack([b for x,b in L.subsets]); w=L.lam
    index=b+(np.cumsum(b.max(1)+1)-(b.max(1)+1))[:,None]
    k=index.max()+1; U=np.bincount(index.ravel(),weights=(w>1e-20).ravel()).astype(int)
    ix=np.where((U[index]>=2)&(w>1e-20))
    x0=index[ix];r=ix[1];j=2*x0+a[ix];ww=w[ix]
    large=U>35; largeindex=np.cumsum(large)-1
    flag=large[x0]; h=largeindex[x0[flag]]
    H0=np.zeros((large.sum(),n)); r0=r[flag]; Hx=h*n+r0
    J=np.flatnonzero(~flag)
    order=J[np.argsort(x0[J])]
    u=U[~large];u=u[u>=2]
    ptr=np.cumsum(u)-u
    ii=np.repeat(order,np.repeat(u,u))
    jj=order[np.repeat(ptr,u**2)+(np.arange((u**2).sum())-np.repeat(np.cumsum(u**2)-u**2,u**2))%np.repeat(u,u**2)]
    ok=r[ii]>=r[jj]
    ii=ii[ok];jj=jj[ok]
    pos=r[ii]+n*r[jj]
    hhead=H0.ravel()
    c=L.channel[ix[0]]
    yes=c>0.
    one=j&1>0
    def gh(v,hh=True,retcost=False):
        val=np.bincount(j,weights=ww*v[r],minlength=k*2)
        p=val[j].clip(1.e-280);q=val[j^1]
        log=np.log1p(q/p)
        a=yes&one;b=yes&(~one)
        log[b]-=c[b]*np.log1p((q[b]/p[b])/c[b])
        log[a]-=np.log1p(c[a]*(q[a]/p[a]))
        grad=np.bincount(r,weights=ww*log,minlength=n)
        if retcost:
            full=val.reshape(-1,2)
            return grad,full
        if not hh:return grad
        ell=(1-2*(j&1))*ww*np.sqrt((q/(p+q))/p)
        ell[a]*=np.sqrt((1.-c[a])/(1+c[a]*(q[a]/p[a])))
        ell[b]*=np.sqrt((1.-c[b])*(q[b]/(c[b]*p[b]+q[b])))
        hhead[Hx]=ell[flag]
        H=dsyrk(1.,H0.T,lower=1)
        a=np.bincount(pos,weights=ell[ii]*ell[jj],minlength=n*n).reshape(n,n)
        H+=a.T
        return grad,H
    L.gh=gh
    return gh

def read_order(L,full,opt,vi):
    d,m,u,t,h,s=L.DK[:6]
    host=L.host and not full
    if not full and L.delayed:return []
    x,y,b,e,f=L.x,L.y,L.B,L.E,L.f
    first=[];second=[];late=[];sing=[]
    for j,r in enumerate(L.rev):
        w=b[j];a=e[j];sigma=w^a;val=L.Y[j]
        if r=='-':
            sing.append((j,val+2*full*w,w))
        elif r in 'TU':
            first.append((j,w));second.append((j,a,a))
        else:
            first.append((j,sigma*(1+2*w)))
            if r in 'MN':
                second.append((j,w+(0 if host else 2*(1-sigma)*val),w))
            if r in 'DI' and full:late.append((j,(1-sigma)*(w+2*val),w))
    first.sort(key=lambda v:(d==3 and v[0]!=1,v[0]))
    sing.sort(key=lambda v:(d==3 and v[0]!=1,v[0]))
    before=[(v,2)for j,v,w in sing]+[(v,1)for j,v in first]+[(v,1)for j,v,w in second+late]
    after=[(v,1)for j,v in first]+[(w,1)for j,v,w in second+late]
    if opt:
        after=[(v,1)for j,v in first]+[(w,1)for j,v,w in second if L.rev[j] in "TU"]
    elif full:after+=[(w,2)for j,v,w in sing]
    res=[]
    def run(ctx,steps,ratio):
        cur=ratio(0);cnt=0
        for v0,width in steps:
            cnt+=width;r1=ratio(cnt)
            assert r1<=cur
            if cur>r1:res.append((ctx,.5*(cur-r1)))
            cur=r1;ctx=8*ctx+v0
        res.append((ctx,.5*cur))
    run(np.zeros_like(x),before,lambda n:1./(1+n))
    if sing and first:
        res[0]=(res[0][0],res[0][1]-.5/6.)
        res.append((first[0][1],.5/6.))
    ctx=y if not host else y&~(1<<int(d==3))
    extra=int(d==3 and not host)
    ratio=lambda n:vi.joint_rate(n,extra)/vi.R0
    if extra:res.append(((y&1)*2+f,.5*(1.-ratio(0))))
    run(ctx,after,ratio)
    return res

def joint83(L,rev,host,blocked):
    d,m,u,t,h,s,rc,tag,var,mask,inc,mode=L.DK
    zz=L.ok
    x,y=L.x[zz],L.y[zz]
    Y,B,E,G=[a[:,zz] for a in (L.Y,L.B,L.E,L.G)]
    f=L.f[zz]
    key=L.DK[:6]
    delayed=v.is_delayed(key,rc,mask)
    beta,alpha=Z[1702],Z[2178]
    a,b=v.graph_prices(key,rc,mode,mask,var,rev)
    # The last graph coefficient was tuned after local optimization.
    L.C += a*Z[1703] + b*Z[1704] + beta*L.f0[zz] + (beta-alpha)*.112*(int(delayed)-int(host))
    if host:
        j=int(d==3)
        z0=y&~(1<<j)
        ids=x+2*(z0+(L.b[zz]<<d)+(L.e[zz]<<(2*d)))
        v0=(m>>z0)&1
        v1=(m>>(z0+(1<<j)))&1
        w=q*r**(1-2*G[j]+(x^v1)-(x^v0))
        residual=(w*(1-Y[j])-Y[j])/(1+w)
        powers=np.unique(ids,return_inverse=True)[1]
        row=np.eye(1+max(powers))[powers].T*residual
        L.R=np.vstack([L.R,row-5.e-9,-row-5.e-9])
    if delayed:
        assert len(L.P)==1
        L.C-=(beta-alpha)*np.log(np.column_stack([L.P[0],1.-L.P[0]]).ravel())
    view=types.SimpleNamespace(n=L.n,DK=L.DK,host=host,delayed=delayed,
                               x=x,y=y,Y=Y,B=B,E=E,f=f,rev=rev)
    rates=[]
    for full,scale in enumerate((beta-alpha,alpha)):
        extra=v.posterior83(key,rev,host,delayed,blocked,mode,full)/(2.*v.R0)
        seq=read_order(view,full,extra>0,v)
        if extra:
            ctx,rate=seq[-1]
            seq[-1]=(ctx,rate-extra)
            L.price+=scale*extra*(L.P*np.log(L.P)+(1.-L.P)*np.log1p(-L.P))
        for ctx,rate in seq:
            assert rate>=-1.e-14
            L.subsets.append((x,np.unique(ctx,return_inverse=True)[1]))
            rates.append(np.full(L.n,scale*max(rate,0.)))
    if rates:L.lam=np.vstack([L.lam,*rates])

def configure(B, name):
    L = copy.copy(B)
    L.price = B.price.copy()
    L.C = B.C.copy()
    L.lam = B.lam.copy()
    L.subsets = list(B.subsets)
    rev = name.split('~')[1].rstrip('|!')
    host = '|' in name
    blocked = '!' in name
    add_fees(L, rev, host, blocked)
    update_rates(L, rev, host, blocked)
    ok = np.ones(B.n, bool)
    if L.DK[8] == 2:
        a, b = v.guards(L.DK[:6])[:2]
        ok &= g.type279(B, a) == g.type279(B, b)
    for j in L.mt:
        h = L.Y[j] + 2 * L.B[j] + 4 * L.E[j]
        ok &= np.isin(h, list(v.TOKENS[rev[j]]))
    rows = bound_rows(L, {i: s for i, s in enumerate(rev) if s != '-'})
    L.nbase = len(B.R)
    L.R = np.vstack([B.R[:, ok]] + [a[ok] for a in rows])
    assert (ok[::2] == ok[1::2]).all()
    L.P = L.P[:, ok[::2]].copy()
    L.dp = L.dp[:, ok[::2], :].copy()
    L.price = L.price[:, ok[::2]].copy()
    L.n = int(sum(ok))
    L.C = L.C[ok]
    L.lam = L.lam[:, ok]
    L.subsets = [(a[ok], np.unique(b[ok], return_inverse=True)[1]) for a, b in L.subsets]
    L.name = name
    L.ok = ok
    add_signal_layers(L,rev,host,blocked)
    joint83(L,rev,host,blocked)
    L.channel=np.pad(L.channel,(0,len(L.lam)-len(L.channel)))
    L.perm = np.lexsort((L.x[ok], L.e[ok], L.b[ok], L.y[ok]))
    return L

def groupkey(k):
    h, t, o = k.split('/')
    d, m, u, a, b, s = map(int, h.split('.'))
    tag, xx = o.split('#')
    mask, flags = map(int, xx.split('@'))
    return (d, m, u, a, b, s, int(t), int(tag.split(':')[0]), int(tag.split(':')[1]) if ':' in tag else 0, mask, flags & 7, flags >> 3)
marginal_bounds = {'P': (188, 203, 133, 190, 56, 113, 476), 'B': (126, 201, 23, 169, 0, 113, 469), 'A': (115, 150, 2, 64, 53, 113, 326), 'X': (223, 272, 196, 283, 45, 113, 668), 'T': (128, 236, 26, 227, 0, 113, 566), 'U': (184, 280, 115, 310, 0, 113, 690)}
for ll in ['BR', 'TMD', 'UNI']:
    for hh in ll[1:]:
        marginal_bounds[hh] = marginal_bounds[ll[0]]

def ports(d, m):
    return 'P' if d == 1 else {2: 'BR', 6: 'XX', 8: 'AA', 14: 'OO', 228: 'TMD', 78: 'UNI'}[m]

def bound_rows(L, rev):
    rows = []
    for j, w in [(-1, ports(L.d, L.m)[0])] + list(rev.items()):
        if w not in marginal_bounds:
            continue
        z = L.lbl[j + 1]
        y = L.val[j + 1]
        bb = marginal_bounds[w]
        for i, col in enumerate([z, y, z ^ y]):
            if bb[2 * i]:
                rows.append(0.001 * bb[2 * i] - col)
            rows.append(col - 0.001 * bb[2 * i + 1])
        rows.append(z + y + (z ^ y) - 0.001 * bb[6])
        if j >= 0 and L.u >> j & 1:
            b = L.B[j]
            e = L.E[j]
            if w in ('U', 'T'):
                rows.extend([0.115 - (e ^ (w == 'U')), (e ^ (w == 'U')) - 0.283])
            if w in ('M', 'N', 'B'):
                rows.extend([0.115 - (1 - (1 - b) * e), 1 - (1 - b) * e - 0.283])
            if w in ('I', 'D'):
                rows.extend([b * e - 0.283, 0.115 - ((b ^ e) + b * e)])
    return rows

# Weighted prefixes in the conditional order. See Supplement 67, section 3.
def conditional_layers(L, kind=0):
    d, m, u, t, h, split, recv, tag, variant, mask, inc, mode = L.DK
    Q = []
    ext = []
    for j in sorted(L.mt, key=lambda j: (d == 3 and j != 1, j)):
        b, e = (L.B[j], L.E[j])
        if t >> j & 1:
            Q.append(b)
            ext.append(e)
        else:
            Q.append((b ^ e) * (1 + 2 * b))
    wt = 1.0
    C = L.y
    out = []
    if variant and len(Q) > 1:
        a, b = Q[:2]
        if variant == 1:
            out.extend([(C, 1 / 3.0), (C * 4 + a, 1 / 6.0), (C * 4 + b, 1 / 6.0)])
            wt = 1 / 3.0
        else:
            out.append((C, 0.5))
            wt = 0.5
        Q = Q[2:]
        C = C * 16 + a * 4 + b
    elif len(Q) == 1 and ext:
        a, b = (Q[0], ext[0])
        out.extend([(C, 1 / 3.0), (C * 4 + a, 1 / 6.0), (C * 4 + b, 1 / 6.0)])
        wt = 1 / 3.0
        Q = []
        ext = []
        C = C * 16 + a * 4 + b
    for a in Q + ext:
        t = wt / (1.0 + wt)
        out.append((C, wt - t))
        C = C * 4 + a
        wt = t
    out.append((C, wt))
    return out

# Encode positive binary32 weights as unsigned integers for exact decoding.
def project(L, order, lam, p):
    statew = np.clip(p / max(p), 1e-36, 1.0).astype(np.float32)
    w = statew.astype(float)
    Y = np.round(lam.clip(0), 11)
    H=gen72(L)(w,False)
    U = L.C + H - Y @ L.R[order]
    values = U[::2] * L.P + U[1::2] * (1 - L.P) - L.dp @ L.u0 - L.price
    dual = [[int(i), round(float(a) * 100000000000.0)] for i, a in zip(order, Y) if a > 0.0]
    return (values/(1+Z[1702]), [statew.view(np.uint32)[L.perm].tolist(), dual])
TARGET = -0.00000060

def solve_case(L, ids, steps=5, tol=7.5e-07, cap=48, goal=TARGET, imax=70, reg=3e-15):
    keep = set(ids)
    best = 1000.0
    wit = None
    carry = []
    for step in range(steps):
        order = sorted(keep)
        R = L.R[order]
        _, it, w = g.fast162(L, R, tol=tol, imax=imax, lim=L.lim, reg=reg)
        if w is None:
            break
        mass, b, sl, dual, pval, p = w
        if not np.isfinite(dual).all() or np.max(dual, initial=0.0) > 100000.0:
            break
        vals, wr = project(L, order, dual, p)
        top = float(vals.max())
        if top < best:
            best = top
            wit = wr
            carry = [i for i, d in wr[1] if i < L.nbase and d > 50]
        if best < goal:
            break
        err = L.R @ p
        ix = np.argsort(-err)[:cap]
        gain = set(map(int, ix[err[ix] > tol * 0.3])) - keep
        if not gain:
            break
        keep |= gain
    return (best, wit, carry)

def with_all_rows(L):
    # Some systems of local moment constraints are infeasible. In this
    # case a growing dual vector, rescaled, can be used as a separator.
    _, _, a = g.fast162(L, L.R, tol=1.8e-7, imax=108, lim=L.lim, reg=3.e-15)
    if a is None or not np.isfinite(a[3]).all():
        return 1000., None
    dual = a[3]
    if dual.max() < 1.e5:
        v, w = project(L, list(range(len(L.R))), dual, a[5])
        return float(v.max()), w

    def gap(row):
        R = row @ L.R
        return np.min(R[::2]*L.P+R[1::2]*(1-L.P))

    d = dual / dual.max()
    bound = gap(d)
    if bound > 1.e-9:
        for exponent in range(-3,-16,-1):
            s = d*(d >= 10.**exponent)
            val = gap(s)
            if val > .5 * bound:
                ids = np.flatnonzero(s)
                v, w = project(L, ids, s[ids]*(5./val), np.ones(L.n))
                return float(v.max()), w
    return 1000., None


def refined(L):
    # Slow fallback when the active-set solve stops near a degenerate face.
    best, sol = 1000., None
    for reg in (3.e-16, 1.e-14, 3.e-15):
        _, _, a = g.fast162(L, L.R, tol=1.e-8, imax=144, lim=L.lim, reg=reg)
        if a is None or not np.isfinite(a[3]).all():
            continue
        dual = a[3]
        if dual.max() >= 1.e5:
            continue
        for e in range(-3, -14, -1):
            ids = np.flatnonzero(dual >= 10.**e)
            v, w = project(L, ids, dual[ids], a[5])
            if v.max() < best:
                best, sol = float(v.max()), w
            if best < TARGET:
                return best, sol
    return best, sol


def work(item):
    key, names = item
    B = base(key)
    ans = []
    for name in names:
        L = configure(B, name)
        seed = REUSE.get(name, [])
        if len(seed) < 3:
            seed = g.sel[key]
        top, wit, _ = solve_case(L, seed, 4, 6.e-7, 45, imax=58)
        if top >= TARGET:
            for init, steps, tol, cap in [(g.sel[key], 6, 3.5e-7, 45), ([], 7, 4.e-7, 35)]:
                if set(seed) == set(init):
                    continue
                t, w, _ = solve_case(L, init, steps, tol, cap, imax=73)
                if t < top:
                    top, wit = t, w
                if top < TARGET:
                    break
        if top >= TARGET and L.n <= 384:
            t, w = with_all_rows(L)
            if t < top:
                top, wit = t, w
        if top >= TARGET:
            t, w = refined(L)
            if t < top:
                top, wit = t, w
        ans.append((name, top, wit))
    return ans

def items(jobs):
    block = defaultdict(list)
    for j in jobs:
        block[j[1].split('~')[0]].append(j[1])

    def score(row):
        key, names = row
        d, m, u, t, h, s, recv, *_ = groupkey(key)
        return -(len(names) + 1) * (1 << 2 * (d + u.bit_count() + recv))
    return sorted(block.items(), key=score)

def collect(jobs, n=6, log=500):
    todo = items(jobs)
    sol = {}
    hits = {}
    t0 = time.time()
    z = 0
    import multiprocessing as mp
    with mp.Pool(n, initializer=setup) as pool:
        for out in pool.imap_unordered(work, todo, chunksize=1):
            for k, t, w in out:
                sol[k] = w
                hits[k] = t
            if log and len(sol) // log > z:
                z = len(sol) // log
                print('secs', round(time.time() - t0), 'cases', len(sol), 'exceptions', sum((x >= TARGET for x in hits.values())), 'peak', max(hits.values()), flush=True, file=sys.stderr)
    print('elapsed', round(time.time() - t0, 3), 'count', len(sol), 'exceptions', sum((x >= TARGET for x in hits.values())), 'peak', max(hits.values()), flush=True, file=sys.stderr)
    return (sol, hits)

HERE = Path(__file__).resolve().parent

def setup():
    global g, Z, config, REUSE
    src = (HERE.parent / 's51' / 'joint_generate.py').read_text(encoding='utf-8')
    assert hashlib.sha256(src.encode()).hexdigest() == '6dae06fd8db65a43861560a421a9de0d3ee096fdeb2165eeabe287a4fcce5b03'
    g = attach51(src)
    config = json.loads((HERE / 'master.json').read_bytes())
    assert config['layout'] == sorted(g.K)
    Z = np.array([float(Q(i, v.S)) for i in config['master']])
    # Use row numbers from the previous numerical solution as starting hints.
    # They supply neither weights nor valid inequalities to the verifier.
    REUSE = {}
    for part in sorted((HERE.parent / 's77').glob("proof-*.json.xz")):
        for k, (_, dual) in json.loads(lzma.decompress(part.read_bytes())).items():
            REUSE[k] = [i for i, val in dual if val > 40]

def write_witness(output, proof):
    raw = json.dumps(proof, sort_keys=True, separators=(',', ':')).encode()
    print('canonical bytes and SHA-256', len(raw), hashlib.sha256(raw).hexdigest(), file=sys.stderr)
    with open(output, 'xb') as file:
        file.write(raw)
if __name__ == '__main__':
    setup()
    output = sys.argv[1]
    if Path(output).exists():
        raise FileExistsError(output)
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    tasks = list(v.jobs(set(config['groups']), set(config['layout'])))
    sols, hits = collect(tasks, n=workers)
    if max(hits.values()) >= TARGET:
        raise ArithmeticError(sorted(hits.items(), key=lambda item: -item[1])[:5])
    write_witness(output, dict(config, cases=sols))
