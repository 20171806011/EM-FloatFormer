"""Independent R304 structural certificate. Python 3.10+, keep assertions.
python binary_local.py [--save cert.json]   (NumPy + SciPy)
python binary_local.py --read cert.json     (standard library only)
"""
import itertools as it
from fractions import Fraction as F
from functools import lru_cache
import argparse, json, hashlib

S=10**11
ql,qh=map(F,('.452635694306432','.452635694308432'))
rl,rh=map(F,('.283617917258245','.283617917258445'))
cl,ch=map(F,('1.1303531785','1.1303531790'))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
assert 1+qh*rh<cl

@lru_cache(None)
def rad(a,b,h,upper):
    # units of 1/S for q^a r^b c^h
    t=S*(qh if (a>=0)==upper else ql)**a * (rh if upper else rl)**b
    t*= (ch if (h>=0)==upper else cl)**h
    return -((-t)//1) if upper else t//1

def val(z,g):
    m,*js=g
    return (m>>sum(z[j]<<b for b,j in enumerate(js)))&1

def weight(z,kept,extra,upper):
    a=sum(z[i] for i,g in kept)-sum(z[j] for j in extra)
    b=sum(z[i]^val(z,g) for i,g in kept)
    return rad(a,b,len(extra)-len(kept),upper)

def verify(case,proof):
    cols,gs=case
    d,n=len(gs),len(cols)
    zz=[tuple((u>>j)&1 for j in range(n)) for u in range(1<<n)]
    demand=[S*weight(z,list(enumerate(gs)),[],True) for z in zz]
    cost=0
    for lam,subs,tgs in proof:
        assert type(lam)==int and 0<lam<=S
        drop=dict(subs)
        assert len(drop)==len(subs)>0
        for i,k in subs:
            assert 0<=i<n and 0<=k<2*n+2
            if k>=2:
                j=k//2-1
                assert j not in drop and cols[j]==cols[i]
        alive=[i for i in range(d) if i not in drop]
        assert len(alive)==len(tgs)
        kept=list(zip(alive,tgs))
        for i,(m,*js) in kept:
            assert 0<=m<1<<(1<<len(js)) and len(js)<=2
            assert all(0<=j<n and j not in drop and cols[i]!=cols[j] for j in js)
        extra=[j for j in drop if j>=d]
        for j,z in enumerate(zz):
            if all(z[i]==((k&1)^(z[k//2-1] if k>=2 else 0)) for i,k in subs):
                demand[j]-=lam*weight(z,kept,extra,False)
        cost+=lam*S
    cost+=sum(max(0,v) for v in demand)
    assert cost<S*S,(case,cost)
    return cost

def essential(d):
    for m in range(1<<(1<<d)):
        if all(any(((m>>x)^(m>>(x^(1<<i))))&1 for x in range(1<<d)) for i in range(d)):
            yield m

# Arc mask notation. For two inputs the first input is the distinguished
# neighbour. P is a one-input copy. In the nonreturning case the order
# of the target's two arguments is immaterial for its class.
P,A,B,C,O,X='PABCOX'
lab={(1,2):P,(2,8):A,(2,2):B,(2,4):C,(2,14):O,(2,6):X}
mask={v:k[1] for k,v in lab.items()}
# Provisional arc list. Every omitted case is proved impossible.
W={
 P:((1,P),(1,B)),
 O:((1,A),(0,B)),
 X:((0,B),),
 A:((1,A),(1,B),(1,C),(1,O),(0,P),(0,A),(0,B),(0,O),(0,X)),
 B:((1,P),(1,A),(1,B),(0,A),(0,B)),
 C:((1,C),(1,A),(0,P),(0,A),(0,B),(0,O),(0,X))
}
def pairs():
    for d,e,m in it.product((1,2),(1,2),(0,1)):
        cols=(0,1)+(1,)*(d-1)+(0,)*(e-m)
        a=tuple(range(1,d+1))
        b=((0,) if m else ())+tuple(range(d+1,len(cols)))
        for f,g in it.product(essential(d),essential(e)):
            if not m and e==2 and (g>>1&1)<(g>>2&1):
                continue
            l,t=lab.get((d,f)),lab.get((e,g))
            # Targets without a label are excluded separately as sources.
            if l is not None and (t is None or (m,t) in W[l]):
                continue
            yield cols,((f,*a),(g,*b))

def patterns(a,b):
    # Full equality patterns across two ordered lists of distinct slots.
    for ys in it.permutations(range(a+b),b):
        h=a
        for j in ys:
            if j>h:
                break
            h+=int(j==h)
        else:
            yield tuple(range(a)),ys,h

def stars(f):
    assert f in (O,X)
    L=W[f]
    for (m,g),(n,h) in it.combinations_with_replacement(L,2):
        a=2-int(g==P)-m
        b=2-int(h==P)-n
        for s,t,k in patterns(a,b):
            args=lambda j,u: ((0,) if j else ())+tuple(3+i for i in u)
            yield (0,1,1)+(0,)*k,((mask[f],1,2),
                  (mask[g],*args(m,s)),(mask[h],*args(n,t)))

def paths():
    # x reads y positively and a negatively. y reads z positively and b
    # negatively, with b != x. z is a copy of y, or has type B.
    pref=((2,1,4),(2,2,3))
    yield (0,1,0,0,1),pref+((2,1),)
    for s in range(1,4):
        for j,k in it.permutations(range(s+1),2):
            if set((0,1,j,k))!=set(range(s+1)) or (j,k)==(3,2):
                continue
            V=[1]+list(range(4,4+s))
            yield (0,1,0,0)+(1,)*s,pref+((2,V[j],V[k]),)

def nbstars():
    # inspect B positive A and B negative A reciprocal
    for (m,g),(n,h) in it.product(W[B],W[C]):
        if h in (O,X):continue
        if g!=A and not ((n,h)==(1,A) and m):
            continue
        a=2-int(g==P)-m
        b=2-int(h==P)-n
        for s,t,k in patterns(a,b):
            if g==A and not m and s[0]>s[1] or h==A and not n and t[0]>t[1]:
                continue
            args=lambda j,u: ((0,) if j else ())+tuple(3+i for i in u)
            yield (0,1,1)+(0,)*k,((2,1,2),
                  (mask[g],*args(m,s)),(mask[h],*args(n,t)))

# The rest of the search code is untrusted. It supplies proposed witnesses.
def noise(g,z):
    m,*js=g
    return (m>>sum(z[j]<<b for b,j in enumerate(js)))&1

def atom(x,f):
    return .452635694307432**x*.283617917258345**(x^f)/1.13035317858148

def gates(args,pos):
    return [(m,*js) for t in range(min(2,len(args))+1)
            for js in it.combinations(args,t) for m in essential(t)
            if not pos or not m&1]

@lru_cache(16)
def geometry(cols,d,lv):
    n=len(cols)
    a=np.arange(1<<n)
    z=(a[None,:]>>np.arange(n)[:,None])&1
    pack=[]
    for s in range(1,len(a)):
        mask=(1<<d)-1
        if lv==0 and not (s<=mask or (s&mask)==mask):
            continue
        if lv in (1,2) and not s&mask:
            continue
        live=[i for i in range(n) if not (s>>i)&1]
        drop=[i for i in range(n) if (s>>i)&1]
        a0=a[(a&s)==0]
        subs=[[(i,k) for k in [0,1]+[2*j+2+v for j in live
                 if cols[j]==cols[i] for v in range(1+(lv>=2))]] for i in drop]
        sub=list(it.product(*subs))
        rows=np.array([a0+sum(((k&1)^(z[k//2-1,a0] if k>=2 else 0))<<i
                      for i,k in u) for u in sub])
        fac=np.ones(rows.shape)
        for i in drop:
            if i>=d:
                fac*=1.13035317858148/.452635694307432**z[i,rows]
        gram=[(i,gates([j for j in live if cols[i]!=cols[j]],lv<2))
              for i in live if i<d]
        term=np.ones((1,len(a0)))
        for i,gs in gram:
            tmp=np.array([atom(z[i,a0],noise(g,z[:,a0])) for g in gs])
            term=(term[:,None,:]*tmp[None,:,:]).reshape(-1,len(a0))
        rules=list(it.product(*(gs for i,gs in gram)))
        pack.append((rows,fac,term,sub,rules))
    return z,pack

def discover(case,lv,cut=64):
    cols,gs=case
    z,pack=geometry(cols,len(gs),lv)
    obj=np.prod([atom(z[i],noise(g,z)) for i,g in enumerate(gs)],axis=0)
    a=np.eye(len(obj))
    desc=[]
    for _ in range(350):
        opt=linprog(-obj,A_ub=a,b_ub=np.ones(len(a)))
        if not opt.success:
            return None
        if -opt.fun<.999999:
            v=-opt.ineqlin.marginals[len(obj):]
            return [(int(u*S+.5),*h) for u,h in zip(v,desc) if u*S>=.5]
        candidates=[]
        for k,(rows,fac,term,sub,rules) in enumerate(pack):
            flat=((opt.x[rows]*fac)@term.T).ravel()
            if flat.max()<=1.0000001:
                continue
            nc=min(cut,len(flat))
            jj=np.argpartition(flat,-nc)[-nc:]
            candidates.extend((flat[j],k,*divmod(int(j),len(term)))
                          for j in jj if flat[j]>1.0000001)
        if not candidates:
            return None
        new=[]
        for _,k,i,j in sorted(candidates,reverse=True)[:cut]:
            rows,fac,term,sub,rules=pack[k]
            row=np.zeros(len(obj))
            row[rows[i]]=fac[i]*term[j]
            new.append(row)
            desc.append((sub[i],rules[j]))
        a=np.vstack([a]+new)

def solve(case):
    cols,gs=case
    levels=(3,) if len(gs)==2 else (0,1,2)
    for lv in levels:
        p=discover(case,lv)
        if p is not None:
            return p
    raise ValueError(case)

def main():
    global np,linprog
    ap=argparse.ArgumentParser()
    ap.add_argument('--save')
    ap.add_argument('--read')
    args=ap.parse_args()
    if not args.read:
        import numpy as np
        from scipy.optimize import linprog
    li=json.load(open(args.read)) if args.read else []
    k=0
    for name,it0 in (('arc',pairs()),('O',stars(O)),('X',stars(X)),
                     ('B',nbstars()),('path',paths())):
        costs=[]
        for case in it0:
            if not args.read:
                li.append(solve(case))
            costs.append(verify(case,li[k]))
            k+=1
        print(name,len(costs),max(costs),'/',S*S,flush=True)
    assert len(li)==k
    data=json.dumps(li,separators=(',',':')).encode()
    print(k,sum(map(len,li)),len(data),hashlib.sha256(data).hexdigest())
    if args.save:
        open(args.save,'wb').write(data)
if __name__=='__main__':
    main()
