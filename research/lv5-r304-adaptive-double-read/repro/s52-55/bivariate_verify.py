"""Bivariate marker certificates for depth two, standard library only."""
import base64,zlib,json
from itertools import product,permutations
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:raise RuntimeError("assertions required")
S=10**17
ql,qh=map(Q,(".452635694306432",".452635694308432"))
rl,rh=map(Q,(".283617917258245",".283617917258445"))
cl,ch=map(Q,("1.1303531785","1.1303531790"))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
pc=int.bit_count
def bit(z,j):return z>>j&1
def view(z,J):return sum(bit(z,j)<<i for i,j in enumerate(J))
def val(F,y):return sum(bit(f,view(y,J))<<i for i,(f,*J)in enumerate(F))
def word(n):return range(1<<n)
def freeze(z):return tuple(map(freeze,z))if type(z)==list else z
@lru_cache(None)
def gates(d):
    b={sum(bit(x,i)<<x for x in word(d))for i in range(d)}
    u=(1<<(1<<d))-1
    a=b|{0};a=a|{x^u for x in a}
    return a|{((~m)&x)|(m&y)for m,x,y in product(b,a,a)}
def essential(d,f):
    return all(any(bit(f,x)!=bit(f,x^(1<<i))for x in word(d))for i in range(d))
@lru_cache(None)
def valid(h,w,k,t):
    e,F,m,v,choices=h
    assert 0<=e<=k and m in word(w) and v in word(w)
    assert len(F)<=t and len(choices)==1<<len(F)
    n=e+pc(m)
    for f,*J in F:
        assert f in gates(len(J)) and len(set(J))==len(J)
        assert all(0<=i<n for i in J)
    assert all(sum(i in a[1:]for a in F)<=1+(i<e)for i in range(n))
    assert all(x in word(t) and len(g)==1<<(w+k)and all(a in word(n)for a in g)for x,g in choices)
    return True
@lru_cache(None)
def power(sign,a,b,d):
    assert min(a,b,d)>=0 and sign in (-1,1)
    q,r,c=(ql,rl,ch)if sign==1 else(qh,rh,cl)
    return (S*sign*q**a*r**b/c**d)//1
@lru_cache(None)
def wt(F,w,k,x,g,z,sign,extra):
    a,b,d=extra
    return sum(power(sign,a+pc(x)+pc(y),b+pc(x^val(F,y))+pc(y^g),d+len(F)+w+k)
               for y in range(z<<k,(z+1)<<k))
zero=(0,0,0)
def rewrite(F,w,x,g,z,h):
    assert valid(h,w,0,1)
    e,L,m,v,choices=h
    assert not (v&m)
    if (z^v)&~m:return 0
    u=view(z^v,[i for i in range(w)if bit(m,i)])
    return (Q(981,1000)**(w-pc(m))*sum(wt(L,pc(m),0,b,hg[g],u,1,zero) for b,(a,hg)in enumerate(choices)if a==x))//1

dmap={}

for d in range(4):
 for m in ((0,1)if d==0 else(2,1)if d==1 else(2,8,6,14,13,7,9,1)if d==2 else(228,78,27,177)):
    for p in permutations(range(d)):
        h=sum(((m>>sum((x>>i&1)<<j for i,j in enumerate(p)))&1)<<x for x in range(1<<d))
        dmap[d,h]=(d,m)
def canon(d,m):
    js=[j for j in range(d)if any(((m>>t)^(m>>(t^(1<<j))))&1 for t in range(1<<d))]
    h=sum(((m>>sum((x>>i&1)<<j for i,j in enumerate(js)))&1)<<x for x in range(1<<len(js)))
    return dmap[len(js),h]
def patterns():
 for d in range(4):
  for m in sorted(set(v[1]for v in dmap.values()if v[0]==d)):
   for roles in product(range(3),repeat=d): # 0 low, 1 other control, 2 own
    if roles.count(2)>1:continue
    L=roles.count(0);D=roles.count(1)
    rows=[]
    for high in range(1<<D):
      stack=[]
      for b in (0,1):
        pos=lambda x:sum(([x,high,b][j]>>roles[:i].count(j)&1)<<i for i,j in enumerate(roles))
        h=sum((m>>pos(x)&1)<<x for x in range(1<<L))
        stack.append(canon(L,h))
      rows.append(tuple(stack))
    yield d,m,roles,rows
def sub1(d,m):
    for i in range(d):
        for b in (0,1):
            yield canon(d-1,sum(((m>>((t%(1<<i))+(b<<i)+((t>>i)<<(i+1))))&1)<<t for t in range(1<<(d-1))))



GATES=sorted(set(dmap.values()))
for d in range(4):
    assert {m for a,m in dmap if a==d}=={m for m in gates(d)if essential(d,m)}
    assert all(canon(d,m)==dmap[d,m]for m in gates(d)if essential(d,m))
D=10**13
U=10**8
DIR=((U,U),(U,0),(0,U),(U,28361790),(28361790,U),(U,67000000),
     (67000000,U),(U,90000000),(90000000,U))
DE=Q(981,1000)
def ce(x):return -(-x//1)
def sc(z,b,den):return z*b//den
def at(d,s,x,g,y):return (((s*2+x)<<d|g)<<d)|y
@lru_cache(None)
def old(f,orient):
    d,m=f
    return tuple(power(orient,x+pc(y),(x^bit(m,y))+pc(y^g),1+d)
                 for x,g,y in product(range(2),word(d),word(d)))
@lru_cache(None)
def sparse(f,contexts,op):
    d,m=f;n=1<<d
    tag,s,*zs=op
    out=[]
    def emit(x,g,y,b):
        assert s in range(contexts)and x in range(2)and g in word(d)and y in word(d)
        out.append((at(d,s,x,g,y),b))
    def val0(x,g,y,k):
        return old(f,k)[at(d,0,x,g,y)]
    if tag=='base':
        name,x,g,*z=zs[0]
        if name=='obs':
            h,=z
            assert h in word(d)
            for y in word(d):
                emit(x,g,y,val0(x,h,y,1)+val0(x,g,y,-1))
        else:
            assert name=='odds'
            y,j=z
            assert j in range(d)
            emit(x,g,y,power(1,0,1,0))
            emit(x,g,y^(1<<j),-S)
    elif tag=='other':
        x,phi=zs
        assert len(phi)==n and all(b in word(d)for b in phi)
        for g,y in product(word(d),repeat=2):
            emit(x,g,y,val0(1-x,phi[g],y,1))
            emit(1-x,g,y,val0(1-x,g,y,-1))
    elif tag=='outer':
        j,=zs
        assert contexts==2 and s in range(len(DIR))and j in range(len(DIR))
        i=s
        for s,x,g,y in product(range(2),range(2),word(d),word(d)):
            emit(x,g,y,sc(val0(x,g,y,1),DIR[i][x]*DIR[j][s],U**2))
    else:
        assert tag=='rule'
        mask,v,F=s
        j,desc=zs
        assert len(desc)==contexts and j in range(len(DIR))
        if contexts==1:assert j==0
        for s,choices in enumerate(desc):
            h=(0,F,mask,v,choices)
            assert valid(h,d,0,1) and not (v&mask)
            w=DIR[j][s]
            if not w:continue
            for x,g,y in product(range(2),word(d),word(d)):
                z=rewrite((),d,x,g,y,h)
                if z:emit(x,g,y,sc(z,w,U))
    return tuple(out)
def cost(op,f,g,tabs):
    if op[0]=='rule':
        return D if g is None else tabs[g][op[2]]
    if op[0]=='outer':
        assert g is not None
        return ce(Q(tabs[f][op[1]]*tabs[g][op[2]],D))
    assert op[0]in('base','other')
    return 0

def exact650(F,record,target,tabs,stats):
    pairs,eta=record
    l=len(F)
    assert l in (1,2)and len(eta)==(0 if l==1 else 4)
    assert all(type(u)==int for u in eta)
    left=[[0]*(2*l*4**d)for d,m in F]
    total=0
    for (i,*op),a in pairs:
        assert type(a)==int and a>0 and i in range(l)
        f=F[i];op=tuple(op)
        assert op[0]!='outer' or i==0
        total+=a*cost(op,f,None if l==1 else F[1-i],tabs)
        t=left[i]
        for j,v in sparse(f,l,op):
            t[j]+=a*v
    fix=0
    for i,f in enumerate(F):
        d,m=f;lo=old(f,1);neg=old(f,-1)
        t=left[i]
        extra=0
        for s,x,g,y in product(range(l),range(2),word(d),word(d)):
            pos=at(d,s,x,g,y)
            u=at(d,0,x,g,y)
            b=t[pos]
            if l==2:
                j=2*s+x if i==0 else 2*x+s
                k=eta[j] if i==0 else -eta[j]
                b+=abs(k)*(lo[u] if k>=0 else neg[u])
                if not i:
                    h,p=target
                    b+=D*power(-1,x+pc(y),(x^bit(m,y))+pc(y^g)+(p^bit(h,j)),1+d)
            else:
                b+=sc(neg[u]*D,DIR[target][x],U)
            assert lo[u]>0
            if b<0:extra=max(extra,(-b+lo[u]-1)//lo[u])
            stats[2]+=1
        fix+=extra
    stats[0]+=1;stats[1]+=len(pairs);stats[3]=max(stats[3],fix)
    return (total+D-1)//D+fix
def singles(data,stats):
    fns=dict(data)
    assert len(fns)==len(data)==len(GATES)-2 and set(fns)==set(GATES[2:])
    T={}
    for f in GATES:
        d,m=f
        if d==0:
            T[f]=tuple(ce(D*(a*rh**m+b*qh*rh**(1-m))/(U*cl)) for a,b in DIR)
        else:
            assert len(fns[f])==len(DIR)-1
            t=[D]
            for j,v in enumerate(fns[f],1):
                b=exact650((f,),v,j,T,stats)
                if j in (1,2):b=min(b,ce(D*qh**(j-1)/cl))
                t.append(max([b]+[ce(DE*T[z][j])for z in sub1(*f)]))
            T[f]=tuple(t)
        for z in sub1(*f):
            assert all(DE*b<=a for a,b in zip(T[f],T[z]))
    return T

def direct(F,w,k,h,p,data,stats):
    # k internal addresses have low indices, w externally visible ones come next
    def W(x,g,y,sign,off=0):
        return wt(F,w,k,x,g,y,sign,(0,off,0))
    perms=[]
    for u,v,j in product(permutations(range(k)),permutations(range(k,k+w)),((0,1),(1,0))):
        xx=[view(x,j)for x in word(2)]
        if any(bit(h,x)!=bit(h,xx[x])for x in word(2)):continue
        pp=u+v
        if any(val(F,view(y,pp))!=xx[val(F,y)]for y in word(k+w)):continue
        gg=[view(z,pp)for z in word(k+w)]
        yy=[gg[y<<k]>>k for y in word(w)]
        perms.append((xx,gg,yy))
    keys=list(product(word(2),word(w+k),word(w)))
    rep={(x,g,y):min((a[x],b[g],d[y])for a,b,d in perms)for x,g,y in keys}
    left={t:0 for t in rep.values()};oldsum=left.copy()
    def add(x,g,y,t):left[rep[x,g,y]]+=t
    for x,g,y in keys:
        add(x,g,y,D*W(x,g,y,-1,p^bit(h,x)))
        oldsum[rep[x,g,y]]+=W(x,g,y,1)
    total=0
    for op,a in data:
        assert type(a)==int and a>0
        tag,x,g,*tail=op
        if tag=='odds':
            y,j=tail;assert j in range(w)
            add(x,g,y,a*power(1,0,1,0))
            add(x,g,y^(1<<j),-a*S)
        elif tag=='obs':
            b,=tail
            assert b in word(k+w)
            for y in word(w):add(x,g,y,a*(W(x,b,y,1)+W(x,g,y,-1)))
        elif tag=='other':
            b=g;phi,=tail
            assert b in word(2)and x in word(2)
            assert len(phi)==1<<(k+w) and all(z in word(k+w)for z in phi)
            for j,y in product(word(k+w),word(w)):
                add(x,j,y,a*W(b,phi[j],y,1))
                add(b,j,y,a*W(b,j,y,-1))
        else:
            assert tag=='op' and not tail
            (ne,m,v,L),rows=x,g
            assert valid((ne,L,m,v,rows),w,k,2)and not(v&m)
            rj=tuple(j for j in range(w)if bit(m,j))
            total+=a
            for y in word(w):
                if (v^y)&~m:continue
                z=view(y,rj)
                for b,(x0,phi) in enumerate(rows):
                    for j,u in enumerate(phi):
                        t=wt(L,pc(m),ne,b,u,z,1,zero)
                        add(x0,j,y,a*((DE**(w-pc(m))*t)//1))
    extra=max([0]+[ce(-Q(v,oldsum[i]))for i,v in left.items()])
    stats[0]+=1;stats[1]+=len(data);stats[2]+=len(keys);stats[3]=max(stats[3],extra)
    return total+extra

def or_pair(data,stats):
    # XOR=1 when both forward gates are OR
    assert len(data)==2
    a=direct(((14,0,1),(14,0,2)),2,1,6,1,data[0],stats)
    b=direct(((14,0,1),(14,2,3)),4,0,6,1,data[1],stats)
    F=((14,0,1),(14,0,1))
    e=ce(D*Q(sum(max(-wt(F,0,2,x,g,0,-1,(0,1^bit(6,x),0))for g in word(2))for x in word(2)),S))
    print('OR OR with XOR=1, common inputs 0 1 2',b/D,a/D,e/D)
    return max(a,b,e)

HVAL=(2,4,8,6,14)
def dual_pairs(data,tabs,stats,adj):
    B={}
    for f,g,records in data:
        assert f in GATES and g in GATES and f<=g and (f,g) not in B
        assert len(records)==2*len(HVAL)
        v=[]
        for j,item in enumerate(records):
            v.append(exact650((f,g),item,(HVAL[j//2],j%2),tabs,stats))
        w=v[2:4]+v[:2]+v[4:]
        if f==g:v=w=list(map(min,v,w))
        B[f,g]=v;B[g,f]=w
        sparse.cache_clear()
    assert len(B)==len(GATES)**2
    z=B[(2,14),(2,14)]
    z[7]=min(z[7],adj)
    for f,g in product(GATES,repeat=2):
        t=B[f,g]
        for j in range(len(t)):
            t[j]=max([t[j]]+[ce(DE*B[a,g][j])for a in sub1(*f)]
                     +[ce(DE*B[f,a][j])for a in sub1(*g)])
    return B
def limits657(B):
    # Both residual gates come from the same original gate with a fixed set of controls.
    trans=sorted({(x[0],y[1])for d,m,r0,A in patterns()for x in A for y in A})
    assert len(trans)==36
    assert max(1+qh*rh, rh+qh) < cl*Q(99826,100000)
    limits=[(1021070,795820),(1021070,795820),(1019550,716440),
            (996530,900410),(992850,926010)]
    print('gate neg upper_e6 exact_worst/1e13 argmax exceptions')
    for j,(m,L)in enumerate(zip(HVAL,limits)):
        for t in range(2):
            k=2*j+t;h=2*j+1-t
            scores=[(ce((B[a,b][k]+qh*B[aa,bb][h])/cl),a,b,aa,bb)
                    for (a,aa),(b,bb)in product(trans,repeat=2)]
            best=max(scores)
            print(m,t,L[t],best[0],best[1:],sum(z[0]>D for z in scores))
            assert 10**6*best[0]<=L[t]*D
def verify(obj,workers=1):
    unary,items,raw=freeze(obj)
    stats=[0]*4
    tabs=singles(unary,stats)
    adj=or_pair(raw,stats)
    B=dual_pairs(items,tabs,stats,adj)
    print('tables, terms, columns, maximum added identity/1e13',*stats)
    limits657(B)
    return B
if __name__=='__main__':
    import sys,hashlib
    raw=open(sys.argv[1],"rb").read()
    print('bytes, sha256',len(raw),hashlib.sha256(raw).hexdigest())
    verify(json.loads(raw))
