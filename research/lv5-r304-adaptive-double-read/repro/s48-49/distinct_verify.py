"""Two adaptive reads.  Proof checker, Python >=3.10, standard library only."""
from itertools import product,permutations,combinations
from functools import lru_cache
from fractions import Fraction as Q
import sys,json,hashlib
if not __debug__:raise RuntimeError('enable assertions')
S=10**11
D=10**16
P0=10**18
dplus=Q(110027865,10**9)

# Upper integer log bounds.  z=(t-1)/(t+1) lies in [0,1/3] for 1<=t<=2.
def core(a,b):
    assert 0<b<=a<=2*b
    u,v=a-b,a+b
    x=D*u//v
    l=0
    for i in range(1,48,2):
        l+=2*x//i
        x=x*(u*u)//(v*v)
    # loss in each x < 9/8, each summand < 4 units, tail < 1 unit
    assert 18*D < 8*49*3**49
    return l,l+97
L2,U2=core(2,1)
@lru_cache(None)
def lu(t):
    assert t>0
    a,b=t.numerator,t.denominator
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    return Q(core(a,b)[1]+k*(U2 if k>=0 else L2),D)
def ld(t):return -lu(1/Q(t))

def bits(i,j):return (i>>j)&1
def table(v):return sum(z<<i for i,z in enumerate(v))
@lru_cache(None)
def gates(d):
    n=1<<d
    b=[tuple(bits(i,j) for i in range(n)) for j in range(d)]
    w=[(0,)*n,(1,)*n]+b+[tuple(1-z for z in a) for a in b]
    h=set(w)
    for a,x,y in product(b,w,w):
        h.add(tuple(y[i] if a[i] else x[i] for i in range(n)))
    return [table(v) for v in sorted(h)]
ms=[(1,2),(2,2),(2,8),(2,6),(2,14),(3,228),(3,78)]
def labels():
    result=[]
    for d in (1,2,3):
        allpairs=set()
        n=1<<d
        for j,g in ms:
            if j!=d:continue
            for u in range(n):
                if g in (6,8,14) and u==2:continue
                result.append((d,g,u))
                for p in permutations(range(d)):
                    def perm(y):return sum(bits(y,p[i])<<i for i in range(d))
                    f=table(bits(g,perm(y)) for y in range(n))
                    allpairs.add((f,next(y for y in range(n) if perm(y)==u)))
        target={(m,u) for m in gates(d) if not m&1 and
                all(any(bits(m,y)!=bits(m,y^(1<<i)) for y in range(n)) for i in range(d))
                for u in range(n)}
        assert target==allpairs
    assert len(result)==31
    return result

def delete(d,live,dead):
    # labels 0,1 are constants, labels 2*i and 2*i+1 copy/negate live i>0
    choices=[(0,1)+tuple(2*i+k for i in live if i*j for k in (0,1)) for j in dead]
    yield from product(*choices)
@lru_cache(None)
def recipes(d):
    result=[]
    for s in range(2<<(d)):
        dead=[i for i in range(d+1) if bits(s,i)]
        live=[i for i in range(d+1) if i not in dead]
        choices=list(delete(d,live,dead))
        for v in choices:
            result.append((tuple(zip(dead,v)),-1,None))
        if 0 in live:
            for v in choices:
                for h in gates(len(live)-1):
                    result.append((tuple(zip(dead,v)),0,(tuple(live[1:]),h)))
        for j in live:
            if j:
                for v in choices:
                    for h in range(6 if 0 in live else 4):
                        result.append((tuple(zip(dead,v)),j,h))
    return result
def read(v,a):return v if v<2 else a[v>>1]^(v&1)

# Exclusion of a gate that outputs 1 at the origin.
def zero_rows(d,q,c):
    for s in range(1<<d):
        dead=[i+1 for i in range(d) if bits(s,i)]
        live=[i+1 for i in range(d) if not bits(s,i)]
        for v in delete(d,live,dead):
            for flips in product((0,1),repeat=len(live)):
                row=[]
                for y in range(1<<d):
                    a=[0]+[bits(y,i) for i in range(d)]
                    if not all(a[i]==read(w,a) for i,w in zip(dead,v)):row.append(Q(0));continue
                    t=sum((1-2*a[i])*k for i,k in zip(live,flips))-sum(a[i] for i in dead)
                    row.append(c**len(dead)*q**t)
                yield row
def zero(q,r,c,proof):
    mx=Q(0)
    for d,m in ms:
        rows=list(zero_rows(d,q,c))
        score=Q(0)
        for x in range(2):
            a=proof[f'{d}.{m}.{x}']
            coeff=[(i,Q(t,S)) for i,t in a]
            assert all(0<=i<len(rows) and t>=0 for i,t in coeff)
            for y in range(1<<d):
                assert sum(rows[i][y]*t for i,t in coeff)>=r**(x^1^bits(m,y))
            score+=q**x*sum(t for _,t in coeff)
        mx=max(mx,score)
    assert mx<c
    return mx

def shortfamilies():
    result=[]
    for d,m,u in labels():
        for v in range(1<<d):
            if v&~u:continue
            if m in (6,8,14) and u==3 and v==2:continue
            result.append((d,m,u,v))
    assert len(result)==84
    for d in (1,2,3):
        actual=set()
        each=[(m,u,v) for k,m,u,v in result if k==d]
        for m,u,v in each:
            for p in permutations(range(d)):
                def perm(y):return sum(bits(y,p[i])<<i for i in range(d))
                actual.add((table(bits(m,perm(y)) for y in range(1<<d)),
                            sum(bits(u,i)<<p[i] for i in range(d)),sum(bits(v,i)<<p[i] for i in range(d))))
        expect={(m,u,v) for m in gates(d) if not m&1 and all(any(bits(m,y)!=bits(m,y^(1<<i)) for y in range(1<<d)) for i in range(d))
                for u in range(1<<d) for v in range(1<<d) if not v&~u}
        assert actual==expect
    return result

def proj_op(d,m,w,z,q,r,c):
    x,y,g=z
    f=bits(m,y)
    if len(w)==1:
        h,=w
        assert 0<=h<5
        if h<2:return (x==h)*c/(q**x*r**(x^f))
        if h==2:return q**(1-2*x)
        return r**((x^(h-3))-(x^f))
    section,top,code=w
    assert 0<=section<2<<(d)
    kill=section&1;mask=(section>>1)^((1<<d)-1)
    live=[i for i in range(d) if not bits(mask,i)]
    dead=[i for i in range(d) if bits(mask,i)]
    out=Q(1)
    new=[x]+[bits(y,j) for j in range(d)]
    for j in reversed(live):
        code,a=divmod(code,6 if kill else 10)
        k=a>>1
        val=(bits(g,j),0,1,x,1-x)[k]
        t=new[j+1]
        out*=q**((1-2*t)*(a&1))*r**((t^val)-(t^bits(g,j)))
    for j in reversed(dead):
        code,a=divmod(code,2+2*len(live))
        val=a if a<2 else new[live[(a-2)//2]+1]^(a&1)
        t=new[j+1]
        if t!=val:return Q(0)
        out*=c/q**t/r**(t^bits(g,j))
    assert code==0
    if kill:
        assert top in (0,1)
        return (x==top)*out*c/q**x/r**(x^f)
    fs=gates(len(live))
    flip,i=divmod(top,len(fs))
    assert flip in (0,1)
    val=bits(fs[i],table(new[j+1] for j in live))
    return out*q**((1-2*x)*flip)*r**((x^val)-(x^f))
def hull(q,r,c,data):
    count=0
    peak=-1
    for d,m in ms:
        rows=data[f'{d}.{m}']
        assert len(rows)==4
        count+=sum(map(len,rows))
        for x,y,g in product(range(2),range(1<<d),range(1<<d)):
            f=bits(m,y)
            pos=(x,f,x+f+(x^f),-x)
            for a,cap,row in zip(pos,[285,318,694,-116],rows):
                val=Q(a)-Q(cap,1000)
                for w,k in row:
                    assert k>=0
                    val-=Q(k,S)*(proj_op(d,m,w,(x,y,g),q,r,c)-1)
                peak=max(peak,val)
                assert val<0,(d,m,x,y,g,a,cap,float(val))
    print("projection",count,float(peak))
    return peak

def families():
    good=[]
    for d,m,u,t in shortfamilies():
        for h in range(1<<d):
            if h & ~(u^t):continue
            if m in (6,8,14) and u==3 and t==0 and h==2:continue
            good.append((d,m,u,t,h))
    assert len(good)==178
    for d in (1,2,3):
        used=set()
        for dd,m,u,t,h in good:
            if dd!=d:continue
            for p in permutations(range(d)):
                def perm(y):return sum(bits(y,p[i])<<i for i in range(d))
                def back(S):return sum(bits(S,i)<<p[i] for i in range(d))
                used.add((table(bits(m,perm(y)) for y in range(1<<d)),back(u),back(t),back(h)))
        target={(m,u,t,h) for m in gates(d) if not m&1 and
                all(any(bits(m,y)!=bits(m,y^(1<<i)) for y in range(1<<d)) for i in range(d))
                for u in range(1<<d) for t in range(1<<d) if not t&~u
                for h in range(1<<d) if not h&~(u^t)}
        assert used==target
    return good
def role(d,m,j):
    if d==3 and j==0:return 1
    return 2*bits(m,1<<j)
def root_tag(m,j,y):
    return bits(y,j)+2*bits(m,y&~(1<<j))+4*bits(m,y|(1<<j))

PRIOR=Q(207,1000)
WEIGHT=Q(158,1000)
def priority_bit(key,b,e):
    d,m,u,t,h,split=key
    j=min((i for i in range(d) if bits(u,i)),key=lambda i:(d==3 and i!=1,1-bits(h,i),i))
    if bits(t,j):return bits(b,j)
    if bits(h,j):return 1-(1-bits(b,j))*bits(e,j)
    return bits(b^e,j)

def guards(key):
    d,m,u,t,h,split=key
    return sorted((j for j in range(d) if bits(u,j)),key=lambda j:(d==3 and j!=1,j))
def quick_hint(key,j,b,e):
    if bits(key[3],j):return bits(b,j)
    return bits(b^e,j)*(1+2*bits(b,j))
def common(key,b,e):
    def value(j):
        if bits(key[3],j):return bits(b,j)
        if bits(key[4],j):return 1-(1-bits(b,j))*bits(e,j)
        return bits(b^e,j)
    j,k=guards(key)[:2]
    return value(j)==value(k)
def layers(key,z,pars,recv,tag,variant,mask,inc,mode):
    d,m,u,v,h,split=key
    x,y,b,e=z
    th=pars[0]
    mut=[j for j in range(d) if bits(u,j)]
    k=len(mut);f=bits(m,y)
    a=sum(pars[1+role(d,m,j)] for j in mut)
    c=sum(pars[4+8*role(d,m,j)+root_tag(m,j,y)] for j in mut)
    a+=recv*pars[28]
    c+=recv*pars[29+f]
    assert a+th+WEIGHT<=1 and c+th+WEIGHT<=1
    extra=WEIGHT if split!=0 else Q(0)
    narrow=d==2 and m==2 and u==1
    wide=d==3 and not bits(u,0)
    for j in range(d):
        if not (bits(mask,j) or bits(mask,j+3)):continue
        other=sorted([i for i in range(d) if i!=j],key=lambda i:(bits(u,i),i))
        if other:
            t0=other[0]
            full=bits(y,t0)+2*bits(e if x else b,t0)
            early=bits(b,t0)+2*bits(e,t0) if bits(u,t0) else full
        else:early=full=0
        g=1-(1-bits(b,j))*bits(e,j)
        if bits(mask,j):
            yield bits(y,j),early,th*g/8
            yield bits(y,j),(x,g,full),th/12
        else:
            yield bits(y,j),(x,g,bits(b,j),full),th/16
    if d==3:
        small=(u&1)*int(f==bits(m,y^1))
        active=bits(u,1+(y&1))
        yield x,f,th*small/6
        yield x,y,th*(2-(u&1)-active)/6-(th/16 if wide and bits(h,1) else 0)
        yield x,2*(y&1)+f,th*(2-active)/12
    elif d==2:
        for j in range(2):
            if j in mut:
                quiet=int(f==bits(m,y^(1<<j)))
                yield x,bits(y,1-j),th*quiet/(8 if narrow and bits(h,0) else 4)
            else:yield x,y,th/(6 if narrow and bits(h,0) else 4)
    else:yield x,y,th*(2-u)/4
    def n(j):return 2-bits(b^e,j)*(1-bits(v,j))
    def pieces(order,t,hist):
        h=sum(n(j) for j in order[:t])
        if t==d:
            yield hist,Q(1,h+1)
            return
        j=order[t]
        if j not in mut:
            yield hist,Q(1,h+1)-Q(1,h+3)
        else:
            yield hist,Q(1,h+1)-Q(1,h+2)
            val=bits(b if bits(v,j) else b^e,j)
            yield 2*hist+val,Q(1,h+2)-Q(1,h+1+n(j))
    order=sorted(range(d),key=lambda j:(bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        for step,(hist,prob) in enumerate(pieces(order,t,pref)):
            if k>0 and not t and not step and (k<d or variant==1):
                j=guards(key)[int(k==d)]
                extra_rate=Q(1,6)
                assert prob>=extra_rate
                yield x,hist,th*(prob-extra_rate)/2
                yield x,(hist,quick_hint(key,j,b,e)),th*extra_rate/2
            else:yield x,hist,th*prob/2
            aux=2*hist+x
            for j in order[:t]:
                if j in mut:
                    act=bits(b^e,j)
                    yield bits(y,j),aux*act,th*prob*act/2
                    aux=2*aux+bits(y,j)
        if t<d:
            j=order[t]
            pref=8*pref+2*bits(b,j)+4*bits(e,j)+(1-bits(b^e,j))*bits(y,j)
    for i,j in enumerate(order):
        if i and j in mut:
            act=bits(b^e,j)
            p=Q(1,2+bits(v,j))-Q(1,1+sum(n(l) for l in order[:i+1]))
            if i>=2 and order[0] not in mut:
                u0=order[0]
                block=Q(1,4+bits(v,j))-Q(1,1+sum(n(l) for l in order[:i+1]))
                assert block>=0
                yield bits(y,j),(4*x+2*bits(b,j)+bits(e,j),bits(y,u0),bits(b,u0)),th*act*block/2
                p-=block
            yield bits(y,j),act*(4*x+2*bits(b,j)+bits(e,j)),th*act*p/2
    later=[]
    order=sorted(range(d),key=lambda j:(1-bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        for step,(hist,prob) in enumerate(pieces(order,t,pref)):
            if variant==1 and t==0 and step==0:
                obs=quick_hint(key,guards(key)[1],b,e)
                parts=[(hist,prob*2/3,None),(hist,prob/3,obs)]
            else:parts=[(hist,prob,None)]
            for hh,wt,seen in parts:
                hc=(hh,seen);hd=(y,hh,seen)
                yield x,hc,(1-th-a-extra)*wt/2
                yield x,hd,(1-th-c-extra)*wt/2
                if split==1:
                    g0=priority_bit(key,b,e)
                    later.extend([(x,(hc,g0),extra*wt/2),(x,(hd,g0),extra*wt/2)])
        if t<d:
            j=order[t]
            pref|=(2*bits(b,j)+bits(e,j))<<(2*j)
    from math import comb
    for j in mut:
        l=bits(v,j)+2*bits(h,j)
        A=pars[1+l]
        B=pars[4+8*l+x+2*bits(b,j)+4*bits(e,j)]
        for s in range(1<<d):
            if bits(s,j):continue
            p=Q(1,2*d*comb(d-1,s.bit_count()))
            yield bits(y,j),y&s,p*A
            yield bits(y,j),(y&s)+(x<<d)+(b<<(d+1))+(e<<(2*d+1)),p*B
    if split in (-1,2):
        yield x,0,extra/2
        yield x,y,extra/2
    yield from later
    for j in range(d):
        if not bits(tag,j):continue
        assert not bits(u,j)
        coeff=Q(1,1 if bits(inc,j) else 2)
        A=coeff*pars[28];B=coeff*pars[29+bits(b,j)]
        for s in range(1<<d):
            if bits(s,j):continue
            p=Q(1,2*d*comb(d-1,s.bit_count()))
            yield bits(y,j),y&s,p*A
            yield bits(y,j),(y&s)+(x<<d)+(b<<(d+1))+(e<<(2*d+1)),p*B
def states(key):
    d,m,u,*_=key
    for y,b,e in product(range(1<<d),repeat=3):
        if (b^e)&~u:continue
        for x in range(2):yield x,y,b,e

def ratio(recipe,a,fg,b,e,W,r):
    removed,j,h=recipe
    val=Q(1)
    for i,v in removed:
        if a[i]!=read(v,a):return Q(0)
        val/=W[a[i],fg[i]]
    if j==-1:return val
    if j==0:
        live,table=h
        new=bits(table,sum(a[i]<<t for t,i in enumerate(live)))
    else:new=(0,1,bits(b,j-1),bits(e,j-1),a[0],1-a[0])[h]
    return val*r**((a[j]^new)-(a[j]^fg[j]))


def projected(key,x,b,e):
    d,m,u,t,h,split=key
    args=[x]
    for j in range(d):
        if bits(u,j):
            if bits(t,j):args.extend((bits(b,j),bits(e,j)))
            else:args.append(bits(b^e,j))
    return args

@lru_cache(None)
def op_base(key):
    d,m,u,t,h,split=key
    n=len(projected(key,0,0,0))
    result=[('base',a) for a in recipes(d)]
    if n==1:return result
    choices=range(2,2*n)
    for v in choices:
        result.append(('sub',v,()))
        for i in range(d):result.append(('copy',v,i+1))
    for s in range(1,1<<d):
        dead=[i+1 for i in range(d) if bits(s,i)]
        live=[i+1 for i in range(d) if not bits(s,i)]
        for seq in delete(d,live,dead):
            for v in choices:result.append(('sub',v,tuple(zip(dead,seq))))
    for j in range(d):
        if bits(u,j) and not bits(t,j):
            for v in range(2*n+2):result.append(('quiet',v,j+1))
    if n<=5:
        for j in range(d):
            for f in gates(n):result.append(('gate',f,j+1))
    for j in range(d):
        for a in choices:
            for b in choices:result.append(('both',a,j+1,b))
    return result

@lru_cache(None)
def book(key):
    d,m,u,t,h,split=key
    r=list(op_base(key))
    for i in range(4):
        for j in range(d+1):r.append(('marg',i,j))
    for j in range(d):
        if not bits(u,j):continue
        choices=(0,1) if bits(t,j) else (2,) if bits(h,j) else (3,4)
        for i in choices:r.append(('role',i,j))
    if split!=2:
        r.append(('pr',0))
        if split>=0 and u:r.append(('pr',1))
    return r

def affine_keys(key,recv,tag):
    d,m,u,v,h,split=key
    slots=[j for j in range(d) if bits(h,j) and role(d,m,j)==2]
    for masks in product((0,1,2),repeat=len(slots)):
        mark=sum(1<<(j+(k-1)*3) for j,k in zip(slots,masks) if k)
        for inc in range(1<<d):
            if inc&~tag:continue
            for mode in range(recv+1):
                yield mark,inc,mode
def eligible(d,m,u):return d==2 and m==2 and u==1
def extend(key,mask):
    d,m,u,t,h,split=key
    rows=[]
    for j in range(d):
        if bits(mask,j+3):rows.append(('inhibit',j))
        if bits(mask,j):rows.extend([('constant',j),('inhibit',j)])
    for j in range(d):
        if not bits(u,j):continue
        for k in range(d):
            for val in [0,1]:
                if not val and bits(h,j) and not (mask&(9<<j)):continue
                rows.append(('two_del',j,k,val))
    return rows

def state_name(mask,inc,mode):return str(mask)+"@"+str(inc+8*mode)

def factor(recipe,a,fg,b,e,W,r,key):
    if recipe[0]=="two_del":
        _,j,k,h=recipe
        d,m,u,t,H,split=key
        p,v=bits(b,j),bits(e,j)
        w=p if bits(t,j) else 1-(1-p)*v if bits(H,j) else p^v
        assert Q(11308,10000)*W[0,0]<=1
        if w!=h or a[k+1]!=h:return Q(0)
        return (Q(11308,10000)*(W[0,0]/W[1,1])**h)**2/r**(a[k+1]^fg[k+1])
    if recipe[0]=="inhibit":return 1+Q(116,1000)-(1-(1-bits(b,recipe[1]))*bits(e,recipe[1]))
    if recipe[0]=="constant":return 1+bits(b,recipe[1])-Q(1,10**6)
    if recipe[0]=='common':
        return 1+int(not common(key,b,e))-Q(1,10**6)
    if recipe[0]=='pr':
        split=key[-1]
        if not recipe[1]:return 1+(PRIOR-a[0])*(1 if split==-1 else -1)
        return 1+(PRIOR-priority_bit(key,b,e))*(2*split-1)
    if recipe[0]=='marg':
        _,i,j=recipe
        v,p=a[j],fg[j]
        return 1+(v-Q(285,1000),p-Q(318,1000),v+p+(v^p)-Q(694,1000),Q(116,1000)-v)[i]
    if recipe[0]=='role':
        _,i,j=recipe
        v,p=bits(b,j),bits(e,j)
        return 1+(v-Q(285,1000),Q(116,1000)-v,Q(715,1000)-(1-v)*p,(v^p)-Q(285,1000),Q(116,1000)-(v^p))[i]
    if recipe[0]=='base':return ratio(recipe[1],a,fg,b,e,W,r)
    v=projected(key,a[0],b,e)
    op,f,j=recipe[:3]
    def proj(i):return v[i>>1]^(i&1)
    if op=='sub':
        if a[0]!=proj(f):return Q(0)
        return ratio((((0,a[0]),)+j,-1,None),a,fg,b,e,W,r)
    mul=Q(1)
    if op=='both':
        if a[0]!=proj(recipe[3]):return Q(0)
        mul/=W[a[0],fg[0]]
    if op=='quiet':
        if bits(b^e,j-1):return Q(1)
        new=f if f<2 else proj(f-2)
    elif op=='gate':new=bits(f,table(v))
    else:
        assert op in ('both','copy')
        new=proj(f)
    return mul*r**((a[j]^new)-(a[j]^fg[j]))



def mix(a,t):return (1-t)*a[0]+t*a[1]
def kernel(A,B,x,y,q,r):
    return q**(x+y)*r**((x^bits(A,y))+(y^bits(B,x)))
def checked_potentials(types,master,q,r,K,show=True):
    tags=sorted({ab for u,v in types for ab in [(u,v),(v,u)]})
    assert all(0<=a<12 and 0<=b<12 for a,b in tags)
    width=2*K+3
    assert len(master)==332+319+2*width*len(tags)
    grid=[Q(1)]+[r**a/(1+r**a) for a in range(-K,K+1)]+[Q(0)]
    fees={}
    for k,(A,B) in enumerate(tags):
        start=319+2*k*width
        for y in (0,1):
            W=[kernel(A,B,x,y,q,r) for x in (0,1)]
            fees[A,B,y]=[mix(W,p)*master[start+y*width+i] for i,p in enumerate(grid)]
    slack=Q(1)
    for A,B in tags:
        for i,p in enumerate(grid):
            for j,t in enumerate(grid):
                a=mix([fees[A,B,y][i] for y in (0,1)],t)
                b=mix([fees[B,A,x][j] for x in (0,1)],p)
                assert a+b>=0,(A,B,i,j,float(a+b))
                slack=min(slack,a+b)
    if show:print('ordered tag pairs',len(tags),'minimum paired slack',float(slack))
    @lru_cache(None)
    def value(A,B,y,a):
        if (A,B,y) not in fees:return Q(0)
        p=Q(0) if a=='+' else Q(1) if a=='-' else r**a/(1+r**a)
        idx=next(j for j in range(width-1) if grid[j]>=p>=grid[j+1])
        t=(grid[idx]-p)/(grid[idx]-grid[idx+1])
        v=mix(fees[A,B,y][idx:idx+2],t)
        return v/mix([kernel(A,B,x,y,q,r) for x in (0,1)],p)
    return value
def paired(key,y,b,e):
    d,m,u,typ,high,split=key
    for j in range(d):
        if not bits(u,j):continue
        G=bits(y,j)
        A=4*role(d,m,j)+bits(m,y&~(1<<j))+2*bits(m,y|(1<<j))
        B=4*bits(typ,j)+8*bits(high,j)+bits(b,j)+2*bits(e,j)
        a=((e^y)&~(1<<j)).bit_count()-((b^y)&~(1<<j)).bit_count()
        yield A,B,G,a

def mix_profile(groups,statew):
    # Relative weights only.  Each entry is a positive binary32 value in units of 2^-149.
    assert all(1<=v<(255<<23) for v in statew)
    data=[v if v<1<<23 else ((1<<23)+(v&((1<<23)-1)))<<((v>>23)-1) for v in statew]
    weights=[]
    count=0
    for group in zip(*groups):
        mass={}
        for w,(bit,context,rate) in zip(data,group):
            assert rate>=0
            if not rate:continue
            if context not in mass:mass[context]=[Q(0),Q(0)]
            mass[context][bit]+=rate*w
        count+=len(mass)
        row={}
        for ctx,(a,b) in mass.items():
            p=max(1,min(P0-1,round(P0*b/(a+b))))
            row[ctx]=(lu(Q(P0,P0-p)),lu(Q(P0,p)))
        weights.append(row)
    return weights,count

def verify_case(key,data,master,q,r,c,M,recv,tag,cap,pot,variant=0,mask=0,inc=0,mode=0):
    d,m,u,typ,high,split=key
    rates=master[:31]
    fee=master[311:319]
    assert min(fee)>=0 and min(rates)>=0

    flow={}
    for i,(t,v) in enumerate(combinations(range(24),2)):
        flow[t,t]=flow[v,v]=Q(0)
        flow[t,v]=master[31+i]
        flow[v,t]=-flow[t,v]
    W={(a,g):q**a*r**(a^g)/c for a,g in product((0,1),repeat=2)}
    logW={k:lu(t) for k,t in W.items()}
    statew,dual=data
    terms=[]
    assert variant in (0,1,2)
    if variant:assert u.bit_count()>=2
    catalog=book(key)+([('common',)] if variant==2 else [])+extend(key,mask)
    for i,t in dual:
        assert t>=0 and 0<=i<len(catalog)
        terms.append((catalog[i],Q(t,S)))
    state=list(states(key))
    layers0=[list(layers(key,z,rates,recv,tag,variant,mask,inc,mode)) for z in state]
    assert len(state)==len(statew)
    assert len(set(map(len,layers0)))==1
    K,probs=mix_profile(layers0,statew)
    vals=[]
    for z,group in zip(state,layers0):
        x,y,b,e=z
        f=bits(m,y)
        a=(x,)+tuple(bits(y,j) for j in range(d))
        fg=(f,)+tuple(bits(e if x else b,j) for j in range(d))
        V=logW[x,f]-recv*master[307+2*x+f]
        for (v,ctx,t),row in zip(group,K):
            assert t>=0
            if t:V+=t*row[ctx][v]
        for j in range(d):
            yj=a[j+1]
            if bits(tag,j):
                idx=2*yj+fg[j+1]
                V+=master[307+idx]/(1 if bits(inc,j) else 2)
                if bits(inc,j):
                    f0=bits(m,y&~(1<<j))
                    f1=bits(m,y|(1<<j))
                    pressure=(f0^f1)*(1-2*(x^f0))
                    V+=master[793+3*idx+1+pressure]
            if bits(u,j):
                l=x+2*bits(m,y&~(1<<j))+4*bits(m,y|(1<<j))
                h=yj+2*bits(b,j)+4*bits(e,j)
                V+=flow[l+8*role(d,m,j),h+8*(bits(typ,j)+2*bits(high,j))]
                if bits(high,j) and role(d,m,j)==2:
                    ab=8*l+h;ba=8*h+l
                    small=eligible(d,m,u)
                    wide=d==3 and not bits(u,0)
                    if wide:V+=master[473+128+ab]
                    if small and bits(mask,j+3):V+=master[473+192+ab]
                    if wide and bits(mask,j):V-=master[473+192+ba]
                    if wide and bits(mask,j+3):V+=master[473+256+ab]-master[473+256+ba]
                    if bits(mask,j+3):V-=master[473+128+ba]
                    if eligible(d,m,u):V+=master[473+ab]
                    if bits(mask,j):
                        V-=master[473+ba]
                        if eligible(d,m,u):V+=master[473+64+ab]-master[473+64+ba]
            elif f!=bits(m,y^(1<<j)):
                i=4*yj+2*fg[j+1]
                V+=fee[i] if x==f else fee[i+1]-fee[i]
        for recipe,t in terms:
            V-=t*(factor(recipe,a,fg,b,e,W,r,key)-1)
        vals.append(V)
    peak=-100
    for i in range(0,len(state),2):
        x,y,b,e=state[i]
        assert not x and state[i+1]==(1,y,b,e)
        f=bits(m,y)
        T=q*r**(1-2*f+(e^y).bit_count()-(b^y).bit_count())
        A,B=fee[2*f:2*f+2]
        C,E=fee[4+2*f:6+2*f]
        v,w=vals[i:i+2]
        pairs=list(paired(key,y,b,e))
        limit=1 if mode else M if recv==cap else recv
        for t in range(-limit,limit+1):
            shift=sum(pot(P,G,h,t+a) for P,G,h,a in pairs)
            R=T*r**t
            if mode:
                j=793+3*f+t+1
                shift-=(master[j]+R*master[j+6])/(1+R)
            peak=max(peak,shift+((v-A*t-B*max(0,-t))+R*(w+C*t-E*max(0,t)))/(1+R))
        if recv<cap or mode:continue
        v+=sum(pot(P,G,h,'+') for P,G,h,a in pairs)
        w+=sum(pot(P,G,h,'-') for P,G,h,a in pairs)
        extra=r**(M+1)/(1-r)
        peak=max(peak,v-A*M+T*C*extra,w-C*M+A*extra/T)
    assert peak<0,(key,recv,tag,float(peak))
    return peak,len(state),probs,len(terms)



def init_local(master,q,r,c,types,K,M,cap):
    global DATA
    DATA=master,q,r,c,M,cap,checked_potentials(types,master,q,r,K,False)

def check_local(args):
    k,nm,recv,tag,witness,variant,mask,inc,mode=args
    master,q,r,c,M,cap,pot=DATA
    t,n,h,coef=verify_case(k,witness,master,q,r,c,M,recv,tag,cap,pot,variant,mask,inc,mode)
    lu.cache_clear()
    return nm,t,n,h,coef

def verify(proof,workers=1):
    q,r,c,goal=map(Q,proof['params'])
    assert (q,r,c,goal)==tuple(map(Q,["0.454","0.279","1.131246239","0.066"]))
    assert 0<q<1 and 0<r<Q(1,2) and c>1+q*r and goal>0
    assert -dplus*lu(dplus)-(1-dplus)*lu(1-dplus)>lu(Q(2))/2
    bound=ld(Q(2))/2+(dplus+goal)*ld(q)+goal*ld(r)
    assert lu(c)<bound
    print('goal',goal,'cost slack >',float(bound-lu(c)))
    mx=zero(q,r,c,proof['zero'])
    print('nonzero at origin, max ratio',float(mx/c))
    hull(q,r,c,proof['hull'])
    M,K,cap=proof['M'],proof['K'],proof['cap']
    assert type(M)==type(K)==type(cap)==int and M>=K+2 and K>=0 and cap==1 and cap<=M
    master=[Q(i,S) for i in proof['master']]
    pot=checked_potentials(proof['pairs'],master,q,r,K)
    count=states_n=probs=coeffs=0
    peak=-100
    allcases=[]
    for j in families():
        opts=(2,) if '.'.join(map(str,j+(2,))) in proof['groups'] else ((-1,0,1) if j[2] else (-1,0))
        allcases.extend(j+(i,) for i in opts)
    jobs=[]
    for k in allcases:
        key='.'.join(map(str,k))
        d,m,u,t,h,split=k
        for recv in range(int(u==0),cap+1):
            for tag in range(1<<d):
                if tag&u:continue
                nm=key+'/'+str(recv)+'/'+str(tag)
                joblist=list(affine_keys(k,recv,tag))
                if nm+'#'+state_name(*joblist[0]) in proof['cases']:vs=[0]
                else:vs=[1,2]
                for variant in vs:
                    n0=nm+(':'+str(variant) if variant else '')
                    for mask,inc,mode in joblist:
                        name=n0+'#'+state_name(mask,inc,mode)
                        jobs.append((k,name,recv,tag,proof['cases'][name],variant,mask,inc,mode))
    args=(master,q,r,c,proof['pairs'],K,M,cap)
    if workers==1:
        init_local(*args)
        rows=map(check_local,jobs)
    else:
        import multiprocessing as mp
        with mp.Pool(workers,initializer=init_local,initargs=args) as pool:
            rows=pool.map(check_local,jobs,chunksize=2)
    for nm,t,n,h,coef in rows:
        count+=1;states_n+=n;probs+=h;coeffs+=coef
        if t>peak:top=nm;peak=t
    assert set(proof['groups'])=={'.'.join(map(str,k)) for k in allcases}
    assert len(proof['cases'])==count
    print('cases, states, probabilities, multipliers',count,states_n,probs,coeffs)
    print('maximum',top,float(peak),'exact fraction',peak)
    return peak
if __name__=='__main__':
    raw=open(sys.argv[1],'rb').read()
    print(len(raw),hashlib.sha256(raw).hexdigest())
    verify(json.loads(raw),int(sys.argv[2]) if len(sys.argv)>2 else 1)
