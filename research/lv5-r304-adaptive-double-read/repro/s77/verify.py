"""R304, Supplement 77. Updated from Supplement 72. Python >=3.10, standard library, assertions enabled.
Derived from Supplement 51. No imports from the numerical generator.
"""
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

# Normalize gate roles up to input permutations.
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
# Integer scales for entropy and linear forms
R0=10080*512
U=2*R0*S
H=U*D
M0=H//S
assert H==M0*S
def pr(t):
    assert t>=1 and R0%t==0
    return R0//t
def mul(w,p):
    assert w%(2*R0)==0
    return (w//(2*R0))*p
def mp0(p,w):
    assert w%R0==0
    return (w//R0)*p
def zceil(t):return -(-t//1)
@lru_cache(None)
def loggrid(t):
    return core(t,32768)[1]
def probcode(y):
    # Upper bound for D*log(P0/y) using a grid and the tangent from below.
    assert 1<=y<P0
    u=P0;v=y
    k=u.bit_length()-v.bit_length()
    v<<=k
    if u<v:u*=2;k-=1
    z=u<<15
    t=z//v
    assert 32768<=t<=65536
    return k*U2+loggrid(t)+128-((v*t-z)*D//(v*t))

# The two numerical labels at a directed port are the output bit and the
# predictions with the specified input set to zero, then one.
LETTERS="PBRAXTUMNDI"
FORMS={(1,2):"P",(2,2):"BR",(2,8):"AA",(2,6):"XX",(3,228):"TMD",(3,78):"UNI"}
BOUND={
    "P":(188,203,133,190,56,113,476),"B":(126,201,23,169,0,113,469),
    "A":(115,150,2,64,53,113,326),"X":(223,272,196,283,45,113,668),
    "T":(128,236,26,227,0,113,566),"U":(184,280,115,310,0,113,690),
}
for w in ("BR","TMD","UNI"):
    for s in w[1:]:BOUND[s]=BOUND[w[0]]

# Table of reciprocal roles from 31, with additional exclusions from 32-34.
ALL="PBRAXOTUMNDI"
RECIP="""..------.---
..------...-
--..--.---..
--..--......
----------.-
----------.-
--..--.---..
---.----.-.-
..-.---....-
-.-.----...-
-...........
--..--.---..""".split()
def legal(s,t):
    return RECIP[ALL.index(s)][ALL.index(t)]=="." and s+t not in ("PP","AR","RA","AN","NA","AI","IA","AU","UA")
assert all(legal(s,t)==legal(t,s) for s in LETTERS for t in LETTERS)
def rtype(s):
    return 1 if s in "TU" else 2 if s in "PBXMN" else 0

def domains():
    V={s:set() for s in LETTERS}
    for (d,m),types in FORMS.items():
        for j,s in enumerate(types):
            assert role(d,m,j)==rtype(s)
            for y in range(1<<d):
                for x in (0,1):
                    V[s].add(x+2*bits(m,y&~(1<<j))+4*bits(m,y|(1<<j)))
    return V
TOKENS=domains()
PAIRS=sorted(((s,i),(t,j)) for s,t in product(LETTERS,repeat=2) if legal(s,t)
             for i in TOKENS[s] for j in TOKENS[t] if (s,i)<(t,j))
assert len(PAIRS)==718
PAIRIDX={a:k+805 for k,a in enumerate(PAIRS)}
def signed(master,left,right):
    if left==right:return 0
    if left<right:return master[PAIRIDX[left,right]]
    return -master[PAIRIDX[right,left]]

def is_delayed(key,recv,mask):
    return key[0]>=2 and key[2].bit_count()==1 and not recv and bool(mask)
def can_host(key,recv,mask):
    d,m,u,t,h,split=key
    j=0 if d==2 else 1
    return bool((recv or u.bit_count()>=2) and (eligible(d,m,u) or (d==3 and not u&1))
                and bits(h,j) and mask&(9<<j))
def plans(key,recv,tag,variant,mask,inc,mode):
    d,m,u,t,h,split=key
    if m==14:return
    gate=FORMS[d,m]
    top=gate[0]
    n=u.bit_count()
    if d==1 and u!=1:return
    if top=="X" and (not recv or mode and n<2):return
    if top=="U" and (not recv and n<2 or mode and n==0):return
    if top=="B" and not recv and not bits(u,0):return
    if top in "AB" and split==-1:return
    if top=="X" and split in (0,1):return
    choices=[]
    for j,w in enumerate(gate):
        if not bits(u,j):
            choices.append("-")
            continue
        candidates=[s for s in LETTERS if legal(w,s) and rtype(s)==bits(t,j)+2*bits(h,j)]
        if bits(mask,j):candidates=[s for s in candidates if s=="B"]
        if bits(mask,j+3):candidates=[s for s in candidates if s in "MN"]
        if top=="B" and u==1 and not recv:candidates=[s for s in candidates if s in "BM"]
        choices.append(candidates)
    for a in product(*choices):
        if top=="A" and not recv and ("M" in a or not set(a).intersection("ATD")):continue
        if top=="U" and not recv:
            if a[1] not in "BMD":continue
            if a[0]!="D" and (a[0]!="-" or a[1] not in "BM" or a[2]!="I"):continue
            if a[1]=="D" and a[2] not in "RTI":continue
        if variant==2 and any(a[j]=="P" for j in guards(key)[:2]):continue
        if top in "BTU" and split==1 and n:
            j=min(guards(key),key=lambda i:(d==3 and i!=1,1-bits(h,i),i))
            if a[j]=="P":continue
        for host,blocked in product(range(1+can_host(key,recv,mask)),range(1+mode)):
            yield "".join(a),host,blocked
def feasible(key,z,variant,rev):
    x,y,b,e=z
    if variant==2 and not common(key,b,e):return False
    return all(s=="-" or bits(y,j)+2*bits(b,j)+4*bits(e,j) in TOKENS[s] for j,s in enumerate(rev))

# Marginals from 29 and physical bits visible in a reverse gate.
def margin_recipes(key,rev):
    for j,s in [(-1,FORMS[key[:2]][0])]+list(enumerate(rev)):
        if s=="-":continue
        for k,bound in enumerate(BOUND[s]):
            if k%2==0 and bound==0:continue
            yield ("box",j,k,bound)
        if j>=0 and s in "TUMNBDI":
            for side in (0,1):yield ("wire",j,s,side)

def margin_value(item,a,fg,b,e):
    op,j,s,t=item
    if op=="box":
        x,y=a[j+1],fg[j+1]
        v=(x,y,x^y)
        return 1000*sum(v)-t if s==6 else (1000*v[s//2]-t)*(1 if s%2 else -1)
    b0,e0=bits(b,j),bits(e,j)
    if s in "DI":
        return 115-1000*(b0|e0) if t else 1000*(b0&e0)-283
    w=(e0^int(s=="U")) if s in "TU" else 1-(1-b0)*e0
    return 1000*w-283 if t else 115-1000*w

def cond_steps(key,y,b,e,variant):
    # Counts are multiplied by R0. A duplicate address in later tests is
    # accompanied by an independent dummy priority.
    order=guards(key)
    tests=[]
    extra=[]
    for j in order:
        tests.append(quick_hint(key,j,b,e))
        if bits(key[3],j):extra.append(bits(e,j))
    prev=(y,)
    n=0
    if len(tests)>1 and variant:
        u,v=tests[:2]
        tests=tests[2:]
        if variant==1:
            yield prev,pr(3)
            yield prev+(u,),pr(6)
            yield prev+(v,),pr(6)
            n=2
        else:
            yield prev,pr(2)
            n=1
        prev+=(u,v)
    elif len(tests)==1 and extra:
        u,v=tests.pop(),extra.pop()
        yield prev,pr(3)
        yield prev+(u,),pr(6)
        yield prev+(v,),pr(6)
        n=2
        prev+=(u,v)
    for h in tests+extra:
        yield prev,pr(n+1)-pr(n+2)
        n+=1
        prev+=(h,)
    yield prev,pr(n+1)

def fractions67(key,pars,recv,mode,y):
    d,m,u,t,h,split=key
    f=bits(m,y)
    kinds=FORMS[d,m]
    a=recv*pars[28]+mode*pars[32]
    c=recv*pars[29+f]+mode*pars[33+f]
    for j,w in enumerate(kinds):
        if bits(u,j):
            a+=rate67(pars,w)
            c+=rate67(pars,w,1+root_tag(m,j,y))
    return a,c

def rate67(pars,w,h=0):
    i=rtype(w)
    ans=pars[1+i if h==0 else 4+8*i+h-1]+pars[35+9*LETTERS.index(w)+h]
    assert ans>=0
    return ans

def exact67(key,recv,mask,variant,mode,blocked):
    if is_delayed(key,recv,mask):return R0
    if not mode or blocked:return 0
    t=list(cond_steps(key,0,0,0,variant))[-1][1]
    assert R0%t==0
    return pr(R0//t+2)

def pre76(t):
    assert t>=1 and R0%(t<<t)==0
    return R0//(t<<t)
def set76(n,k):
    from math import comb
    assert 0<=k<=n<=2
    return sum((-1)**j*comb(n-k,j)*pre76(k+j+1) for j in range(n-k+1))

def ilayers(key,z,pars,recv,tag,variant,mask,inc,mode,rev,host,blocked,exact):
    d,m,u,v,h,split=key
    x,y,b,e=z
    th=pars[0]
    mut=[j for j in range(d) if bits(u,j)]
    k=len(mut);f=bits(m,y)
    a,c=fractions67(key,pars,recv,mode,y)
    assert 0<=a<=U-th-pars[31] and 0<=c<=U-th
    extra=pars[31] if split!=0 else 0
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
            yield bits(y,j),early,th*g//8
            yield bits(y,j),(x,g,full),th//12
        else:
            yield bits(y,j),(x,g,bits(b,j),full),th//16
    if d==3:
        small=(u&1)*int(f==bits(m,y^1))
        active=bits(u,1+(y&1))
        yield x,f,th*small//6
        yield x,y,th*(2-(u&1)-active)//6-(th//16 if wide and bits(h,1) else 0)
        yield x,2*(y&1)+f,th*(2-active)//12
    elif d==2:
        for j in range(2):
            if j in mut:
                quiet=int(f==bits(m,y^(1<<j)))
                yield x,bits(y,1-j),th*quiet//(8 if narrow and bits(h,0) else 4)
            else:yield x,y,th//(6 if narrow and bits(h,0) else 4)
    else:yield x,y,th*(2-u)//4
    def n(j):return 2-bits(b^e,j)*(1-bits(v,j))
    def pieces(order,t,hist,pr=pr):
        h=sum(n(j) for j in order[:t])
        if t==d:
            yield hist,pr(h+1)
            return
        j=order[t]
        if j not in mut:
            yield hist,pr(h+1)-pr(h+3)
        else:
            yield hist,pr(h+1)-pr(h+2)
            val=bits(b if bits(v,j) else b^e,j)
            yield 2*hist+val,pr(h+2)-pr(h+1+n(j))
    order=sorted(range(d),key=lambda j:(bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        for step,(hist,prob) in enumerate(pieces(order,t,pref)):
            if k>0 and not t and not step and (k<d or variant==1):
                j=guards(key)[int(k==d)]
                extra_rate=pr(6)
                assert prob>=extra_rate
                yield x,hist,mul(th,prob-extra_rate)
                yield x,(hist,quick_hint(key,j,b,e)),mul(th,extra_rate)
            else:yield x,hist,mul(th,prob)
            aux=2*hist+x
            for j in order[:t]:
                if j in mut:
                    act=bits(b^e,j)
                    yield bits(y,j),aux*act,mul(th*act,prob)
                    aux=2*aux+bits(y,j)
        if t<d:
            j=order[t]
            pref=8*pref+2*bits(b,j)+4*bits(e,j)+(1-bits(b^e,j))*bits(y,j)
    for i,j in enumerate(order):
        if i and j in mut:
            act=bits(b^e,j)
            p=pr(2+bits(v,j))-pr(1+sum(n(l) for l in order[:i+1]))
            if i>=2 and order[0] not in mut:
                u0=order[0]
                block=pr(4+bits(v,j))-pr(1+sum(n(l) for l in order[:i+1]))
                assert block>=0
                yield bits(y,j),(4*x+2*bits(b,j)+bits(e,j),bits(y,u0),bits(b,u0)),mul(th*act,block)
                p-=block
            yield bits(y,j),act*(4*x+2*bits(b,j)+bits(e,j)),mul(th*act,p)
    early=EARLY_A
    early_a=fractions67(key,early,recv,mode,y)[0]
    assert 0<=early_a<=U-th-pars[31]
    later=[]
    order=sorted(range(d),key=lambda j:(1-bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        early_parts=list(pieces(order,t,pref,pre76))
        for step,(hist,prob) in enumerate(pieces(order,t,pref)):
            assert hist==early_parts[step][0]
            early_w=early_parts[step][1]
            if variant==1 and t==0 and step==0:
                obs=quick_hint(key,guards(key)[1],b,e)
                assert set76(2,0)+set76(2,1)==early_w
                parts=[(hist,prob*2//3,None,set76(2,0)),(hist,prob//3,obs,set76(2,1))]
            else:parts=[(hist,prob,None,early_w)]
            for hh,wt,seen,ew in parts:
                assert 0<=ew<=wt
                hc=(hh,seen)
                yield x,hc,mul(U-th-a-extra,wt-ew)+mul(U-th-early_a-extra,ew)
                if split==1:
                    g0=priority_bit(key,b,e)
                    later.append((x,(hc,g0),mul(extra,wt)))
        if t<d:
            j=order[t]
            pref|=(2*bits(b,j)+bits(e,j))<<(2*j)
    if split in (-1,2):
        yield x,0,extra//2
    yield from later
    # In the conditional part a host has one delayed primary input.
    # The probability of the old subset is unchanged. Only the context moves.
    from math import comb
    delayed_port=(1 if d==3 else 0) if host else -1
    for j in range(d):
        if bits(u,j):
            A=rate67(pars,rev[j])
            A0=rate67(early,rev[j])
            B=rate67(pars,rev[j],1+x+2*bits(b,j)+4*bits(e,j))
        elif bits(tag,j):
            one=bits(inc,j)
            A=(pars[28]+one*pars[32])//(2-one)
            A0=(early[28]+one*early[32])//(2-one)
            B=(pars[29+bits(b,j)]+one*pars[33+bits(b,j)])//(2-one)
            assert A>=0 and B>=0
        else:continue
        for s in range(1<<d):
            if bits(s,j):continue
            p=pr(2*d*comb(d-1,s.bit_count()))
            pw=set76(d-1,s.bit_count())
            assert pw%2==0 and 0<=pw<=2*p and A0>=0
            yield bits(y,j),y&s,mp0(p-pw//2,A)+mp0(pw//2,A0)
            if j==delayed_port:
                known=((1<<d)-1)^(1<<j)
                yield bits(y,j),(y&known,x,b,e),mp0(p,B)

# The conditional code reveals zeros in three passes. All ranks are
# independent from pass to pass. Survival probabilities have denominator 100.
SURVIVAL=(100,35,8,0)
CS=100**3
def log_ratio_up(a,b):
    # D log(a/b) rounded upwards. After scaling, 1 <= a/b < 2.
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    z=a<<15
    t=z//b
    return k*(U2 if k>=0 else L2)+loggrid(t)-((b*t-z)*D//(b*t))

def signal_cost(a,b,old,new):
    # Tangent of H(a,b)-H(new/old*a,b), based on an interior prior.
    total=a+b
    p,h=divmod(P0*b,total)
    p=max(1,min(P0-1,p+int(2*h>total or 2*h==total and p&1)))
    if new==0:return probcode(P0-p),probcode(p)
    first=new*(P0-p)
    den=first+old*p
    l0=probcode(P0-p)+(-((-new*log_ratio_up(first,den))//old))
    l1=log_ratio_up(old*P0,den)
    return l0,l1

def physical(key,rev,b,e,variant):
    out=[]
    late=[]
    for j in guards(key):
        s=rev[j]
        a,h=bits(b,j),bits(e,j)
        if s in "TU":
            out.append(a);late.append(h^int(s=="U"))
        elif s in "PBXMN":
            out.append(1-(1-a)*h)
        else:
            out.append(a^h)
    n=1
    if variant:
        assert len(out)>=2
        if variant==2:
            assert out[0]==out[1]
            del out[1]
        else:n=2
    elif len(out)==1 and late:n=2
    out+=late
    return tuple(out[:n]),tuple(out[n:])

@lru_cache(None)
def templates(bit,main,aux,exact):
    from math import comb
    n=len(main)
    assert 0<=n<=2
    out=[]
    for stage,(old,new) in enumerate(zip(SURVIVAL,SURVIVAL[1:])):
        drop=(100 if bit else old)*100**(2-n)
        for j in range(1<<n):
            rate=pr((n+1)*comb(n,j.bit_count()))
            er=set76(n,j.bit_count())
            if not new and j+1==1<<n:
                z=table(main)
                p=drop*100**n
                i=n+1
                for w in aux:
                    i+=1
                    after=pr(i)
                    out.append(((stage,j,i,z),p*(rate-after),p*(er-pre76(i))))
                    z=z*2+w
                    rate,er=after,pre76(i)
                assert rate>=exact>=0
                e0=pre76(R0//exact) if exact else 0
                if rate>exact:out.append(((stage,j,i+1,z),p*(rate-exact),p*(er-e0)))
                continue
            for sig in range(1<<n):
                t=drop
                for i,v in enumerate(main):
                    emit=(1-v)*(100-(new if bits(j,i) else old))
                    t*=emit if bits(sig,i) else 100-emit
                if t:out.append(((stage,j,0,sig),t*rate,t*er))
    return out

# The final round uses the old rates. Other rounds add increments
# to the conditional transfer coefficients for each role and tag.
INDEX75=[29,30,33,34]+[35+9*i+t for i in range(len(LETTERS)) for t in range(1,9)]
assert len(INDEX75)==92
def stage_rates(pars,master):
    out=[]
    for p in (1705,1797):
        rates=list(pars)
        for i,k in enumerate(INDEX75):rates[k]+=master[p+i]
        out.append(rates)
    return out+[pars]

INDEX_A=[28,32]+[35+9*i for i in range(len(LETTERS))]
def rank_rates(pars,stages,master):
    early=list(pars)
    for j,i in enumerate(INDEX_A):early[i]+=master[1889+j]
    ce=[]
    for s,a in enumerate(stages):
        b=list(a)
        for j,i in enumerate(INDEX75):b[i]+=master[1902+s*92+j]
        ce.append(b)
    return early,ce

def scalars75(key,recv,mode,rev,inc,j):
    d,m,u,*_=key
    def val(p,t):
        if j<0:return U-p[0]-fractions67(key,p,recv,mode,t)[1]
        if bits(u,j):return rate67(p,rev[j],1+t)
        unit=bits(inc,j)
        return (p[29+t]+unit*p[33+t])//(2-unit)
    result=[]
    for t in range(1<<d if j<0 else 8 if bits(u,j) else 2):
        row=tuple(val(p,t) for p in STAGES75+EARLY_C)
        assert all(h>=0 and h%R0==0 for h in row)
        result.append(tuple(h//R0 for h in row))
    return result

def conditional_costs(key,state,statew,pars,recv,tag,variant,mask,inc,mode,rev,host,exact):
    d,m,u,*_=key
    delayed=is_delayed(key,recv,mask)
    skip=int(d==3) if host else -1
    count=0
    scores=[0]*len(state)
    weights=[v if v<1<<23 else ((1<<23)+(v&((1<<23)-1)))<<((v>>23)-1) for v in statew]
    assert U==2*R0*S
    for j in range(-1,d):
        if j<0:
            if delayed:continue
        elif j==skip or not(bits(u,j) or bits(tag,j)):continue
        rows=[]
        mix={}
        table75=scalars75(key,recv,mode,rev,inc,j)
        for z,w in zip(state,weights):
            x,y,b,e=z
            if j<0:
                hs=table75[y]
                main,aux=physical(key,rev,b,e,variant)
                bit=x
                base=y
                test=exact
            else:
                if bits(u,j):
                    hs=table75[x+2*bits(b,j)+4*bits(e,j)]
                else:
                    hs=table75[bits(b,j)]
                bit=bits(y,j)
                main=tuple(bits(y,i) for i in range(d) if i!=j and i!=skip)
                aux=()
                base=(x,b,e)
                test=0
            entries=[]
            row=mix.setdefault(base,{})
            for ctx,t,et in templates(bit,main,aux,test):
                assert 0<=et<=t
                j0=ctx[0]
                t=(t-et)*hs[j0]+et*hs[j0+3]
                if not t:continue
                item=row.get(ctx)
                if item is None:item=row[ctx]=[0,0]
                item[bit]+=w*t
                entries.append((t,item))
            rows.append((bit,entries))
        for group in mix.values():
            for ctx,entry in group.items():
                i=ctx[0]
                entry[:]=signal_cost(*entry,SURVIVAL[i],SURVIVAL[i+1])
            count+=len(group)
        for i,(v,terms) in enumerate(rows):
            scores[i]+=sum(t*item[v] for t,item in terms)
    return [-(-a//(2*CS)) for a in scores],count

def states(key):
    d,m,u,*_=key
    for y,b,e in product(range(1<<d),repeat=3):
        if (b^e)&~u:continue
        for x in range(2):yield x,y,b,e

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
    for j in range(d):
        if not bits(u,j):continue
        for val in [0,1]:
            if not val and bits(h,j) and not (mask&(9<<j)):continue
            rows.append(('star_del',j,val,(),()))
            for subset in range(1,2<<d):
                ids=tuple(i for i in range(d+1) if bits(subset,i))
                if len(ids)<2:continue
                for z in product((0,1),repeat=len(ids)):
                    rows.append(('star_del',j,val,ids,z))
    return rows

def twin_table(key,variant,mask):
    d,m,u,t,h,split=key
    order=guards(key)
    test=[]
    for a,j in enumerate(order):
        if bits(t,j):
            test.extend((0,j,p,i)for p,i in product(range(2),repeat=2))
        elif not bits(h,j):
            test.append((1,j))
        for k in order[a+1:]:
            independent=variant==1 and [j,k]==order[:2]
            for p,z in product(range(2),repeat=2):
                if p==z and not independent:continue
                if not p and bits(h,j) and not mask&(9<<j):continue
                if not z and bits(h,k) and not mask&(9<<k):continue
                test.append((2,j,k,p,z))
    out=[]
    for obs in test:
        for sub in range(2<<d):
            ix=tuple(i for i in range(d+1)if bits(sub,i))
            out.extend(("twin",obs,ix,z)for z in product((0,1),repeat=len(ix)))
    return out

def twin_observe(obs,b,e,key):
    def g(j):
        p,v=bits(b,j),bits(e,j)
        if bits(key[3],j):return p
        return 1-(1-p)*v if bits(key[4],j) else p^v
    tag,j,*extra=obs
    if tag==0:
        p,v=extra
        return p if bits(b,j)==p and bits(e,j)==v else -1
    if tag==1:return 1 if bits(b&e,j) else -1
    k,p,v=extra
    return p+v if g(j)==p and g(k)==v else -1

def state_name(mask,inc,mode):return str(mask)+"@"+str(inc+8*mode)

def mix(a,t):return (1-t)*a[0]+t*a[1]
def kernel(A,B,x,y,q,r):
    return q**(x+y)*r**((x^bits(A,y))+(y^bits(B,x)))
def checked_potentials(types,master,q,r,K,show=True):
    tags=sorted({ab for u,v in types for ab in [(u,v),(v,u)]})
    assert all(0<=a<12 and 0<=b<12 for a,b in tags)
    width=2*K+3
    assert len(tags)==11 and K==2 and 319+2*width*len(tags)==473
    assert len(master)==2178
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

def imix(groups,statew):
    assert all(type(v)==int and 1<=v<(255<<23) for v in statew)
    data=[v if v<1<<23 else ((1<<23)+(v&((1<<23)-1)))<<((v>>23)-1) for v in statew]
    weights=[]
    count=0
    for group in zip(*groups):
        mass={}
        for w,(bit,context,rate) in zip(data,group):
            assert type(rate)==int and rate>=0
            if not rate:continue
            if context not in mass:mass[context]=[0,0]
            mass[context][bit]+=rate*w
        count+=len(mass)
        row={}
        for ctx,(a,b) in mass.items():
            total=a+b
            p,u=divmod(P0*b,total)
            p=max(1,min(P0-1,p+int(2*u>total or (2*u==total and p&1))))
            row[ctx]=(probcode(P0-p),probcode(p))
        weights.append(row)
    return weights,count
def iratio(recipe,a,fg,b,e):
    removed,j,h=recipe
    natural=err=0
    for i,v in removed:
        if a[i]!=read(v,a):return 0
        natural+=a[i];err-=a[i]^fg[i]
    if j!=-1:
        if j==0:
            live,table=h
            new=bits(table,sum(a[i]<<t for t,i in enumerate(live)))
        else:new=(0,1,bits(b,j-1),bits(e,j-1),a[0],1-a[0])[h]
        err+=(a[j]^new)-(a[j]^fg[j])
    return IP[len(removed),0,natural,err]

def ival(recipe,a,fg,b,e,key):
    op=recipe[0]
    if op=="helper":
        _,j,code,sign=recipe
        d,m=key[:2]
        y=table(a[1:])
        live=(y&~(1<<j))
        weight=-(M0//200000000)
        if code!=a[0]+2*(live+(b<<d)+(e<<(2*d))):
            return M0+weight
        t=1-2*fg[j+1]+(a[0]^bits(m,live|(1<<j)))-(a[0]^bits(m,live))
        aa,bb=TA[t]
        num=-bb if a[j+1] else aa
        return M0+weight+(sign*M0*num)//(aa+bb)
    if op in ("box","wire"):return M0+margin_value(recipe,a,fg,b,e)*(M0//1000)
    if op=="twin":
        _,obs,idx,z=recipe
        n=twin_observe(obs,b,e,key)
        if n<0:return 0
        err=0
        for i,t in zip(idx,z):
            if a[i]!=t:return 0
            n+=t;err-=a[i]^fg[i]
        return IP[len(idx),2,n,err]
    if op=="star_del" or op=="two_del":
        if op=="star_del":_,j,f,ids,z=recipe
        else:
            _,j,k,f=recipe
            ids=(k+1,);z=(f,)
        p,v=bits(b,j),bits(e,j)
        w=p if bits(key[3],j) else 1-(1-p)*v if bits(key[4],j) else p^v
        if w!=f:return 0
        natural=f;err=0
        for i,t in zip(ids,z):
            if a[i]!=t:return 0
            natural+=t;err-=a[i]^fg[i]
        if op=="two_del":return IP[0,2,natural,err]
        return IP[len(ids),1,natural,err]
    if op=="inhibit":return M0+ILOW-M0*(1-(1-bits(b,recipe[1]))*bits(e,recipe[1]))
    if op=="constant":return M0+M0*bits(b,recipe[1])-M0//10**6
    if op=='common':
        return M0+M0*int(not common(key,b,e))-M0//10**6
    if op=='pr':
        split=key[-1]
        if not recipe[1]:return M0+(IPRIOR-M0*a[0])*(1 if split==-1 else -1)
        return M0+(IPRIOR-M0*priority_bit(key,b,e))*(2*split-1)
    if op=='marg':
        _,i,j=recipe
        v,p=a[j],fg[j]
        return M0+(M0*v-IGH,M0*p-IFH,M0*(v+p+(v^p))-ITOT,ILOW-M0*v)[i]
    if op=='role':
        _,i,j=recipe
        v,p=bits(b,j),bits(e,j)
        return M0+(M0*v-IGH,ILOW-M0*v,M0-IGH-M0*(1-v)*p,M0*(v^p)-IGH,ILOW-M0*(v^p))[i]
    if op=='base':return iratio(recipe[1],a,fg,b,e)
    v=projected(key,a[0],b,e)
    f,j=recipe[1:3]
    def proj(i):return v[i>>1]^(i&1)
    if op=='sub':
        if a[0]!=proj(f):return 0
        return iratio((((0,a[0]),)+j,-1,None),a,fg,b,e)
    dead=0;natural=0;err=0
    if op=='both':
        if a[0]!=proj(recipe[3]):return 0
        dead=1;natural=a[0];err=-(a[0]^fg[0])
    if op=='quiet':
        if bits(b^e,j-1):return M0
        new=f if f<2 else proj(f-2)
    elif op=='gate':new=bits(f,table(v))
    else:
        assert op in ('both','copy')
        new=proj(f)
    return IP[dead,0,natural,err+(a[j]^new)-(a[j]^fg[j])]

@lru_cache(256)
def cols597(key):
    d,m,*_=key
    return [((x,)+tuple(bits(y,j)for j in range(d)),(bits(m,y),)+tuple(bits(e if x else b,j)for j in range(d)),b,e)
        for x,y,b,e in states(key)]
@lru_cache(2600)
def row597(key,recipe):
    return tuple(ival(recipe,a,g,b,e,key)-M0 for a,g,b,e in cols597(key))
def prepare597(q,r,c,pot):
    global EXACT_LOG,SURVIVE_LOG,IP,IPRIOR,ILOW,IGH,IFH,ITOT,HMAIN,TA,SHIFT
    IP={};row597.cache_clear()
    c0=Q(113035,100000)
    assert c>=c0
    for nc in range(5):
        for nn in range(3):
            for i in range(nc+nn+1):
                for err in range(-nc-nn-1,2):
                    IP[nc,nn,i,err]=(M0*c**nc*c0**nn*r**err/q**i)//1
    IPRIOR=M0*PRIOR//1
    ILOW=M0*Q(115,1000)//1
    IGH=M0*Q(285,1000)//1
    IFH=M0*Q(318,1000)//1
    ITOT=M0*Q(697,1000)//1
    assert M0%10**6==0 and IPRIOR==M0*PRIOR and M0%4000==0
    TA={i:(t.numerator,t.denominator) for i in range(-30,31)for t in [q*r**i]}
    @lru_cache(None)
    def pt(P,G,h,t):
        return zceil(pot(P,G,h,t)*H)
    SHIFT=pt
    EXACT_LOG={i:(zceil(lu(1+t)*D),zceil(lu(1+1/t)*D)) for i in TA for t in [q*r**i]}
    a=Q(SURVIVAL[-2],100)
    SURVIVE_LOG={i:(zceil(a*lu(1+t/a)*D),zceil(lu(1+a/t)*D)) for i in TA for t in [q*r**i]}
# New layer. Times are the maximum of two required first-bank ranks.
# A root with three surviving inputs also tests its unused address.
@lru_cache(None)
def joint_rate(n,extra):
    assert 0<=n<=6 and extra in (0,1)
    v=min((Q(1,1+i)+Q(1,1+j))/(2+2*n+extra-i-j)
          for i,j in product(range(n+1),repeat=2))
    assert (v*R0).denominator==1
    return int(v*R0)

def joint_layers(key,z,rev,host,delayed,scale):
    if delayed:
        return
    x,y,b,e=z
    d,m,u,t,h,s=key
    # First-bank ranks: all the nonreciprocal neighbors, then the
    # first and second hints at reciprocal neighbors.
    single=[]
    first=[]
    second=[]
    for j,k in enumerate(rev):
        a=bits(b,j)
        w=bits(e,j)
        if k=='-':
            single.append(bits(y,j))
        elif k in "TU":
            first.append((j,a))
            second.append(w)
        else:
            first.append((j,(a^w)*(1+2*a)))
            if k in "MN":
                second.append(a)
    first.sort(key=lambda p:(d==3 and p[0]!=1,p[0]))
    hints=[v for j,v in first]+second
    ctx=0
    cnt=0
    prev=R0
    for bitval,width in [(v,2) for v in single]+[(v,1) for v in hints]:
        cnt+=width
        assert not R0%(cnt+1)
        cur=R0//(cnt+1)
        yield x,ctx,scale*(prev-cur)
        ctx=4*ctx+bitval
        prev=cur
    yield x,ctx,scale*prev
    # Second-bank ranks: true three-address hosts with a deferred
    # input wait for both of their other addresses.
    ctx=y if not host else y&~(1<<int(d==3))
    extra=int(d==3 and not host)
    prev=joint_rate(0,extra)
    if extra:
        yield x,2*(y&1)+bits(m,y),scale*(R0-prev)
    for n,v in enumerate(hints,1):
        cur=joint_rate(n,extra)
        assert prev>=cur
        yield x,ctx,scale*(prev-cur)
        prev=cur
        ctx=4*ctx+v
    yield x,ctx,scale*prev

def graph_prices(key,recv,mode,mask,variant,rev):
    d,m,u,t,h,s=key
    A=d==2 and m==8
    B=d==2 and m==2
    low=u.bit_count()+2*recv-mode==1
    commonA=A and variant==2 and rev=="AA"
    a_count=int(A and not low and not commonA)*int('A' in rev)-int(commonA)*(2-recv)
    core=B and not recv and rev=='BR' and not (mask&1)
    outside=B and rev[0]=='B' and u==3 and not core
    marked=B and rev[1]=='R' and recv
    b_count=int(outside)+2*int(marked)-int(core)
    return a_count,b_count

def helper_recipes(key,rev,variant):
    d=key[0]
    j=int(d==3)
    groups=set()
    for z in states(key):
        if not feasible(key,z,variant,rev):
            continue
        x,y,b,e=z
        groups.add(x+2*((y&~(1<<j))+(b<<d)+(e<<(2*d))))
    for sign in (1,-1):
        for code in sorted(groups):
            yield ("helper",j,code,sign)

def verify_case(key,data,master,q,r,c,M,recv,tag,cap,pot,variant,mask,inc,mode,rev,host,blocked):
    d,m,u,typ,high,split=key
    rates=RATES
    assert len(rates)==134 and all(type(t)==int for t in rates)
    master=MASTER_H
    fee=master[311:319]
    assert min(fee)>=0 and rates[0]>=0 and rates[31]>=0
    assert min(rates[28:31])>=0 and all(rates[j]+rates[j+4]>=0 for j in (28,29,30))
    gate=FORMS[d,m]
    delayed=is_delayed(key,recv,mask)
    exact=exact67(key,recv,mask,variant,mode,blocked)
    assert not (delayed and host)
    assert not exact or not recv or mode
    flow={}
    for i,(t,v) in enumerate(combinations(range(24),2)):
        flow[t,t]=flow[v,v]=0
        flow[t,v]=master[31+i]
        flow[v,t]=-flow[t,v]
    W={(a,g):q**a*r**(a^g)/c for a,g in product((0,1),repeat=2)}
    logW={k:zceil(H*lu(t)) for k,t in W.items()}
    statew,dual=data
    terms=[]
    assert variant in (0,1,2)
    if variant:assert u.bit_count()>=2
    catalog=book(key)+([('common',)] if variant==2 else [])+extend(key,mask)+twin_table(key,variant,mask)
    catalog+=list(margin_recipes(key,rev))
    if host:catalog+=list(helper_recipes(key,rev,variant))
    for i,t in dual:
        assert t>=0 and 0<=i<len(catalog)
        assert type(t)==int
        terms.append((catalog[i],t))
    valid=[i for i,z in enumerate(states(key)) if feasible(key,z,variant,rev)]
    import operator
    state=list(operator.itemgetter(*valid)(list(states(key))))
    beta=master[1702]//M0
    assert beta>=0 and master[1702]==beta*M0
    ga,gb=graph_prices(key,recv,mode,mask,variant,rev)
    local=ga*master[1703]+gb*master[1704]
    assert master[1703]>=0 and master[1704]>=0
    local+=(int(delayed)-int(host))*112*(M0//1000)*beta
    layers0=[list(ilayers(key,z,rates,recv,tag,variant,mask,inc,mode,rev,host,blocked,exact))+
             list(joint_layers(key,z,rev,host,delayed,beta)) for z in state]
    assert len(state)==len(statew) and state
    assert len(set(map(len,layers0)))==1
    K,probs=imix(layers0,statew)
    channel,used=conditional_costs(key,state,statew,rates,recv,tag,variant,mask,inc,mode,rev,host,exact)
    probs+=used
    sel=operator.itemgetter(*valid)
    cols=[sel(row597(key,recipe))for recipe,t in terms]
    multipliers=[t for recipe,t in terms]
    penalty=[sum(map(operator.mul,multipliers,vs))for vs in zip(*cols)] if cols else [0]*len(state)
    assert len(penalty)==len(state)
    vals=[]
    for z,group in zip(state,layers0):
        x,y,b,e=z
        f=bits(m,y)
        a=(x,)+tuple(bits(y,j) for j in range(d))
        fg=(f,)+tuple(bits(e if x else b,j) for j in range(d))
        V=logW[x,f]-recv*master[307+2*x+f]+local-((-logW[x,f]*beta)//S)
        for (v,ctx,t),row in zip(group,K):
            assert t>=0
            if t:V+=t*row[ctx][v]
        for j in range(d):
            yj=a[j+1]
            if bits(tag,j):
                idx=2*yj+fg[j+1]
                V+=master[307+idx]//(1 if bits(inc,j) else 2)
                if bits(inc,j):
                    f0=bits(m,y&~(1<<j))
                    f1=bits(m,y|(1<<j))
                    pressure=(f0^f1)*(1-2*(x^f0))
                    V+=master[793+3*idx+1+pressure]
                    if host and j==(1 if d==2 else 0):
                        V+=master[1587+3*idx+1+pressure]
            if bits(u,j):
                l=x+2*bits(m,y&~(1<<j))+4*bits(m,y|(1<<j))
                h=yj+2*bits(b,j)+4*bits(e,j)
                V+=flow[l+8*role(d,m,j),h+8*(bits(typ,j)+2*bits(high,j))]
                V+=signed(master,(gate[j],l),(rev[j],h))
                if delayed:V+=master[1523+8*l+h]
                if host and j==(0 if d==2 else 1):V-=master[1523+8*h+l]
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
        V-=penalty[len(vals)]
        assert type(V)==int
        vals.append(V+channel[len(vals)])
    peak=-100*H
    extra=r**(M+1)/(1-r)
    hh,kk=extra.numerator,extra.denominator
    for i in range(0,len(state),2):
        x,y,b,e=state[i]
        assert not x and state[i+1]==(1,y,b,e)
        f=bits(m,y)
        T=1-2*f+(e^y).bit_count()-(b^y).bit_count()
        A,B=fee[2*f:2*f+2]
        C,E=fee[4+2*f:6+2*f]
        v,w=vals[i:i+2]
        pairs=list(paired(key,y,b,e))
        limit=1 if mode else M if recv==cap else recv
        mass=mul(U-rates[0]-fractions67(key,rates,recv,mode,y)[1],exact)
        if exact and not delayed:
            diff=fractions67(key,rates,recv,mode,y)[1]-fractions67(key,EARLY_C[2],recv,mode,y)[1]
            mass+=mul(diff,pre76(R0//exact))
        if delayed:mass+=beta*(U//S)
        assert mass>=0
        for t in range(-limit,limit+1):
            shift=sum(SHIFT(P,G,h,t+a) for P,G,h,a in pairs)
            aa,bb=TA[T+t]
            lo=v-A*t-B*max(0,-t)
            hi=w+C*t-E*max(0,t)
            if mode:
                j=793+3*f+t+1
                lo-=master[j]; hi-=master[j+6]
                if blocked:
                    lo-=master[j+794]
                    hi-=master[j+800]
            if mass:
                l0,l1=(EXACT_LOG if delayed else SURVIVE_LOG)[T+t]
                lo+=mass*l0
                hi+=mass*l1
            peak=max(peak,shift-((-bb*lo-aa*hi)//(aa+bb)))
        if recv<cap or mode:continue
        v+=sum(SHIFT(P,G,h,'+') for P,G,h,a in pairs)
        w+=sum(SHIFT(P,G,h,'-') for P,G,h,a in pairs)
        aa,bb=TA[T]
        peak=max(peak,v-A*M-((-aa*C*hh)//(bb*kk)),w-C*M-((-bb*A*hh)//(aa*kk)))
    peak=Q(peak*S,H*(S+beta))

    return peak,len(state),probs,len(terms)



def init_local(master,q,r,c,types,K,M,cap):
    global DATA,MASTER_H,RATES,STAGES75,EARLY_A,EARLY_C
    MASTER_H=[int(x*H) for x in master]
    RATES=[int(x*U) for x in master[:31]+master[1599:1702]]
    STAGES75=stage_rates(RATES,[int(x*U) for x in master])
    EARLY_A,EARLY_C=rank_rates(RATES,STAGES75,[int(x*U) for x in master])
    assert EARLY_A[28]>=0 and EARLY_A[28]+EARLY_A[32]>=0
    for p in STAGES75+EARLY_C:
        assert all(p[i]>=0 and p[i]+p[i+4]>=0 for i in (29,30))
    DATA=master,q,r,c,M,cap,checked_potentials(types,master,q,r,K,False)
    assert all(type(Q(x)*H//1)==int and int(x*H)==x*H for x in master)
    prepare597(q,r,c,DATA[-1])


def check_local(job):
    k,nm,recv,tag,witness,variant,mask,inc,mode,rev,host,blocked=job
    master,q,r,c,M,cap,pot=DATA
    t,n,h,coef=verify_case(k,witness,master,q,r,c,M,recv,tag,cap,pot,variant,mask,inc,mode,rev,host,blocked)
    return nm,t,n,h,coef

def jobs(groups,legacy,cases=None):
    for j in families():
        opts=(2,) if '.'.join(map(str,j+(2,))) in groups else ((-1,0,1) if j[2] else (-1,0))
        for i in opts:
            k=j+(i,)
            key='.'.join(map(str,k))
            d,m,u,t,h,split=k
            for recv in range(int(u==0),2):
                for tag in range(1<<d):
                    if tag&u:continue
                    nm=key+'/'+str(recv)+'/'+str(tag)
                    joblist=list(affine_keys(k,recv,tag))
                    if nm+'#'+state_name(*joblist[0]) in legacy:
                        variants=[0]
                    else:
                        assert u.bit_count()>=2
                        variants=[1,2]
                    for variant in variants:
                        n0=nm+(':'+str(variant) if variant else '')
                        for mask,inc,mode in joblist:
                            base=n0+'#'+state_name(mask,inc,mode)
                            for rev,host,blocked in plans(k,recv,tag,variant,mask,inc,mode):
                                name=base+'~'+rev+'|'*host+'!'*blocked
                                yield (k,name,recv,tag,None if cases is None else cases[name],variant,mask,inc,mode,rev,host,blocked)

PARAMS=(".452635694307432",".283617917258345","1.13035317859")
def verify(proof,workers=1):
    q,r,c=map(Q,PARAMS)
    goal=Q(proof["goal"])
    assert Q(".06635")<=goal<Q(".06666")
    assert Q(".452635694306432")<=q<=Q(".452635694308432")
    assert Q(".283617917258245")<=r<=Q(".283617917258445")
    assert Q("1.1303531785")<=c<=Q("1.1303531790")
    assert 0<q<1 and 0<r<Q(1,2) and c>1+q*r and c*c>=1+q*q+2*q*r*r
    assert -dplus*lu(dplus)-(1-dplus)*lu(1-dplus)>lu(Q(2))/2
    budget=ld(Q(2))/2+(dplus+goal)*ld(q)+goal*ld(r)-lu(c)
    assert budget>Q(1,10**8)
    print("goal",goal,"pressure budget >",float(budget))
    assert len(proof['master'])==2178 and all(type(i)==int for i in proof['master'])
    master=[Q(i,S) for i in proof['master']]
    types=proof["pairs"]
    K,M,cap=2,4,1
    checked_potentials(types,master,q,r,K)
    tasks=list(jobs(set(proof["groups"]),set(proof["layout"]),proof["cases"]))
    assert len(tasks)==len(proof["cases"])==len(set(t[1] for t in tasks))
    args=(master,q,r,c,types,K,M,cap)
    if workers<=1:
        init_local(*args)
        result=list(map(check_local,tasks))
    else:
        import multiprocessing as mp
        with mp.Pool(workers,initializer=init_local,initargs=args) as pool:
            result=pool.map(check_local,tasks,chunksize=20)
    print("cases, states, probabilities, multipliers",len(result),*[sum(r[i]for r in result)for i in (2,3,4)])
    name,peak,*_=max(result,key=lambda r:r[1])
    print("largest local bound",name,float(peak),peak)
    assert peak<budget,(name,float(peak))
    print("certified budget minus peak",float(budget-peak))
    print("PASS")
def open_proof(src):
    import lzma
    if src.is_dir():
        proof=json.loads((src/"master.json").read_bytes())
        cases={}
        for p in sorted(src.glob("proof-*.json.xz")):
            part=json.loads(lzma.decompress(p.read_bytes()))
            assert cases.keys().isdisjoint(part.keys())
            cases.update(part)
        proof["cases"]=cases
        return proof
    raw=src.read_bytes()
    if raw.startswith(b"\xfd7zXZ"):raw=lzma.decompress(raw)
    return json.loads(raw)

if __name__=="__main__":
    import pathlib
    src=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).parent
    proof=open_proof(src)
    canonical=json.dumps(proof,sort_keys=True,separators=(",",":")).encode()
    print("canonical bytes and SHA-256",len(canonical),hashlib.sha256(canonical).hexdigest())
    verify(proof,int(sys.argv[2]) if len(sys.argv)>2 else 1)
