"""R304 costs with shared ordinary inputs and controls. Run with Python 3.10+."""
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
    assert valid(h,w,0,2)
    e,L,m,v,choices=h
    if (z^v)&~m:return 0
    u=view(z^v,[i for i in range(w)if bit(m,i)])
    return sum(wt(L,pc(m),0,b,hg[g],u,1,zero)for b,(a,hg)in enumerate(choices)if a==x)
def field(F,w,x,g,z,h,off):
    kind,l,m,*others=h
    assert l in word(2)and m in word(w)and kind in ('obs','odds')
    if (x,g)!=(l,m):return 0
    if kind=='obs':
        y,=others
        assert y in word(w)
        return wt(F,w,0,x,y,z,1,(0,off,0))+wt(F,w,0,x,g,z,-1,(0,off,0))
    u,j=others
    assert 0<=j<w and u in word(w)
    v=u^(1<<j)
    return (power(1,0,off+1,0)if z==u else 0)+(power(-1,0,off,0)if z==v else 0)
def decode(s):return freeze(json.loads(zlib.decompress(base64.b64decode(s))))

def original(a,b,same):
    F=[];w=0
    for j in (a,b):
        if j<2:F.append((j,))
        else:
            F.append((2 if j==2 else 1,0 if same else w))
            w+=1
    if same:
        assert w==2
        return tuple(F),0,1
    return tuple(F),w,0

def small(m,h,a,b,same,q,r,c):
    F,w,k=original(a,b,same)
    assert w==0
    # max reverse for the internal input. If neither input is live k=0.
    return sum(max(sum(q**(pc(x)+pc(t))*r**(pc(x^val(F,t))+pc(g^t)+(h^bit(m,x))) for t in word(k))
                   for g in word(k))/c**(2+k) for x in word(2))

A,B,C,D=map(Q,(".93341",".35461",".90710",".45774"))
def budget(h,a):
    return (A,B)[h] if a==0 else (C,D)[h]

def check(rows):
    keys={(2,h,a,b)for h,a,b in product(range(2),range(4),range(4))if max(a,b)>=2}
    assert len(keys)==len(rows)and keys=={k for k,_ in rows}
    peak={};cnt=other=columns=0
    for (m,h,a,b),(U,V) in rows:
        F,w,k=original(a,b,False)
        assert k==0 and 1<=w<=2
        assert all(type(n)==int and n>0 for _,n in U+V)
        n=sum(v for _,v in U)
        assert n>0
        charge=sum(v*(A/C)**(w-pc(t[2]))for t,v in U)
        cnt+=len(U);other+=len(V)
        for x,g,z in product(word(2),word(w),word(w)):
            t=F,w,x,g,z
            off=h^bit(m,x)
            W=-wt(F,w,0,x,g,z,-1,(0,off,0))
            H=sum(v*rewrite(*t,op)for op,v in U)+sum(v*field(*t,op,off)for op,v in V)
            assert H>0 and budget(h,a)*H>W*charge,(m,h,a,b,x,g,z)
            key=int(a!=0),h
            peak[key]=max(peak.get(key,0),W*charge/H)
            columns+=1
    closed=0
    for h,a,b in product(range(2),range(4),range(4)):
        if min(a,b)<2<=max(a,b):continue
        val0=small(2,h,a,b,int(min(a,b)>=2),qh,rh,cl)
        assert val0<budget(h,a)
        key=int(a!=0),h
        peak[key]=max(peak[key],val0)
        closed+=1
    print("tables, rewrites, side rows, columns, closed",len(rows),cnt,other,columns,closed)
    for key,v in sorted(peak.items()):
        print(key,"upper in billionths",-(-v*10**9//1))

def cycles():
    assert A>C>0 and D>B>0 and ql*(D-B)>A-C
    t=(C+qh*D)/cl
    p=(A-C)/(C+ql*D)
    e=Q(3,2)*p**2+12*p**3/(1-6*p)
    assert 0<p<Q(1,6) and e<1
    bound=t/(1-e)
    bad=(A+qh*D)/cl
    print("p, e, total, risky",*[float(x)for x in(p,e,bound,bad)])
    assert p<Q(".023612") and e<Q(".001021")
    assert bound<Q(".98680") and bad<Q("1.00907")
    assert Q(".98680")**7*Q("1.00907")**10<Q(".99728")
    assert Q(".98680")*Q("1.00907")<1
    print("pass")

d628=decode('''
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
f7VVN88=
''')

check(d628)
cycles()
