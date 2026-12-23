"""R304 single-site tilt with two-occurrence certificate. Run with Python 3.10+."""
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
def field(F,w,x,g,z,h,b):
    kind,l,m,*others=h
    assert l in (0,1)and m in word(w) and kind in ('obs','odds')
    if (x,g)!=(l,m):return 0
    if kind=='obs':
        y,=others
        assert y in word(w)
        return wt(F,w,0,x,y,z,1,(0,x^b,0))+wt(F,w,0,x,g,z,-1,(0,x^b,0))
    u,j=others
    assert 0<=j<w and u in word(w)
    v=u^(1<<j)
    return (power(1,0,(x^b)+1,0)if z==u else 0)+(power(-1,0,x^b,0)if z==v else 0)
def decode(s):return freeze(json.loads(zlib.decompress(base64.b64decode(s))))
TABLE=[[1,2,872810,438281],[1,1,577627,490194],[2,2,900176,432267],[2,8,915823,397005],[2,6,871376,498650],[2,14,832609,503737],[2,13,560158,488733],[2,7,457730,480171],[2,9,752985,504853],[2,1,767760,506088],[3,228,893680,461315],[3,78,868810,497550],[3,27,644536,495787],[3,177,749789,504586]]
def check(data):
    costs={(d,m,b):v for d,m,*a in TABLE for b,v in enumerate(a)}
    assert len(costs)==len(data)and set(j for j,_ in data)==set(costs)
    slack=10**15
    cnt=[0,0,0]
    for p,(H,U)in data:
        d,m,b=p
        assert m in gates(d)and essential(d,m)
        F=((m,*range(d)),)
        assert all(isinstance(k,int)and k>0 for _,k in H+U)
        n=sum(k for h,k in H)
        assert n>0
        cnt[0]+=len(H);cnt[1]+=len(U)
        for x,g,z in product(word(1),word(d),word(d)):
            a=(F,d,x,g,z)
            W=-wt(F,d,0,x,g,z,-1,(0,x^b,0))
            t=sum(k*rewrite(*a,h)for h,k in H)+sum(k*field(*a,h,b)for h,k in U)
            s=costs[p]*t-1000000*n*W
            assert s>0,(p,x,g,z,s/(1000000*n*W))
            slack=min(slack,s*10**12//(1000000*n*W))
            cnt[2]+=1
    print("tables, rewrites, other rows, columns, slack_e12",len(data),*cnt,slack)

from math import comb
from collections import Counter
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
risk=[((0,0),(1,1)),((2,8),(2,13))]

def sub1(d,m):
    for i in range(d):
        for b in (0,1):
            yield canon(d-1,sum(((m>>((t%(1<<i))+(b<<i)+((t>>i)<<(i+1))))&1)<<t for t in range(1<<(d-1))))

def groups():
    q,r,c=qh,rh,cl
    A=(1+q*r*r)/c;B=(q+r*r)/c;J=(1+q)*r/c
    Al=(1+ql*rl*rl)/ch;Bl=(ql+rl*rl)/ch
    L={(d,m):(Q(s,10**6),Q(t,10**6))for d,m,s,t in TABLE}
    L[0,0]=(A,J);L[0,1]=(J,B)
    C={}
    for j in sorted(L):
        C[j]=tuple(max([L[j][b]]+[C[z][b]*Q('.981') for z in sub1(*j)])for b in (0,1))
    # Extrema over all legal 2-read tables, including nonessential slots.
    H=list(map(Q,('.9985','.9985','.9921','.96')))
    a,b=A,Q('.50609')
    for d in range(4):
        assert {m for m in gates(d) if essential(d,m)}=={m for j,m in dmap if j==d}
        for m in gates(d):
            t=canon(d,m)
            u,v=C[t]
            assert max((u-a),(v-b))<=0
            assert (u+q*v)/c<H[3-d] and (q*u+v)/c<Q('.813')
            if t!=(0,0):assert u<Al
            if t!=(0,1):assert v<Bl or v>B
            if essential(d,m):
                for z in sub1(d,m):
                    assert C[z][0]*Q('.981')<=u and C[z][1]*Q('.981')<=v
    assert a/c<Q('.812')and q*b/c<Q('.203')
    assert (1+q*r)/c<Q('.99826') and (q+r)/c<1
    for k in range(2,6):
        top=0
        for t in range(k+1):
            total=0
            for i,j in product(range(t+1),range(k-t+1)):
                h=t-i+j
                d=abs(2*h-k)
                if d==0:scal=1
                elif d==1:scal=a if h*2<k else b
                else:
                    scal=r**d+(1-r**d)*q**(h*2>k)/c
                    assert scal<=(a if h*2<k else b)
                total+=comb(t,i)*comb(k-t,j)*q**(i+j)*r**min(h,k-h)*scal
            top=max(top,total/c**k)
        assert top<(Q('.973')if k==2 else Q('.947'))
        print("group",k,"ceiling e10",-((-10**10*top)//1))
    large=(a*(1+q*r)**6+b*(q+r)**6)/c**6
    assert a>b and a+b>1 and 1+q*r>=q+r and large<Q('.947')
    assert Q('1.0075')**7*Q('.947')<1
    assert Q('1.0075')**3*Q('.973')<1
    assert Q('1.0075')*Q('.9988')**7<1
    assert q*B/c<Q('.190') and q*C[1,1][1]/c<Q('.197')
    assert C[1,1][0]/c<Q('.796')
    assert q*C[1,1][1]/c-ql*Bl/ch<Q('.008')
    assert Al/ch-Q('.008')>Q('.796')
    cn=Counter()
    for d,m,roles,rows in patterns():
        if not 2 in roles:
            assert all(t==u and t[0]<=3-roles.count(1)for t,u in rows)
            cn['absent']+=1
            continue
        u=max(C[l][0]for l,w in rows)
        v=max(C[w][1]for l,w in rows)
        if any(z in risk for z in rows):
            if risk[1]in rows:assert (d,m,roles)==(3,228,(0,2,0))
            assert (u+q*v)/c<Q('1.0075')
            cn['exception']+=1
        elif (u+q*v)/c<1:
            cn['strict']+=1
        elif u==A and v==B:
            for l,w in rows:
                assert l==(0,0)or C[l][0]<Al
                assert w==(0,1)or C[w][1]<Bl
            if len(set(rows))==1:assert (d,m,roles)==(1,2,(2,))
            cn['copy bound']+=1
        else:
            assert roles.count(1)==1
            assert set(rows)=={((0,0),(0,1)),((1,1),(1,1))}
            cn['switch']+=1
    print('patterns',sorted(cn.items()))
    assert sum(cn.values())==152
    x=[[81116,79600],[18885,19632]]
    assert A/c<Q(81116,100000) and q*B/c<Q(18885,100000)
    assert q*C[1,1][1]/c<Q(19632,100000)
    for u,v in product((0,1),repeat=2):
        t=[[sum(x[i][k^u]*x[k][j^v]for k in (0,1))for j in (0,1)]for i in (0,1)]
        assert sum(map(max,t))<10**10
    for j,s in enumerate(H):
        assert max(Q('.812'),Q('.203'))<s<Q('1.015')
        z=j*(Q('1.015')-s)/s
        assert z<1 and s/(1-z*z)<Q('.9988')
        if j:assert z>=Q('.008')
    print("group and cycle inequalities OK")

d478=decode('''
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
''')

check(d478)
groups()
