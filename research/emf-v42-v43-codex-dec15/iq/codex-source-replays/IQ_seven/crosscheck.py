#!/usr/bin/env python3
'''Check only the explicit sparse words and weights in certificate.json.
Independent of the construction. Includes all distance-four disjoint pairs.
'''
from collections import Counter
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from math import comb, lcm
from fractions import Fraction as F
import json
if not __debug__:raise RuntimeError('Assertions must be on')
n=192
D=json.loads(Path(__file__).with_name('certificate.json').read_text())
P=[(u,v)for u in range(n+1)for v in range(n+1-u)]
size={(u,v):comb(n,u)*comb(n-u,v)*(1<<u)for u,v in P}
Q={(3,0):3456,(2,1):2192,(1,2):232,(0,3):-1392,(4,0):54,(3,1):18,(2,2):-2,(1,3):6,(0,4):6,(1,0):655046,(0,1):224150}
C0=50288612
@lru_cache(maxsize=None)
def profile(idx):
    # g(x,y)=(1+2x+y)^(n-i-j)*(1-y)^i*(1-2x+y)^j.
    # ((1+y)^2 - 4x^2)g_x = (b(1+y) - 4(n-i)x)g.
    i,j=idx
    b,c=2*(n-i-2*j),n-2*i
    w={(0,0):1}
    for v in range(1,n+1):
        num=c*w[0,v-1]-(n-v+2)*w.get((0,v-2),0)
        assert num%v==0
        w[0,v]=num//v
    for u in range(1,n+1):
        for v in range(n+1-u):
            num=b*(w[u-1,v]+w.get((u-1,v-1),0))-4*(n-i-u+2)*w.get((u-2,v),0)
            assert num%u==0
            w[u,v]=num//u-2*w.get((u,v-1),0)-w.get((u,v-2),0)
    return w

def index(s):return tuple(map(int,s.split(',')))
def integer(z):
    d=lcm(*(F(w).denominator for w in z.values()))
    return d,{index(k):int(F(w)*d)for k,w in z.items()}

# XOR type of sparse words around a fixed ambient center.
def typ(a,b):
    d=[a.get(i,0)^b.get(i,0) for i in a.keys()|b.keys()]
    return d.count(1)+d.count(2),d.count(3)

# Directed payment on one D step. The two directions must majorize twice
# the product. Check the universal range independently of both witnesses.
def pay(g,w,h):
    if not g or not h:return 0
    if g==h:return w*w
    if h==3:return 44*w
    if g==3:return 190*max(0,w-22)
    return 190*w if g==2 else 0
def universal():
    possible=[(0,0)]+[(g,w)for g in (1,2,3)for w in range(96+(g==3))]
    for g,w in possible:
        for h,v in possible:
            assert pay(g,w,h)+pay(h,v,g)>=2*w*v
    print('Universal directed D bound pairs',len(possible)**2)

@lru_cache(None)
def actual(key):
    g,u,v,w,x,y,d=key
    arr=D['words'][','.join(map(str,key))]
    words=[dict(row) for row in arr]
    assert all(len(row)==len(word)and all(0<=s<n and h in (1,2,3)for s,h in row)
               for row,word in zip(arr,words))
    root=[z for z in words if len(z)==1]
    assert len(root)==(g!=3) and all(1<=len(z)<=2 for z in words)
    if root:assert typ({},root[0])==((1,0)if g==1 else (0,1))
    types=[typ(z,{})[1]for z in words if len(z)==2]
    assert [types.count(k)for k in range(3)]==[u,v,w]
    cnt=[0]*7;apart=[0]*6
    triples={(0,0,2):0,(0,2,2):1,(0,1,3):2,(1,1,2):3,(0,1,1):4,
             (1,2,1):5,(1,1,0):6}
    doubles=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
    for a,b in combinations(words,2):
        diff=typ(a,b)
        assert sum(diff)in (3,4)
        if len(a)==1 or len(b)==1:
            assert sum(diff)==3
            continue
        s,t=sorted([typ(a,{})[1],typ(b,{})[1]])
        if sum(diff)==3:
            assert len(a.keys()&b.keys())==1
            cnt[triples[s,t,diff[0]]]+=1
        else:
            assert not a.keys()&b.keys() and diff==(4-s-t,s+t)
            apart[doubles.index((s,t))]+=1
    assert cnt[4:]==[x,y,d]
    # Calculate neighboring class counts directly from the provided words.
    ff=[0]*4
    for i in range(n):
        near=[typ(z,{i:3})for z in words if i in z or len(z)==1]
        hits=[s for s in near if sum(s)<=1]
        assert len(hits)<=1
        h=3 if not hits else {(0,0):0,(1,0):1,(0,1):2}[hits[0]]
        ff[h]+=1
    assert ff[:3]==[int(g==2),v+(g==1),2*w]
    assert sum(ff)==192
    return cnt,apart,ff

def test(name,rec):
    m,x=integer(rec['weights'])
    p={k:t for k,t in x.items()if len(k)==2}
    a={k:t for k,t in x.items()if len(k)==7}
    assert len(p)+len(a)==len(x) and min(x.values())>0
    assert sum(p.values())==m and 2048*p[0,0]==m
    assert all(2048*v<=m*size[q]for q,v in p.items())
    A={q:sum(t*profile(k)[q]for k,t in p.items())for q in P}
    assert all(0<=A[q]<=m*size[q] for q in P)
    assert 2048*sum(A.values())==4**192*m
    assert all(A[q]==0 for q in P if sum(q)in (1,2))
    assert all(F(A[index(k)],m)==F(v) for k,v in rec['shells'].items())
    t=A[1,2]+2*A[2,1]+3*A[3,0]
    assert t==m*F(rec['T'])<4608*m
    d=sum(A[q]*w for q,w in Q.items())-m*C0
    assert d==m*F(rec['Q_slack'])>=0
    assert d-(8*t-32*A[2,1]-96*A[3,0]-6144*m)==m*F(rec['X_slack'])>=0
    assert sum(v*k[2]*k[3]for k,v in a.items()if k[0]==2)==m*F(rec['J'])<=2*A[1,2]+3*A[1,3]
    assert [sum(v for k,v in a.items()if k[0]==g) for g in (1,2,3)]==[384*m,192*m,1471*m]
    for i in range(3):
        assert sum(v*k[i+1]for k,v in a.items()if k[0]==1)==(3-i)*A[3-i,i]
        assert sum(v*k[i+1]for k,v in a.items()if k[0]==2)==(i+1)*A[2-i,i+1]
        assert sum(v*k[i+1]for k,v in a.items())==size[2-i,i]*m
        for j in range(3):
            assert sum(v*k[i+1]*k[j+1]for k,v in a.items())==sum(
                v*profile(k)[2-i,i]*profile(k)[2-j,j]for k,v in p.items())
    # Direct word-pair counts, with the root omitted in these two tallies.
    shared=[sum(v*actual(k)[0][i]for k,v in a.items())for i in range(7)]
    separate=[sum(v*actual(k)[1][i]for k,v in a.items())for i in range(6)]
    assert shared==[2*A[2,1],2*A[2,1],6*A[3,0],2*A[2,1],4*A[1,2],2*A[1,2],6*A[0,3]]
    assert shared==[m*F(t)for t in rec['contacts']]
    assert separate==[3*A[4,0],3*A[3,1],A[2,2],2*A[2,2],3*A[1,3],3*A[0,4]]
    assert sum(shared)==6*m*F(rec['A3'])
    if name!='base':
        assert any(min(actual(k)[0])>0 for k in a)
    trans=Counter({(0,2):192*m})
    L=0
    for k,v in a.items():
        for h,num in enumerate(actual(k)[2]):
            trans[k[0],h]+=v*num
            L+=v*num*pay(k[0],k[3],h)
    assert all(trans[i,j]==trans[j,i]for i in range(4)for j in range(4))
    C=sum(v*(192-2*i)*(((192-2*i)**2-192)//2)**2 for (i,j),v in p.items())
    assert C==2274*A[0,3]+30*A[0,5]
    assert F(C,m)==F(rec['transport']['spectral']) and F(L,m)==F(rec['transport']['cap'])
    assert F(C-L,m)==F(rec['transport']['violation'])>0
    print(name,'PASS, frequencies',len(p),'local types',len(a),'shells',len(A),
          'signed-contact classes 7, disjoint classes 6, violation',float(F(C-L,m)))

universal()
for name,rec in D['cases'].items():test(name,rec)
print('Distinct local configurations checked',actual.cache_info().currsize)
print('PASS independent sparse-word reconstruction and gluing obstruction.')
