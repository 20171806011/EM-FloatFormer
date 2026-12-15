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

@lru_cache(None)
def actual(key):
    g,u,v,w,x,y,d=key
    arr=D['stars'][','.join(map(str,key))]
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

    # Directly identify each of the four views on the coordinate line.
    B=Counter();C=Counter();S=Counter()
    for i in range(n):
        labels=[]
        near_words=[z for z in words if i in z or len(z)==1]
        for h in (1,2,3):
            near=[typ(z,{i:h})for z in near_words]
            hits=[s for s in near if sum(s)<=1]
            assert len(hits)<=1
            labels.append(3 if not hits else {(0,0):0,(1,0):1,(0,1):2}[hits[0]])
        b,c,d=labels
        B[b]+=1;B[c]+=1;C[d]+=1
        S[d,min(b,c),max(b,c)]+=1
    return cnt,apart,dict(B=B,D=C,L=S)

def audit(name,r):
    K=[tuple(t)for t in r['keys']]
    Z=dict(zip(K,r['weights']))
    den=lcm(*(F(t).denominator for t in list(Z.values())+list(r['p'].values())+
              [row[-1]for tab in r['M'].values()for row in tab]))
    def scaled(x):return int(F(x)*den)
    H={k:scaled(v)for k,v in Z.items()}
    p={index(k):scaled(v)for k,v in r['p'].items()}
    assert len(H)==len(K) and sum(H.values())==2048*den and min(H.values())>0
    assert K[0]==(0,)*7 and H[K[0]]==den
    assert sum(p.values())==den and p[0,0]*2048==den
    assert all(0<w*2048<=den*size[k]for k,w in p.items())
    A={q:sum(w*profile(k)[q]for k,w in p.items())for q in P}
    assert all(0<=w<=den*size[q]for q,w in A.items())
    assert sum(A.values())*2048==den*4**n and A[0,0]==den
    assert not any(A[q]for q in P if sum(q)in (1,2))
    assert all(A[index(q)]==scaled(w)for q,w in r['shells'].items())
    T=A[1,2]+2*A[2,1]+3*A[3,0]
    assert T==scaled(r['T'])<4608*den
    delta=sum(w*A[q]for q,w in Q.items())-den*C0
    assert delta>=0 and delta>=8*T-32*A[2,1]-96*A[3,0]-6144*den
    assert sum(m*k[2]*k[3]for k,m in H.items()if k[0]==2)<=2*A[1,2]+3*A[1,3]
    assert [sum(m for k,m in H.items()if k[0]==g)for g in (1,2,3)]==[384*den,192*den,1471*den]
    for i in range(3):
        assert sum(v*k[i+1]for k,v in H.items()if k[0]==1)==(3-i)*A[3-i,i]
        assert sum(v*k[i+1]for k,v in H.items()if k[0]==2)==(i+1)*A[2-i,i+1]
        assert sum(v*k[i+1]for k,v in H.items())==den*size[2-i,i]
        for j in range(3):
            assert sum(v*k[i+1]*k[j+1]for k,v in H.items())==sum(
               q*profile(k)[2-i,i]*profile(k)[2-j,j]for k,q in p.items())
    shared=[sum(H[k]*actual(k)[0][i]for k in K[1:])for i in range(7)]
    apart=[sum(H[k]*actual(k)[1][i]for k in K[1:])for i in range(6)]
    assert shared==[2*A[2,1],2*A[2,1],6*A[3,0],2*A[2,1],4*A[1,2],2*A[1,2],6*A[0,3]]
    assert apart==[3*A[4,0],3*A[3,1],A[2,2],2*A[2,2],3*A[1,3],3*A[0,4]]
    assert sum(shared)==6*scaled(r['A3'])
    if name!='D':assert min(shared)>0
    for t,tab in r['M'].items():
        M=Counter();J=Counter()
        for i,j,*s,w in tab:
            assert 0<=i<=j<len(K) and scaled(w)>0
            assert len(s)==2*(t=='L')
            a=scaled(w)
            M[i,j]+=a
            J[(i,K[j][0])+tuple(s)]+=a
            if i!=j:
                M[j,i]+=a
                J[(j,K[i][0])+tuple(s)]+=a
        expected=Counter()
        assert all(v==M[j,i]for (i,j),v in M.items())
        for i,k in enumerate(K):
            if i==0:
                h=dict(D={2:n},B={1:2*n},L={(2,1,1):n})[t]
            else:h=actual(k)[2][t]
            for key,w in h.items():
                rkey=(i,)+key if type(key)==tuple else (i,key)
                expected[rkey]+=w*H[k]
        assert J==expected
        assert sum(M.values())==(384 if t=='B'else 192)*2048*den
        q=(1,0)if t=='B'else (0,1)
        for u in range(3):
            for v in range(3):
                calc=sum(w*K[i][u+1]*K[j][v+1]for (i,j),w in M.items())
                goal=sum(w*profile(k)[q]*profile(k)[2-u,u]*profile(k)[2-v,v]for k,w in p.items())
                assert calc==goal
        print(name,t,'PASS exact marginals, directed mass',sum(M.values())//den,'all nine products')
    print(name,'PASS 18721 shells, 7 contacts and 6 disjoint counts, total T',float(F(T,den)))
for name,r in D['cases'].items():audit(name,r)
print('PASS independent derivative recurrence and literal local words.')
