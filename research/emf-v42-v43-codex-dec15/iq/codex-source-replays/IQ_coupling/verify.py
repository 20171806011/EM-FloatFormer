#!/usr/bin/env python3
'''Standalone exact certificates for IQ_coupling. Python >=3.10, no LP package.
All inputs are sparse supports embedded below. Keep assertions enabled.'''
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json, sys
if not __debug__:raise RuntimeError("Run without -O")
from math import comb, lcm
from fractions import Fraction as F
from functools import lru_cache
n=192
G=tuple((i,j)for i in range(n+1) for j in range(n+1-i))
cut={(1,0):655046,(0,1):224150,(3,0):3456,(2,1):2192,(1,2):232,(0,3):-1392,(4,0):54,(3,1):18,(2,2):-2,(1,3):6,(0,4):6}
obj={(1,2):1,(2,1):2,(3,0):3}
den=2048
base=[(0,0),(0,1),(1,0),(0,2),(1,1),(2,0)]
def cap(x):
    u,v=x
    return (1<<u)*comb(n,u)*comb(n-u,v)
@lru_cache(None)
def kraw(N,x,k):
    if k>N-k:return (-1)**x*kraw(N,x,N-k)
    return sum((-1)**a*comb(x,a)*comb(N-x,k-a) for a in range(k+1))

def lam(q,x):
    u,v=q
    i,j=x
    if i+u>n:return 0
    return (kraw(n-i,j,u)<<u)*kraw(n-u,i,v)

def Kraw(N,x):
    a,b=1,N-2*x
    yield a
    for k in range(1,N+1):
        yield b
        z=(N-2*x)*b-(N-k+1)*a
        assert z%(k+1)==0
        a,b=b,z//(k+1)
def shells(p):
    # p has been scaled to integer weights.
    result=[[0]*(n+1-u) for u in range(n+1)]
    for (i,j),w in p.items():
        for u,z in enumerate(Kraw(n-i,j)):
            t=w*(z<<u)
            if t:
                for v,k in enumerate(Kraw(n-u,i)):
                    result[u][v]+=t*k
    return {(u,v):a for u,row in enumerate(result)for v,a in enumerate(row)}
def integerize(mapping):
    h=lcm(*(v.denominator for v in mapping.values()))
    return h,{x:int(h*v)for x,v in mapping.items()}


primary=[
    (0,0),(14,97),(20,94),(86,101),(92,51),
    (94,49),(98,46),(102,88),(106,84),(114,75),
    (122,35),(132,13),(140,3),(142,1),(144,48),
    (1,0,0,0,0,0,0),(1,0,0,39,0,0,0),(1,0,0,79,0,0,0),
    (2,0,39,1,0,0,0),(2,0,41,11,0,0,0),(2,0,47,0,0,0,0),
    (3,36,58,2,0,0,0),(3,45,55,0,0,0,8),(3,59,36,16,0,24,6),
    (3,59,46,14,46,0,0),(3,63,30,18,15,15,0),(3,64,32,16,32,0,0),
]

# Local column names are (g,u,v,w,x,y,d). In ordinary columns x,y,d
# denote the three final contact counts. The extra R column is special.
rich=(3,8,20,2,4,2,6)
extra=[(1,3,2,0,0,0,0),(2,1,0,0,0,0,0),rich]
order=list(combinations_with_replacement(range(3),2))
rhs=([F(1,2048),1,0,0,0,0,0]+[384,192,1471]+[0]*6+
     [73344,73344,18336]+[0]*6+[0]*7)
rows=[i for i in range(25)if i!=13]+[29,30,31]
assert len(rows)==27 and len(rhs)==32
def contacts(k):
    return ([2,2,6,2] if k==rich else [0]*4)+list(k[4:])
def pairproducts(z):
    return [z[i]*z[j]for i,j in order]
def col(k):
    if len(k)==2:
        a,b,c,d=[lam((i,3-i),k)for i in range(4)]
        z=[lam(t,k)for t in [(2,0),(1,1),(0,2)]]
        return ([int(k==(0,0))]+[lam(q,k)for q in base]+[0]*3
                +[3*d,2*c,b,c,2*b,3*a]+[0]*3+pairproducts(z)
                +[2*c,2*c,6*d,2*c,4*b,2*b,6*a])
    g=k[0];z=list(k[1:4])
    return ([0]*7+[int(g==j)for j in (1,2,3)]+[-t*(g==j)for j in (1,2)for t in z]
            +z+[-t for t in pairproducts(z)]+[-t for t in contacts(k)])

def star(k):
    # Emit actual radius-two words as sorted (position, XOR change) pairs.
    g,u,v,w,x,y,d=k
    N=n-(g!=3)
    slots=[[]for _ in range(N)]
    U=list(range(u)); V=list(range(u,u+v)); W=list(range(u+v,u+v+w))
    if k==rich:
        pairs=[]
        def meet(l,a,r,b):pairs.append([(l,a),(r,b)])
        meet(U[0],1,U[1],2);meet(U[2],1,U[3],2)
        meet(U[0],1,W[0],3);meet(U[2],1,W[1],3)
        for j,l in enumerate([1,3,4,5,6,7]):meet(U[l],1,V[j],3)
        for j in (0,1):
            meet(V[j],1,V[6+j],3)
            meet(V[2+j],1,W[j],3)
        for j in range(4):meet(U[4+j],1,V[6+j],2)
        for j in (4,10,12,14,16,18):meet(V[j],1,V[j+1],2)
        assert len(pairs)==24
        for j in range(8,20):pairs.append([(V[j],3)])
        slots[:len(pairs)]=pairs
    else:
        # Disjoint U ends, D ends of V, both ends of W. Then place V_B.
        L=2*u+v+2*w
        assert L<=N and x<=2*u and y<=2*w and v>=x+y+2*d
        assert L+v-x-y-d<=N and min(k)>=0
        for i in range(2*u):slots[i].append((U[i//2],1))
        for i in range(v):slots[2*u+i].append((V[i],3))
        for i in range(2*w):slots[2*u+v+i].append((W[i//2],3))
        j=0
        for i in range(x):slots[i].append((V[j],2));j+=1
        for i in range(y):slots[2*u+v+i].append((V[j],1));j+=1
        for i in range(d):
            slots[L+i].extend([(V[j],1),(V[j+1],2)])
            j+=2
        i=L+d
        while j<v:
            slots[i].append((V[j],1));j+=1;i+=1
    words=[[]for _ in range(u+v+w)]
    pairs=set()
    actual=[0]*7
    for i,local in enumerate(slots):
        assert len({s for j,s in local})==len(local)
        for j,s in local:words[j].append((i,s))
        for (l,a),(r,b)in combinations(local,2):
            pair=tuple(sorted([l,r]))
            assert l!=r and pair not in pairs
            pairs.add(pair)
            def tag(j,h):
                if j<u:return 'U'
                if j>=u+v:return 'W'
                return 'D'if h==3 else 'B'
            typ=''.join(sorted([tag(l,a),tag(r,b)]))
            actual[['UU','UW','DU','BD','BU','BW','BB'].index(typ)]+=1
    assert actual==contacts(k)
    assert all(len(z)==2 and z[0][0]!=z[1][0] and
               sum(h==3 for i,h in z)==(j>=u)+(j>=u+v)for j,z in enumerate(words))
    if g!=3:words.append([(n-1,1 if g==1 else 3)])
    return words

def deg(t,k):
    g,u,v,w=k[:4]
    if t=='D':
        if g==0:return (0,0,n,0)
        return (int(g==2),v+(g==1),2*w,n-(g!=3)-v-2*w)
    if g==0:return (0,2*n,0,0)
    return (int(g==1),2*u+2*(g==2),v+(g==1),2*n-2*(g!=3)-2*u-v)
@lru_cache(None)
def feature(k):
    if len(k)==2:
        return tuple(lam(q,k)for q in [(2,0),(1,1),(0,2)])
    return k[1:4]
def trans(t,k):
    if t=='D':return n-2*k[0]
    return 2*(n-k[0]-2*k[1])
def lin(rows,n):
    piv={}
    for r_ in rows:
        r={k:F(v)for k,v in r_.items()if v}
        while r:
            colid=min(r)
            if colid==n:raise ValueError(('inconsistent',r))
            a=r.pop(colid)
            if colid in piv:
                for j,b in piv[colid].items():
                    u=r.get(j,0)-a*b
                    if u:r[j]=u
                    elif j in r:del r[j]
            else:
                piv[colid]={j:b/a for j,b in r.items()}
                break
    if len(piv)<n:raise ValueError(('rank',len(piv),n))
    x=[F(0)]*n+[F(-1)]
    for k in reversed(range(n)):
        x[k]=-sum((x[i]*w for i,w in piv[k].items()),F(0))
    return x[:n]

root=(0,0,0,0,0,0,0)
# For L the two additional indices are the sorted classes at the other
# points of the same slot. Each stored weight is for one direction.
bases={}
bases['old']={'K':[root]+[k for k in primary if len(k)==7]+extra,
              'p':[k for k in primary if len(k)==2], 'E':{},'eps':'1/32'}
bases['D']=dict(eps='0',
    K=[
        (0,0,0,0,0,0,0),(1,0,0,0,0,0,0),(1,0,0,8,0,0,0),(1,0,0,24,0,0,0),
        (1,0,0,32,0,0,0),(1,0,0,50,0,0,0),(1,0,0,60,0,0,0),(1,0,0,70,0,0,0),
        (1,0,0,95,0,0,0),(2,0,1,90,0,0,0),(2,0,30,45,0,0,0),(2,0,40,0,0,0,0),
        (2,0,44,0,0,0,0),(2,0,48,24,0,0,0),(2,0,55,24,0,0,0),(3,36,58,2,0,0,0),
        (3,39,58,0,0,0,2),(3,58,34,21,31,3,0),(3,59,30,22,0,30,0),(3,62,24,22,14,10,0),
        (3,62,34,17,34,0,0),(3,63,30,18,15,15,0),
    ],
    p=[
        (0,0),(10,182),(24,92),(28,92),
        (92,51),(94,49),(98,46),(108,38),
        (110,76),(110,78),(114,75),(122,67),
        (134,58),(138,54),(140,2),(142,1),
    ],
    E={
        'D':[
            (0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,1),(1,15),
            (1,16),(2,2),(2,11),(2,21),(3,3),(3,11),(3,19),(3,20),
            (4,4),(4,11),(4,20),(5,5),(5,11),(5,17),(5,18),(6,6),
            (6,12),(6,17),(7,7),(7,12),(7,17),(8,8),(8,9),(8,10),
            (8,13),(8,14),(8,17),(9,9),(9,14),(9,17),(10,10),(10,13),
            (10,17),(11,15),(11,18),(11,20),(11,21),(12,18),(12,19),(13,17),
            (14,17),(15,20),(15,21),(16,16),(16,19),(16,21),(17,17),(18,20),
            (19,20),(20,20),
        ],
    })
bases['DB']=dict(eps='1/32',
    K=[
        (0,0,0,0,0,0,0),(1,0,0,0,0,0,0),(1,0,0,1,0,0,0),(1,0,0,6,0,0,0),
        (1,0,0,11,0,0,0),(1,0,0,14,0,0,0),(1,0,0,24,0,0,0),(1,0,0,39,0,0,0),
        (1,0,0,50,0,0,0),(1,0,0,60,0,0,0),(1,0,0,95,0,0,0),(2,0,1,90,0,0,0),
        (2,0,20,0,0,0,0),(2,0,40,0,0,0,0),(2,0,44,0,0,0,0),(2,0,47,0,0,0,0),
        (2,0,48,0,0,0,0),(2,0,55,0,0,0,0),(2,0,70,0,0,0,0),(2,0,70,24,0,0,0),
        (3,36,58,2,0,0,0),(3,39,58,0,0,0,2),(3,58,36,20,0,36,0),(3,59,30,22,0,30,0),
        (3,59,46,14,46,0,0),(3,62,24,22,14,10,0),(3,62,34,17,34,0,0),(3,63,30,18,15,15,0),
        (3,64,32,16,32,0,0),(3,66,31,6,10,12,0),(3,68,44,5,30,10,2),(3,70,30,8,19,0,5),
        (1,3,2,0,0,0,0),(2,1,0,0,0,0,0),(3,8,20,2,4,2,6),
    ],
    p=[
        (0,0),(24,92),(28,92),(86,106),
        (92,50),(92,51),(94,49),(98,46),
        (108,38),(110,78),(114,75),(122,66),
        (140,52),(142,1),(144,48),
    ],
    E={
        'D':[
            (0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),
            (0,19),(0,33),(1,1),(1,20),(1,21),(1,29),(1,30),(1,31),
            (2,2),(2,12),(2,28),(2,32),(3,3),(3,12),(3,27),(4,4),
            (4,13),(4,27),(5,5),(5,13),(5,27),(6,6),(6,13),(6,25),
            (6,26),(7,7),(7,13),(7,22),(7,23),(7,24),(8,8),(8,13),
            (8,22),(9,9),(9,14),(9,22),(10,10),(10,11),(10,15),(10,16),
            (10,17),(10,18),(10,19),(10,22),(11,11),(11,19),(11,24),(12,24),
            (12,29),(12,31),(13,20),(13,26),(13,27),(13,28),(14,27),(15,27),
            (16,22),(16,23),(16,25),(17,23),(18,34),(19,23),(20,21),(20,26),
            (20,27),(20,28),(20,31),(20,32),(21,21),(21,29),(22,22),(23,26),
            (24,25),(25,26),(26,26),(26,27),(30,33),(30,34),(31,33),(32,34),
        ],
        'B':[
            (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),
            (0,9),(0,10),(0,32),(1,11),(1,13),(1,14),(1,15),(1,16),
            (1,17),(1,18),(1,19),(1,20),(1,22),(1,23),(1,24),(1,26),
            (1,27),(2,13),(2,27),(3,13),(3,27),(4,13),(4,27),(5,13),
            (5,27),(6,13),(6,21),(6,27),(6,28),(7,13),(7,21),(8,13),
            (8,21),(8,25),(8,30),(9,13),(9,25),(10,12),(10,13),(10,29),
            (10,31),(10,33),(10,34),(11,12),(11,21),(11,25),(11,28),(11,29),
            (11,30),(11,31),(12,17),(12,18),(12,19),(12,22),(12,24),(13,13),
            (13,14),(13,15),(13,16),(13,17),(13,20),(13,21),(13,22),(13,23),
            (13,26),(13,27),(13,28),(13,32),(14,21),(15,27),(16,21),(16,27),
            (17,25),(18,25),(19,25),(19,34),(20,20),(20,21),(20,27),(20,28),
            (21,23),(21,26),(22,25),(22,29),(22,31),(23,30),(24,29),(24,33),
            (24,34),(25,26),(26,27),(27,32),(32,32),
        ],
    })
bases['L']=dict(eps='1/32',
    K=[
        (0,0,0,0,0,0,0),(1,0,0,0,0,0,0),(1,0,0,11,0,0,0),(1,0,0,14,0,0,0),
        (1,0,0,24,0,0,0),(1,0,0,39,0,0,0),(1,0,0,50,0,0,0),(1,0,0,60,0,0,0),
        (1,0,0,95,0,0,0),(2,0,1,90,0,0,0),(2,0,40,0,0,0,0),(2,0,48,0,0,0,0),
        (2,0,70,24,0,0,0),(3,36,58,2,0,0,0),(3,39,58,0,0,0,2),(3,58,36,20,0,36,0),
        (3,59,30,22,0,30,0),(3,62,24,22,14,10,0),(3,62,34,17,34,0,0),(3,63,30,18,15,15,0),
        (3,64,32,16,32,0,0),(1,3,2,0,0,0,0),(2,1,0,0,0,0,0),(3,8,20,2,4,2,6),
    ],
    p=[
        (0,0),(24,92),(28,92),(54,138),
        (92,50),(92,51),(94,49),(96,48),
        (98,46),(108,38),(110,78),(114,75),
        (116,70),(138,6),(138,54),(140,3),
        (140,52),(142,1),
    ],
    E={
        'L':[
            (0,9,1,1),(0,10,1,1),(0,11,1,1),(0,12,1,1),(0,22,1,1),(1,13,3,3),(1,14,3,3),(1,20,3,3),
            (1,1,0,2),(1,21,0,2),(2,10,3,3),(2,19,3,3),(2,2,0,2),(3,10,3,3),(3,19,3,3),(3,3,0,2),
            (4,10,3,3),(4,17,3,3),(4,18,3,3),(4,4,0,2),(5,10,3,3),(5,18,3,3),(5,5,0,2),(6,10,3,3),
            (6,16,3,3),(6,6,0,2),(7,10,3,3),(7,15,3,3),(7,7,0,2),(8,9,3,3),(8,11,3,3),(8,12,3,3),
            (8,15,3,3),(8,8,0,2),(9,9,3,3),(9,12,3,3),(9,15,2,3),(9,15,3,3),(9,16,3,3),(10,16,2,3),
            (10,17,2,3),(10,19,2,3),(10,13,3,3),(10,16,3,3),(10,17,3,3),(10,18,3,3),(10,19,3,3),(10,20,3,3),
            (11,23,2,3),(11,13,3,3),(12,12,3,3),(12,16,2,3),(12,16,3,3),(13,18,1,3),(13,19,1,3),(13,20,1,3),
            (13,21,3,3),(13,13,2,3),(13,14,2,3),(14,19,1,3),(14,14,2,2),(14,23,2,2),(15,16,1,3),(16,16,1,3),
            (16,18,1,3),(16,19,1,3),(17,20,1,2),(17,19,1,3),(18,18,1,2),(19,19,1,2),(19,20,1,2),(20,23,1,2),
            (20,22,3,3),(21,23,1,3),(21,21,3,3),(21,23,2,3),(21,23,3,3),(22,23,1,3),(23,23,1,1),(23,23,3,3),
        ],
    })

def label(k):return ','.join(map(str,k))

@lru_cache(None)
def signature(k):
    if k==root:return Counter({(2,1,1):n})
    byslot=[[3,3,3] for _ in range(n)]
    if k[0]==1:byslot[-1]=[0,2,1]
    if k[0]==2:byslot[-1]=[1,1,0]
    for r in star(k):
        if len(r)==1:continue
        (i,u),(j,v)=r
        assert byslot[i][u-1]==byslot[j][v-1]==3
        byslot[i][u-1]=1+(v==3)
        byslot[j][v-1]=1+(u==3)
    return Counter((h,min(a,b),max(a,b))for a,b,h in byslot)

def reconstruct(name):
    case=bases[name]
    K=case['K'];eps=F(case['eps'])
    E={t:[(t,)+tuple(edge)for edge in L]for t,L in case['E'].items()}
    fixed={root:F(1),(0,0):F(1,2048)}
    if eps:fixed.update({k:eps for k in extra})
    assert set(fixed)<=set(K+case['p'])
    atoms=[k for k in K+case['p']if k not in fixed]
    unknown=[edge for L in E.values()for edge in L]+atoms
    ids={k:i for i,k in enumerate(unknown)}
    N=len(ids)
    assert N==len(unknown)
    eq=[]
    def add(coeff,b=0):
        assert all(k in ids or k in fixed for k in coeff)
        row={ids[k]:v for k,v in coeff.items()if v and k in ids}
        row[N]=b-sum(v*fixed[k]for k,v in coeff.items()if k in fixed)
        eq.append(row)
    for t,L in E.items():
        d='D'if t=='L'else t
        for i,k in enumerate(K):
            assert tuple(sum(w for s,w in signature(k).items()if s[0]==g)for g in range(4))==deg('D',k)
            cells=signature(k)if t=='L'else {(g,):w for g,w in enumerate(deg(d,k))}
            for (g,*ab),w in cells.items():
                match={edge:1 for edge in L if i in edge[1:3]and
                       K[edge[2]if i==edge[1]else edge[1]][0]==g and list(edge[3:])==ab}
                add(match|{k:-w})
        for edge in L:
            _,i,j,*ab=edge
            assert 0<=i<=j<len(K)
            if t=='L':
                assert signature(K[i])[(K[j][0],)+tuple(ab)]>0 and signature(K[j])[(K[i][0],)+tuple(ab)]>0
            else:assert deg(d,K[i])[K[j][0]] and deg(d,K[j])[K[i][0]]
        # Include the full 3 by 3 matrix, even the transposed rows.
        for u,v in product(range(3),repeat=2):
            coeff={k:trans(d,k)*feature(k)[u]*feature(k)[v]for k in case['p']}
            for edge in L:
                i,j=edge[1:3]
                coeff[edge]=-K[i][1+u]*K[j][1+v]-(i!=j)*K[j][1+u]*K[i][1+v]
            add(coeff)
    local={k:col(k)for k in K[1:]+case['p']}
    for r,b in enumerate(rhs):add({k:c[r]for k,c in local.items()},b)
    weights=lin(eq,N)
    assert min(weights)>0
    assert all(sum(weights[i]*c for i,c in row.items()if i<N)==row[N] for row in eq)
    x=dict(zip(unknown,weights))|fixed
    p={k:x[k]for k in case['p']}
    a={k:x[k]for k in K}
    M={t:{e[1:]:x[e]for e in L} for t,L in E.items()}
    return K,p,a,M,N,len(eq)

def audit(name):
    K,p,a,M,N,nrows=reconstruct(name)
    h,f=integerize(p)
    assert all(0<w*2048<=cap(k)*h for k,w in f.items())
    assert sum(f.values())==h and f[0,0]*2048==h
    H=shells(f)
    assert len(H)==len(G)==18721 and H[0,0]==h
    assert sum(H.values())*2048==4**n*h
    assert all(0<=H[k]<=cap(k)*h for k in G)
    assert all(H[q]==0 for q in base[1:])
    A={k:F(w,h)for k,w in H.items()if sum(k)<=5}
    T=sum(w*A[q]for q,w in obj.items())
    assert T<4608
    q=sum(w*A[k]for k,w in cut.items())-50288612
    assert q>=0 and q>=8*T-32*A[2,1]-96*A[3,0]-6144
    J=sum(v*k[2]*k[3]for k,v in a.items()if k[0]==2)
    sq=sum(t*(3*k[1]+k[2]-k[3]-190*(k[0]==3))**2 for k,t in a.items())
    assert J<=2*A[1,2]+3*A[1,3]and 4*J>=88*(2*A[1,2]+3*A[0,3]-3*A[2,1])-192*44**2-sq
    assert sum(a.values())==2048 and a[root]==1
    assert all(2*k[1]+k[2]+2*k[3]<=n-(k[0]!=3)for k in K[1:])
    assert all(2*k[1]+3*k[2]<=2*(n-(k[0]!=3))for k in K[1:])
    assert A[2,1]==A[3,0]==F(bases[name]['eps'])
    if name!='D':assert min(sum(a[k]*contacts(k)[i]for k in K[1:])for i in range(7))>0
    assert T==sum(w*sum(k[1:4])for k,w in a.items()if k[0]==1)
    assert sum(A[i,3-i]for i in range(4))>=3968
    return dict(T=str(T),A3=str(sum(A[i,3-i]for i in range(4))),
                support_size=N,equations=nrows,keys=K,weights=[str(a[k])for k in K],
                p={label(k):str(w)for k,w in p.items()},shells={label(k):str(w)for k,w in A.items()},
                M={t:[list(k)+[str(w)]for k,w in table.items()]for t,table in M.items()})

def main():
    cases={name:audit(name)for name in bases}
    stars={label(k):star(k) for case in bases.values()for k in case['K'][1:]}
    stars[label(root)]=[[]]
    if '--json'in sys.argv:
        print(json.dumps(dict(cases=cases,stars=stars),sort_keys=True,separators=(',',':')))
        return
    for name,d in cases.items():
        print(name,'T',d['T'],'~',format(float(F(d['T'])),'.12f'))
        print('  A3',float(F(d['A3'])),'K',len(d['keys']),'frequencies',len(d['p']),
              'positive upper entries',{t:len(L)for t,L in d['M'].items()})
        print('  rank',d['support_size'],'checked rows',d['equations'],'18721 shells PASS')
    print('PASS exact positive supports and every entry of each common moment matrix.')
    print('No optimality or existence of a global code is inferred.')

if __name__=='__main__':main()
