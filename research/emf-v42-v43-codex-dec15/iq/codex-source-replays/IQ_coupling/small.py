#!/usr/bin/env python3
'''Six symbols, 64 actual words. Explicit simultaneous D and B tables.
No external data or other scripts. Uses all 4096 ambient centers.
'''
from collections import Counter
from itertools import product,combinations
if not __debug__:raise RuntimeError('Assertions required')
n=6;N=4**n
cyc=(0,2,3,1)
def number(x):return sum(d<<(2*i)for i,d in enumerate(x))
S={number((a,b,c,cyc[a^b],cyc[b^c],a^c))for a,b,c in product(range(4),repeat=3)}
m=len(S)
assert m==64
def typ(x):
    h=[(x>>(2*i))&3 for i in range(n)]
    return h.count(1)+h.count(2),h.count(3)
dist=list(map(typ,range(N)))
A=Counter(dist[x^y]for x,y in product(S,repeat=2))
assert all(sum(t)>=3 for t in A if t!=(0,0))
assert all(A[u,3-u]for u in range(4))
mask=[tuple(h<<(2*i)for h in range(4))for i in range(n)]
def node(x):
    h=Counter(dist[x^y]for y in S)
    near=[i for i,k in enumerate(((0,0),(1,0),(0,1)))if h[k]]
    assert len(near)<=1
    return (near[0] if near else 3,h[2,0],h[1,1],h[0,2])
K=list(map(node,range(N)))
a=Counter(K)
def degree(k,t):
    g,u,v,w=k
    if t=='D':
        if g==0:return 0,0,n,0
        return int(g==2),v+(g==1),2*w,n-(g!=3)-v-2*w
    if g==0:return 0,2*n,0,0
    return int(g==1),2*u+2*(g==2),v+(g==1),2*n-2*(g!=3)-2*u-v
D=Counter();B=Counter();L=Counter()
for x in range(N):
    k=K[x]
    for _,b,c,d in mask:
        i,j,l=K[x^b],K[x^c],K[x^d]
        D[k,l]+=1;B[k,i]+=1;B[k,j]+=1
        L[(k,l)+tuple(sorted((i[0],j[0])))]+=1
assert all(L[k,l,u,v]==L[l,k,u,v]for k,l,u,v in L)
# Count complementary D diagonals directly on unordered coordinate lines.
Bfrom=Counter()
for x in range(N):
    for _,b,c,d in mask:
        if x&d:continue
        r,s,t,u=K[x],K[x^d],K[x^b],K[x^c]
        for i,j in product((r,s),(t,u)):Bfrom[i,j]+=1;Bfrom[j,i]+=1
assert Bfrom==B
# An integer FWHT of the indicator, no Krawtchouk implementation used.
f=[int(i in S)for i in range(N)]
d=1
while d<N:
    for i in range(0,N,d*2):
        for j in range(i,i+d):
            f[j],f[j+d]=f[j]+f[j+d],f[j]-f[j+d]
    d*=2
p=Counter()
for k,w in enumerate(f):p[dist[k]]+=w*w
assert sum(p.values())==N*m
print('n=6 true set',m,'centers',N,'types',len(a),'A30,A21,A12,A03',[A[i,3-i]//m for i in (3,2,1,0)])
for t,M in [('D',D),('B',B)]:
    assert all(M[k,l]==M[l,k]for k,l in M)
    for k in a:
        assert tuple(sum(M[k,l]for l in a if l[0]==g)for g in range(4))==tuple(w*a[k]for w in degree(k,t))
    C=[[sum(w*k[i+1]*l[j+1]for (k,l),w in M.items())for j in range(3)]for i in range(3)]
    F=[[0]*3 for _ in range(3)]
    for (r,s),w in p.items():
        b,c=2*(n-r-2*s),n-2*r
        z=b*b//2-2*(n-r),b*(c-1),(c*c-n)//2
        for i,j in product(range(3),repeat=2):F[i][j]+=w*(b if t=='B'else c)*z[i]*z[j]
    assert all(C[i][j]*N==F[i][j]for i,j in product(range(3),repeat=2))
    assert all(x%m==0 for row in C for x in row)
    print(t,'directed count',sum(M.values()),'all nine products / m',[[x//m for x in row]for row in C])
print('PASS actual small set and full coordinate lines')
