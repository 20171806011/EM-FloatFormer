#!/usr/bin/env python3
'''Exact scalar projections, a joint obstruction, and the four-point-line test.'''
from pathlib import Path
import json
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product
if not __debug__:raise RuntimeError('Assertions required')
D=json.loads(Path(__file__).with_name('certificate.json').read_text())
def index(k):return tuple(map(int,k.split(',')))
def key(k):return ','.join(map(str,k))
def degree(k,t):
    g,u,v,w=k[:4]
    if t=='D':
        if g==0:return (0,0,192,0)
        return (int(g==2),v+(g==1),2*w,192-(g!=3)-v-2*w)
    if g==0:return (0,384,0,0)
    return (int(g==1),2*u+2*(g==2),v+(g==1),384-2*(g!=3)-2*u-v)
def score(z,l):return sum(u*v for u,v in zip(z,l))
def spectral(rec,t):
    C=[[F(0)]*3 for i in range(3)]
    for q,p in rec['p'].items():
        i,j=index(q)
        b,c=2*(192-i-2*j),192-2*i
        z=b*b//2-2*(192-i),b*(c-1),(c*c-192)//2
        w=F(p)*(b if t=='B'else c)
        for i,j in product(range(3),repeat=2):C[i][j]+=w*z[i]*z[j]
    return C
def val(C,l):
    return sum(w*score(row,l)for w,row in zip(l,C))

def signatures(k):
    if k[0]==0:return Counter({(2,1,1):192})
    S=[[3]*3 for _ in range(192)]
    if k[0]==1:S[-1]=[0,2,1]
    if k[0]==2:S[-1]=[1,1,0]
    for row in D['stars'][key(k)]:
        if len(row)==2:
            (i,b),(j,c)=row
            S[i][b-1]=1+(c==3);S[j][c-1]=1+(b==3)
    return Counter((c,min(a,b),max(a,b))for a,b,c in S)

def bins(rec,t,refine=False):
    B=defaultdict(dict)
    for i,(k,w)in enumerate(zip(rec['keys'],rec['weights'])):
        if refine:
            for (g,u,v),cnt in signatures(k).items():B[k[0],g,u,v][i]=F(w)*cnt
        else:
            for g,cnt in enumerate(degree(k,t)):
                if cnt:B[k[0],g][i]=F(w)*cnt
    return B

def reverse(q):return (q[1],q[0])+q[2:]
def assign(B,scores,rev,ties):
    # Pair sorted masses in every block. The transpose is another valid
    # directed plan, so their average is one symmetric matrix.
    M=Counter()
    for q,H in B.items():
        L=sorted([[scores[i],ties[i],i,w]for i,w in H.items()])
        R=sorted([[scores[i],ties[i],i,w]for i,w in B[reverse(q)].items()],reverse=rev)
        assert sum(t[-1]for t in L)==sum(t[-1]for t in R)
        while L:
            a,b=L[-1],R[-1];i,j=a[2],b[2]
            amount=min(a[3],b[3])
            M[i,j]+=amount/2;M[j,i]+=amount/2
            a[3]-=amount;b[3]-=amount
            if a[3]==0:L.pop()
            if b[3]==0:R.pop()
    return M

def moments(M,K):
    return [[sum(w*K[i][r+1]*K[j][s+1]for (i,j),w in M.items())for s in range(3)]for r in range(3)]
def margins(M,K,rec,t):
    assert min(M.values())>=0 and all(M[j,i]==v for (i,j),v in M.items())
    for i,k in enumerate(K):
        for h,b in enumerate(degree(k,t)):
            assert sum(M.get((i,j),0)for j,x in enumerate(K)if x[0]==h)==b*F(rec['weights'][i])
def single_witnesses(rec):
    K=rec['keys']
    C=spectral(rec,'B')
    # The same two plans straddle all nine targets separately.
    M,N=[assign(bins(rec,'B'),[k[1]for k in K],rev,[key(k)for k in K])for rev in (True,False)]
    for table in (M,N):margins(table,K,rec,'B')
    U,V=moments(M,K),moments(N,K)
    coeff=[]
    for r,s in product(range(3),repeat=2):
        q=(C[r][s]-U[r][s])/(V[r][s]-U[r][s])
        assert 0<q<1
        P=Counter({ij:(1-q)*M[ij]+q*N[ij]for ij in set(M)|set(N)})
        margins(P,K,rec,'B')
        assert sum(w*K[i][r+1]*K[j][s+1]for (i,j),w in P.items())==C[r][s]
        coeff.append(float(q))
    print('Old B all nine scalar targets individually attainable, interpolation weights',coeff)
def project(name,t,l,refine=False):
    rec=D['cases'][name];K=rec['keys']
    C=val(spectral(rec,t),l)
    S=[score(k[1:4],l)for k in K]
    B=bins(rec,t,refine)
    lo,hi=[sum(S[i]*S[j]*w for (i,j),w in assign(B,S,r,list(range(len(K)))).items())for r in (True,False)]
    assert lo<=hi and not lo<=C<=hi
    print(name,t,'refined'if refine else 'by-class',l,'min, required, max',*[float(x)for x in (lo,C,hi)])
    print('exact violation',max(lo-C,C-hi))

def line(rec,l):
    K=rec['keys']
    B=defaultdict(dict);S=[]
    for i,j,u,v,w in rec['M']['L']:
        typ=tuple(sorted((K[i][0],K[j][0]))),(u,v)
        B[typ][len(S)]=F(w)/(1+(i==j))
        S.append(score(K[i][1:4],l)+score(K[j][1:4],l))
    assert sum(sum(c.values())for c in B.values())==192*2048//2
    lo,hi=[sum(S[i]*S[j]*w for (i,j),w in assign(B,S,r,list(range(len(S)))).items())for r in (True,False)]
    C=val(spectral(rec,'B'),l)
    assert not lo<=C<=hi
    print('L four-point test',l,'min, required, max',*[float(x)for x in (lo,C,hi)])
    print('exact violation',max(lo-C,C-hi))

project('old','D',(0,0,1))
single_witnesses(D['cases']['old'])
for t in ('D','B'):project('old',t,(1,-1,-3))
for name in ('D','DB'):project(name,'D',(1,0,0),True)
project('L','B',(1,-1,-3))
rec=D['cases']['L']
K=rec['keys'];S=[k[1] for k in K]
lo,hi=[sum(S[i]*S[j]*w for (i,j),w in assign(bins(rec,'B'),S,r,list(range(len(K)))).items())for r in (True,False)]
required=spectral(rec,'B')[0][0]
assert lo<required<hi
print('L coarse B UU',float(lo),float(required),float(hi))
line(D['cases']['L'],(1,0,0))
line(D['cases']['L'],(1,-1,-3))
print('PASS independent rational transports. Only the displayed full vectors are excluded.')
