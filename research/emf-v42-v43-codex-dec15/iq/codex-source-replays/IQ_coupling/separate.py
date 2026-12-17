#!/usr/bin/env python3
'''Integer Farkas certificate for one restricted intersection.
The countercolumn deliberately tests the boundary of the conclusion.
'''
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations_with_replacement as pairs
import json
if not __debug__:raise RuntimeError('Assertions required')
def load(s):return json.loads(Path(__file__).with_name(s).read_text())
data=load('certificate.json')
d=load('farkas.json')
K=list(map(tuple,data['cases']['DB']['keys']))
freq=list(map(tuple,d['p']))
assert len(K)==len(set(K))==35 and len(freq)==len(set(freq))==1119
assert all(min(i,j)>=0 and 0<i+j<=192 for i,j in freq)
assert K[0]==(0,)*7 and K[-3:]==[(1,3,2,0,0,0,0),(2,1,0,0,0,0,0),(3,8,20,2,4,2,6)]
Y=d['y']
assert len(Y)==281 and all(isinstance(w,int)for w in Y)
marg=list(map(tuple,d['margin']))
assert len(set(marg))==len(marg)==243
pi=dict(zip(marg,Y[38:]))
def getmask(k):
    if k==K[0]:return (Counter({(2,1,1):192}),Counter({(1,):384}))
    S=[[3]*3 for _ in range(192)]
    W=data['stars'][','.join(map(str,k))]
    for r in W:
        if len(r)==1:
            i,a=r[0]
            S[i]=[(0,1,1,2)[a^t]for t in (1,2,3)]
        else:
            (i,u),(j,v)=r
            S[i][u-1]=1+(v==3);S[j][v-1]=1+(u==3)
    return (Counter((h,min(a,b),max(a,b))for a,b,h in S),
            Counter((x,)for a,b,h in S for x in (a,b)))
binmap={(t,i,*q):w for i,k in enumerate(K)for t,row in zip('LB',getmask(k))for q,w in row.items()}
assert set(pi)==set(binmap)
def dot(a,b):
    assert len(a)==len(b)
    return sum(u*v for u,v in zip(a,b))
def quad(z):return [z[i]*z[j]for i,j in pairs(range(3),2)]
def fc(k):
    i,j=k
    b,c=2*(192-i-2*j),192-2*i
    U,V,W=b*b//2-2*(192-i),b*(c-1),(c*c-192)//2
    A30=b*(b*b-12*(192-i)+8)//6
    A21=(c-2)*U;A12=b*((c-1)**2-191)//2;A03=c*(c*c-574)//6
    z=quad((U,V,W))
    r=[1,c,b,W,V,U]+[0]*3+[3*A30,2*A21,A12,2*A12,3*A03]+[0]*3+z+[4*A12,2*A12,6*A03]
    return dot(Y[:26],r)+dot(Y[26:32],z)*c+dot(Y[32:38],z)*b
def ac(i):
    g,u,v,w,x,y,d0=K[i];z=[u,v,w]
    val=-sum(a*pi[k]for k,a in binmap.items()if k[1]==i)
    if g==0:return val
    return val+dot(Y[:26],[0]*6+[int(g==h)for h in (1,2,3)]+[-t*(g==1)for t in z]
                   +[-v*(g==2),-w*(g==2)]+z+[-a for a in quad(z)]+[-x,-y,-d0])
def edge(t,i,j,s):
    k=(t,i,K[j][0])+s;l=(t,j,K[i][0])+s
    z,w=K[i][1:4],K[j][1:4]
    v=[z[u]*w[r]+(i!=j)*z[r]*w[u]for u,r in pairs(range(3),2)]
    return pi[k]+(i!=j)*pi[l]-dot(Y[26:32]if t=='L'else Y[32:38],v)
def run():
    vals=[fc(k)for k in freq]+[ac(i)for i in range(1,len(K)-3)]
    for t,expect in [('L',607),('B',531)]:
        count=0
        for i,j in pairs(range(len(K)),2):
            for h,x,g,*s in marg:
                if h!=t or x!=i or g!=K[j][0]:continue
                if (t,j,K[i][0])+tuple(s)not in pi:continue
                vals.append(edge(t,i,j,tuple(s)))
                count+=1
        assert count==expect
    assert len(vals)==2288 and min(vals)>=0
    rhs=Y[0]+dot(Y[6:9],[384,192,1471])+dot(Y[14:17],[73344,73344,18336])
    rhs-=F(fc((0,0)),2048)+ac(0)+F(sum(ac(i)for i in range(32,35)),32)
    assert rhs==F(d['gap'])==F(-12787667297658846437,512)<0
    assert (40,79)not in freq and fc((40,79))==-579470475540013799800
    print('Restricted intersection only: 281 rows, 2288 columns, min yA',min(vals),'yb',rhs)
    print('Excluded frequency (40,79) gives',fc((40,79)),'so this dual does not cover all frequencies.')
run()
