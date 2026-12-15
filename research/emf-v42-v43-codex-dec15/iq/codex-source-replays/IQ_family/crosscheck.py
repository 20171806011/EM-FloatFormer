#!/usr/bin/env python3
'''Read only certificate.json. Use a derivative recurrence, low-degree
closed forms and a piecewise quadratic test, independently of verify.py.
'''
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
T={(3,0):3,(2,1):2,(1,2):1}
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

def local(x):
    i,j=x
    b,c=2*(n-i-2*j),n-2*i
    U=b*b//2-2*(n-i)
    V=b*(c-1)
    W=(c*c-n)//2
    z30=b*(b*b-12*(n-i)+8)//6
    z21=(c-2)*U
    z12=b*((c-1)**2-(n-1))//2
    z03=c*(c*c-3*n+2)//6
    r=(-1)**i
    return (b,c,U,V,W,z30,z21,z12,z03,r,r*c,r*U)

def primal(name):
    rec=D[name]
    m,x=integer(rec['primal'])
    p={q:w for q,w in x.items()if len(q)==2}
    assert min(x.values())>0 and sum(p.values())==m and p[0,0]*2048==m
    assert all(v*2048<=size[q]*m for q,v in p.items())
    A={q:sum(w*profile(i)[q]for i,w in p.items())for q in P}
    assert all(0<=v<=m*size[q] for q,v in A.items()) and sum(A.values())==4**n*m//2048
    assert all(A[q]==0 for q in P if sum(q)in (1,2))
    C=sum(w*A[q]for q,w in T.items())
    assert C==m*F(rec['objective'])
    delta=sum(w*A[q] for q,w in Q.items())-m*C0
    assert delta==m*F(rec['delta'])>=0
    assert delta-8*C+32*A[2,1]+96*A[3,0]+6144*m==m*F(rec['X_slack'])>=0
    for q in p:
        seq=[(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3),(0,192),(0,191),(2,190)]
        assert tuple(profile(q)[r] for r in seq)==local(q)
    if name=='x':
        print(name,'primal OK',len(A),'shells')
        return
    for k,w in rec['shells'].items():assert A[index(k)]==m*F(w)
    a={q:w for q,w in x.items()if len(q)==4}
    def summand(func):return sum(h*func(*q)for q,h in a.items())
    for (g,u,v,w)in a:
        k=191+int(g==3)
        assert min(u,v,w)>=0 and (2*u+v<=2*k and v+2*w<=k)
    for g,count in enumerate((384,192,1471),1):
        assert summand(lambda j,u,v,w:int(j==g))==count*m
    assert sum(h for q,h in a.items())==2047*m
    for i in range(3):
        assert summand(lambda g,*z:z[i])==m*size[2-i,i]
        assert summand(lambda g,*z:z[i]*(g==1))==(3-i)*A[3-i,i]
        assert summand(lambda g,*z:z[i]*(g==2))==(i+1)*A[2-i,i+1]
        for j in range(3):
            assert summand(lambda g,*z:z[i]*z[j])==sum(h*local(q)[2+i]*local(q)[2+j]for q,h in p.items())
    assert summand(lambda g,u,v,w:v*w*(g==2))<=2*A[1,2]+3*A[1,3]
    charge=summand(lambda g,u,v,w:max(0,2*u+v+2*w-191-(g==3)))
    assert charge==m*F(rec['charge'])
    if name=='combined':
        assert charge==4*A[2,1]+6*A[3,0]
        assert A[0,192]==A[0,191]==A[2,190]==0
    else:assert charge>4*A[2,1]+6*A[3,0]
    print(name,'primal OK',len(A),'shells and all raw moment identities')

def xdual():
    rec=D['x']
    d=rec['dual']
    h=lcm(*(F(w).denominator for w in d.values()))
    y={k if k in ('X','rho')else index(k):int(F(w)*h)for k,w in d.items()}
    assert all(w>0 for q,w in y.items() if q=='X' or (q!='rho'and sum(q)>2))
    xq=Q.copy()
    xq[1,2]-=8
    xq[2,1]+=16
    xq[3,0]+=72
    coef={q:h*T.get(q,0)-y['X']*xq.get(q,0)-y.get(q,0)
          for q in set(xq)|set(T)|set(y) if isinstance(q,tuple)}
    # Reverse shell and frequency indices, with exact multiplicity correction.
    seq={i:sum(w*size[q]*profile(q)[i]for q,w in coef.items())-int(i==(0,0))*y['rho'] for i in P}
    assert min(seq.values())==0 and {i for i,w in seq.items()if w==0}=={index(k)for k in rec['primal']}
    assert F(y['rho'],2048)+y[0,0]+y['X']*(C0-6144)==h*F(rec['objective'])
    print('X dual OK, all',len(P),'reversed-index tests')

def quadratic(z,y):
    a,b,c=z
    return (y[19]*a*a+y[20]*a*b+y[21]*a*c+y[22]*b*b+y[23]*b*c+y[24]*c*c)

def fval(q,y):
    b,c,U,V,W,d,e,f,h,j,k,l=local(q)
    return (y[0]*int(q==(0,0))+y[1]+y[2]*c+y[3]*b+y[4]*W+y[5]*V+y[6]*U
            +3*y[10]*d+2*y[11]*e+y[12]*f+y[13]*e+2*y[14]*f+3*y[15]*h
            +quadratic((U,V,W),y)+(4*e+6*d)*y[25]+j*y[26]+k*y[27]+l*y[28])

def aval(q,y):
    g,u,v,w=q
    cost=y[6+g]+y[16]*u+y[17]*v+y[18]*w-quadratic((u,v,w),y)
    if g==1:cost-=y[10]*u+y[11]*v+y[12]*w
    if g==2:cost-=y[13]*u+y[14]*v+y[15]*w
    return cost-y[25]*max(0,2*u+v+2*w-191-(g==3))

def obj(y):
    return F(y[0],2048)+y[1]+384*y[7]+192*y[8]+1471*y[9]+73344*(y[16]+y[17])+18336*y[18]

def dual():
    rec=D['combined']
    h,y=rec['denominator'],rec['integer_dual']
    assert min(y[25:])>0 and y[19]>0 and y[0]>0 and y[9]<0
    assert obj(y)==h*F(rec['objective'])
    vf=set()
    for q in P:
        d,e,f=local(q)[5:8]
        dif=h*(3*d+2*e+f)-fval(q,y)
        assert dif>=0
        if dif==0:vf.add(q)
    assert vf==set(map(tuple,rec['tight_frequencies']))
    # Maximize a strictly concave quadratic in u on each of two intervals.
    # An integer maximum is attained at an endpoint or either nearest
    # integer to the vertex. Every zero is a maximum.
    va=set()
    count=0
    for g in (1,2,3):
        N=191+(g==3)
        for v in range(N+1):
            for w in range((N-v)//2+1):
                last=(2*N-v)//2
                count+=last+1
                split=(N-v-2*w)//2
                for lo,hi in [(0,split),(split+1,last)]:
                    if lo>hi:continue
                    s={lo,hi}
                    if hi>lo:
                        def val(u):return aval((g,u,v,w),y)
                        a=(val(lo+1)-val(lo)+y[19]*(2*lo+1))//(2*y[19])
                        s.update([a,a+1])
                    for u in s:
                        if not lo<=u<=hi:continue
                        q=g,u,v,w
                        gap=-aval(q,y)
                        assert gap>=0
                        if gap==0:va.add(q)
    assert count==4488481 and va==set(map(tuple,rec['tight_atoms']))
    r=list(map(F,rec['all_optima_A3_dual']))
    assert all(aval(q,r)==0 for q in va)
    assert all(fval(q,r)==sum(local(q)[5:9]) for q in vf)
    assert obj(r)==F(rec['A3'])<3968
    print('Combined dual OK,',len(P),'low-degree tests,',count,'triples via quadratic vertices')
    print('All',len(vf)+len(va),'tight columns checked for the common distance-three obstruction')

for name in ('x','control','combined'):primal(name)
xdual()
dual()
print('PASS independent check of certificate.json')
