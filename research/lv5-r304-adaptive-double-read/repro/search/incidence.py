#!/usr/bin/env python3
"""R304 one-sided path/cycle certificate. No LP, floating point, or installed
packages at verification time. Run 'python3 incidence.py'. Requires C++17
with unsigned __int128 for the remaining length-6..11 cyclic words.
"""
from functools import lru_cache
from itertools import product
from math import isqrt
import os
from pathlib import Path
import subprocess
import tempfile

# Positive parameter box. Original rational bracket certified separately.
D=10**8
q,r,p,h=45263570,28361792,127769830,113035000
Q0,R0,D0=452635694306432,283617917258245,10**15
assert q*10**7>=452635694308432 and r*10**7>=283617917258445
assert h*h<D*p and p*D0**3<D*(D0**3+Q0*Q0*D0+2*Q0*R0*R0)
assert D**2+q*r<D*h
F=(1,2,4,6,7,8,9,11,13,14)
assert set(F)==set(range(16))-{0,3,5,10,12,15}
L=10**10
V=((9721092075,1991067052),(9191829880,4677181120),
   (7791303171,7791303171),(5793260621,8689890931))
E=10**10  # rounding scale for nonnegative 4x4 lifts and bounds
H,J=2500,201
C=(H,J,J,H)
I=(H,-J,-J,H)
gamma=H*H-J*J
den=D**3*p*gamma
bit=(0,1)
wt=int.bit_count
def ceil(a,b): return (a+b-1)//b
def rootup(x): return isqrt(x-1)+1 if x else 0

def mul(A,B):
    a,b,c,d=A
    u,v,w,z=B
    return a*u+b*w,a*v+b*z,c*u+d*w,c*v+d*z
def row(x,M):
    a,b=x
    return a*M[0]+b*M[2],a*M[1]+b*M[3]
def area(x,y): return x[0]*y[1]-x[1]*y[0]
def matrix(f,x,g):
    raw=[]
    for u,v in product(bit,repeat=2):
        d=(x^((f>>(2*u+v))&1))+(u^g)
        raw.append(q**(x+v)*r**d*D**(4-x-v-d))
    M=mul(mul(I,raw),C)
    assert min(M)>0
    return M
T={f:tuple(tuple(matrix(f,x,g) for g in bit) for x in bit) for f in F}

# Determinants of the 2x2 matrices are independent in absolute value of
# g. Bound sum_x max_g sqrt(|det M|) by 2/5 at every vertex.
for t in T.values():
    residual=sum(max(rootup(abs(a*d-b*c)) for a,b,c,d in xx) for xx in t)
    assert 5*residual<2*den

@lru_cache(250)
def matrices(w):
    if not w: return (((1,0,0,1),),)
    return tuple(tuple(mul(A,B) for A in first for B in last)
                 for first in matrices(w[:-1]) for last in T[w[-1]])

def envelope(v,mats):
    a,b=v
    c=d=0
    for i,j,k,l in mats:
        c=max(c,a*i+b*k)
        d=max(d,a*j+b*l)
    return c,d

def lift(y,s):
    # Express y/s as a nonnegative combination of consecutive V_i/L.
    # Coefficients are rounded upward to E^{-1}.
    for i in range(3):
        a,b=V[i:i+2]
        u,v=area(y,b),area(a,y)
        if u>=0 and v>=0:
            target=s*area(a,b)
            assert target>0
            t=[0]*4
            t[i]=ceil(E*L*u,target)
            t[i+1]=ceil(E*L*v,target)
            assert all(sum(t[k]*V[k][j] for k in range(4))*s>=E*L*y[j] for j in bit)
            return tuple(t)
    raise AssertionError(('outside lift cone',y,s))

def wedge_bound(A):
    # ceil sqrt of the induced infinity norm of the exterior square.
    best=0
    for i in range(4):
        a,b,c,d=A[i]
        for j in range(i):
            x,y,z,t=A[j]
            best=max(best,abs(a*y-b*x)+abs(a*z-c*x)+abs(a*t-d*x)
                +abs(b*z-c*y)+abs(b*t-d*y)+abs(c*t-d*z))
    return rootup(best)

def bounds(w):
    total=[[0]*4 for _ in range(4)]
    alpha=0
    s=L*den**len(w)
    for xx in matrices(w):
        A=tuple(lift(envelope(v,xx),s) for v in V)
        alpha+=wedge_bound(A)
        for i in range(4):
            for j in range(4): total[i][j]+=A[i][j]
    return max(map(sum,total)),alpha,wedge_bound(total)

# Path: 0 means absent unary endpoint, 1 means NOT, 2 means copy.
endpoint=(0,1,2)
def start(f):
    def entry(x,u):
        m=x+u
        j=(x^((f>>u)&1)) if f else 0
        return q**m*r**j*D**(3-m-j)
    vec=[row(tuple(entry(x,u) for u in bit),C) for x in (bit if f else (0,))]
    return vec,D**2*(p if f else h)*H
def end(f):
    def vec(x,g):
        raw=[]
        for u in bit:
            j=(u^g)+((x^((f>>u)&1)) if f else 0)
            raw.append(H*q**x*r**j*D**(3-x-j))
        y=row(raw,I)
        assert min(y)>0
        return y
    return [[vec(x,g) for g in bit] for x in (bit if f else (0,))],D**2*(h if f else D)*gamma
def start_bound(w,f):
    a,s=start(f)
    return sum(sum(lift(envelope(v,t),s*den**len(w))) for v in a for t in matrices(w))
def inner(a,b): return a[0]*b[0]+a[1]*b[1]
def end_bound(w,f):
    b,s=end(f)
    score=max(sum(max(inner(row(v,M),u) for M in t for u in xx)
                  for t in matrices(w) for xx in b) for v in V)
    return ceil(E*score,s*L*den**len(w))
def short_path(w,f,g):
    if not w and sorted((f,g))==[0,2]: return # paired copy, exact equality
    a,s=start(f)
    b,t=end(g)
    z=sum(max(inner(row(v,M),u) for M in obs for u in xx)
          for v in a for obs in matrices(w) for xx in b)
    assert z<s*t*den**len(w),(w,f,g)

def paths():
    for n in range(4):
        for w in product(F,repeat=n):
            for i,j in product(endpoint,repeat=2): short_path(w,i,j)
    A=B=0
    for n in (2,3):
        for w in product(F,repeat=n):
            A=max(A,*(start_bound(w,i) for i in endpoint))
            B=max(B,*(end_bound(w,i) for i in endpoint))
    print('path prefix, suffix upper numerators over',E,':',A,B,flush=True)
    assert A*B<E**2
    print('All path lengths certified once the three-letter contraction is checked.',flush=True)

def unsafe(a,n,b):
    c,x,y=a
    return (c**b+3*x**b+3*y**b)*5**(b*n) + E**b*2**(b*n) >= E**b*5**(b*n)

def tables():
    result={}
    for k in (3,4):
        T0={w:bounds(w) for w in product(F,repeat=k)}
        assert all(max(v)<E for v in T0.values())
        for b in (2,3,4):
            bad=[w for w,v in T0.items() if unsafe(v,k,b)]
            print('words',k,'blocks',b,'failed AM-GM count',len(bad),flush=True)
            if k==3 and b==4:
                assert set(bad)<={(1,4,2),(4,4,2)}
            if k==4 and b==3: assert not bad
        print('word length',k,'max c,alpha,beta over',E,':',tuple(map(max,zip(*T0.values()))),flush=True)
        result.update(T0)
    return result

def close_cycles(tab):
    assert E==10**10
    for k in (3,4):
        assert all(all(v>0 for v in tab[w]) for w in product(F,repeat=k))
    payload=[v for k in (3,4) for w in product(F,repeat=k) for v in tab[w]]
    payload.append(ceil((1<<24)*r,D))
    payload.extend(ceil((1<<36)*q**i*r**j,D**(i+j)) for i in range(23) for j in range(12))
    payload.extend(ceil((1<<36)*p**n,D**n) for n in range(6,12))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'short'
        cmd=[os.environ.get('CXX','c++'),'-O3','-std=c++17',
             str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)]
        subprocess.run(cmd,check=True)
        subprocess.run([str(exe)],check=True,text=True,input=' '.join(map(str,payload))+'\n')

if __name__=='__main__':
    paths()
    val=tables()
    close_cycles(val)
    print('One-sided incidence paths and cycles verified, using five.py for cycle lengths 2 through 5.')
