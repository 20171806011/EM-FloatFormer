"""Optional witness search. Not part of the certificate checker."""
import numpy as np
from functools import lru_cache
from itertools import product
from scipy.optimize import linprog

a=.172407137776602423
b=.062379273338242872
theta=(a-b)/(1-2*b)
target=2*b*(1-a)

def join(u,v,mat=False):
    i=j=0
    r=u[0][1];s=v[0][1]
    S=[]
    while i<len(u) and j<len(v):
        mass=min(r,s)
        if mass>1e-14:
            for p,l,h in [(1-theta,1-b,b),(theta,b,1-b)]:
                z=(u[i][0]*l+v[j][0]*h,mass*p)
                if mat:z+=(l*u[i][2]+h*v[j][2],)
                S.append(z)
        r-=mass;s-=mass
        if r<1e-14:
            i+=1
            if i<len(u): r=u[i][1]
        if s<1e-14:
            j+=1
            if j<len(v): s=v[j][1]
    S.sort(key=lambda z:-z[0])
    return S

def separate(w):
    eye=np.eye(len(w))
    S=[[(x,1,eye[i])] for i,x in enumerate(w)]
    while len(S)>1:
        S=[join(u,v,True) for u,v in zip(S[::2],S[1::2])]
    r=a;grad=np.zeros(len(w))
    for x,p,g in S[0]:
        l=min(r,p);grad+=l*g;r-=l
        if r<=0:break
    return grad

def find_dual(s,limit=400):
    n=len(s)
    f=np.array(list(map(int,s)))
    k=n.bit_length()-1
    pi=np.array([a**i.bit_count()*(1-a)**(k-i.bit_count()) for i in range(n)])
    q=f@pi
    x=f.astype(float);ub=1;coef=[];rhs=[]
    for it in range(limit):
        g=separate(x)
        val=a+q-2*(g@x-b*pi@(x-f))
        if val>target+1e-8:
            return val,x,it
        coef.append(list(g-b*pi)+[-1]);rhs.append(-b*q)
        res=linprog([0]*n+[1],A_ub=coef,b_ub=rhs,bounds=[(float(y),1) for y in f]+[(0,1)])
        if not res.success or a+q-2*res.fun < target+1e-8:
            return None
        x=res.x[:-1]
    return None

def misses(k,rigid=False):
    @lru_cache(None)
    def rec(x):
        if len(x)==1:return [(int(x),1.)]
        i=len(x)//2
        return join(rec(x[:i]),rec(x[i:]))
    pi=np.array([a**i.bit_count()*(1-a)**(k-i.bit_count()) for i in range(1<<k)])
    for i in range(1<<(1<<k)):
        s=format(i,'0{}b'.format(1<<k))
        q=sum(p for j,p in zip(s,pi) if j=='1')
        if rigid:
            if abs(q-a)>1e-10:continue
        elif q>=a-1e-10 or q<a-2*b*(1-a):continue
        r=a;z=0
        for v,p in rec(s):
            l=min(p,r);z+=v*l;r-=l
            if r<=1e-12:break
        if a+q-2*z<(target-1e-8 if rigid else target+1e-8):yield s

if __name__=='__main__':
    import json
    for rigid in [False,True]:
        W={}
        for s in misses(4,rigid):
            sol=find_dual(s)
            assert sol is not None
            W[s]=[round(x*10**8) for x in sol[1]]
        assert len(W)==38
        file='records/depth4-rigidity.json' if rigid else 'records/depth4-witness.json'
        with open(file,'w') as f:json.dump(W,f,indent=2)
        print('search',file,len(W))
