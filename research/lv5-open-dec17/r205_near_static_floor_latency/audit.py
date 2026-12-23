from fractions import Fraction as F
from random import Random
import json

def lin(a,b):
    n=len(a);e=[list(r)+[v] for r,v in zip(a,b)]
    for i in range(n):
        j=next(j for j in range(i,n) if e[j][i]);e[i],e[j]=e[j],e[i]
        d=e[i][i];e[i]=[v/d for v in e[i]]
        for j in range(n):
            if j!=i:
                d=e[j][i];e[j]=[v-d*z for v,z in zip(e[j],e[i])]
    return [r[-1] for r in e]
def stationary(P):
    n=len(P)
    M=[[F(i==j)-P[j][i] for j in range(n)] for i in range(n)]
    M[-1]=[F(1)]*n
    return lin(M,[0]*(n-1)+[1])
def dot(v,u):return sum(a*b for a,b in zip(v,u))
def compose(P, pi):return [sum(pi[i]*P[i][j] for i in range(len(pi))) for j in range(len(pi))]
def endpoint(n,eta):
    A=[[F(0)]*n for i in range(n)]
    for i in range(n):
        if i+1<n:A[i][i+1]=eta if i==0 else F(1)
        A[i][i]=1-sum(A[i])
    B=[list(reversed(row)) for row in reversed(A)]
    g=[F(1,2) if 2*i==n-1 else F(2*i>n-1) for i in range(n)]
    return A,B,g
def evaluate(A,B,g,p=F(1,4)):
    n=len(A);R=(1-p)/p;J=R**(2*(n-1))
    P=[[x*(1-p)+y*p for x,y in zip(r,s)] for r,s in zip(A,B)]
    Q=[[x*p+y*(1-p) for x,y in zip(r,s)] for r,s in zip(A,B)]
    v,u=stationary(P),stationary(Q)
    a,b=dot(u,g),dot(v,[1-x for x in g])
    ratios=[x/y for x,y in zip(v,u)];m,M=min(ratios),max(ratios)
    assert M<=J*m
    Fm=dot(u, [g[i]*sum(Q[i][j]*(1-g[j]) for j in range(n)) for i in range(n)])
    Fp=dot(v, [g[i]*sum(P[i][j]*(1-g[j]) for j in range(n)) for i in range(n)])
    assert Fp==dot(v, [(1-g[i])*sum(P[i][j]*g[j] for j in range(n)) for i in range(n)])
    G=J*a*b-(1-a)*(1-b)
    assert G>=0 and (M-R**2*m)*Fm<=M*a-(1-b)+R**2*(b-m*(1-a))
    assert Fp/m<=R*J*Fm
    stay=[[P[i][j]*(1-g[j]) for j in range(n)] for i in range(n)]
    start=[u[i]*(1-g[i]) for i in range(n)]
    h=lin([[F(i==j)-stay[i][j] for j in range(n)] for i in range(n)],[1]*n)
    delay=dot(start,h)
    v2=start
    for t in range(12):
        assert sum(v2)>=1-a-t*R*J*Fm
        v2=compose(stay,v2)
    if Fm: assert delay>=(1-a)**2/(2*R*J*Fm)
    e=(a+b)/2
    floor=1/(1+R**(n-1))
    return dict(steady=e,delta=e-floor,flow=Fm,delay=delay,product=(e-floor)*delay)
def main():
    out={}
    for n in (3,4):
        aa=[]
        for eta in map(F,['1','1/4','1/16','1/64']):
            row=evaluate(*endpoint(n,eta))
            aa.append(row)
        assert all(x['delta']>y['delta']>0 and x['delay']<y['delay'] for x,y in zip(aa,aa[1:]))
        out[n]=aa
    s2=evaluate(*endpoint(2,F(1)))
    assert s2['delta']==0 and s2['delay']==1
    rng=Random(103)
    for n in (3,4):
        for j in range(10):
            def make():
                mat=[[rng.randrange(1,9) for i in range(n)] for k in range(n)]
                return [[F(x,sum(row)) for x in row] for row in mat]
            evaluate(make(),make(),[F(rng.randrange(1,7),7) for _ in range(n)])
    return dict(sticky_comparators=out,newest_vote_two_states=s2,dense_randomized_regressions=20)
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
