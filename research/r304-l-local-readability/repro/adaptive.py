"""R304-L, section 8.6. Exact-rational checks on adaptive physical orders.
The full cube is used only for independent verification of the identities.
The simulated algorithm visits at most the path and the selected shortlist.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

n=5; k=4; r=3
sites=frozenset(range(n))
bits=list(product((0,1),repeat=n))
a=F(1,5); b=F(1,16); sd=F(2,5)
theta=(a-b)/(1-2*b); gam=b*(1-b)/(a*(1-a))
colors=(0,1,2,0,2)
groups=list(product(range(1,r+1),range(3)))
pairs=[(g,h) for g in groups for h in groups if g<h and g[1]!=h[1]]
def mass(v,p):return prod(p if x else 1-p for x in v)
pi={v:mass(v,a) for v in bits}
X={v:tuple((x-a)/sd for x in v) for v in bits}
sets=[frozenset(i for i,x in enumerate(v) if x) for v in bits]
@cache
def subs(A):return [S for S in sets if S<=A]
def jnext(u):
    if not u:return 0
    if len(u)==1:return 1 if u[0][1] else 2
    if len(u)==2:return 3 if u[1][1] else 3-u[1][0]
    if len(u)==3:return 4 if u[2][1] else min(left(u))
    return None
def left(u):return sites-frozenset(i for i,x in u)
def path(v):
    u=()
    for t in range(k):
        i=jnext(u); assert i in left(u)
        u+=((i,v[i]),)
    return u
P={v:path(v) for v in bits}
def output(u):
    z=sum((2*j+1+4*t)*x for t,(j,x) in enumerate(u))
    return F((7*z*z+3*z+5)%23-11,11)
f={v:output(P[v]) for v in bits}
paths={v:[P[v][:t] for t in range(k)] for v in bits}
members=defaultdict(list)
for v in bits:
    for u in paths[v]+[P[v]]:members[u].append(v)
prob={u:sum(pi[v] for v in ws) for u,ws in members.items()}
def dot(x,y):return sum(xi*yi for xi,yi in zip(x,y))
@cache
def mono(v,S):return prod(X[v][i] for i in S)
def coeff(u,S,Ft):
    assert S<=left(u)
    return sum(pi[v]*Ft[v]*mono(v,S) for v in members[u])/prob[u]
@cache
def c(u,S):return coeff(u,S,f)
def high(u,l,v):
    return sum(c(u,S)*mono(v,S) for S in subs(left(u)) if len(S)>=l)
def energy(u,l):
    return sum(c(u,S)**2 for S in subs(left(u)) if len(S)>=l)
@cache
def q(u,j):
    return sum(pi[v] for v in members[u] if j not in left(P[v]))/prob[u]
def before(v,j):return next((u for u in paths[v] if jnext(u)==j),P[v])
@cache
def H(j,A):
    row={}
    for v in bits:
        u=before(v,j)
        row[v]=c(u,A|{j}) if jnext(u)==j and A<=left(u)-{j} else F(0)
    return row

def check_energy():
    visited=0;estimates=0
    for u,vs in members.items():
        if len(u)==k:continue
        i=jnext(u)
        for l in range(1,n+1):
            Slist=[S for S in subs(left(u)) if i in S and len(S)==l]
            B=sum(c(u,S)**2 for S in Slist)
            exp=sum(prob[u+((i,x),)]*energy(u+((i,x),),l) for x in [0,1])/prob[u]
            assert exp==energy(u,l)-B
            for v in vs:
                t=u+((i,v[i]),)
                assert high(u,l,v)-high(t,l,v)==sum(c(u,S)*mono(v,S) for S in Slist)
                visited+=1
        for j in left(u)-{i}:
            for T in subs(left(u)-{i,j}):
                assert c(u,T|{i,j})==sum(coeff(u,(T-A)|{i},H(j,A)) for A in subs(T))
                estimates+=1
    for d in range(n):
        e=sum(pi[v]*H(j,A)[v]**2 for j in sites for A in subs(sites-{j})
              if len(A)==d for v in bits)
        assert e==energy((),d+1)
    return visited,estimates

def setup(lam,cap):
    chosen={}
    for v in bits:
        short=set();stopped=False
        for u in paths[v]:
            if not stopped:
                grown=short|{j for j in sites if q(u,j)>=lam}
                if len(grown)>cap:stopped=True
                else:short=grown
            chosen[u]=frozenset() if stopped else frozenset(short)
    return chosen

def matrices(v,chosen):
    D={g:[F(0)]*n for g in groups}
    Hm={g:[[F(0)]*n for _ in sites] for g in groups}
    loss=[F(0)]*(r+1)
    for u in paths[v]:
        i=jnext(u)
        for T in subs(left(u)):
            if i not in T or len(T)>r:continue
            l=len(T);g=(l,colors[i])
            if not T<=chosen[u] or len({colors[j] for j in T})<l:
                loss[l]+=c(u,T)**2
                continue
            D[g][i]+=c(u,T)*mono(v,T-{i})
            for j in T-{i}:
                Hm[g][i][j]+=c(u,T)*mono(v,T-{i,j})
    return D,Hm,loss

def check_sample(lam,cap,full):
    chosen=setup(lam,cap)
    data={v:matrices(v,chosen) for v in bits}
    loss=[sum(pi[v]*data[v][2][l] for v in bits) for l in range(1,r+1)]
    T={(l,v):sum(dot(X[v],data[v][0][l,j]) for j in range(3))
       for l in range(1,r+1) for v in bits}
    for l in range(1,r+1):
        assert sum(pi[v]*(high((),l,v)-T[l,v])**2 for v in bits)<=loss[l-1]
        for v in bits:
            for i in sites:
                vf=v[:i]+(1-v[i],)+v[i+1:]
                assert data[v][0][l,colors[i]][i]==data[vf][0][l,colors[i]][i]
    if not full:return loss
    e=F(0);nz=0;unvisited=0;arrows=set()
    for v in bits:
        D,Hm,_=data[v]
        for g in groups:
            for i,j in product(sites,repeat=2):
                if Hm[g][i][j]:
                    assert len(before(v,i))<len(before(v,j))
                    assert j in chosen[before(v,i)]
                    arrows.add((i,j))
                    unvisited+=int(j in left(P[v]))
    assert any((j,i) in arrows for i,j in arrows) and unvisited>0
    for y in bits:
        p=tuple(b+(1-2*b)*x for x in y)
        lhs={gh:F(0) for gh in pairs};rhs=lhs.copy()
        for v in bits:
            pv=prod(m if x else 1-m for x,m in zip(v,p))
            N=tuple((x-m)/sd for x,m in zip(v,p))
            D,Hm,_=data[v]
            score={g:dot(N,D[g]) for g in groups}
            A={g:[sum(N[i]*Hm[g][i][j] for i in sites) for j in sites] for g in groups}
            for g,h in pairs:
                lhs[g,h]+=pv*score[g]*score[h]
                rhs[g,h]+=pv*gam*(dot(A[g],D[h])+dot(A[h],D[g]))
            e+=mass(y,theta)*pv*(f[v]-sum(score.values())/(gam*r))**2
        assert lhs==rhs
        nz+=sum(int(x!=0) for x in lhs.values())
    e0=sum(pi[v]*(f[v]-sum(T[l,v] for l in range(1,r+1))/r)**2 for v in bits)
    e0+=(1-gam)/(gam*r*r)*sum(pi[v]*dot(D,D) for v in bits for D in data[v][0].values())
    assert e==e0 and nz>0
    print('cross checks',len(pairs)*len(bits),'nonzero',nz,'off-path terms',unvisited)
    print('adaptive ideal residual',e,'exact agreement')
    return loss

def main():
    print('conditional rank checks, marked decompositions',*check_energy())
    print('shortlist loss by rank',*[str(x) for x in check_sample(F(1,3),n,True)])
    print('capped loss by rank',*[str(x) for x in check_sample(F(2,5),4,False)])
    print('PASS')
if __name__=='__main__':main()
