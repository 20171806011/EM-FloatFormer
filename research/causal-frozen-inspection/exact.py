"""Exact finite checks: installed stochastic postprocessing, shell witnesses, and bad cells."""
from fractions import Fraction as F
from itertools import product
import json
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("failed invariant")


def dot(x,y):
    check(len(x)==len(y))
    return sum(a*b for a,b in zip(x,y))


def norm(v):
    return tuple(F(a,sum(v)) for a in v)


def projection(raw,post):
    # P(i,x) is joint; conditional S(y|i) is installed and immutable.
    q=[norm(r) for r in raw]
    mass=norm([sum(r) for r in raw])
    S=[norm(r) for r in post]
    X=range(len(q[0]))
    records=range(len(raw))
    names=range(len(post[0]))
    M=[norm([sum(mass[i]*S[i][y]*q[i][x] for i in records) for x in X]) for y in names]
    E=[(i,y) for i,y in product(records,names) if S[i][y]]
    w=[mass[i]*S[i][y] for i,y in E]
    d=[[q[i][x]-M[y][x] for x in X] for i,y in E]
    ip=lambda a,b:sum(z*t*s for z,t,s in zip(w,a,b))
    check(sum(w)==1 and min(w)>0)
    tv=[sum(max(z,0) for z in col) for col in d]
    # Weighted Gram-Schmidt: normalize only the squared lengths to avoid square roots.
    basis=[]
    for x in X:
        v=[col[x] for col in d]
        for b,nb in basis:
            coef=ip(v,b)/nb
            v=[a-coef*c for a,c in zip(v,b)]
        if any(v):basis.append((v,ip(v,v)))
    rank=len(basis)
    leverage=[sum(b[i]**2/nb for b,nb in basis) for i in range(len(E))]
    check(dot(w,leverage)==rank)
    best=F()
    audit={tuple(int(x>0) for x in t) for t in d}
    for u in product(range(2),repeat=len(X)):
        P=[dot(q[i],u) for i,y in E]
        Q=[dot(M[y],u) for i,y in E]
        psi=lambda t:sum(z*(max(p,t)-max(m,t)) for z,p,m in zip(w,P,Q))
        knots=sorted(set(P+Q+[0,1]))
        area=sum((b-a)*psi((a+b)/2) for a,b in zip(knots,knots[1:]))
        vec=[a-b for a,b in zip(P,Q)]
        check(ip(Q,vec)==0 and ip(vec,vec)==2*area)
        if u in audit:best=max(best,max(map(psi,knots)))
        check(all(v*v<=c*ip(vec,vec) for v,c in zip(vec,leverage)))
    check(ip(tv,tv)<=2*rank*best and dot(w,tv)**2<=ip(tv,tv))
    return dict(edges=len(E),directions=len(audit),rank=rank,mean_TV=str(dot(w,tv)),mean_TV2=str(ip(tv,tv)),
                max_TV=str(max(tv)),event_best=str(best),upper=str(2*rank*best))


def grid(K):
    # Integer arithmetic. Coordinates X,Y use denominator Q, t and offsets Q².
    N=K**4
    Q=2*N
    B=Q*Q
    H=B//(K*K)
    P=128*B
    U=16*B
    high=(8*B,8*B,U,0,8*B)
    def posterior(X,Y,t):
        a,b=16*(Q+X)*Q,16*(Q+Y)*Q
        m=(96*B-a-b)//2
        z=X*X+Y*Y+t
        return (a,b,m+z,m-z,32*B)
    def tangent(c):
        x,y,s=c
        return (8*B+4*x*Q,8*B+4*y*Q,0,U,8*B-2*Q*(x+y)-x*x-y*y+s)
    def block(j):
        return (4*j+2,1) if 2*j+1<N else (4*j+1,0)
    def loss(c,X,Y):
        x,y,s=c
        return (x-X)**2+(y-Y)**2-s
    def val(p,u):
        z=dot(p,u)-P*U//2
        check(z%U==0)
        return z//U # = B times the score in normalized units
    groups=(N+1)//2
    centers=tuple(block(i) for i in range(groups))
    blocks=tuple((x,y,t+s) for (x,t),(y,s) in product(centers,repeat=2))
    vec={c:tangent(c) for c in blocks}
    check(all(min(z)>=0 and max(z)<=U for z in vec.values()))
    total=[0]*5
    direct=0
    # Impose the full dyadic parity witness including odd-N singleton edges.
    evens=tuple(range(0,N,2))
    check(len(evens)**2==len(blocks))
    # Every 1D block is nonnegative at every grid input, equality on its own group.
    for i, (m,r) in product(range(N),centers):
        check((m-2*i-1)**2>=r)
    for i,j in product(range(N),repeat=2):
        X,Y=2*i+1,2*j+1
        assigned=blocks[(i//2)*groups+j//2]
        check(loss(assigned,X,Y)==0)
        p0=posterior(X,Y,0)
        for t in [-H,H]:
            p=posterior(X,Y,t)
            check(min(p)>=P//16 and sum(p)==P)
            check(sum(max(a-b,0) for a,b in zip(p,p0))==H)
            total=[a+b for a,b in zip(total,p)]
        check(all(a+b==2*z for a,b,z in zip(posterior(X,Y,-H),posterior(X,Y,H),p0)))
        # Full all-option check on the small grid. Larger grid: assigned option
        # at each site plus two prescribed corner blocks.
        options=blocks if K==2 else (assigned,blocks[0],blocks[-1])
        winners=[]
        for t in [-H,0,H]:
            p=posterior(X,Y,t)
            a=val(p,high)
            check(a==X*X+Y*Y+t)
            best=a
            for c in options:
                z=val(p,vec[c])
                direct+=1
                check(z-a==-2*(loss(c,X,Y)+t))
                best=max(best,z)
            winners.append(best)
        check(winners[0]+winners[2]-2*winners[1]==2*H)
    check(sum(total)==2*N*N*P and min(total)>0)
    # Distinct central anchors, no shift. Check a d-menu at each scale.
    thin=[]
    C=tuple(((2*x+1)*(N//K),(2*y+1)*(N//K),0) for x,y in product(range(K),repeat=2))
    for size in sorted(set([1,2,K,len(C)])):
        cost=0
        for i,j in product(range(N),repeat=2):
            X,Y=2*i+1,2*j+1
            r=min(loss(c,X,Y) for c in C[:size])
            cell=i//(N//K)*K+j//(N//K)
            if cell<size:check(2*r<=H)
            cost+=max(0,H-r)
        ratio=F(cost,N*N*H)
        check(ratio>=F(size,2*K*K))
        thin.append(dict(d=size+1,fraction=str(ratio)))
    return dict(K=K,N=N,names=N*N,posterior_vectors=2*N*N,physical_prior=[str(x) for x in norm(total)],
                tested_action_cells=direct,required_full=1+len(blocks),delta_infty=str(F(H,P)),
                examples=thin)


def noisy():
    # Binary fresh target and one binary receipt, identical for both installed front ends.
    tested=0
    for n in [4,7]:
        for a,b in product(range(n+1),repeat=2):
            u=[F(a,n),F(b,n)]
            channel=lambda x,t,y:F(1,2)+(1 if t==y else -1)*u[x]/4
            for i in range(1,n):
                p=(F(i,n),1-F(i,n))
                for y in range(2):
                    joint=[sum(p[x]*channel(x,t,y)/2 for x in range(2)) for t in range(2)]
                    check(sum(joint)==F(1,2) and min(joint)>0)
                    check(2*max(joint)==2*joint[y]==F(1,2)+dot(p,u)/4)
                    tested+=1
    return tested



def irregular():
    # K=4, denominator Q. Two high planes, translated copies of a low subgrid
    # with a missing 8x8 patch of labels. Shift g(x)=3*|x-1/4| is common.
    N=256
    Q=2*N
    H=Q*Q//16
    hole=range(60,68)
    def center(i):return 4*i+2
    def near(i,j):
        a,b=i//2,j//2
        if a not in hole or b not in hole:return [(a,b)]
        return [(a,59),(a,68),(59,b),(68,b)]
    def labels(a,b):
        x,y=F(center(a),Q),F(center(b),Q)
        return [F(1,2)+x/4,F(1,2)+y/4,0,1,F(1,2)-(2*(x+y)+x*x+y*y)/16]
    def shifted(l,k):
        return [l[0]+k*F(3,16),l[1],l[2],l[3],l[4]-k*F(15,128)]
    checked=0
    for i,j in product(range(N//2),repeat=2):
        if i in hole and j in hole:continue
        for k in (-1,1):
            s=shifted(labels(i,j),k)
            check(min(s)>=0 and max(s)<=1)
            checked+=1
    for k in (-1,1):
        s=shifted([F(1,2),F(1,2),1,0,F(1,2)],k)
        check(min(s)>=0 and max(s)<=1)
        checked+=1
    D={}
    high={}
    win={}
    for i,j in product(range(N),repeat=2):
        x,y=2*i+1,2*j+1
        # In the missing rectangle the nearest retained center is on one of its four sides.
        cost,(a,b)=min(((center(a)-x)**2+(center(b)-y)**2,(a,b)) for a,b in near(i,j))
        check(cost<H and not (a in hole and b in hole))
        k=1 if x>Q//4 else -1
        high[i,j]=x*x+y*y+3*abs(x-Q//4)*Q
        D[i,j]=cost
        win[i,j]=a,b,k
    E=max(F(4),F(sum(D.values()),N*N))
    check(256*E<H)
    m=isqrt(int(E/4))
    if 4*m*m<E:m+=1
    step2=(2*m)**2
    check(m>=1 and E<=step2<=4*E)
    hx=hy=curved=regular=bad_edge=0
    bad=sum(v>32*E for v in D.values())
    groups={}
    for i,j in product(range(m,N-m),repeat=2):
        dx=high[i+m,j]+high[i-m,j]-2*high[i,j]
        dy=high[i,j+m]+high[i,j-m]-2*high[i,j]
        check(dx>=0 and dy>=0)
        hx+=dx
        hy+=dy
        if dx+dy>576*step2:curved+=1;continue
        if max(D[i,j],D[i+m,j],D[i-m,j],D[i,j+m],D[i,j-m])>32*E:
            bad_edge+=1
            continue
        regular+=1
        a,b,k=win[i,j]
        groups.setdefault((a,b,k),[]).append((i,j))
        # Difference of chosen high and low branches at arbitrary neighboring location:
        # 2*distance² + 3*(|x-1/4| − k(x-1/4)) evaluated at high-envelope level.
        for u,v in [(i,j),(i+m,j),(i-m,j),(i,j+m),(i,j-m)]:
            x,y=2*u+1,2*v+1
            diff=2*((center(a)-x)**2+(center(b)-y)**2)+3*Q*(abs(x-Q//4)-k*(x-Q//4))
            check(diff<=770*step2)
        check(max(abs(4*(2*i+1-center(a))),abs(4*(2*j+1-center(b))))<=834*2*m)
    check(max(hx,hy)<=36*step2*N*N)
    check(0<bad*32<=N*N and bad_edge<=5*bad and 0<curved*8<=N*N and 4*regular>=N*N)
    for points in groups.values():
        for coord in zip(*points):check(max(coord)-min(coord)<=1200*m)
    return dict(cells=N*N,width=checked,defective=bad,bad_plus_neighbors=bad_edge,
                high_curvature=curved,regular=regular,groups=len(groups),stride=m,
                normalized_e=str(E/(Q*Q)),actual_fraction=str(1-F(sum(D.values()),H*N*N)))


def main():
    data=dict(
        lens=[
            projection([[8,1,3],[3,8,1],[2,3,1],[4,3,9]],[[1,0],[1,1],[1,2],[0,1]]),
            projection([[3,1],[1,3],[1900,1900]],[[1,0],[1,0],[0,1]]),
            projection([[3,1],[1,3]],[[1,0],[0,1]])],
        grids=[grid(K) for K in (2,3)],physical=noisy(),irregular=irregular())
    print(json.dumps(data,sort_keys=True,indent=2))


if __name__=="__main__":main()

