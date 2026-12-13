"""Exact pilot exchange checks; Python standard library only.  No Monte Carlo."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json

def check(c,*info):
    if not c: raise AssertionError(info)

def e(t):
    t=F(t)
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def plus(u,v):
    return u[0]+v[0],u[1]+v[1]

def minus(u,v):
    return u[0]-v[0],u[1]-v[1]

def mult(a,u):
    return a*u[0],a*u[1]

def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]

def sq(u):
    return dot(u,u)

def rot90(u):
    return -u[1],u[0]

def image(x,tau,d):
    return plus(mult(d[0],x),mult(tau*d[1],rot90(x)))

def geometry():
    # x=Q^T e_1; z is a concrete pilot sequence, also used to choose inputs
    pts=[e(t) for t in (0,1,-1,F(1,2),F(-1,4),3,F(7,6))]
    ys=[(F(1),F(-1)), (F(3,5),F(2,3)),(F(-3),F(4,3)),(F(0),F(0))]
    n=0
    seen=set()
    for x,xp,tau,first in product(pts,pts,(-1,1),(0,3)):
        if x==xp:continue
        d2=sq(minus(x,xp))
        for y0,y1 in product(ys,repeat=2):
            yseq=[y0,y1,minus(y0,y1)]
            p=q=h=score=F(0); choice=first;tr=[]
            for y in yseq:
                d=pts[choice];tr.append(choice)
                a,b=image(x,tau,d),image(xp,tau,d)
                check(sq(a)==sq(b)==1 and sq(minus(a,b))==d2)
                p+=sq(minus(y,a))/2
                q+=sq(minus(y,b))/2
                h+=sq(minus(y,mult(F(1,2),plus(a,b))))/2
                score+=d2/2+dot(minus(y,a),minus(a,b))
                choice=(choice+2+int(dot(d,y)>0)+int(y[0]<y[1]))%len(pts)
            check((p+q)/2==h+len(yseq)*d2/8)
            check(q-p==score)
            n+=1;seen.add(tuple(tr))
    # A bad substitution: with different determinants the squared gap can depend on the input.
    x=pts[0]
    c=[sq(minus(image(x,1,d),image(x,-1,d))) for d in pts[:2]]
    check(c==[0,4])
    g=0
    for m in range(1,20):
        for x,tau in product(pts,(-1,1)):
            for guessed in (-1,1):
                # Mean and covariance of the 2-ray combine-and-correct statistic.
                mu=(0,0);cov=[[0]*2 for _ in range(2)]
                for i in range(m):
                    apply=(lambda v: v) if i%2==0 else (lambda v: mult(-guessed,rot90(v)))
                    mu=plus(mu,apply(image(x,tau,pts[i%2])))
                    for base in pts[:2]:
                        b=apply(base)
                        for u,v in product(range(2),repeat=2):
                            cov[u][v]+=b[u]*b[v]
                check(cov==[[m,0],[0,m]])
                check(mu==mult(m if tau==guessed else m%2,x))
                g+=1
    return dict(adaptive_paths=n,distinct_designs=len(seen),correlation_combinations=g,
                opposite_determinant_gap_sq=list(map(int,c)))

def regression():
    # Synthetic rational observations cover the angle geometry exactly through
    # half-angle parameters. Check local inequalities, not just fitted values.
    pts=[e(x) for x in (F(1,3),F(-1,2),1,0,F(4,3))]
    bs=[e(x) for x in (F(1,7),F(2,15),F(1,19))]
    def excess(m,p,k,c,u):
        return (m-p)**2+1-c*c+sq(minus(k,mult(c,u)))
    n=0
    for x,y,d,b,k in product(pts,pts,pts,bs,[(F(-3,4),F(2,3)),(F(0),F(0)),(F(3),F(1,2))]):
        p,s=F(1,8),F(1,5)
        c1=dot(d,b);c2=d[0]*b[0]-d[1]*b[1]
        def layers(u):
            return (excess(s,p,k,c1,u)+excess(-s,p,k,c2,u))/2
        base=s*s+b[1]**2
        v=mult(d[0],k)
        rhs=base+p*p+d[1]**2*sq(k)+sq(minus(v,mult(b[0],x)))
        check(layers(x)==rhs)
        check((layers(x)+layers(y))/2>=base+b[0]**2*sq(minus(x,y))/4)
        check((excess(s,p,k,c1,x)+excess(-s,p,k,c2,y))/2>=base)
        check((excess(s,p,k,c1,x)+excess(s,p,k,c1,y))/2>=sq(minus(x,y))/4)
        check((layers(x)+layers(mult(-1,x)))/2==1+s*s+p*p+sq(k))
        n+=1
    return n


def at(x):
    # Alternating series for arctan x; 0<x<=1.
    y=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(12))
    return y,y+x**25/25

def constants():
    # Machin identity for pi, and log 2=2 atanh(1/3).
    l,r=at(F(1,5));u,v=at(F(1,239))
    a,b=16*l-4*v,16*r-4*u
    x=F(1,3)
    c=2*sum(x**(2*i+1)/(2*i+1) for i in range(18))
    d=c+2*x**37/(37*(1-x*x))
    check(F(314159,100000)<a<b<F(314160,100000) and F(69314,100000)<c<d<F(69315,100000))
    return a,b,c,d

def floor_sqrt(x):
    return isqrt(x.numerator//x.denominator)
def ceil_sqrt(x):
    k=floor_sqrt(x)
    return k+int(k*k<x)
def bounds(x,y):
    check(0<x<y)
    return [(1000*x)//1,-((-1000*y)//1)]

def asymptotic(V):
    # Certified bounds for the (finite!) experiments m=j^3,L=M*m,M=2^j.
    # V=2 full, V=4 fixed-line only. Example epsilon=1/100.
    pl,ph,ll,lh=constants()
    rows=[]
    for a in (5,6,8,10,12,14):
        j=1<<a
        m=j**3; M=1<<j; n=M//V; L=M*m
        check(n*V==M and V*(n+1)>M)
        T=j*ll;jup=j*lh
        Aminus=(j-4*a)*ll; Dsq=16*Aminus/m
        check(0<Dsq<1 and m>=128*jup)
        # Use y=sqrt(m*x)/2.  If y<=1/j then overlap >=1-1/j.
        xlow=Dsq/(4*n*n)
        small=(1-F(1,j))*xlow*(1-xlow/6)**2
        # Otherwise, 2 Phi(-y) >= exp(-y^2/2)/(16*(1+y)).
        # y^2/2<=2*(j-4*a)log(2).  Also used for cross-row conflicts.
        Ov=F(j**8,16*(1+2*ceil_sqrt(j))*M**2)
        far=Ov/(m*j*j)
        cross=Ov/100
        lo=min(small,far,cross)
        Aplus=(j+2*a)*lh; hsq=4*Aplus/m
        K=floor_sqrt(ph**2*m/(4*(j+2*a)*ll))
        def safe(k):
            arg=pl/k
            return (arg-arg**3/6)**2*(1-ph/(2*n))**2>=hsq
        while K>=2 and not safe(K): K-=1
        check(K>=4 and safe(K))
        # On a correct input axis choice, the normalized squared error is
        # bounded by the ordinary cell error plus Gaussian aliasing loss.
        # det error probability <=2exp(-m/32)<=2/M^4 in two-axis case.
        tail=F(1,M**2*j**4)
        eta=ph/(K*n)
        U=eta**2*(1+tail)+8*(hsq+F(2,m))*tail
        if V==2:U+=F(8,M**4)
        upper=(1+F(1,j))*U+(1+j)*(ph/(L//4))**2
        rr=bounds(lo*m*M**2/jup,upper*m*M**2/T)
        rows.append(dict(log2M=j,pilots=m,periods=K,
                         normalized_milli=rr,tightest_lower=('short' if lo==small else 'other')))
    return rows

def budgets():
    # Recheck small-count partitions and floor/cap effects. Here replace
    # 1+ln(M) by log brackets from the exact log2 series via 2-adic intervals.
    # The non-power-of-two cases use both endpoints of a safe interval.
    _,ph,ll,lh=constants()
    count=0; branch=[0,0,0]
    for M in list(range(1,49))+[63,64,65,100,512,1024]:
        i=M.bit_length()-1
        for lam in (1+i*ll,1+(i+1)*lh):
            for m in [0,1,2,5,25,98,1024,20001]:
                Fm=min(F(1),lam/(m+1))
                if M<16:
                    branch[0]+=1
                    val=F(4) if m<2 else min(F(4),F(8,m//2)+F(8,m-m//2))
                    check(val<=10240*Fm/M**2)
                else:
                    n=M//4
                    check(4*n<=M<=5*n and n>=4)
                    K=max(1,floor_sqrt((m+1)/(5*lam)))
                    check(F(1,K*K)<=20*Fm)
                    a=ph/(K*n)
                    check(a**2*(M*K)**2<250)
                    if K==1:
                        branch[1]+=1;val=a*a
                    else:
                        branch[2]+=1
                        check(m>=4*K*K*lam and 2*(a+F(1,K))<F(4,K))
                        val=2*a*a+8*(F(1,K*K)+F(2,m))/M**2
                    check(val<=10240*Fm/M**2)
                for L in [1,2,3,4,7,8,31,77,130,1777]:
                    B=max(F(1,L**2),Fm/M**2)
                    if L<4:
                        check(2<=16384*F(3,4)*B)
                    else:
                        b=ph/(L//4)
                        check(F(5,4)*val+5*b**2<=16384*B)
                    count+=1
    return dict(tested=count,small_M=branch[0],plain_grid=branch[1],modular=branch[2])

def finite_obstructions():
    # Cross-check the arbitrary-group and randomized-last-label steps
    # by enumeration at tiny sizes, with exact rational squared losses.
    colorings=0; kernels=0
    for M in (1,2,3,4,5):
        for f in product(range(M),repeat=M+1):
            d=min(j-i for j in range(M+1) for i in range(j) if f[i]==f[j])
            check(1<=d<=M)
            colorings+=1
    # L=2; each of three source angles in a short quadrant can choose
    # a mixture over two labels. For each feasible test use actual vector
    # estimates, and an arbitrary bias term. The score dominates projected loss.
    U=[e(z) for z in (0,F(1,4),F(1,2))]
    grid=U+[(F(0),F(0)),(F(1,3),F(5,6)),(F(-1,2),F(3,4))]
    for a,b in product(grid,repeat=2):
        tab=[(sq(minus(a,u)),sq(minus(b,u))) for u in U]
        best=[int(rr[1]<rr[0]) for rr in tab]
        i,j=next((i,j) for j in range(3) for i in range(j) if best[i]==best[j])
        lower=sq(minus(U[i],U[j]))/4
        for weights in product(range(5),repeat=3):
            peak=max((w*r[0]+(4-w)*r[1])/4 for w,r in zip(weights,tab))
            check(peak>=lower)
            kernels+=1
    return dict(colorings=colorings,randomized_terminal_tables=kernels)

if __name__=="__main__":
    print(json.dumps(dict(geometry=geometry(),regression=regression(),
        budget=budgets(),finite=finite_obstructions(),
        high_pilot=dict(full_axes=asymptotic(2),one_axis=asymptotic(4))),
        ensure_ascii=True,sort_keys=True,indent=2))
