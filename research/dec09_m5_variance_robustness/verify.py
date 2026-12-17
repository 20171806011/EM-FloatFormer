#!/usr/bin/env python3
"""Rigorous rational enclosures for the heteroscedastic Gaussian witness."""
from fractions import Fraction as Q
from functools import lru_cache

ONE = (Q(1),Q(1))
TOL = Q(1,10**18)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul(a,b):
    products=[x*y for x in a for y in b]
    return min(products),max(products)


def div(a,b):
    assert 0<b[0]
    return mul(a,(1/b[1],1/b[0]))


def atan_bounds(x, n):
    z = sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n)),Q(0))
    nz = z + (-1)**n*x**(2*n+1)/(2*n+1)
    return min(z,nz),max(z,nz)


pi = sub(mul((Q(16),Q(16)),atan_bounds(Q(1,5),16)),
         mul((Q(4),Q(4)),atan_bounds(Q(1,239),16)))
INV = (Q(398942280401432,10**15),Q(398942280401433,10**15))
assert 2*pi[1]*INV[0]**2<1<2*pi[0]*INV[1]**2


@lru_cache(None)
def cdf(x):
    if x < 0:
        return sub(ONE,cdf(-x))
    term=partial=x
    for j in range(1,200):
        new = -term*x*x*Q(2*j-1,2*j*(2*j+1))
        following=partial+new
        if abs(new)<TOL:
            integral = (min(partial,following),max(partial,following))
            return add((Q(1,2),Q(1,2)),mul(INV,integral))
        term,partial=new,following
    raise AssertionError("integration bound exhausted")


def probability(l,u,mu,sigma):
    return sub(cdf((u-mu)/sigma),cdf((l-mu)/sigma))


def exp_bounds(x):
    if x<0:
        return div(ONE,exp_bounds(-x))
    t=s=Q(1)
    for n in range(1,200):
        t*=x/n
        s+=t
        if n+2>x:
            remainder=(t*x/(n+1))/(1-x/(n+2))
            if remainder<TOL:
                return s,s+remainder
    raise AssertionError("exponential bound exhausted")


def point(x):
    return Q(x),Q(x)


def show(x):
    return "[" + ",".join(str(v) for v in x) + "]"


def million(x):
    k=10**6
    return f"[{int(x[0]*k)},{-int((-x[1]*k)//1)}]/10^6"


def interval_mass(lo,u,mu,s):
    """Certified enclosures, allowing uncertainty in lower cut and source mean."""
    return sub(cdf((u-mu[1])/s),cdf((lo[1]-mu[0])/s))[0], \
           sub(cdf((u-mu[0])/s),cdf((lo[0]-mu[1])/s))[1]


def ratio(y,mean,spread,q):
    a=sub(y,point(q))
    b=sub(y,mean)
    k=sub(mul(mul(a,a),point(Q(1,2))),mul(mul(b,b),point(1/(2*spread**2))))
    el,eh=exp_bounds(k[0])[0],exp_bounds(k[1])[1]
    return mul((el,eh),point(1/spread))


def main():
    q,u,s = Q(2,5),Q(13,4),Q(6,5)
    l=(Q(1964671478,10**10),Q(1964671480,10**10))
    m=(Q(-31490838,10**9),Q(-31490836,10**9))
    total_low=add(probability(l[0],u,0,Q(1)),probability(l[0],u,q,Q(1)))
    total_high=add(probability(l[1],u,0,Q(1)),probability(l[1],u,q,Q(1)))
    assert total_low[0]>1>total_high[1]
    rho=interval_mass(l,u,point(0),Q(1))
    assert interval_mass(l,u,point(m[0]),s)[1]<rho[0]
    assert rho[1]<interval_mass(l,u,point(m[1]),s)[0]
    assert -Q(1,5)*l[0]<m[0]<m[1]<0

    A_l,A_u=ratio(l,m,s,q),ratio(point(u),m,s,q)
    B_l,B_u=ratio(l,point(0),Q(1),q),ratio(point(u),point(0),Q(1),q)
    assert A_l[1]<A_u[0] and B_u[1]<B_l[0]
    D=sub(mul(A_u,B_l),mul(A_l,B_u))
    alpha=div(sub(B_l,B_u),D)
    beta=div(sub(A_u,A_l),D)
    assert min(alpha[0],beta[0])>0
    for y in map(Q,["-2","0","1/2","1","3","7/2","4"]):
        test=add(mul(alpha,ratio(point(y),m,s,q)),
                 mul(beta,ratio(point(y),point(0),Q(1),q)))
        if l[1]<y<u:
            assert test[1]<1
        else:
            assert 1<test[0]

    r_pair=cdf(-q/2)
    l_new,u_new=Q(19547,10**5),Q(3203,1000)
    err_outer=interval_mass(point(l_new),u_new,m,s)
    err_pos=sub(ONE,probability(l_new,u_new,q,Q(1)))
    cap=Q(42152,10**5)
    assert max(r_pair[1],err_outer[1],err_pos[1])<cap<rho[0]
    print(f"l in {show(l)}; m in {show(m)}")
    print(f"full exact minimax risk enclosure {million(rho)}")
    print(f"equal-variance opposing pair risk {million(r_pair)}")
    print(f"unequal-variance pair feasible cut errors {million(err_outer)} and {million(err_pos)}")
    print("all pairs pass 0.42152, all-three fail; two exact implicit roots and seven mixture sign checks")
    print("scope: rationally certified synthetic Gaussian integrals, no recordings or host.")


if __name__=="__main__":
    main()
