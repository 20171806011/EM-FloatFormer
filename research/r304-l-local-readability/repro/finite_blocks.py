"""Explicit finite inner-block witnesses for Sections 9 and 10. Python >=3.10.

All signs and feasibility checks use exact integers or Fractions. The log
routine brackets ln on positive integers, with an absolute error propagated
through the count of factorials. Rounding is deterministic, ties upward.
No random codebook of exponential size is generated or stored.
"""
from fractions import Fraction as F
from math import comb,isqrt
from collections import Counter
from certify import a,b

S=10**12
def ceildiv(x,y):return -(-x//y)
def near(x):return (2*x.numerator+x.denominator)//(2*x.denominator)
def log_unit(u,v):
    # 1 <= u/v <= 2, z=(u-v)/(u+v) <= 1/3. All brackets scaled by S.
    assert v<=u<=2*v
    lo=(u-v)*S//(u+v)
    hi=ceildiv((u-v)*S,(u+v))
    x,y=lo,hi
    l,h=0,1
    # Geometric upper bound after 20 terms is below 1/S.
    assert 2*S*9 < 8*41*3**41
    for j in range(1,41,2):
        l+=2*x//j;h+=ceildiv(2*y,j)
        x=x*lo*lo//(S*S);y=ceildiv(y*hi*hi,S*S)
    return l,h
L2,H2=log_unit(2,1)
def log_int(u):
    assert u>=1
    k=u.bit_length()-1
    l,h=log_unit(u,1<<k)
    return k*L2+l,k*H2+h

def symmetric(v,w,step=1,parity=0):
    c=step*near((v-parity)/step)+parity
    return range(c-step*w,c+step*w+1,step)
def logfac(m):
    low=[0];high=[0]
    for j in range(1,m+1):
        x,y=log_int(j)
        low.append(low[-1]+x);high.append(high[-1]+y)
    return low,high

def rounded_targets(V,step=1,residues=None):
    # Round the sum down, then adjust the nearest individual entries.
    if residues is None:residues=[0]*len(V)
    U=[step*((v-r)//step)+r for v,r in zip(V,residues)]
    z=(sum(V)-sum(U))//step
    for i in sorted(range(len(V)),key=lambda i:U[i]-V[i])[:z]:U[i]+=step
    assert sum(U)<=sum(V)<sum(U)+step
    return U

def witness(m,eps,slope=F(3,4),sizes=None):
    # These are rational planning values; only the final exact weights matter.
    P=a.l+eps; Q=b.l
    r=near(2*m*(P-Q)/(1-2*Q));l=m-r
    wx=max(1,isqrt(m)//7);wz=max(1,isqrt(m)//10);wt=max(1,isqrt(m)//15)
    if sizes is not None:wx,wz,wt=sizes
    X=list(symmetric(l*Q,wx))
    mean=F(sum(X),len(X))
    U=rounded_targets([m*P-mean+slope*(j-mean) for j in X])
    Z=iter(rounded_targets([m*Q-mean]*len(X)**2,2,[(u+v)%2 for u in U for v in U]))
    byweight=Counter()
    for j,u in zip(X,U):byweight[j+u]+=comb(l,j)*comb(r,u)
    risk={i:F(k,comb(m,i)) for i,k in byweight.items()}
    pmax=max(risk.values());pbar=sum(risk[j+u] for j,u in zip(X,U))/len(X)
    # Given the true mask and pair, each other label hits either side
    # with probability <= delta_j + delta_h. They are conditionally iid.
    # Use -ln(1-x) <= x/(1-x) and average the conditional log loss.
    assert 2*pmax<1
    M=((1-2*pmax)/(2*pbar)).__floor__()+1
    price=2*(M-1)*pbar/(1-2*pmax)
    assert price<=1
    low,high=logfac(m)
    def logmulti(n,v):
        assert sum(v)==n and min(v)>=0
        return low[n]-sum(high[t] for t in v)
    ha=hi=sa=si=0
    for j,u in zip(X,U):
        for h,v in zip(X,U):
            for t in symmetric(F(j*h,l),wt):
                hi+=logmulti(l,(l-j-h+t,h-t,j-t,t));si+=j+h-2*t
            center=next(Z)
            for z in range(center-2*wz,center+2*wz+1,2):
                assert (u+v-z)%2==0
                t=(u+v-z)//2
                ha+=logmulti(r,(r-u-v+t,v-t,u-t,t));sa+=z
    na=len(X)**2*(2*wz+1);ni=len(X)**2*(2*wt+1)
    types=na*(2*wt+1)
    H_lb=log_int(M)[0]+log_int(types)[0]+F(ha,na)+F(hi,ni)-S*price
    D0=F(sum(X)+sum(U),m*len(X))
    D1=(F(sa,na)+F(si,ni))/m
    Dm=(F(sa,na)+F(sum(X),len(X)))/m
    margin=H_lb-m*H2
    ok=D0<a.l+eps and Dm<b.l and margin>0
    print('m',m,'eps',eps,'active',r,'log2 labels (floor)',M.bit_length()-1,
          'sizes',len(X),2*wz+1,2*wt+1,
          'H-m ln2 lower (micro-nats, floor)',margin//10**6,
          'D0',D0,'D1',D1,'Dm',Dm,'feasible',ok)
    return ok

if __name__=='__main__':
    cases=[(500,F(1,100),None),(1100,F(1,200),None),
           (4600,F(1,1000),(13,7,5)),(9600,F(1,2000),(19,10,8)),
           (20600,F(1,4000),(27,14,11))]
    ok=[witness(m,e,sizes=v) for m,e,v in cases]
    assert all(ok)
    print('PASS')
