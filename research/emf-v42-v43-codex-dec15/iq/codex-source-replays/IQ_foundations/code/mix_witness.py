#!/usr/bin/env python3
"""Independent synthetic mixture counterexample and budget theorem arithmetic.
No V43 tensors. Only synthetic arithmetic is included.
Exact rational tanh values, normal rounding, and outward-rounded normal CDF.
"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import comb,isqrt
import json
from iq_bound import S,up,CL,CH,uppermul,phi
KAPPA=F(13,100)
def roundup(x):
    return -((-x.numerator)//x.denominator)
def pow2(k):
    return F(2)**k

def quant(a,p):
    """Nearest-even binary precision p incl hidden bit. All nonzeros normal."""
    if not a:return a
    e=abs(a).numerator.bit_length()-a.denominator.bit_length()
    if abs(a)<pow2(e):e-=1
    assert -126<=e<=126
    step=pow2(e-p+1)
    return round(a/step)*step
def rounded(xs,p):
    return tuple(quant(x,p)for x in xs)
def normal(x):
    """Bounds for Phi(rational x) in units of 10^-36, 0<=x<=3."""
    assert 0<=x<=3
    n=x.numerator;d=x.denominator
    lo=n*S//d;hi=up(n*S,d);a=b=0
    for k in range(141):
        if k%2:a-=hi;b-=lo
        else:a+=lo;b+=hi
        if k==139:left=a
        f=n*n*(2*k+1);g=2*d*d*(k+1)*(2*k+3)
        lo=lo*f//g;hi=up(hi*f,g)
    return (S//2+left*CL//S,S//2+uppermul(b,CH))
def target():
    for x in [0,100,232,233,290]:
        assert normal(F(x,100))==phi(x)
    lo,hi=F(232,100),F(233,100);goal=99*S//100
    assert normal(lo)[1]<goal<normal(hi)[0]
    for _ in range(90):
        mid=(lo+hi)/2;l,h=normal(mid)
        if goal<l:hi=mid
        elif goal>h:lo=mid
        else:break
    assert normal(lo)[1]<goal<normal(hi)[0] and hi-lo<F(1,10**22)
    return 4*lo**2,4*hi**2
def nreads(d2,sigma,goals):
    if not d2:return 'infinite'
    a,b=[roundup(u*sigma*sigma/d2)for u in goals]
    assert a==b
    return a
def neuron(row,x):
    # W=row*atanh(1/64), b=atanh(1/2), exp(2*(Wx+b))=3*(65/63)^(row*x).
    t=3*F(65,63)**(row*x)
    return KAPPA*(t-1)/(t+1)
def d2(u,v):
    return sum((a-b)**2 for a,b in zip(u,v,strict=True))
def binary_case():
    h=((0,2),(3,1));weights=(F(1,4),F(3,4))
    y=[tuple(sum(w*neuron(l,x)for x,w in zip(u,weights))for l in [1,2])for u in h]
    z=[(neuron(1,u[0]),neuron(2,u[1]))for u in h]
    goals=target();sigma=F(1,400)
    def arm(pairs):
        p32=[rounded(u,24) for u in pairs]
        bf=[rounded(u,8) for u in pairs]
        assert all(rounded(u,8)==v for u,v in zip(p32,bf))
        out={}
        for name,v in [('real',pairs),('round_real_to_FP32',p32),('round_real_to_BF16',bf)]:
            gap=d2(*v)
            out[name]=dict(arithmetic_means=[[str(a)for a in row]for row in v],squared_distance=str(gap),
                 optimal_worst_case_reads_at_noise_sd_0p0025_and_error_0p01=nreads(gap,sigma,goals))
        return out
    mix=arm(y);sep=arm(z)
    assert y[0]!=y[1] and rounded(y[0],8)==rounded(y[1],8)==(F(138,2048),F(142,2048))
    assert rounded(z[0],8)==(F(133,2048),F(145,2048)) and rounded(z[1],8)==(F(142,2048),F(139,2048))
    # The task uses a common future reference. Distances here are descriptive.
    # Check empirically if it would prefer one root; no classification claims.
    q=(neuron(1,0),neuron(2,0))
    return dict(ordered_candidates=h,weights=list(map(str,weights)),mixed=mix,separate=sep,
           late_reference_0_distances_to_two_mixed_outputs=[str(d2(q,u))for u in y],
           fixed_D2_target_for_1pct=[str(x)for x in goals])
def finite_differences():
    # derivative of tanh: P_(m+1)(u) = (1-u^2) P'_m(u).
    p=[0,1];out=[]
    for n in range(1,12):
        q=[0]*(len(p)+1)
        for j in range(1,len(p)):
            q[j-1]+=j*p[j];q[j+1]-=j*p[j]
        p=q
        if n%2==0:continue
        k=(n+1)//2
        left=[j for j in range(0,n+1,2)];right=[n-j for j in left]
        a=[F(comb(n,j),2**(n-1))for j in left]
        assert len(a)==k and sum(a)==1 and not set(left)&set(right)
        for r in range(n):
            assert sum(v*(x**r-y**r)for x,y,v in zip(left,right,a))==0
        d=sum(v*(x**n-y**n)for x,y,v in zip(left,right,a))
        assert d and p[0]!=0
        bound=KAPPA*sum(map(abs,p))/2**(n-1)
        # h=atanh(1/64) < 1/63 for base arguments b+jh, row 1.
        gap=abs(sum(v*(neuron(1,x)-neuron(1,y))for x,y,v in zip(left,right,a)))
        assert gap<=bound*F(1,63)**n
        out.append(dict(K=k,order=n,first_moment_difference=str(d),tanh_derivative_at_zero=p[0],
                        difference_bound_prefactor=str(bound),exact_sample_gap=str(gap),
                        noisy_read_exponent=2*n))
    return out

def solve(A):
    a=[list(r)for r in A];n=len(a)
    for j in range(n):
        pivot=next(k for k in range(j,n) if a[k][j])
        a[j],a[pivot]=a[pivot],a[j]
        z=a[j][j];a[j]=[x/z for x in a[j]]
        for k in range(n):
            if k!=j:a[k]=[x-a[k][j]*y for x,y in zip(a[k],a[j])]
    return tuple(row[-1]for row in a)
NODES=(F(1,4),F(1),F(4))
def encode(measure):
    # Each atom (x,u) uses two scalar directions 3x and 3x+u.
    return tuple(KAPPA*(1-2*sum(w/(1+t*pow2(3*x+j*u))for (x,u),w in measure))
                 for j in (0,1) for t in NODES)
def rootF(u):
    q=F(isqrt(u.numerator),isqrt(u.denominator))
    assert q*q==u
    return q
def log2F(z):
    p=z.numerator.bit_length()-z.denominator.bit_length();assert z==pow2(p)
    return p
def invert3(obs):
    vals=[(1-x/KAPPA)/2 for x in obs]
    # One atom? Check all three, not just the fitting equation.
    z=(1/vals[0]-1)/NODES[0]
    if all(r==1/(1+t*z)for r,t in zip(vals,NODES)):
        return [(log2F(z),F(1))]
    A,B,C=solve([(r*t,r*t*t,-t,1-r)for t,r in zip(NODES,vals)])
    d=rootF(A*A-4*B);z1=(A-d)/2;z2=(A+d)/2
    w1=(C-z1)/d
    return [(log2F(z1),w1),(log2F(z2),1-w1)]
def invert(obs):
    u,v=invert3(obs[:3]),invert3(obs[3:])
    out=[]
    for (z,w),(a,b)in zip(u,v,strict=True):
        assert w==b and z%3==0
        out.append(((z//3,a-z),w))
    return tuple(out)
def interpolation():
    measures=[(((x,u),F(1)),)for x,u in product(range(-2,3),range(-1,2))]
    for x,y in combinations(range(-2,3),2):
        for u,v,w in product(range(-1,2),range(-1,2),[F(1,4),F(1,2),F(3,4)]):
            measures.append((((x,u),w),((y,v),1-w)))
    assert len(measures)==285
    words=[encode(m)for m in measures]
    assert all(invert(z)==m for m,z in zip(measures,words))
    # A counterexample without an identifying anchor. In dimension 3,
    # two distinct pairs with identical three separate marginal probes.
    P=[(0,-1,-1),(0,1,1)];Q=[(0,-1,1),(0,1,-1)]
    def words3(X):
        return [sum(1/(1+t*pow2(3*x[0]+(x[j]if j else 0)))for x in X)
                for j in [0,1,2]for t in NODES]
    assert words3(P)==words3(Q)and not set(P)&set(Q)
    return dict(exact_inversions=len(measures),atoms_at_most=2,dimensions=2,features=6,
        different_BF16_outputs=len(set(rounded(z,8)for z in words)),
        no_BF16_inverse_claim=True,anchor_tie_collision=[P,Q])
def graph_test():
    # Hard integer resources, a skip action, and multiple acquisition qualities.
    # One log-likelihood coordinate with variance equal to twice its |mean|.
    # Exact integer DP, checked against all action words for small budgets.
    choices=[('small',2,3),('large',5,9),('recompute_only',1,0)]
    M=[(0,())]
    def paths(b):
        yield 0
        for _,c,v in choices:
            if c<=b:
                for w in paths(b-c):yield v+w
    for b in range(1,17):
        M.append(max([(0,())]+[(v+M[b-c][0],(name,)+M[b-c][1])for name,c,v in choices if c<=b]))
        assert M[-1][0]==max(paths(b))
    def oracle(t):return next(i for i,(v,_)in enumerate(M)if v>=t)
    costs=[oracle(z)for z in target()]
    assert costs[0]==costs[1]
    return dict(cost_information_actions=choices,exhaustive_budgets=16,information=[v for v,_ in M],
        first_budget_for_1pct=costs[0],achieving_actions=M[costs[0]][1])
def run():
    return dict(scope='independent synthetic math only',
        counterexample=binary_case(),finite_differences=finite_differences(),
        rational_activation_inverse=interpolation(),controlled_budget=graph_test())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(run(),indent=2,sort_keys=True))
