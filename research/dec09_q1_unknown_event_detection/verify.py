from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, expm1, factorial, log1p, prod

def beta_cdf_int(r,b,u):
    return sum(F(comb(r+b-1,j))*u**j*(1-u)**(r+b-1-j) for j in range(r,r+b))

beta_checks=0
for r,u,lam,kcap in product(range(1,13),(F(0),F(1,5),F(1,2),F(3,4),F(99,100),F(1)),
                              (F(1,4),F(1),F(3,2),F(4)),(0,3,12)):
    left=sum(lam**k/factorial(k)*beta_cdf_int(r+k,1,u) for k in range(kcap+1))
    right=u**r*sum((lam*u)**k/factorial(k) for k in range(kcap+1))
    assert left==right
    for k in range(kcap+1):
        assert prod(range(r,r+k))>=r**k
        beta_checks+=1

def solve(edges,n):
    a=[[F(v) for v in b]+[F(rhs)] for b,rhs in edges]
    for j in range(n):
        rows=[k for k in range(j,n) if a[k][j]]
        if not rows:
            return None
        a[j],a[rows[0]]=a[rows[0]],a[j]
        a[j]=[v/a[j][j] for v in a[j]]
        for k in range(n):
            if k!=j:
                a[k]=[u-a[k][j]*v for u,v in zip(a[k],a[j])]
    return [row[-1] for row in a]

def score_segments(nprobs,aprob):
    slopes=[]
    fpr,tpr=F(0),F(0)
    for p,q in zip(nprobs,aprob):
        m=q/p
        slopes.append((m,tpr-m*fpr))
        fpr+=p
        tpr+=q
    assert fpr==tpr==1
    assert all(m>=m2 for (m,_),(m2,_) in zip(slopes,slopes[1:]))
    return slopes

def lp_cap(n,N,A,alpha):
    # Independent fractional LP: q <= m*eta_i + c*(1-sum previous eta_j)
    # for each support line of the finite likelihood-ranked ROC.
    nvars=n+1
    rows=[([-int(j==i) for j in range(nvars)],F(0)) for i in range(nvars)]
    rows.append(([1]*n+[0],alpha))
    for i in range(n):
        for m,c in score_segments(N,A):
            row=[c if j<i else -m if j==i else 0 for j in range(n)]+[1]
            rows.append((row,c))
    best=F(0)
    tests=0
    for active in combinations(rows,nvars):
        x=solve(active,nvars)
        if x is not None and all(sum(a*b for a,b in zip(row,x))<=rhs for row,rhs in rows):
            best=max(best,x[-1])
        tests+=1
    return best,tests

def minimum_budget(q,n,N,A):
    fp,tp=F(0),F(0)
    starts=[]
    for p,r in zip(N,A):
        starts.append((fp,tp,p,r))
        fp+=p
        tp+=r
    s=F(1)
    for _ in range(n):
        if s<q or not s:
            return F(2)
        for x0,y0,dx,dy in starts:
            if s*(y0+dy)>=q:
                cost=s*x0+(q-s*y0)*dx/dy
                assert cost>=0
                s-=cost
                break
        else:
            raise AssertionError(q)
    return 1-s

timing_checks=0
for N,A,n,alpha in product(((F(1,5),F(1,5),F(3,5)),(F(1,4),F(1,4),F(1,2))),
                            ((F(1,2),F(1,4),F(1,4)),(F(2,5),F(3,10),F(3,10))),
                            (2,3),(F(1,5),F(1,2))):
    q,tests=lp_cap(n,N,A,alpha)
    assert minimum_budget(q,n,N,A)==alpha
    assert minimum_budget(q+F(1,1000),n,N,A)>alpha
    timing_checks+=tests

def one_reference_power(r,lam,a):
    z=log1p(-a)/r
    return -expm1(log1p(-a)+lam*expm1(z))

def local_one_ref_energy(r,a,power):
    return (log1p(-a)-log1p(-power))/(-expm1(log1p(-a)/r))

def gamma_survival(k,x):
    s=exp(-x)
    term=s
    for i in range(1,k):
        term*=x/i
        s+=term
    return min(1.,s)

def beta_survival(r,b,u):
    n=r+b-1
    return min(1.,sum(comb(n,j)*u**j*(1-u)**(n-j) for j in range(r)))

def qtile_survival(tail,a,high):
    lo=0.
    while tail(high)>a:
        high*=2
    for _ in range(54):
        x=(lo+high)/2
        if tail(x)>a:
            lo=x
        else:
            high=x
    return (lo+high)/2

def mix_survival(lam,surv):
    term=exp(-lam)
    s=0.
    for k in range(max(100,int(lam+16*lam**.5+16)+1)):
        s+=term*surv(k)
        term*=lam/(k+1)
    return s

def local_roc_at(r,b,a,lam):
    if a==0.:
        return 0.
    if a==1.:
        return 1.
    if b==1:
        return one_reference_power(r,lam,a)
    if b is None:
        t=qtile_survival(lambda x: gamma_survival(r,x),a,r+10.)
        return mix_survival(lam,lambda k: gamma_survival(r+k,t))
    t=qtile_survival(lambda u: beta_survival(r,b,u),a,1.)
    return mix_survival(lam,lambda k: beta_survival(r+k,b,t))

def required_energy(r,b,a,power):
    if b==1:
        return local_one_ref_energy(r,a,power)
    lo,hi=0.,1.
    while local_roc_at(r,b,a,hi)<power:
        hi*=2
    for _ in range(38):
        x=(lo+hi)/2
        if local_roc_at(r,b,a,x)<power:
            lo=x
        else:
            hi=x
    return (lo+hi)/2

print(f"exact one-reference moments / factorial-bound tests={beta_checks}")
print(f"independent rational LP timing vertices considered={timing_checks}")
print("illustration: N=100, whole-record alpha=.01, want correct first-block alarm .8")
print("energy brackets: necessary local .8 at a=.0001, sufficient local .8/.99 at a=.0001")
for name,r,b in (("known shape, known scale",1,None),("unknown shape r=16, known scale",16,None),
                 ("known shape, 16 eligible noise modes",1,16),
                 ("unknown shape r=16, 1 eligible noise mode",16,1)):
    print(f"{name}: {required_energy(r,b,.0001,.8):.4f} .. "
          f"{required_energy(r,b,.0001,.8/.99):.4f}")
