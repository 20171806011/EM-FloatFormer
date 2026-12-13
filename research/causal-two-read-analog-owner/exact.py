"""Rational audit for an analog residual. No samples, fitted parameters, or I/O."""
from fractions import Fraction as Q
from math import lcm, comb
from itertools import product
import json
if not __debug__:
    raise SystemExit("Assertions required")
PM=(-1,1)
tilts=(Q(-3,4),Q(-1,4),Q(1,4),Q(3,4))
co={1:Q(630,193),3:Q(-840,193),5:Q(756,193),7:Q(-360,193),9:Q(70,193)}
p=Q(5,7)
g=Q(3,4)
def G(t):return sum(c*t**j for j,c in co.items())
def F(t):return sum(c*t**(j+1)/(j+1) for j,c in co.items())
def prim(w,x):return (x-w)/(1-w*x)/2
def coeffs(x):
    d=lcm(*(c.denominator for c in x))
    assert all((d*c).denominator==1 for c in x)
    return [int(d*c) for c in x]
def solve(A):
    """Gauss-Jordan over rationals."""
    n=len(A)
    for i in range(n):
        k=next(k for k in range(i,n) if A[k][i])
        A[k],A[i]=A[i],A[k]
        pivot=A[i][i]
        A[i]=[v/pivot for v in A[i]]
        for j in range(n):
            if i!=j:
                x=A[j][i]
                A[j]=[u-x*v for u,v in zip(A[j],A[i])]
    assert all(a[i]==1 and sum(abs(v) for v in a[:-1])==1 for i,a in enumerate(A))
    return [a[-1] for a in A]

def cuts(n,p):
    """Construct a candidate; all facts checked separately by signs and Newton sums."""
    a,b=(n+1)//2,n//2
    exp=n%2-p
    t=[Q(1)]
    for k in range(1,n+1):t.append(t[-1]*(k-1-exp)/k)
    den=[Q(1)]+solve([[t[i-j] for j in range(1,b+1)]+[-t[i]] for i in range(a+1,n+1)])
    num=[sum(den[j]*t[i-j] for j in range(min(b,i)+1)) for i in range(n+1)]
    assert not any(num[a+1:])
    return coeffs(num[:a+1]),coeffs(den)

def isolate(C,grid):
    # Homogeneous integer evaluation at i / grid, reversed polynomial.
    def val(i):
        a=C[0]
        d=1
        for c in C[1:]:
            d*=grid
            a=a*i+d*c
        assert a
        return a
    start=val(0)
    out=[]
    for i in range(1,grid+1):
        end=val(i)
        if start*end<0:out.append(i-1)
        start=end
    assert len(out)==len(C)-1
    return out

def newton(C,kmax):
    # Roots of the descending-coefficient polynomial C on (0,1).
    n=len(C)-1
    S=[Q(0)]
    for k in range(1,kmax+1):
        v=sum(C[j]*S[k-j] for j in range(1,min(n,k-1)+1))
        S.append(Q(-v-(k*C[k] if k<=n else 0),C[0]))
    return S

def certify(N,p,grid=4096):
    n=N+10
    A,B=cuts(n,p)
    ra,rb=isolate(A,grid),isolate(B,grid)
    edges=sorted(ra+rb)
    assert edges[::2]==ra and edges[1::2]==rb and len(set(edges))==n
    S,T=newton(A,n+1),newton(B,n+1)
    M=[(n%2-p-S[k]+T[k])/k for k in range(1,n+2)]
    assert all(x==0 for x in M[:n])
    assert M[n]*(-1)**(n+1)>0
    def tilt(i):
        return sum(c*M[i+j] for j,c in co.items())
    checks=0
    for s,q in product(tilts,PM):
        assert M[0]+s*q*tilt(0)==0
        for k in range(1,N+1):
            assert q**k*(M[k]+s*q*tilt(k))==0
            checks+=1
        k=N+1
        assert q**k*(M[k]+s*q*tilt(k))!=0
    x=(M[N+1]+Q(3,4)*tilt(N+1))/8
    assert x==Q(105,3088)*M[n]
    return dict(N=N,p=p,n=n,grid=grid,edge_bins=edges,odd_poly=A,even_poly=B,
                verified_side_constraints=checks,first_new_moment=M[n],first_failed_joint_plus=x),M

def signed_moms(A,B,n,p,K):
    S,T=newton(A,K+1),newton(B,K+1)
    return [(n%2-p-S[k]+T[k])/k for k in range(1,K+2)]

def tilt(M,i):return sum(c*M[i+j] for j,c in co.items())

def plus_center(M,k,q,s):
    return Q(q**k,8)*(M[k]+s*q*tilt(M,k))

def event_tv(M,s,k):
    # Joint TV on (q,coin,test), OTHER coin label gives opposite errors.
    # For each q, b+ error = d/2+u, b- error = d/2-u.
    v=Q(0)
    for q in PM:
        d=(M[0]+s*q*tilt(M,0))/2
        u=plus_center(M,k,q,s)
        v+=abs(d/2+u)+abs(d/2-u)
    return v

def risk(name,h,c,M):
    # Direct h,c raw likelihoods. For "hard" use only h at the old cut and
    # hardware sign on the last read. All other plans use the three old labels.
    r1=r2=mass=Q(0)
    old=h if name=='hard' or h==c else 0
    for T,V,z,b,q in product(PM,repeat=5):
        w=Q(T,2)
        pz=(prim(w,Q(1))-prim(w,Q(0))) if z==1 else (prim(w,Q(0))-prim(w,Q(-1)))
        w=g*c
        pb=(prim(w,Q(1))-prim(w,Q(0))) if b==1 else (prim(w,Q(0))-prim(w,Q(-1)))
        hh,cc=(old,b) if name=='hard' else ((old,old) if old else (-b,b))
        a=cc*z
        s=V*(Q(1,2)+Q(c*a*T,4))
        assert s in tilts
        pq=(1+s*q)/2
        assert 0<pz<1 and 0<pb<1 and 0<pq<1
        if a==1:
            plus=pq if hh*z==1 else Q(0)
        elif name=='hard':
            plus=pq if q==1 else Q(0)
        elif name=='five':
            plus=None
        else:
            plus=p*pq+(M[0]+s*q*tilt(M,0))/2
        if plus is None:
            weighted=[(1 if q==1 else Q(-1,7),pq)]
        else:
            assert 0<=plus<=pq
            weighted=[(1,plus),(-1,pq-plus)]
        for u,pr in weighted:
            prob=pz*pb*pr/4
            mass+=prob
            r1+=prob*abs(h*T-u)/2
            r2+=prob*abs(V-q)/2
    assert mass==1
    return (r1+4*r2)/5

def risk_ledger(certs):
    one=[(p**(k+1)-p)/(k+1) for k in range(20)]
    data={'hard':None,'five':None,'coin':[Q(0)]*20,'one_unbalanced':one}
    data.update({f'exact_N{z["N"]}':M for z,M in certs})
    out={}
    for name,M in data.items():
        vals=[risk(name,h,c,M) for h,c in product(PM,repeat=2)]
        assert set(vals)==({Q(19,80)} if name=='hard' else {Q(33,140)})
        out[name]=vals
    leak=Q(3,8)*(p-F(p))
    assert leak>0 and leak==-Q(3,8)*tilt(one,0)
    return dict(values=out,one_cut_leak_joint_positive_sign=leak)

def tail_check():
    # A dyadic certificate for reverse deficiency, not a floating point root estimate.
    assert 2*p-1==Q(3,7) and Q(19,80)-Q(33,140)==Q(1,560)
    assert G(Q(0))==0 and G(Q(1))==Q(256,193) and F(Q(1))==1
    assert (1-Q(3,4)*G(Q(1)))/2==Q(1,386)
    assert [n*x for n,x in co.items()]==[Q(630,193)*(-1)**i*comb(4,i) for i in range(5)]
    a,b=Q(0),Q(1)
    for _ in range(64):
        m=(a+b)/2
        if G(m)<1:a=m
        else:b=m
    assert G(a)<1<=G(b)
    # D(t)=t-F(t). Increasing up to the crossing, |D'|<=1.
    lo=Q(3,8)*(a-F(a))
    hi=lo+Q(3,8)*(b-a)
    fixed=Q(3,8)*(Q(1,2)-F(Q(1,2)))
    assert lo>fixed>0 and G(Q(1,2))>1
    scale=10**15
    return dict(rational_half_event=fixed,root_bin=int(a*2**64),root_den=2**64,
                deficiency_enclosure_num=[int(lo*scale),-((-hi*scale)//1)],den=scale)

def slide(a,b,p):
    # The true endpoint is the unique zero; the returned right endpoint is
    # rational. Every tilt has density < 1 on x, so the TV error of the
    # rounded interval on both signs together is at most 4*(hi-lo).
    width=p*(b-a)
    def f(t):return F(t+width)-F(t)-p*(F(b)-F(a))
    lo,hi=a,b-width
    assert f(lo)<0<f(hi)
    for _ in range(52):
        m=(lo+hi)/2
        if f(m)<0:lo=m
        else:hi=m
    assert f(lo)<0<=f(hi)
    return hi,hi+width,4*(hi-lo)

def piece(a,b,p,K):
    l,r,err=slide(a,b,p)
    return ([(r**(k+1)-l**(k+1)-p*(b**(k+1)-a**(k+1)))/(k+1)
             for k in range(K+1)],err)

def rate_checks():
    tests=(1,2,3,6,8,9,13,17,21,32,41,53)
    K=max(tests)+9
    summary=[]
    def verify(M,ear,code,key,count,bound):
        assert M[0]==0 and abs(tilt(M,0))<ear
        events=[event_tv(M,s,k) for s,k in product(tilts,tests)]
        assert max(events)+ear<=bound,(code,key,bound)
        summary.append(dict(kind=code,parameter=key,cuts_at_most=count,cap=bound,
                tested_joint_atoms=8*len(events),max_tested_upper_scaled_1e12=-((-(max(events)+ear)*10**12)//1)))
    for m in (1,2,5,8):
        mats=[piece(Q(i,m),Q(i+1,m),p,K) for i in range(m)]
        M=[sum(vals) for vals in zip(*(v for v,_ in mats))]
        verify(M,sum(e for _,e in mats),'uniform',m,2*m,Q(1,8*m))
    for n in (1,2,4,8):
        deg=n+9
        A,B=cuts(deg,p)
        ra,rb=isolate(A,4096),isolate(B,4096)
        assert sorted(ra+rb)[::2]==ra and sorted(ra+rb)[1::2]==rb and len(set(ra+rb))==deg
        u=signed_moms(A,B,deg,p,K)
        assert u[:deg]==[0]*deg and u[deg]
        M,ear=piece(1-Q(1,2**n),Q(1),p,K)
        for i in range(n):
            a=1-Q(1,2**i)
            L=Q(1,2**(i+1))
            assert a+L/2+3*L/2==1
            for k in range(deg,K+1):
                M[k]+=sum(comb(k,j)*a**(k-j)*L**(j+1)*u[j] for j in range(deg,k+1))
        verify(M,ear,'dyadic',n,n*(n+10)+2,Q(1,2**n))
    assert Q(15,16)**64<Q(1,16)
    for d in range(1,65):
        r=d-1
        core=Q(1,8)*Q(1,16)**r*Q(3,16)**(4*d)
        tail=Q(15,256)**(4*d)
        assert 2*tail<core and core-tail>=Q(1,2**(16*d))
        assert Q(1,2**(16*d))/(64**(d-1)*2**(r+4*d)*8)>=Q(1,2**(27*d+1))
    return dict(test_indices=tests,rows=summary,shell_arithmetic_range=[1,64])

if __name__=='__main__':
    certs=[certify(n,p) for n in (8,9,10,14,19)]
    evidence=dict(cut_certificates=[z for z,_ in certs],states=list(product(PM,repeat=2)),
                  raw=risk_ledger(certs),kernel=tail_check(),rates=rate_checks())
    print(json.dumps(evidence,default=str,sort_keys=True,indent=2))
