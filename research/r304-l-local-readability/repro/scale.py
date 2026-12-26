"""Explicit finite upper bounds at very small slack, no inner codebook, no
factorial-sized integer and no type enumeration. See Sec. 9.3. Run
    python3 -B repro/scale.py --eps 1e-5 --tau 0
or add --m N for a particular block length. The search returns a sufficient
budget, not a lower bound. The proof uses Fraction arithmetic throughout.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial
from argparse import ArgumentParser
from certify import I, a, b

R=10**30
def ceildiv(x,y):return -(-x//y)
def log_unit(n,d):
    assert d<=n<=2*d
    x=(n-d)*R//(n+d);y=ceildiv((n-d)*R,n+d)
    lo=x;hi=y;l=0;u=1
    # Tail of 2 atanh z for |z|<=1/3.
    assert 2*R*9 < 8*81*3**81
    for j in range(1,81,2):
        l+=2*lo//j;u+=ceildiv(2*hi,j)
        lo=lo*x*x//(R*R);hi=ceildiv(hi*y*y,R*R)
    return I(F(l,R),F(u,R))
L2=log_unit(2,1)
@lru_cache(maxsize=16384)
def ln(q):
    q=F(q);assert q>0
    u,v=q.numerator,q.denominator
    k=u.bit_length()-v.bit_length()
    if k>=0:v<<=k
    else:u<<=-k
    if u<v:u<<=1;k-=1
    return log_unit(u,v)+k*L2
def h(q):return -q*ln(q)-(1-q)*ln(1-q)
def odds(q):return ln((1-q)/q)
def fl(q):return q.numerator//q.denominator
def near(q):return fl(q+F(1,2))
def ard(q):return max(abs(q.l),abs(q.u))
def bint(v):return F(v*(v+1),3)
def const():
    n=128
    k=ln(factorial(n))-(n+F(1,2))*ln(n)+n
    return I(k.l-F(1,12*n),k.u)
D=const()
assert D.l>F('.91893') and D.u<F('.91960')
def mlog(m,mu,var,low):
    assert sum(mu)==m and min(low)>0 and len(mu)==4
    assert all(0<c<=x and y>=0 for x,y,c in zip(mu,var,low))
    # For d_infty in D, ln m!= (m+1/2)ln m - m + d_infty + [0,1/(12m)].
    ans=(m+F(1,2))*ln(m).l-3*D.u
    for x,y,c in zip(mu,var,low):
        ans-=(x+F(1,2))*ln(x).u+y/(2*c)+F(1,12)/c
    return ans

def witness(m,eps,tau=F(0),widths=(180,105,85),proof=None):
    assert 10000<=m<=10**16 and 0<eps<=F(1,1000) and tau>=0
    P=a.l+eps;Q=b.l+min(eps,tau)
    r=near(2*m*(P-Q)/(1-2*Q));l=m-r
    J=near(l*Q);U=fl(m*P)-J
    z=m*Q-J
    p=F(J+U,m);q1=F(J,l);q2=F(U,r)
    assert 0<q1<p<q2<1
    aj,au,ap=map(odds,(q1,q2,p))
    slope=(aj-ap)/(ap-au)
    assert slope.l>0
    sx,sz,st=[max(1,isqrt(m*v*v)//1000) for v in widths]
    du=slope.u*sx+F(1,2)
    jl,jh=J-sx,J+sx;ul,uh=U-du,U+du
    xl,xh=jl+ul,jh+uh
    assert 0<jl<=jh<l and 0<ul<=uh<r and 0<xl<=xh<m
    # Each total weight j+u corresponds to just one j. Tangents for numerator,
    # curvature bound for denominator. Slope cancels the linear term.
    ratio=F(l*r,m)*xh*(m-xl)/(jl*(l-jh)*ul*(r-uh))
    logp=(l*h(q1)+r*h(q2)-m*h(p)).u+(ap-au).u*(F(1,2)+(slope.u-slope.l)*sx)
    logp+=m*(sx+du)**2/(2*xl*(m-xh))+ln(ratio).u/2-D.l
    logp+=(F(1,l)+F(1,r)+1/xl+1/(m-xh))/12
    assert logp < -10 and ln(10000).u<10
    # N chosen with pmax, not computed. Price <=1, ln(1-2 pmax)>-1/1000.
    label=-logp-L2.u-F(1,1000)
    vx=bint(sx);vt=2*q1*q1*vx+vx*vx/l**2+bint(st)+F(1,4)
    vu=slope.u**2*vx+slope.u*F(sx*(sx+1),2*sx+1)+F(1,4)
    vz=4*bint(sz)+1
    t=F(J*J,l)
    vi=[2*vx+vt-4*q1*vx,vx+vt-2*q1*vx,vx+vt-2*q1*vx,vt]
    def cell(x,y):return F(x*y,l)-st-1
    lowi=[cell(l-jh,l-jh),cell(l-jh,jl),cell(l-jh,jl),cell(jl,jl)]
    mi=mlog(l,[l-2*J+t,J-t,J-t,t],vi,lowi)
    zl=z-2*sz-2;zh=z+2*sz+2
    lowa=[r-uh-zh/2,(zl-2*du)/2,(zl-2*du)/2,ul-zh/2]
    ma=mlog(r,[r-U-z/2,z/2,z/2,U-z/2],[(2*vu+vz)/4]*4,lowa)
    types=(2*sx+1)**2*(2*sz+1)*(2*st+1)
    surplus=label+ln(types).l+mi+ma-1-m*L2.u
    D1=(2*J-2*t+z)/m
    assert p<=a.l+eps and Q<=b.l+min(tau,eps)
    if proof is not None:proof.update(logp=logp,slope=slope,mi=mi,ma=ma)
    return surplus,(r,l,J,U,sx,sz,st),p,D1,Q

def small_check():
    from math import comb
    from finite_blocks import logfac,S
    m=10000;eps=F(1,1000)
    pf={}
    surplus,(r,l,J,U,sx,sz,st),D0,D1,Dm=witness(m,eps,widths=(35,30,20),proof=pf)
    bot,top=logfac(m)
    def cost(n,cells):
        assert len(cells)==4 and min(cells)>0 and sum(cells)==n
        return F(bot[n]-sum(top[j] for j in cells),S)
    def shift(x):
        lo=near(x*pf['slope'].l)
        hi=near(x*pf['slope'].u)
        assert lo==hi
        return lo
    def grid(mean,width,step=1,rem=0):
        a=fl((mean-rem)/step)*step+rem
        p=(mean-a)/step
        for j in range(-width,width+1):
            yield a+j*step,(1-p)/(2*width+1)
            yield a+(j+1)*step,p/(2*width+1)
    pairs=[(J+x,U+shift(x)) for x in range(-sx,sx+1)]
    assert len(set(j+u for j,u in pairs))==len(pairs)
    mi=ma=pi=pa=0
    cases=0
    for j,u in pairs:
        risk=F(comb(l,j)*comb(r,u),comb(m,j+u))
        assert ln(risk).u<=pf['logp']
        for j2,u2 in pairs:
            for t,pr in grid(F(j*j2,l),st):
                mi+=pr*cost(l,[l-j-j2+t,j-t,j2-t,t])
                pi+=pr*(j+j2-2*t)
                cases+=1
            for z,pr in grid(m*Dm-J,sz,2,(u+u2)%2):
                assert (u+u2-z)%2==0
                t=(u+u2-z)//2
                ma+=pr*cost(r,[r-u-u2+t,u-t,u2-t,t])
                pa+=pr*z
                cases+=1
    n=len(pairs)**2
    assert mi/n>=pf['mi'] and ma/n>=pf['ma']
    assert sum(F(j+u,m*len(pairs)) for j,u in pairs)==D0
    assert (pi+pa)/(n*m)==D1 and (J+pa/n)/m==Dm
    print('direct factorial and collision comparison',len(pairs),'weights',cases,'conditional tables')

def curve(eps):
    """Outward enclosure for the one-read excess at the slack supplied.
    On a comparison too close to decide, keep the previous enclosing bracket.
    """
    from certify import en
    P=a+eps;Q=b+eps
    def eq(t):return en(P)+(1-P)*en(Q-P*t)+P*en(Q+(1-P)*t)-1
    lo,hi=F(0),F('0.0062')
    assert eq(lo).l>0 and eq(hi).u<0
    for j in range(36):
        t=(lo+hi)/2;y=eq(t)
        if y.l>0:lo=t
        elif y.u<0:hi=t
        else:break
    assert lo<hi
    return 2*(1-P)*(Q-P*I(lo,hi))-b

def record(m,eps,tau):
    s,idx,D0,D1,Dm=witness(m,eps,tau)
    print('eps',eps,'tau',tau,'m',m,'r',idx[0],'micro-nats floor',fl(s*10**6),
          'D0',D0,'Dm',Dm,'feasible',s>0)
    return s>0

def search(eps,tau):
    # Try a fixed rational grid in eps*m, favoring low rounding loss.
    # Every accepted point is independently checked, regardless of monotonicity.
    start=max(10,fl(100000*eps))
    for q in range(start,251):
        base=max(10000,fl(q/(10*eps)))
        if base+255>10**16:break
        m=min(range(base,base+256),key=lambda v:(v*(a.l+eps))%1)
        if witness(m,eps,tau)[0]>0:return m
    raise SystemExit('No certificate found on this grid. This gives no impossibility result.')

def try_small(eps,tau):
    """Check a baseline witness from the first finite table, with time sharing."""
    from finite_blocks import witness as small
    gap=(b*(1-2*a)).u
    alpha=max(F(0),1-tau/gap)
    for m,e,sizes in [(500,F(1,100),None),(1100,F(1,200),None),
                      (4600,F(1,1000),(13,7,5)),(9600,F(1,2000),(19,10,8)),
                      (20600,F(1,4000),(27,14,11))]:
        if alpha*e>eps:continue
        if not small(m,e,sizes=sizes):raise AssertionError('record no longer valid')
        assert (1-alpha)*gap<=tau and alpha*e<=eps
        return m,alpha
    return None
def plan(eps,tau):
    # With this shared fraction, the other coordinates use the untilted
    # endpoint construction. All lengths are chosen before a budget arrives.
    gap=(b*(1-2*a)).u
    assert tau<gap
    alpha=1-max(F(0),tau-eps)/gap
    high=min(F(1,1000),eps/alpha)
    loss=min(high,tau) if tau<=eps else high
    assert 0<alpha<=1 and alpha*high<=eps and (1-alpha)*gap+alpha*loss<=tau
    return alpha,high,loss

def main():
    if not __debug__:raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
    p=ArgumentParser(description=__doc__)
    p.add_argument('--eps',type=F)
    p.add_argument('--tau',type=F,default=F(0))
    p.add_argument('--m',type=int)
    args=p.parse_args()
    if args.eps is None:
        if args.tau or args.m is not None:p.error('--eps is needed with --tau or --m')
        small_check()
        for j,m0,m1 in [(4,62067,22173),(5,690007,250010),(6,7700234,2700238),
                        (8,920000244,330000245),(10,107000000239,38000000062),
                        (12,12200000000251,4400000000241)]:
            e=F(1,10**j)
            for m,tau in [(m0,F(0)),(m1,e)]:
                if not record(m,e,tau):raise AssertionError(m)
        print('PASS')
        return
    e,t=args.eps,args.tau
    if not F(1,10**13)<=e<=F(1,1000) or t<0:
        p.error('require 1e-13 <= eps <= 1e-3 and tau >= 0')
    if args.m is not None and not 10000<=args.m<=10**16:
        p.error('require 10000 <= m <= 1e16')
    one=t>=(b*(1-2*a)).u
    if e<=F(1,100000):
        gap=curve(e)
        print('L_1(eps) in',gap)
        if t>=gap.u:one=True
        elif t<gap.l:print('K*>1')
        else:print('One-read comparison unresolved at this precision.')
    if one:print('K*=1')
    if args.m is not None:
        if record(args.m,e,t):print('Certificate gives K* <=',args.m,'with asymptotic outer coding.')
        else:print('No certificate at this width. This gives no impossibility result.')
        return
    if one:return
    baseline=try_small(e,t)
    if baseline is not None and baseline[0]<=10000:
        m,alpha=baseline
    else:
        alpha,high,loss=plan(e,t)
        m=search(high,loss)
        if baseline is not None and baseline[0]<=m:m,alpha=baseline
        else:assert record(m,high,loss)
    print('Short-block fraction',alpha,'remaining fraction uses the endpoint one-read code.')
    print('Certificate gives K* <=',m,'with asymptotic outer coding.')

if __name__=='__main__':main()
