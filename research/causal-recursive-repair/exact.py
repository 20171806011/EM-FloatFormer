"""Exact synthetic adversaries. Python standard library; no data or network."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import ceil, floor, isqrt
import json

def check(c):
    if not c:
        raise ValueError('counterexample in exact replay')

zero=Q(0)
one=Q(1)
half=Q(1,2)

def p(z):
    return Q(1,4)+z/2

def count(width,u):
    return min(width-1,floor(width*u))

def mix(x,u,r):
    return r*x+(1-r)*u

def hull(x):
    return min(x),max(x)

def span(x):
    return max(x)-min(x)

def covers(intervals,lo,hi):
    end=lo
    for a,b in sorted(intervals):
        if a<=end and b>=a:
            end=max(end,b)
    return end>=hi

def continuum(rates):
    # Track intervals of realizable states of the optimal nominal construction;
    # no discretization of the analogue receipt in this step.
    D=half
    trace=[D]
    used=[]
    for r in rates:
        a=1-r+r*D
        b=(1+r*D)/2
        e=min(a,b)
        used.append('hold' if a<=b else 'fan')
        for v,w in ((zero,D),(1-D,one)):
            # all shifts s such that r*[v,w]+s fits in a given destination
            windows=[(l-r*v,h-r*w) for l,h in ((zero,e),(1-e,one))]
            check(covers(windows,zero,1-r))
        D=e
        trace.append(e)
    return trace,used

def at_cap(rates,E):
    # Independent backward elimination of actual two-interval feasibility.
    # At each source name use only near (home), only far (other),
    # or their union to cover every shift. Both current radii
    # share the same two child interval widths. Empty branches are pruned.
    check(E<1)
    horizon=len(rates)
    tried=9**horizon
    live={(E,E):1}
    expanded=0
    for r in reversed(rates):
        next_live={}
        for (L,R),paths in live.items():
            def limits(A,B):
                home=(A-1+r)/r if r else (E if A>=1 else -1)
                other=E if B>=1 else -1
                union=(A+B-1)/r if r else (E if A+B>=1 else -1)
                return [min(E,z) for z in (home,other,union)]
            for x,y in product(limits(L,R),limits(R,L)):
                expanded+=1
                if x<0 or y<0 or x+y<1:
                    continue
                next_live[x,y]=next_live.get((x,y),0)+paths
        live=next_live
    return tried,sum(live.values()),expanded

def windows():
    rates=[zero,Q(1,4),Q(2,3),Q(4,5),Q(9,10)]
    nb=raw=ways=expanded=down=only_late=0
    for r in product(rates,repeat=3):
        trace,used=continuum(r)
        cap=max(trace)
        t,c,b=at_cap(r,cap)
        t2,c2,b2=at_cap(r,cap-Q(1,10**9))
        check(c>=1 and not c2)
        nb+=1
        raw+=t+t2
        ways+=c
        expanded+=b+b2
        if trace[-1]<cap:
            down+=1
            only_late+=int(bool(at_cap(r,trace[-1])[1]))
    check(only_late==0 and down>0)
    phases=[]
    for u in [Q(1,2),Q(2,3),Q(3,4),Q(9,10),Q(15,16),Q(63,64)]:
        trace,used=continuum([u]*500)
        first=used.index('fan')+1
        first_weak=next(t for t in range(1,501) if u**t<=2*(1-u))
        check(all(v=='fan' for v in used[first-1:]))
        check(first==first_weak or (first==first_weak+1 and u**first_weak==2*(1-u)))
        phases.append(dict(rho=u,first_strict_fan=first,first_weak_fan=first_weak,
                           first_three_D=trace[:4]))
    return dict(schedules=nb,ternary_pattern_pairs=raw,branches_checked=expanded,
                live_pattern_total=ways,nonterminal_peak=down,phase=phases)

def finite_receipts():
    # Arbitrary initial bit and all maps old bit x raw receipt -> next bit.
    # Use scaled integers: t=0 denominator a; t=1 denominator a*den(r).
    result=[]
    for a,(m,n) in product([3,4],[(0,1),(1,2),(2,3),(4,5)]):
        least=10**9
        total=ties=0
        for initial in product((0,1),repeat=a+1):
            old=[[x for x,i in enumerate(initial) if i==j] for j in (0,1)]
            init=max(span(a) for a in old if a)*n
            active=[((a+1)*i+u,m*min(j)+(n-m)*u,m*max(j)+(n-m)*u)
                    for i,j in enumerate(old) if j for u in range(a+1)]
            for action in range(1<<(2*(a+1))):
                low=[a*n+1,a*n+1]
                high=[-1,-1]
                for ix,start,stop in active:
                    j=(action>>ix)&1
                    low[j]=min(low[j],start)
                    high[j]=max(high[j],stop)
                d=max(init,high[0]-low[0],high[1]-low[1])
                if d<least: least,ties=d,0
                ties+=int(d==least)
                total+=1
        r=Q(m,n)
        continuous=max(continuum([r])[0])
        check(Q(least,a*n)<=continuous)
        result.append(dict(receipts=a+1,rho=r,total=total,winners=ties,
                           finite_D=Q(least,a*n),continuous_D=continuous))
    check(any(z['finite_D']<z['continuous_D'] for z in result))
    return result

def strong():
    # Verify the full fan covers every translated interval for all old
    # entries; vary the width and hit the exact rate endpoint.
    checks=0
    for seq in product(range(1,6),repeat=4):
        D=Q(1,seq[0])
        old=[(j*D,(j+1)*D) for j in range(seq[0])]
        for t,W in enumerate(seq[1:]):
            r=Q(1,W) if W>1 else Q(t,4)
            c=r*D; step=(1-c)/W; D=c+step
            new=[(j*step,j*step+D) for j in range(W)]
            check(new[0][0]==0 and new[-1][1]==1)
            for a,b in old:
                check(covers([(l-r*a,h-r*b) for l,h in new],0,1-r))
                checks+=1
            old=new
    return dict(schedules=5**4,all_shift_rows=checks)

def coupled_hidden():
    # Raw density in the analytical model at each listed receipt; grid
    # here tests the disintegration algebra, not a substitute sensor.
    k=3; A=k*k; eta=Q(1,k*A)
    us=[zero,Q(1,4),half,Q(3,4),one]
    tested=rows=0
    states=list(product((0,1),repeat=2))
    maxima=[zero,zero]
    def coin(a,u): return a if u else 1-a
    def tilt(u):return eta*u+(1-eta)*int(u>=half)
    for seq in product(us,repeat=k+1):
        z=w=seq[0]
        q=count(k*A,z)
        C=count(2*k*A,z)
        law={(x,y):coin(p(z),x)*coin(p(w),y) for x,y in states}
        for t,u in enumerate(seq):
            if t:
                r=Q(k+t-1,k+t)
                new={s:zero for s in states}
                for (x,y),pu in law.items():
                    pp=mix(x,p(u),r);pq=mix(y,p(tilt(u)),r)
                    for a,b in states:
                        term=coin(pp,a)*coin(pq,b)
                        check(term>0)
                        new[a,b]+=term*pu
                        rows+=1
                law=new
                z=mix(z,u,r); w=mix(w,tilt(u),r)
                q+=A*int(u>=half)
                C=count(2*k*A,mix((C+half)/(2*k*A),u,r))
            check(sum(law.values())==1)
            check(sum(law[1,y] for y in (0,1))==p(z))
            check(sum(law[x,1] for x in (0,1))==p(w))
            check(0<=q<(k+t)*A)
            de=abs(p((q+half)/((k+t)*A))-p(w))
            ce=abs(p((C+half)/(2*k*A))-p(z))
            maxima=[max(maxima[0],ce),max(maxima[1],de)]
            check(de<=eta/4)
            check(ce<=Q((t+1)*(2*k+t),2*(k+t)*2*k*A)/4)
            tested+=1
    return dict(ticks=tested,positive_kernel_entries=rows,observed_grid_maxima=maxima)

def boundary():
    samples=[]
    for k in [4,8,16,32,64,256,1024]:
        W=2*k**3; L=k*k; N=k*k
        G=zero
        for t in range(k+1):
            if t: G*=Q(k+t-1,k+t)
            G+=Q(1,W)
            check(G==Q((t+1)*(2*k+t),2*(k+t)*W))
        check(G==Q(3*(k+1),4*W))
        LB=Q(N,N+4*k)*G/(1+N*G)
        lo=ceil(Q(3*(k+1)*N*(k*L-N-4*k),4*(N+4*k)))
        hi=ceil(Q(3*(k+1)*k*L,4))
        check(lo<=hi)
        ell=isqrt(k)
        short=(ell+1)*k*L
        samples.append(dict(k=k,N=N,at_common_width=W,A_probability_lower=LB/4,
          A_probability_upper=G/4,B_probability_upper=Q(1,4*k*L),
          aligned_cap=[k**3,W],continuous_cap=[max(k**3,lo),hi],
          reset_edges=ell,reset_pass=short,global_fail=short<lo))
    return samples

def coupled_norm():
    # The lattice A_d lives in an n=d+1 dimensional coordinate space.
    # Round, subtracting 0 or adding 1 to each floor at the right places.
    result=[]
    for n in [3,4]:
        total=0; overlaps=0
        for K in [3,4,9]:
            pts=set()
            for r in product(range(-4,5),repeat=n-1):
                v=r+(-sum(r),)
                if span(v)>4:continue
                x=[Q(z,4) for z in v]
                raw=[K*z for z in x]
                z=[floor(y) for y in raw]
                order=sorted(range(n),key=lambda i:raw[i]-z[i],reverse=True)
                for i in order[:-sum(z)]:z[i]+=1
                check(sum(z)==0 and span([raw[i]-z[i] for i in range(n)])<=1)
                pts.add(tuple(z))
                c=[Q(t,K) for t in z]
                d=[min(t,min(c)+1) for t in c]
                q=[t-sum(d)/n for t in d]
                check(span(q)<=1 and sum(q)==0 and span([q[i]-x[i] for i in range(n)])<=Q(1,K))
                total+=1
            check(len(pts)<=(K+2)**(n-1))
            overlaps+=len(pts)
        result.append(dict(d=n-1,checks=total,visited_lattice_sites=overlaps))
    # Three incompatible alternatives with nontrivial permutations.
    n=3; s=Q(1,2*n); r=Q(4,5); rows=0
    vectors=[x for x in product((-half,zero,half),repeat=n) if sum(x)==0]
    simp=lambda x:[Q(1,n)+s*t for t in x]
    for x,z,perm in product(vectors,vectors,permutations(range(n))):
        m=simp(x);b=simp(z)
        mat=[[r*int(perm[i]==j)+(1-r)*b[j] for j in range(n)] for i in range(n)]
        check(all(min(row)>0 and sum(row)==1 for row in mat))
        vals=[sum(m[i]*mat[i][j] for i in range(n)) for j in range(n)]
        y=[mix(x[perm.index(j)],z[j],r) for j in range(n)]
        check(sum(y)==0 and span(y)<=1 and vals==simp(y))
        for i,j in permutations(range(n),2):
            p1=sum(vals[t]*(half+Q(int(t==i)-int(t==j),4)) for t in range(n))
            check(p1==half+s*(y[i]-y[j])/4)
            rows+=1
    return dict(geometric=result,late_pair_checks=rows)

if __name__=='__main__':
    results=dict(bit=windows(),finite=finite_receipts(),strong=strong(),
                 physical=coupled_hidden(),scales=boundary(),simplex=coupled_norm())
    print(json.dumps(results,sort_keys=True,indent=2,default=str))

