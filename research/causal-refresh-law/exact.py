"""Offline finite audits of the three-tick model. Python >=3.10, standard library."""
from fractions import Fraction as F
from math import ceil, floor, isqrt
from itertools import product, combinations
from functools import lru_cache
import json

def check(pred):
    if not pred: raise ArithmeticError("failed exact check")

def step(r,x,u):
    return r*x+(1-r)*u

def interval(a,b,n):
    return [a+(b-a)*F(2*j+1,2*n) for j in range(n)]

def digit(t,n):
    return max(0,min(n-1,floor(t*n)))

def price():
    # r=1-1/t, width=t^3; a=t-1, N=t^2. Directed rational enclosure.
    Q=10**24
    j=isqrt(2*Q*Q)
    rt=F(j,Q)
    check(1<rt<2 and rt**2<2<(rt+F(1,Q))**2)
    rows=[]
    for t in [4,8,12,16,32,64,128,256,1024]:
        W=t**3
        a=t-1
        r=F(a,t); N=t*t
        h=F(1,N+2*a)
        def bound(C):
            return F(N*h*C*W,W+2*N*C)
        active=bound((1+(3+2*rt)*r)/4)
        fixed=bound(2*r)
        weak=bound(3*r*r)
        # A small-error choice has sigma=1/W^2 and readout spacing 1/W^2.
        def cycle(sig):
            eta=5*sig+F(1,2*W**2)
            def fixed_UB(early):
                d=F(1,W); high=d
                for i in (1,2):
                    d=F(1,W)+(2*eta if (i==1)==early else r*d)
                    high=max(high,d)
                return W*high
            # Exact floor: floor((1-1/sqrt(2))*W)=W-ceil(sqrt(W^2/2)).
            n0=W-isqrt(W*W//2)-1
            check(n0>0 and 2*(W-n0)**2>W**2>2*(W-n0-1)**2)
            ns=[n0,W//2,W-n0]
            def costs(arm):
                d=F(0); table=[]
                for i in range(3):
                    size=ns[i] if arm==1 else W-ns[i]
                    L=1-r**i/2
                    d=L/size+(2*eta if i==arm else r*d)
                    table.append(W*d)
                return table
            left=costs(1); right=costs(2)
            up=max(left+right)
            early=fixed_UB(True); late=fixed_UB(False)
            check(active<=up and fixed<=min(early,late))
            return dict(active_upper=up,fixed_upper=min(early,late),
                        left=left,right=right,early_slots=ns,beats_fixed=up<fixed)
        fast=cycle(F(1,W*W))
        critical=cycle(F(1,100*W))
        n=ceil(r*W)-1
        back=W*max(F(1,n),r/n+F(1,W),r*r/n+F(1,W))
        check(fixed<=back)
        check(weak<=1+r+r*r)
        if t==64:
            check(fast["beats_fixed"] and not critical["beats_fixed"])
        if t>=128:
            check(fast["beats_fixed"] and critical["beats_fixed"])
            check(back<weak)
        archive=[]
        for k in sorted({1,2,4,64,t}):
            s=r/n
            low=bound(r*r+r/k+1)
            up=W*max(F(1,n),r/n+s,r*r/n+r*s/k+F(1,W))
            check(low<=up)
            archive.append(dict(k=k,lower=low,upper=up))
        rows.append(dict(t=t,W=W,phase_tariffs=archive,active_lower=active,fixed_lower=fixed,
            replay_upper=back,weak_lower=weak,no_read_upper=1+r+r*r,
            sigma_W_squared_inverse=fast,sigma_1_over_100W=critical))
    return rows

def replay():
    cases=sites=tests=0
    bad=[]
    for W,r in product(range(3,17),[F(1,2),F(2,3),F(4,5),F(9,10)]):
        n=ceil(r*W)-1
        mids=interval(0,1,n)
        gl={F(0),F(1)}
        for z in mids:
            for k in range(1,W):
                u=(F(k,W)-r*z)/(1-r)
                if 0<u<1:gl.add(u)
        knots=sorted(gl)
        gl.update((x+y)/2 for x,y in zip(knots,knots[1:]))
        for u in sorted(gl):
            img=[digit(step(r,z,u),W) for z in mids]
            check(len(set(img))==n)
            reverse={v:i for i,v in enumerate(img)}
            for i,q in enumerate(img):
                check(reverse[q]==i)
                tests+=1
            sites+=1
        cases+=1
        # Naive inverse at full width need not exist.
        for u in [F(0),F(1,2),F(1)]:
            x=interval(0,1,W)
            img=[digit(step(r,z,u),W) for z in x]
            if len(set(img))<W:
                i,j=next((i,j) for i,j in combinations(range(W),2) if img[i]==img[j])
                bad.append(dict(W=W,r=r,u=u,indices=[i,j],alias=img[i]))
    check(bad)
    return dict(cases=cases,sites=sites,tests=tests,
                full_width_collisions=len(bad),first=bad[0])

def pin():
    # Independent integer dual check. n_i are *local* address counts.
    # An early pair imposes E>=max(1/n0,r/n1+1/n2)
    # A late pair imposes E>=max(r/n0+1/n1,1/n2).
    attempts=0
    best=[]
    for r in [F(1,4),F(1,2),F(9,10),F(1)]:
        tight=F(10**8)
        for n,m,k in product(range(1,14),repeat=3):
            s,t,v=1/F(n),1/F(m),1/F(k)
            early=max(s,r*t+v)
            dense=max(s,5*t,v)
            late=max(r*s+t,v)
            low=r*r*s+r*t+v
            lowdense=max(r*r*s+v,5*t)
            for cap in (early,late,dense):
                w=cap*(n+2*m+k)
                # w>=1+r*(3+2*sqrt(2)).
                check(w-1-3*r>=0 and (w-1-3*r)**2>=8*r*r)
                tight=min(tight,w/4)
            check((m+k)*early>=4*r and (n+m)*late>=4*r)
            check(min(low,lowdense)*(n+m+k)>=9*r*r)
            attempts+=1
        best.append(dict(rho=r,grid_best=tight))
    return dict(integer_cells=attempts,least_weighted=best)


def proof_traps():
    """Stress overlap counting; then show why picking a most likely label fails."""
    masks=rows=0
    for n in range(1,13):
        for mask in range(1<<n):
            L={i for i in range(n) if not (mask>>i)&1}
            R=set(range(n))-L
            need=0
            for i in L:
                possible=sum(abs(i-j)<=4 for j in R)
                check(possible<=8)
                need+=15-possible
                rows+=1
            check(need>=len(L)*5)
            check(len(R)+ceil(F(need,5))>=n)
            masks+=1
    # Single prefix z1=1/2 -> Gaussian reference quantiles assign each
    # middle label probability 1/20. No terminal coin and no suffix memory.
    r=F(9,10); x=F(1,2); C=[step(r,x,F(i,18)) for i in range(19)]+[F(0)]
    good=set(range(20)); t=F(1,360)
    def output(q,u):
        if q==min(19,floor(20*u)):return 19
        return floor(18*u+F(1,2))
    knots={F(i,20) for i in range(21)}|{F(2*i+1,36) for i in range(18)}
    pts=sorted(knots)
    knots.update((a+b)/2 for a,b in zip(pts,pts[1:]))
    for u in knots:
        acceptable={q for q in range(20) if abs(step(r,x,u)-C[output(q,u)])<=t}
        check(len(acceptable)==19)
        good&=acceptable
    check(not good)
    return dict(heavy_patterns=masks,light_points=rows,tests=len(knots),
                good_per_suffix=19,good_uniform=len(good))

def finite(r=F(2,3),threshold=F(1,2),old=(F(0),F(1,2),F(1))):
    """All two-name deterministic actions, one optional binary noisy threshold."""
    paths=list(product(old,(0,1),(0,1)))
    U=tuple(zip(*paths)); cc=len(paths)
    Z=[list(U[0])]
    for us in U[1:]:
        Z.append([step(r,x,u) for x,u in zip(Z[-1],us)])
    # Exact common denominator under the supplied integer-grid initial alphabet
    mult=2*r.denominator**2
    z=[[int(val*mult) for val in xs] for xs in Z]
    check(all(F(v,mult)==x for vv,xx in zip(z,Z) for v,x in zip(vv,xx)))
    @lru_cache(None)
    def diam(t,h):
        pts=[v for j,v in enumerate(z[t]) if h>>j&1]
        return max(pts)-min(pts) if pts else 0
    def width(t,p):
        return max(diam(t,p[0]),diam(t,p[1]))
    def mask(index,sym):
        return sum(1<<j for j,k in enumerate(index) if k==sym)
    def rows(t):
        # (buy, all-possible columns, modal columns); both stored as bitsets.
        x=[int(u) for u in U[t]]
        y=[int(a>=threshold) for a in Z[t]]
        out=[]
        for buy in [0,1]:
            for code in range(16 if buy else 4):
                def f(j,b):
                    return code>>(2*x[j]+b if buy else x[j])&1
                support=[sum((1<<j) for j in range(cc)
                             if a in (f(j,0),f(j,1))) for a in (0,1)]
                modal=[mask([f(j,y[j]) for j in range(cc)],a) for a in (0,1)]
                out.append((buy,support,modal))
        return out
    def merge(p,x,y):
        return ((p[0]&x[0])|(p[1]&y[0]),(p[0]&x[1])|(p[1]&y[1]))
    def mode(buy):
        return 'always' if buy==(1,1) else 'never' if buy==(0,0) else 'flex'
    r1=rows(1); r2=rows(2); legal=0
    out={}
    for b in product(range(2),repeat=len(old)):
        q=[b[old.index(u)] for u in U[0]]
        ini=[mask(q,i) for i in (0,1)]
        d0=width(0,ini)
        for a,e in product(r1,repeat=2):
            all1=merge(ini,a[1],e[1]); modal1=merge(ini,a[2],e[2])
            first=mode((a[0],e[0]))
            paid=merge([f*b0 for f,b0 in zip(ini,[a[0],e[0]])],a[1],e[1])
            d1=max(d0,width(1,all1)); m1=max(d0,width(1,modal1))
            for u in (r2[:4] if paid[0] else r2):
                for v in (r2[:4] if paid[1] else r2):
                    all2=merge(all1,u[1],v[1]); modal2=merge(modal1,u[2],v[2])
                    second=mode((u[0],v[0]))
                    if first=='never' and second=='never':kind='neither'
                    elif first=='always' and second=='never':kind='first'
                    elif first=='never' and second=='always':kind='second'
                    else:kind='flex'
                    legal+=1
                    if kind not in out:out[kind]=[0,mult,mult]
                    entry=out[kind]
                    entry[0]+=1
                    entry[1]=min(entry[1],max(d1,width(2,all2)))
                    entry[2]=min(entry[2],max(m1,width(2,modal2)))
    for k in ('neither','first','second','flex'):
        check(out[k][1]==out['neither'][1] and out[k][2]<=out[k][1])
    check(sum(e[0] for e in out.values())==legal==161536)
    check(min(out['first'][2],out['second'][2])==min(e[2] for e in out.values()))
    return dict(r=r,threshold=threshold,paths=cc,legal_programs=legal,
                raw_programs=2**len(old)*20**4,
                categories={k:dict(tables=n,D94=F(a,mult),D95=F(b,mult))
                            for k,(n,a,b) in out.items()})



def phase_grid():
    cases=slots=coords=saturated=0
    peak_memo=set()
    first_clip=None
    for w,r,k in product([3,5,8,17],[F(1,2),F(2,3),F(9,10)],[1,2,3,5,16]):
        n=ceil(r*w)-1
        s=r/n; g=(1-r)/s
        check(n>0 and s*w>1)
        partition={F(0),F(1)}
        for j in range(1,ceil(k*(F(1,2)+g))):
            u=(F(j,k)-F(1,2))/g
            if 0<u<1:partition.add(u)
        knots=sorted(partition)
        partition.update((a+b)/2 for a,b in zip(knots,knots[1:]))
        for u in sorted(partition):
            shift=F(1,2)+g*u
            j=floor(shift)
            memo=digit(shift-j,k)
            peak_memo.add((k,memo))
            for i,z in enumerate(interval(0,1,n)):
                q=i+j
                check(0<=q<w)
                check(q==floor(step(r,z,u)/s))
                mid=s*(q+F(1,2))
                rec=s*(q+F(2*memo+1,2*k))
                exact=step(r,z,u)
                check(abs(mid-exact)<=s/2)
                check(abs(rec-exact)<=s/(2*k))
                slots+=1
                if rec>1 or mid>1:
                    saturated+=1
                    if first_clip is None:
                        first_clip=dict(w=w,r=r,k=k,u=u,i=i,mid=mid,rec=rec)
                for v in (F(0),F(1,2),F(1)):
                    top=step(r,rec,v)
                    terminal=F(2*digit(top,w)+1,2*w)
                    for xx in (F(i,n),F(i+1,n)):
                        target=step(r,xx,u)
                        check(abs(target-mid)<=(r/n+s)/2)
                        check(abs(step(r,target,v)-terminal)<=(r*r/n+r*s/k+F(1,w))/2)
                        coords+=1
        cases+=1
    check(len(peak_memo)==sum([1,2,3,5,16]))
    return dict(cases=cases,slots=slots,suffix_coordinates=coords,
                seen_memo_entries=len(peak_memo),outside_unit=saturated,
                first_outside=first_clip)


if __name__=="__main__":
    block=[finite(r) for r in [F(1,2),F(2,3),F(3,4),F(4,5),F(9,10)]]
    chosen=block[2]["categories"]
    check(chosen["first"]["D94"]==F(23,32))
    check(chosen["first"]["D95"]==F(17,32))
    check(chosen["second"]["D95"]==F(5,8))
    output=dict(cells=pin(),replay=replay(),scales=price(),traps=proof_traps(),
                finite=block,phase=phase_grid())
    print(json.dumps(output,sort_keys=True,indent=2,default=str))

