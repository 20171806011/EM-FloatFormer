"""Deterministic rational checks for autonomous calibration, no Monte Carlo."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from functools import lru_cache
import json

def need(ok, cause):
    if not ok:
        raise ValueError(cause)

A, C = F(7,16), F(9,16)
mid=F(1,2)
grid=(A,mid,C)

def forest_arrows(f):
    # d=0,1 -> the next state. d=2 -> stop in the current state.
    out=[]
    for directions in product(range(3),repeat=len(f)):
        ends=[]
        for x in range(len(f)):
            for _ in f:
                d=directions[x]
                if d==2:
                    ends.append(x)
                    break
                x=f[x][d]
            else:
                break
        if len(ends)==len(f):
            out.append((directions,ends))
    return out

def forests():
    W=3
    horizon=13
    machines=survive=balances=overlaps=peaks=transient=0
    labels=((0,1,2),(0,0,1))
    geo=(F(1,2),F(9,10))
    for row in product(range(W),repeat=2*W):
        machines+=1
        f=tuple(zip(row[::2],row[1::2]))
        arrows=forest_arrows(f)
        survive+=len(arrows)
        # Remove any state that can ever change its label under either bit.
        closed={}
        for g in labels:
            z=set(range(W))
            while True:
                u={x for x in z if all(y in z and g[y]==g[x] for y in f[x])}
                if u==z:
                    break
                z=u
            closed[g]=z
        maxima={(s,g):[F(0)]*(max(g)+1) for s in geo for g in labels}
        for p in grid:
            a,b=p.numerator,p.denominator
            fixed=[1,0,0]
            for _ in range(horizon):
                nxt=[0]*W
                for x,(d,u) in enumerate(f):
                    nxt[d]+=(b-a)*fixed[x]
                    nxt[u]+=a*fixed[x]
                fixed=nxt
            need(sum(fixed)==b**horizon,'fixed law')
            for s in geo:
                u,v=s.numerator,s.denominator
                wt=(u*(b-a),u*a,(v-u)*b)
                num=[[0]*W for _ in f]
                for (i,j,k),ends in arrows:
                    mass=wt[i]*wt[j]*wt[k]
                    for x,r in enumerate(ends):
                        num[x][r]+=mass
                den=sum(num[0])
                need(den>0 and all(sum(line)==den for line in num),'common denominator')
                for x,(lo,hi) in enumerate(f):
                    for y in range(W):
                        need(v*b*num[x][y]==(v-u)*b*den*(x==y)
                             + u*((b-a)*num[lo][y]+a*num[hi][y]),'resolvent')
                        balances+=1
                for g in labels:
                    cover=sum(fixed[x] for x in closed[g])
                    overlap=0
                    for j in range(max(g)+1):
                        x=sum(fixed[t] for t in range(W) if g[t]==j)
                        y=sum(num[0][t] for t in range(W) if g[t]==j)
                        overlap+=min(x*den,y*b**horizon)
                        mx=maxima[s,g]
                        mx[j]=max(mx[j],F(y,den))
                    need(overlap*v**horizon>=u**horizon*den*cover,'sealed coverage')
                    overlaps+=1
                    transient+=int(0<cover<b**horizon)
        for mx in maxima.values():
            need(sum(mx)**2<=4*W,'finite peaks')
            peaks+=1
    need(transient>0,'degenerate coverage audit')
    return dict(W=W,m=horizon,machines=machines,row_assignments=machines*27,
                acyclic=survive,bellman_cells=balances,coverage_checks=overlaps,
                mixed_cover_checks=transient,finite_peak_checks=peaks,
                p=list(map(str,grid)),s=list(map(str,geo)),readouts=labels)

def c(i,t):
    return mid+F(t,16*2**i)

def tau(i,t,h):
    return c(i,t)+F(2*h-1,64*2**i)

@lru_cache(maxsize=None)
def digits(th,B):
    # Test floor(j*a) with exact integers, even when a<0.
    b,v=th.numerator,th.denominator
    z=0
    result=[0]  # position 0 is unused
    n=d=1
    for j in range(1,2*B):
        n*=b
        d*=v-b
        if n*b>=d*v:
            delta=1
            n*=b
            d*=v
        elif n>=d:
            delta=0
        else:
            delta=-1
            n*=v
            d*=b
        need(n>=d and n*b<d*v,'floor recurrence')
        z+=delta
        result.append(delta)
        if j%64==0 or j in (1,2*B-1):
            # Independently compare (th/(1-th))**j * th**k against 1.
            def le(k):
                return b**(j+k)*v**max(-k,0)>=(v-b)**j*v**max(k,0)
            need(-j<=z<=j and le(z) and not le(z+1),'integer logit floor')
    return tuple(result)

def move(e,x,y):
    if x:
        return 0 if e==1 and not y else 1
    return 0 if e==-1 and not y else -1

def exact_tests():
    D=2
    trials=sites=tied=letters=0
    data=[]
    for i in range(D):
        d=D-i
        B=512*2**i*d
        for t,h in product(range(1-2**i,2**i),(0,1)):
            th=tau(i,t,h)
            e=digits(th,B)
            letters+=len(e)-1
            data.append(dict(i=i,t=t,second=h,B=B,tau=str(th),
                            counts=[e[1:].count(x) for x in (-1,0,1)]))
            for p in sorted(set(grid+(th,))):
                trials+=1
                tied+=int(p==th)
                a,b=p.numerator,p.denominator
                # Ordered-pair masses under both tosses; no external coins.
                mass={}
                for r in (-1,0,1):
                    j=[0,0,0]
                    for x,y in product((0,1),repeat=2):
                        j[1+move(r,x,y)]+=(a if x else b-a)*(a if y else b-a)
                    v=(b-a)*(a if r==-1 else b)
                    u=a*(a if r==1 else b)
                    need(j==[v,b*b-u-v,u] and 8*min(u,v)>=b*b,'pair masses')
                    mass[r]=u,v
                # Scale all potentials to integers; no logarithm, no simulation.
                w=[a**(4*B)*b**(2*B)]
                for r in e[1:]:
                    u,v=mass[r]
                    y,rem=divmod(w[-1]*v,u)
                    need(rem==0 and y>0,'harmonic scale')
                    w.append(y)
                total=sum(w)
                half=sum(w[:B])
                wrong=half if p<th else total-half
                s=(1-max(p,th))/(1-min(p,th))
                need(wrong*s.denominator**B<=3*total*s.numerator**B,'half error')
                prefix=0
                for j in range(1,2*B):
                    prefix+=w[j-1]
                    u,v=mass[e[j]]
                    need(u*w[j]==v*w[j-1],'harmonic row')
                    if p>=th:
                        need(64*B*u*w[j]>=b*b*(total-prefix),'right exit before return')
                    if p<=th:
                        need(64*B*v*w[j-1]>=b*b*prefix,'left exit before return')
                    sites+=1
    return dict(D=D,table=data,integer_digits=letters,comparisons=trials,
                at_threshold=tied,sites=sites)


def automaton(D,scale):
    # Real state ID, including the half pair, node, phase and lattice site.
    def width(i):
        return scale*2**i*(D-i)
    def start(i,t,h=0):
        if i==D:
            return i,t
        return i,t,h,width(i),-1
    def step(s,bit):
        if len(s)==2:
            return s
        i,t,h,j,first=s
        if first<0:
            return i,t,h,j,bit
        B=width(i)
        val=j+move(digits(tau(i,t,h),B)[j],first,bit)
        if 0<val<2*B:
            return i,t,h,val,-1
        if h==0 and val:
            return start(i,t,1)
        u=(1 if val else 0) if h else -1
        return start(i+1,2*t+u)
    keys=[start(0,0)]
    lut={keys[0]:0}
    table=[]
    for s in keys:
        row=[]
        for bit in (0,1):
            y=step(s,bit)
            if y not in lut:
                lut[y]=len(keys)
                keys.append(y)
            row.append(lut[y])
        table.append(tuple(row))
    K=2**D
    need(len(table)==2*K-1+sum((2*2**i-1)*6*(2*width(i)-1) for i in range(D)),
         'state inventory')
    out=[c(s[0],s[1]) for s in keys]
    need(len(set(out))==2*K-1,'label codebook')
    sealed={i for i,s in enumerate(keys) if len(s)==2}
    need(len(sealed)==2*K-1 and all(table[j]==(j,j) for j in sealed),'absorption')
    # Check one common table at every time, including odd terminal horizons.
    for p in grid:
        for i in range(D):
            for t in range(1-2**i,2**i):
                r=F(1,16*2**i)
                if abs(c(i,t)-p)>r:
                    continue
                for x,y in product((0,1),repeat=2):
                    if (abs(p-tau(i,t,0))>=r/4 and x!=(p>tau(i,t,0))) or (
                        x and abs(p-tau(i,t,1))>=r/4 and y!=(p>tau(i,t,1))):
                        continue
                    need(abs(c(i+1,2*t+(y if x else -1))-p)<=r/2,'child centre')
    return table,out,sealed

def dp_smoke():
    D=3
    scale=1 # reduced barrier, not the theorem constant 512
    table,out,sealed=automaton(D,scale)
    runs=[]
    for p in grid:
        dist={0:1}
        denom=1
        closed=F(0)
        for m in range(513):
            need(sum(dist.values())==denom,'mass')
            new=F(sum(n for w,n in dist.items() if w in sealed),denom)
            need(closed<=new,'irreversible')
            closed=new
            if m in (31,32,511,512):
                mse=sum(n*(out[w]-p)**2 for w,n in dist.items())/denom
                runs.append(dict(m=m,p=str(p),closed_floor_ppm=int(new*10**6),
                                 mse_floor_ppb=int(mse*10**9)))
            if m==512:
                break
            nxt=defaultdict(int)
            for w,n in dist.items():
                nxt[table[w][0]]+=n*(p.denominator-p.numerator)
                nxt[table[w][1]]+=n*p.numerator
            denom*=p.denominator
            dist=nxt
        need(0<new<1,'deadline is not an external stop')
    return dict(D=D,scale=scale,W=len(table),L=len(sealed),runs=runs)

def budgets():
    rows=[]
    for D in range(1,33):
        K=2**D
        st=2*K-1
        pilots=risk=prob=0
        for i in range(D):
            d=D-i
            B=512*2**i*d
            st+=6*(2*2**i-1)*(2*B-1)
            pilots+=8192*B*B*d
            prob+=F(2,2**(8*d))
            risk+=F(32*4**d,2**(8*d))
        need(st<=8192*K*K and pilots<=2**32*K*K,'resources')
        need(prob<=F(2,255) and risk<=F(32,63),'risks')
        if D in (1,2,3,8,16,32):
            rows.append(dict(D=D,states=st,labels=2*K-1,pilots=pilots))
    return dict(depths=32,sample_rows=rows)

if __name__=='__main__':
    print(json.dumps(dict(forests=forests(),comparators=exact_tests(),smoke=dp_smoke(),
                          budgets=budgets()),sort_keys=True,indent=2))

