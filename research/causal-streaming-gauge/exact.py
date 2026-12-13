"""Exact finite checks, no external data, floating point, or simulated model."""
import json
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

def check(test):
    if not test:
        raise ArithmeticError("finite certificate failed")

def ceil(n,d):
    return -(-n//d)

def splice():
    """All time-dependent binary transitions at width two, n=4.
    Initial states 0,1; final lookup identity.  Bit zero is lexically first."""
    valid = ordered = checks = cross = period = 0
    n,t = 4,2
    for tables in product(range(16), repeat=n):
        levels = [[0,1]]
        for a in tables:
            levels.append([a>>(2*w+b)&1 for w in levels[-1] for b in (0,1)])
        def symmetric(q):
            s=levels[q]
            return all(s[i*2**q+k] == s[i*2**q+(1<<k.bit_count())-1]
                       for i in (0,1) for k in range(2**q))
        if not symmetric(n):
            continue
        valid += 1
        ordered += not all(symmetric(q) for q in range(1,n))
        g = [[levels[-1][i*2**n+(1<<k)-1] for k in range(n+1)] for i in (0,1)]
        nodes=[(i,k,levels[t][i*(1<<t)+((1<<k)-1)*(1<<(t-k))])
               for i in (0,1) for k in range(t+1)]
        for j,(i,k,v) in enumerate(nodes):
            for u,l,w in nodes[j+1:]:
                if v!=w: continue
                cross += i!=u
                period += i==u
                for s in range(n-t+1):
                    check(g[i][k+s]==g[u][l+s])
                    checks+=1
    check(0<ordered<valid<16**n and period and cross)
    return dict(machines=16**n,final_symmetric=valid,internal_order_sensitive=ordered,
                equalities=checks,aligned_merges=cross,periodic_merges=period)

def centered(n,a,d,lo,hi):
    """Bin(n,a/d) likelihood numerators, inclusive support [lo,hi]."""
    w=comb(n,lo)*a**lo*(d-a)**(n-lo)
    for k in range(lo,hi+1):
        yield w
        if k!=hi:
            w,r=divmod(w*(n-k)*a,(d-a)*(k+1))
            check(not r)

def shifted():
    rows=[]
    for n,C,rho in [(4096,1,1),(25600,4,32)]:
        H=isqrt(n*C)//64
        # C <= 1+ln(rho) <= C+1/2; the floor is the same over this interval.
        rbits=rho.bit_length()-1
        lo=sum(F(1,j*2**j) for j in range(1,11))
        hi=lo+F(1,11*2**10)
        check(rho==2**rbits and C<=1+rbits*lo and 1+rbits*hi<=C+F(1,2))
        check(n>=4096*(1+rbits*hi) and n*(C+F(1,2))<4096*(H+1)**2)
        d=96
        pts=[42,43,45,46,48,49,51,52,54]
        r=isqrt(n)//4
        total=d**n
        masses={}
        for a in pts:
            lo=n*a//d-r-H-2
            hi=n*a//d+r+H+2
            masses[a]=dict(enumerate(centered(n,a,d,lo,hi),lo))
        count=0
        least=total
        for a,b in product(pts, repeat=2):
            if a==b: continue
            for u in range(-H,H+1):
                delta=n*b//d-n*a//d+u
                z=0
                for k,v in masses[a].items():
                    if abs(d*k-n*a)>d*r: continue
                    check(3*n<=8*(k+delta)<=5*n)
                    z+=min(v,masses[b][k+delta])
                check(128*rho*z>=total)
                least=min(least,z)
                count+=1
        rows.append(dict(n=n,H=H,C_lower=C,rho_bound=rho,comparisons=count,
                         min_overlap_floor_per_million=least*10**6//total))
    return rows

def counters():
    lo=sum(F(1,j*2**j) for j in range(1,11))
    hi=lo+F(1,11*2**10)
    cases=[]
    for bits,n,L in [(7,4096,16384),(16,256,131072)]:
        for mode in ('U','P'):
            M=2**bits
            lm,lp=1+bits*lo,1+bits*hi
            k=isqrt(int(lm))+1
            check((k-1)**2<lm<=lp<k*k and n>=lp)
            g=k-1 if mode=='U' else 1
            h=M//g
            N=h*g
            W=4*h*n
            s=isqrt(n)
            check(s*s==n)
            B=16*k*s
            scale=2*N
            cap=n+(g-1)*s
            check(M<=W and L<=W and (cap+1)*h<=W)
            d=96
            total=d**n
            worst=0
            paths=near=far=alias=change=0
            for a in range(42,55):
                # Old address (c,v), with v physically embedded in the count.
                slot=n*a*N//(d*B)
                b,z=divmod(slot,N)
                c,v=divmod(z,g)
                check(0<=c<h and 0<=v<g and (mode!='P' or c==z))
                check(abs(n*a*scale-d*(2*slot+1)*B)<=d*B)
                S=risk=raw=0
                for x,mass in enumerate(centered(n,a,d,0,n)):
                    S+=mass
                    U=v*s+x
                    check(U<=cap)
                    candidates=[]
                    for other in range(g):
                        beta=(2*(c*g+other)+1)*B
                        block=(scale*(U-other*s)-beta)//(B*scale)
                        for j in (block,block+1):
                            zp=j*B*scale+beta
                            candidates.append((abs(zp+scale*(other*s-U)),j,other,zp))
                    _,bp,vp,zp=min(candidates)
                    error=abs(zp*d-n*a*scale)
                    fluct=abs(x*d-n*a)
                    if 8*fluct<=B*d:
                        check(bp==b and error*s<=B*(3*d*s+4*fluct))
                        near+=1
                    else:
                        check(error<=4*scale*fluct)
                        far+=1
                    alias+=bp!=b
                    change+=vp!=v
                    paths+=1
                    raw+=mass*error**2
                    # Clip to I and use nearest one of L midpoints.
                    y=max(0,min(L-1,((16*zp-7*n*scale)*L)//(2*n*scale)))
                    risk+=mass*(d*(7*L+2*y+1)-16*L*a)**2
                check(S==total and raw<=8*total*(2*B*d)**2)
                prob=F(risk,total*(16*L*d)**2)
                check(prob<=16*F(B,N*n)**2+F(1,128*L**2))
                worst=max(worst,prob)
            check(far and near and (not change if mode=='P' else change>0))
            if n==4096: check(alias)
            cases.append(dict(mode=mode,n=n,M=M,W=W,L=L,k=k,g=g,h=h,
                              allocated=h*(cap+1),tested_counts=paths,near=near,
                              far=far,block_changes=alias,offset_changes=change,
                              scalar_mse_grid_ceiling_per_trillion=ceil(worst.numerator*10**12,worst.denominator)))
    # Simultaneous old aliases and actual address pooling; no 2^n path enumeration.
    n=2**18
    M=128
    s=isqrt(n)
    B=16*3*s
    g=2
    x=7*n//16
    r=ceil(x*M,B)
    if r%g: r+=1
    centers=[(2*(r+j*M+v)+1)*B for j in (0,1) for v in (0,1)]
    check(min(centers)*16>=7*(2*M*n) and max(centers)*16<=9*(2*M*n))
    names=[divmod((z//B//2)%M,g) for z in centers]
    check(names[0]==names[2] and names[1]==names[3] and names[0]!=names[1])
    states=[]
    for (c,v),bit in zip(names,(1,0,1,0)):
        u=v*s
        for _ in range(s):u=min(n+s,u+bit)
        states.append((c,u))
    check(len(set(states))==1)
    return dict(cases=cases,packed_example=dict(n=n,old=names,after_s=states,steps=s))

def clocked():
    """Exact likelihood propagation on *all words* by absorbing-stage DP."""
    out=[]
    d=32
    for L in (2,3,4,5):
        N=64*L**2
        W=3*L+1
        worst=0
        checks=0
        for a in range(14,19):
            p=F(a,d)
            alive=F(1)
            law=[]
            for j in range(1,L):
                # Encoded addresses: live 0..2L, pass 2L+1, buckets 2L+2..3L.
                tau=F(7,16)+F(j,8*L)
                check((N*tau).denominator==1)
                upper=2*L+1
                stop=upper+j
                check(stop<W)
                row={L:1}
                for t in range(1,N+1):
                    delta=int(t*tau)-int((t-1)*tau)
                    new={}
                    for u,w in row.items():
                        for b,r in enumerate((d-a,a)):
                            if u>=upper: y=u
                            else:
                                y=u+b-delta
                                if y<0:y=stop
                                if t==N:y=upper if y>=L and y!=stop else stop
                            check(0<=y<W)
                            new[y]=new.get(y,0)+r*w
                    row=new
                check(sum(row.values())==d**N and set(row)=={stop,upper})
                prob=F(row[stop],d**N)
                law.append(alive*prob)
                alive*=1-prob
            law.append(alive)
            check(sum(law)==1)
            truth=min(L-1,int((p-F(7,16))*8*L))
            risk=0
            for j,w in enumerate(law):
                k=abs(truth-j)
                if k: check(w<=2*F(2,3)**(k-1))
                risk+=w*(p-F(7*L+2*j+1,16*L))**2
                checks+=1
            check(16*risk<=F(67,L**2))
            worst=max(worst,risk)
        out.append(dict(L=L,W=W,n=N*(L-1),bucket_checks=checks,
                        scalar_mse_grid_ceiling_per_trillion=ceil(worst.numerator*10**12,worst.denominator)))
    return out

if __name__=='__main__':
    print(json.dumps(dict(splice=splice(),shifted=shifted(),counters=counters(),clocked=clocked()),
                     indent=2,sort_keys=True))

