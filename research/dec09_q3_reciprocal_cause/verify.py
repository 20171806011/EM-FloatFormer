#!/usr/bin/env python3
"""Exact observation-menu, timing, and phase-lift audit (no measurements)."""
from fractions import Fraction as Q
from itertools import product

ROWS={
    'F':(1,0,0,1,1), 'R':(0,1,1,0,1),
    'A':(1,1,0,0,0), 'B':(0,0,1,1,0),
    'U':(1,0,0,0,0), 'V':(0,0,1,0,0)}
GOALS=[tuple(int(j==i) for j in range(5)) for i in (0,4,3)]

def rank(M):
    rows=list(map(lambda r:list(map(Q,r)),M))
    k=0
    for j in range(5):
        p=next((p for p in range(k,len(rows)) if rows[p][j]),None)
        if p is not None:
            rows[k],rows[p]=rows[p],rows[k]
            rows[k]=[t/rows[k][j] for t in rows[k]]
            for i in range(k+1,len(rows)):
                if rows[i][j]:
                    q=rows[i][j]
                    rows[i]=[a-q*b for a,b in zip(rows[i],rows[k])]
            k+=1
    return k

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def menu():
    mag={frozenset(t) for t in ('BUV','RAUV','RABU','RABV')}
    pha={frozenset(t) for t in ('BUV','RAUV')}
    total=0
    for mask in product((False,True),repeat=5):
        extras=frozenset(n for bit,n in zip(mask,'RABUV') if bit)
        rows=[ROWS[n] for n in sorted(extras|{'F'})]
        good_mag=any(a<=extras for a in mag)
        good_pha=any(a<=extras for a in pha)
        assert (rank(rows)==rank(rows+GOALS))==good_mag
        if 'U' not in extras and 'V' not in extras:
            assert (rank(rows)==rank(rows+[GOALS[1]]))==set('RAB').issubset(extras)
        for n in (2,4,6):
            lookup=set()
            for x in product(range(n),repeat=5):
                if all(dot(r,x)%n==0 for r in rows):
                    lookup.add((x[0],x[4],x[3]))
                total+=1
            assert (lookup=={(0,0,0)})==good_pha
            if set('RAB').issubset(extras):
                assert all((2*x[1])%n==0 for x in lookup)
                if ('U' in extras)^('V' in extras):
                    assert len(lookup)==2
    assert [dot(r,x)%2 for x in ((0,0,0,0,1),(0,0,1,1,0))
            for r in (ROWS['F'],ROWS['R'],ROWS['A'],ROWS['B'],ROWS['U'])]==[1,1,0,0,0]*2
    return total

def sign(x): return (x>0)-(x<0)

def effects(u,t):
    f,r,a,b=t
    return (u[0](f)+u[3](f)+u[4](f),u[2](r)+u[1](r)+u[4](r),
            u[0](a)+u[1](a),u[2](b)+u[3](b))

def target_radius(times,t0,slew,noise):
    f,r,a,b=times
    x,y,z,w,p=slew
    return (x*abs(f-a)+y*abs(r-a)+z*abs(r-b)+w*abs(f-b)
            +p*(abs(f-t0)+abs(r-t0))+sum(noise))/2

def make_null(times,t0,slew,noise,sgn):
    f,r,a,b=times
    x,y,z,w,p=slew
    der=(x*sign(f-a),y*sign(r-a),z*sign(r-b),w*sign(f-b))
    path=lambda s: sgn*p*abs(s-t0)
    centered=tuple(lambda s,d=d:sgn*d*(s-t0) for d in der)+(path,)
    ef,er,ea,eb=(sgn*d*sign0 for d,sign0 in zip(noise,(1,1,-1,-1)))
    f0,r0,a0,b0=(-t-e for t,e in zip(effects(centered,times),(ef,er,ea,eb)))
    pv=(f0+r0-a0-b0)/2
    offset=(Q(0),a0,b0-f0+pv,f0-pv,pv)
    out=tuple(lambda s,u=u,c=c:u(s)+c for u,c in zip(centered,offset))
    assert tuple(a+b for a,b in zip(effects(out,times),(ef,er,ea,eb)))==(0,0,0,0)
    for maxs, fn in zip(slew,out):
        for i,j in product((*times,t0),repeat=2):
            assert abs(fn(i)-fn(j))<=maxs*abs(i-j)
    return out[-1](t0)

def times():
    tests=timing=0
    for f,r,a,b in product(map(Q,range(-2,3)),repeat=4):
        for t0,Ls in product((Q(0),Q(1,2),f),((1,4,3,2,1),(3,0,1,5,4),(0,0,0,0,0))):
            noise=(Q(1,8),Q(3,7),Q(0),Q(1,5))
            radius=target_radius((f,r,a,b),t0,Ls,noise)
            assert make_null((f,r,a,b),t0,Ls,noise,1)==-radius
            assert make_null((f,r,a,b),t0,Ls,noise,-1)==radius
            tests+=1
    for f,r,x,y in product(range(-3,4),range(-3,4),range(5),range(5)):
        lo=min(x,y)*abs(f-r)
        for t in range(-5,6):
            assert x*abs(f-t)+y*abs(r-t)>=lo
        t=f if x>=y else r
        assert x*abs(f-t)+y*abs(r-t)==lo
        timing+=1
    return tests,timing

def circular():
    n,period=120,60
    def d(x,y):
        k=(x-y)%n
        return min(k,n-k)
    branch_table={}
    for r,a in product(range(period//2),range(period)):
        branches=[{k for k in range(n) if d(a+s*period,k)<=r} for s in (0,1)]
        assert all((d(2*k,2*a)<=2*r)==(k in (branches[0]|branches[1])) for k in range(n))
        branch_table[r,a]=branches
    panels=0
    for h in range(period+1):
        history={k for k in range(n) if d(k,0)<=h}
        for r in range(period//2):
            seen=False
            for a in range(period):
                branches=branch_table[r,a]
                mixed=bool(history&branches[0]) and bool(history&branches[1])
                seen|=mixed
                panels+=1
            assert seen==(h+r>=period//2)
    return panels

if __name__=='__main__':
    count=menu()
    skew,plans=times()
    print(f"PASS all 32 exact real-log menu ranks and {count:,} even-phase-grid worlds")
    print(f"PASS skew saturation in {skew:,} schedules and {plans:,} faster-leg placement panels")
    print(f"PASS independent circular branch reports, including equality: {circular():,}")
