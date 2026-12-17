"""Independent exact checks. No NumPy, statistical sampling or floating point."""
from collections import Counter
from fractions import Fraction
from itertools import product
from json import dumps


def target(x,n,m):
    # Direct run-parity definition, independent of the Lean token grammar.
    trailing = len(x)-len(x.rstrip('0'))
    chunks=x.rstrip('0').split('0')
    if any(len(c)%2 for c in chunks[:-1]):
        return None
    if len(chunks[-1])%2==0:
        return 1
    if trailing<=n:
        return 0
    if trailing>=m:
        return 1
    return None


def cube(n,m,t):
    # One bit per test word. Clockwise tape updates operate on all bits together.
    words=[format(i,f'0{t}b') for i in range(2**t)]
    outcomes=[target(w,n,m) for w in words]
    yes=sum(1<<i for i,y in enumerate(outcomes) if y==1)
    no=sum(1<<i for i,y in enumerate(outcomes) if y==0)
    valid=yes|no
    assert yes and no
    columns=[sum(1<<i for i,w in enumerate(words) if w[j]=='1') for j in range(t)]
    # Truth-table code: bit 2*z+x gives next state on old state z and digit x.
    def step(z,x,d):
        return (((~z&~x) if d&1 else 0) | ((~z&x) if d&2 else 0) |
                ((z&~x) if d&4 else 0) | ((z&x) if d&8 else 0)) & valid
    def safe(d):
        return bool((d&1) ^ ((d>>2)&1))
    # Every one of 16^t table sequences. The counter stores exact multiplicities.
    counts=[]
    for init in [0,valid]:
        cur=Counter({(init,0):1})
        for x in columns:
            nxt=Counter()
            for (z,k),freq in cur.items():
                for d in range(16):
                    nxt[step(z,x,d),min(k+1,m) if safe(d) else 0]+=freq
            cur=nxt
        assert sum(cur.values())==16**t
        # Both nonconstant decoders; constants cannot output both classes.
        for want in [yes,no]:
            assert not any(z==want and not n<=k<m for z,k in cur)
            counts.append(sum(freq for (z,k),freq in cur.items() if z==want))
    assert sum(counts)>0
    # Independent direct enumeration for the tight two-table family.
    victories=[0]*(t+1)
    for tape in product((6,7),repeat=t):
        z=valid
        for x,d in zip(columns,tape):
            z=step(z,x,d)
        capped=tape[-n:]==(6,)*n and 7 in tape[-m:]
        assert (z==yes)==capped
        if z==yes:
            victories[tape.count(6)]+=1
    for den in range(1,10):
        for num in range(den+1):
            w=sum(c*num**k*(den-num)**(t-k) for k,c in enumerate(victories))
            p=Fraction(num,den)
            assert Fraction(w,den**t)==p**n-p**m
    return dict(n=n,m=m,t=t,legal=valid.bit_count(),all_tables=16**t,
                winners_by_interface=counts,canonical_tapes=2**t,
                canonical_winners=sum(victories))


def deterministic(n,m):
    # All zero/one unary maps on w=n+1 names. Relabel the start as 0.
    # We even allow picking an output coloring separately for each machine.
    # A conflict on the one-marker sublanguage already suffices for rejection.
    w=n+1
    t=m+w*w+w
    total=survive=0
    unary=list(product(range(w),repeat=w))
    for f in unary:
        paths=[]
        for s in range(w):
            path=[s]
            for _ in range(t):
                path.append(f[path[-1]])
            paths.append(path)
        for g in unary:
            total+=1
            short={paths[g[paths[0][t-k-1]]][k] for k in range(n+1)}
            if all(paths[g[paths[0][t-k-1]]][k] not in short for k in range(m,t)):
                survive+=1
    assert total==w**(2*w) and survive==0
    return dict(n=n,m=m,t=t,width=w,tables=total,admitting_any_decoder=survive)


def replay(n,m):
    # Exact multiplicity DP for every word, including the true 99% parameters.
    # -1 means all completed/current runs are even, 0 means an open odd run,
    # 1..m the trailing zero count following it, capped at m.
    t=m+(n+1)**2+n+1
    high=n+1
    cur={(-1,high,1):1}
    for date in range(1,t+1):
        nxt={}
        for (age,z,b),count in cur.items():
            # digit 0
            nxt_age=-1 if age<0 else min(m,age+1)
            q=(nxt_age,min(z+1,high),1 if date==t-n else b)
            nxt[q]=nxt.get(q,0)+count
            # digit 1. A closed odd run cannot precede a later run of ones.
            if age<=0:
                q=(-1-age,0 if z==high else high,1-b)
                nxt[q]=nxt.get(q,0)+count
        cur=nxt
    good=[0,0]
    for (age,z,b),count in cur.items():
        if n<age<m:
            continue
        label=int(age==-1 or age==m)
        assert label==int(z==high)==b
        good[label]+=count
    assert min(good)>0 and good[1]>=2**(t//2)
    if t<=16:
        assert good==[sum(target(format(i,f'0{t}b'),n,m)==y for i in range(2**t))
                      for y in (0,1)]
    return dict(n=n,m=m,t=t,autonomous=n+2,clocked=2,counts_by_label=good)


def enough(n,m):
    d=m-n
    assert n>0 and d>0
    return 99**d*m**m<=100**d*n**n*d**d


def boundary(n):
    lo,hi=760*n,761*n
    assert not enough(n,lo) and enough(n,hi)
    while hi>lo+1:
        mid=(lo+hi)//2
        if enough(n,mid):
            hi=mid
        else:
            lo=mid
    # Independent rational choice: each of 115*n outcomes is equiprobable;
    # exactly one outcome sets the latch on digit zero.
    den=115*n
    m=761*n
    numerator=(den-1)**n*den**(m-n)-(den-1)**m
    assert 100*numerator>99*den**m
    return dict(n=n,last_m_below=lo,first_m_at_least_99=hi,
                rational_at_m=m,floor_success_times_1e12=(10**12*numerator)//den**m)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Require Python assertions.")
    cases=[(1,2,3),(1,3,4),(2,4,5),(1,4,6),(2,5,6)]
    result=dict(cubes=[cube(*v) for v in cases],
                deterministic=[deterministic(n,n+1) for n in (1,2,3)],
                real_horizons=[replay(*v) for v in [(1,2),(2,3),(3,4),(1,761),(2,1522)]],
                thresholds=[boundary(n) for n in (1,2,3,4,5,8,13,21,34)])
    print(dumps(result,sort_keys=True,indent=2))
