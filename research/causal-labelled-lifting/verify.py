"""Reproduce the finite labelled-lifting checks. Standard library, assertions on."""
from functools import lru_cache
from itertools import product, combinations, permutations
from fractions import Fraction
from math import ceil

assert __debug__

def family(n, a):
    assert n % a == 0 and n >= 1
    return tuple((tuple(range(t)),tuple(min(x+a,t) if t%a == 0 else t for x in range(t)))
                 for t in range(1,n+1))

@lru_cache(None)
def partitions(n,k):
    """All set partitions into <= k unnamed blocks; empty cells discarded."""
    if n == 0:
        return ((),)
    return tuple(v+(i,) for v in partitions(n-1,k)
                 for i in range(min(k,max(v,default=-1)+2)))

@lru_cache(None)
def advance(words, maps, cap):
    # Each input/old-label pair maps to one next label.
    entries = tuple(frozenset(f[x] for x in word)
                    for word in words for f in maps)
    out = set()
    for tags in partitions(len(entries),cap):
        cells = [set() for _ in range(1+max(tags))]
        for data,tag in zip(entries,tags):
            cells[tag].update(data)
        out.add(tuple(sorted(tuple(sorted(c)) for c in cells)))
    return out

def direct(world,caps):
    """No interval hull, trajectory cut or floor assumption is used here."""
    states = {((0,),)}
    for maps,cap in zip(world,caps):
        states = {s for words in states for s in advance(words,maps,cap)}
    return min(max(max(c)-min(c) for c in s) for s in states)

def domains(world):
    x={0}
    for maps in world:
        x={f[y] for y in x for f in maps}
        assert min(x)==0
        yield tuple(sorted(x))

def grids(domain,cap):
    return tuple((0,)+g for k in range(min(cap,len(domain)))
                 for g in combinations(domain[1:],k))

def block(world,caps):
    """Optimise on time-space marker grids, not on machines."""
    configs={frozenset({(0,0)})}
    for maps,cap,domain in zip(world,caps,domains(world)):
        nxt=set()
        prev=dict(zip(domain[1:],domain))
        for config in configs:
            endpoints={(f[x],f[y]) for x,y in config for f in maps}
            for marked in grids(domain,cap):
                closure=set(endpoints)
                for x,y in endpoints:
                    while x not in marked:
                        x=prev[x]
                        closure.add((x,y))
                nxt.add(frozenset(closure))
        configs=nxt
    return min(max(y-x for x,y in pairs) for pairs in configs)

def canonical(world,caps):
    """All floor policies, with midpoint shifted from the floor."""
    paths={frozenset({(0,0)})}
    for maps,cap,d in zip(world,caps,domains(world)):
        paths={frozenset((max(s for s in grid if s<=f[x]),f[y])
                         for x,y in path for f in maps)
               for grid in grids(d,cap) for path in paths}
    return min(max(y-x for x,y in pairs) for pairs in paths)

def compare(world,caps):
    x,y,z=direct(world,caps),block(world,caps),canonical(world,caps)
    assert x==y==z, (x,y,z,world,caps)
    return x

def small():
    maps=[f for f in product(range(3),repeat=3)
          if all(0<=y-x<=1 for x,y in zip(f,f[1:]))]
    assert len(maps)==8
    count=0
    for Fs in product(maps,repeat=3):
        world=tuple(((0,1,2),f) for f in Fs)
        for caps in product((1,2,3),repeat=3):
            compare(world,caps)
            count+=1
    print("direct vs cuts vs compiled floors, short monotone models:",count)
    trials=0
    table=[]
    for n in range(1,7):
        for a in range(1,n+1):
            if n%a:
                continue
            world=family(n,a)
            row=tuple(compare(world,(w,)*n) for w in range(1,4))
            table.append((n,a,row))
            assert row[0]==n
            assert row[1]==max(n//2,n-a)
            if n<=4:
                for v in product((1,2,3),repeat=n):
                    compare(world,v)
                    trials+=1
    print("constant caps 1,2,3: (n,a,exact terminal diameters)",table)
    print("additional variable-cap family checks:",trials)
    witness=next((n,D) for n in range(1,7) for D in range(2*n//3+1)
                 if any((direct(family(n,1),(w,)*n)<=D) !=
                        (direct(family(n,n),(w,)*n)<=D)
                        for w in (1,2,3)))
    assert witness==(3,1)
    print("count vs last reset first discrepancy (n,D):",witness)

def verify_grid(n,a,delta):
    m=n//a
    J=ceil(Fraction(1,2*m)/delta)
    if m*J>n+1:
        return 0
    top=m*J-1
    def label(s):
        return min(top,(J*s)//a)
    seen=0
    for t in range(1,n+1):
        for s in range(t):
            q=label(s)
            value1=min(s+a,t) if t%a==0 else t
            q1=min(top,q+J,(J*t)//a) if t%a==0 else label(t)
            assert q1==label(value1)
            seen+=1
    for i in range(n+1):
        q=label(i)
        assert abs(2*J*i - (2*q+1)*a) <= 2*J*n*delta
    return seen

def metric_test():
    trials=0
    steps=0
    for n in range(1,38):
        for a in range(1,n+1):
            if n%a: continue
            world=family(n,a)
            assert all(d==tuple(range(i+1))
                       for i,d in enumerate(domains(world),1))
            D={(x,y):y-x for x in range(n+1) for y in range(x,n+1)}
            for t in range(n,0,-1):
                D={(x,y):max(D[f[x],f[y]] for f in world[t-1])
                   for x in range(t) for y in range(x,t)}
                assert all(z==y-x for (x,y),z in D.items())
                trials+=len(D)
            for h in (3,4,5,8,13,17,24,37,101):
                steps+=verify_grid(n,a,Fraction(1,h))
    print("ordered-pair suffix checks, integer update rows:",trials,steps)
    print("1024 endpoint reset rows:",verify_grid(1024,1024,Fraction(1,3)))

def endpoint():
    m=1024
    D=(2*m)//3
    K=m-D
    assert (m+1+D)//(D+1)==2
    required=K*(K+1)
    floor=next(w for w in range(1,m+1) if w*(2*m+1-w)>=required)
    assert floor==59
    print("1024: (D,required,width58,width59,min allowed by bound)",
          D,required,58*(2*m+1-58),59*(2*m+1-59),floor)
    frac=1+Fraction(m,D+1)
    assert frac<Fraction(5,2)
    print("1024: fractional feasible peak (minima included)",frac)
    for n in range(1,60):
        d=2*n//3
        dp={(0,0):0}
        for t in range(1,n+1):
            nxt={}
            for (x,y),cost in dp.items():
                for b in (0,1):
                    key=x+b,y+b
                    nxt[key]=min(nxt.get(key,n+1),cost)
            for i in range(t,0,-1):
                for y in range(i,t+1):
                    if (i,y) in nxt:
                        nxt[i-1,y]=min(nxt.get((i-1,y),n+1),nxt[i,y]+1)
            dp=nxt
        assert min(c for (x,y),c in dp.items() if y-x>d)==d+1
    print("uniform fractional shortest-path certificates:",59)

def gray(x):
    return x^(x>>1)

def ungray(x):
    y=0
    while x:
        y ^= x
        x >>= 1
    return y

def gray_checks():
    cnt=0; mx=0
    for k in range(1,14):
        Q=1<<k
        for n in range(Q):
            assert ungray(gray(n))==n
            for j in range(k):
                for b in (0,1):
                    old=gray(n)
                    nxt=gray((n+(b<<j))%Q)
                    mx=max(mx,(old^nxt).bit_count())
                    diff=old^nxt^((1<<j)>>1)
                    assert diff.bit_count() <= 1
                    if b: assert diff.bit_count()==1
                    cnt+=1
    assert mx==2
    print("Gray old/new tick pairs; largest unmasked toggles:",cnt,mx)
    items=(('X',0),('Y',0),('Y',1),('Z',0),('Z',1))
    epochs=0; tapes=0
    for order in permutations(items):
        for values in product((0,1),repeat=len(items)):
            X=0; word=0; mask=0; exact=0
            for (c,j),b in zip(order,values):
                old=(X<<2)|word
                if c=='X':
                    X ^= b
                else:
                    prior=ungray(word^mask)
                    mask ^= (1<<j)>>1
                    word=gray((prior+(b<<j))%4)^mask
                    exact+=b<<j
                    assert ungray(word^mask)==exact%4
                assert (old^((X<<2)|word)).bit_count()<=1
                epochs+=1
            assert mask==0
            tapes+=1
    print("complete tagged streams; physical ticks:",tapes,epochs)
    successes=0
    for p in permutations(range(4)):
        if all((p[x]^p[y]).bit_count()<=1 for x,y in ((0,1),(0,2),(1,2))):
            successes+=1
    assert successes==0
    print("static two-bit injective embeddings of triangle:",successes)

if __name__=="__main__":
    small()
    metric_test()
    endpoint()
    gray_checks()
