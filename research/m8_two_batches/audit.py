from itertools import combinations, product


def price_closed(n):
    s = 0
    while (s+1)*(s+4)//2 <= n:
        s += 1
    return 2*n-s


def symmetric(n):
    options = [list(product((False,True),range(j+1))) for j in range(1,n+1)]
    best, count = 10**10, 0
    for first in product(*options):
        count += 1
        sunk = clean = dirty = 0
        for j,(center,leaves) in enumerate(first,1):
            sunk += center+leaves
            if center:
                dirty = max(dirty,j-leaves)
            else:
                if leaves:
                    dirty=max(dirty,1)
                if j>leaves:
                    clean+=j-leaves+1
        best=min(best,sunk+max(clean,dirty))
    return best,count


def direct(n):
    size = n*(n+3)//2
    E,cur = set(),0
    for j in range(1,n+1):
        E.update((1<<cur)|(1<<x) for x in range(cur+1,cur+j+1))
        cur+=j+1
    worlds = [0]+[1<<x for x in range(size)]+[(1<<x)|(1<<y)
                   for x,y in combinations(range(size),2)]
    best=size
    for first in range(1<<size):
        groups={}
        for w in worlds:
            groups.setdefault(first&w,[]).append(w)
        worst=0
        for group in groups.values():
            # Compute second-batch necessity just by opposite outputs on
            # otherwise identical complete transcripts.
            mandatory=0
            for a,b in combinations(group,2):
                if (a in E)!=(b in E) and (a^b).bit_count()==1:
                    mandatory |= a^b
            # Independently verify sufficiency against every row world.
            outputs={}
            for w in group:
                key=w&mandatory
                assert key not in outputs or outputs[key]==(w in E)
                outputs[key]=w in E
            worst=max(worst,mandatory.bit_count())
        best=min(best,first.bit_count()+worst)
    return best


total=0
for n in range(1,7):
    x,c=symmetric(n)
    total+=c
    assert x==price_closed(n)
    if n<=3:
        assert direct(n)==x
    print(f"n={n}: fixed={n*(n+3)//2}; two_batches={x}; adaptive={n+1}; cases={c}")
assert price_closed(7)==12
print(f"{total} symmetric first-batch types; full transcript oracle for n=1..3")
print("n=7: 35 fixed / 12 in two batches / 8 fully adaptive")
