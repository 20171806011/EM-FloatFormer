"""Exact CPU audits for ordered two-read coordination; standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random

BITS=(0,1)


def local_choices(a,b):
    return tuple(tuple(product(range(i[0],i[1]+1),range(j[0],j[1]+1)))
                 for i,j in zip(a,b))


def resources(seq):
    return (len(set(seq)),len({x[0] for x in seq}),len({x[1] for x in seq}))


def pareto(stuff):
    stuff=set(stuff)
    return {x for x in stuff if not any(y!=x and all(i<=j for i,j in zip(y,x)) for y in stuff)}


def dp(choices):
    state={p:{(1,1,1)} for p in choices[0]}
    for row in choices[1:]:
        new={}
        for p in row:
            costs=[]
            for q, old in state.items():
                if q[0]<=p[0] and q[1]<=p[1]:
                    inc=(p!=q,p[0]!=q[0],p[1]!=q[1])
                    costs.extend(tuple(a+b for a,b in zip(c,inc)) for c in old)
            if costs:
                new[p]=pareto(costs)
        state=new
    return pareto(c for starts in state.values() for c in starts)


def normal_form(choices,seq):
    """Independent case: reorder by last covered position then take prefix max."""
    rows=sorted(set(seq))
    bins={}
    for v in rows:
        hits=[i for i,opts in enumerate(choices) if v in opts]
        assert hits==list(range(hits[0],hits[-1]+1))
        bins[v]=hits[0],hits[-1]
    prev=(-1,-1)
    out=[]
    for i,opts in enumerate(choices):
        row=max((r for r in rows if bins[r][0]<=i),key=lambda r:(bins[r][1],r))
        assert row in opts
        prev=tuple(map(max,zip(prev,row)))
        assert prev in opts
        out.append(prev)
    assert all(i<=j for i,j in zip(resources(out),resources(seq)))
    assert {p[0] for p in out}<={p[0] for p in seq}
    assert {p[1] for p in out}<={p[1] for p in seq}


def audit_dp():
    exact=uncross=states=0
    lengths=range(3)
    coords=list(combinations_with_replacement(range(3),len(lengths)))
    families=[tuple(zip(p,q)) for p in coords for q in coords if all(x<=y for x,y in zip(p,q))]
    all_fam=list(product(families,repeat=2))
    rg=Random(20261214)
    for n in (4,5,6):
        for _ in range(70):
            def make():
                a=sorted(rg.randrange(4) for _ in range(n))
                b=sorted(rg.randrange(4) for _ in range(n))
                return tuple((min(i,j),max(i,j)) for i,j in zip(a,b))
            all_fam.append((make(),make()))
    for a,b in all_fam:
        choices=local_choices(a,b)
        costs=set()
        for seq in product(*choices):
            costs.add(resources(seq))
            states+=1
            if states%17==0:
                normal_form(choices,seq)
                uncross+=1
        assert dp(choices)==pareto(costs),(a,b,dp(choices),pareto(costs))
        exact+=1
    a=tuple((v,v) for v in [0,0,1,1,2,2])
    b=((0,0),(0,1),(0,1),(1,2),(1,2),(2,2))
    choices=local_choices(a,b)
    front=dp(choices)
    assert front=={(3,3,3),(4,3,2)}
    lower=tuple(min(q) for q in choices)
    assert resources(lower)==(5,3,3)
    assert resources(tuple(zip((0,0,1,1,2,2),(0,0,1,1,2,2))))==(3,3,3)
    assert resources(tuple(zip((0,0,1,1,2,2),(0,0,0,2,2,2))))==(4,3,2)
    print('DP vs unrestricted exhaustive rows:',exact,'ordered families;',states,'tables;',
          uncross,'separate normalization checks.')
    print('Six contexts: Pareto (old,intermediate route 0,route 1) =',sorted(front),
          'lower-endpoint choice =',resources(lower))


def condprob(success, guess, truth):
    return success if guess==truth else 1-success


def table(routes, good):
    s=Counter()
    for u,w,v0,v1 in product(BITS,repeat=4):
        ts=(u,w,v0,v1)
        for z,y,t in product(BITS,repeat=3):
            r=routes[z]
            sy=(F(3,4) if good[z] else F(5,8)) if r==z else F(1,2)
            sw=F(3,4) if r==u else F(1,2)
            p=F(1,16)*condprob(F(3,4),z,u)*condprob(sy,y,ts[2+r])*condprob(sw,t,w)
            s[(z,y,t),ts]+=p
    assert sum(s.values())==1
    return s


def audit_risks():
    records=0
    answers=tuple(product(BITS,repeat=3))
    for a0,a1,b0,b1 in product(BITS,repeat=4):
        rows=table((a0,a1),(b0,b1))
        extras=[F(0)]*4
        for z,y,t in answers:
            h=(z,y,t)
            mass=sum(p for (obs,_),p in rows.items() if obs==h)
            assert mass==F(1,8)
            want=(z,t,y,y)
            ref=(F(3,4),F(11,16),F(3,4) if z==0 else F(1,2),
                 F(3,4) if z==1 else F(1,2))
            r=(a0,a1)[z]; g=(b0,b1)[z]
            actual=(F(3,4),F(11,16) if r==z else F(9,16),
                    (F(3,4) if g else F(5,8)) if r==z==0 else F(1,2),
                    (F(3,4) if g else F(5,8)) if r==z==1 else F(1,2))
            for q in range(4):
                for report in BITS:
                    m=sum(p for (obs,ts),p in rows.items() if obs==h and ts[q]==report)
                    c=actual[q] if report==want[q] else 1-actual[q]
                    assert m==c/8
                    assert ref[q]/8-m>=0
                    records+=1
                extras[q]+=(ref[q]-actual[q])/8
        if (a0,a1)==(0,1):
            assert extras==( [0,0,F(1-b0,16),F(1-b1,16)] )
        else:
            assert extras[1]==F(int(a0!=0)+int(a1!=1),16)
    rows=table((0,1),(1,1))
    cost=[F(0)]*4
    vecs=set()
    for h in answers:
        z,y,t=h
        guess=(z,0 if (z,y)==(0,0) else t,y if z==0 else 0,y if z==1 else 0)
        vecs.add(guess)
        for q in range(4):
            cost[q]+=sum(p for (obs,ts),p in rows.items() if obs==h and ts[q]!=guess[q])
    assert len(vecs)==7
    assert tuple(cost[q]-v for q,v in enumerate((F(1,4),F(5,16),F(3,8),F(3,8))))==(0,F(3,64),0,0)
    print('Two strict noisy reads:',records,'exact conditional report cells;',
          '7 terminal names first attained at boundary 3/64 (ample old/action tags).')


def audit_real_bands_and_product():
    fixed=(0,0,1,1,2,2)
    modes=(((0,0),(0,0),(1,1),(1,1),(2,2),(2,2)),
           ((0,0),(0,1),(0,1),(1,2),(1,2),(2,2)))
    tight=(0,0,1,1,2,2)
    economical=(0,0,0,2,2,2)
    samples=0
    for shape in (tight,economical):
        for i in range(5):
            for a in range(33):
                u=F(a,32)
                left= u<=F(1,2)
                chosen=(fixed[i],shape[i]) if left else (fixed[i+1],shape[i+1])
                for z in BITS:
                    l0,h0=modes[z][i]
                    l1,h1=modes[z][i+1]
                    lo=l0+(l1-l0)*max(0,2*u-1)
                    hi=h0+(h1-h0)*min(1,2*u)
                    assert lo<=chosen[z]<=hi
                    samples+=1
    P={(0,0,0)}
    for B in range(1,65):
        P=pareto(tuple(a+b for a,b in zip(p,q))
                 for p in P for q in ((3,3,3),(4,3,2)))
        assert P=={(4*B-j,3*B,2*B+j) for j in range(B+1)}
    raw=tuple(product(BITS,repeat=3))
    named=0
    for t in (1,2,3):
        histories=tuple(product(raw,repeat=t-1))
        B=len(histories)
        for j in (0,B//2,B):
            old=set(); tags=[set(),set()]; saved=set()
            for k,p in enumerate(histories):
                shape=tight if k<j else economical
                for x in range(6):
                    row=(fixed[x],shape[x])
                    old.add((p,row))
                    for h in raw:
                        z,y,w=h
                        assert modes[z][x][0]<=row[z]<=modes[z][x][1]
                        tags[z].add((p,z,row[z]))
                        saved.add(p+(h,))
                        named+=1
            assert (len(old),len(tags[0]),len(tags[1]),len(saved))==(4*B-j,3*B,2*B+j,8*B)
    assert (28,24,20) in {(32-j,24,16+j) for j in range(9)}
    print('Continuous bands:',samples,'rational checks; product: 64 independent Pareto sums,',
          named,'compiled label/late-evidence transitions.')


if __name__=='__main__':
    audit_dp()
    audit_risks()
    audit_real_bands_and_product()
