"""Exact CPU checks independent of the Lean proofs. No simulation or floating point."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from json import dumps
from math import prod


def scalar_survival():
    # Prescribed good sets at four successive dates, all possible sets on three atoms.
    # Surviving words can check the date-specific condition as long as they are still on track.
    total=tight=0
    prob=(1,2,4)
    def mass(mask):
        return sum(v for i,v in enumerate(prob) if (mask>>i)&1)
    for choices in product(range(8),repeat=4):
        total+=1
        same=mass(choices[0]&choices[1]&choices[2]&choices[3])
        fresh=prod(mass(c) for c in choices)
        assert fresh*(14-same)<=7**5
        tight+=fresh*(14-same)==7**5
    return dict(checks=total,equality=tight)


def truth(rows):
    # Initial name zero, binary input and identity binary terminal map.
    v=(0,)
    for row in rows:
        v=tuple(row[2*s+b] for s in v for b in (0,1))
    return v


def exhaustive():
    tables=list(product(range(2),repeat=4))
    laws=words=passed=saturated=below=0
    for x,y in combinations(tables,2):
        for t in range(2,7):
            tapes=[(ds.count(0),truth([x if b==0 else y for b in ds]))
                   for ds in product((0,1),repeat=t)]
            words+=len(tapes)
            for den in (2,100,1000):
                laws+=1
                distribution=Counter()
                for k,z in tapes:
                    distribution[z]+=(den-1)**k
                assert sum(distribution.values())==den**t
                for f,count in distribution.items():
                    if count*100<99*den**t:continue
                    passed+=1
                    j=next((n for n in range(1,t) if
                            len({f[i:i+(1<<(t-n))] for i in range(0,1<<t,1<<(t-n))})==2),None)
                    if j is None:continue
                    saturated+=1
                    k=max((j+t-j-1)//(t-j),(t-j+j-1)//j)
                    e=1-Q(count,den**t)
                    a=(1-e)**(k+1)
                    mass=Q((den-1)*int(f==tapes[0][1])+int(f==tapes[-1][1]),den)
                    below+=mass<1
                    assert 4*e<a and mass>=1-2*e/(a-2*e) and mass>=Q(23,24)
    return dict(laws=laws,tapes=words,high_probability_targets=passed,
                saturated=saturated,nontrivial_fixed_mass=below)


def edge(j):
    # Three letters: hold, advance, return to zero. Last key of final name
    # differs on the second atom; the difference is not reachable before date j+1.
    w=j+1
    d=[(i,min(w-1,i+1),0) for i in range(w)]
    b=d[:-1]+[(j,j,1)]
    states={0}
    for i in range(j):
        assert j not in states
        assert all(d[z]==b[z] for z in states)
        states={y for z in states for y in d[z]}
    assert len(states)==w and len(set(d))==w and d[j]!=b[j]
    # Identity terminal decoder. All words correct iff the last table equals d.
    rho=Q(99,100)
    beta=rho**(j+1)
    assert beta>4*(1-rho)
    assert rho>=1-2*(1-rho)/(beta-2*(1-rho))
    return dict(width=w,length=w,split=j,alphabet=3,terminal_labels=w,
                fixed_mass=str(rho),iid_mass=str(rho))


def ratio():
    results=[]
    for k in [1,9,64,100,200,319,320]:
        a=Q(99,100)**(k+1)
        assert (a>Q(4,100))==(k<=319)
        b=1-Q(2,100)/(a-Q(2,100))
        results.append(dict(K=k,passes=a>Q(4,100),lower_ppm=max(0,int(b*10**6))))
    assert Q(99,100)**65>=Q(1,2)
    assert 1-Q(2,100)/(Q(1,2)-Q(2,100))==Q(23,24)
    assert Q(99,100)**320>=Q(401,10000)
    assert 1-Q(2,100)/(Q(401,10000)-Q(2,100))==Q(1,201)
    return results


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be active.')
    print(dumps(dict(survival=scalar_survival(),small=exhaustive(),
                     larger=[edge(i) for i in [64,319]],ratios=ratio()),
                sort_keys=True,indent=2))
