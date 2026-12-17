"""Integer or rational finite checks only. No third-party solver required."""
import itertools as it
from collections import Counter
from fractions import Fraction as Q
from json import dumps
from math import prod


def tables(T):
    """All 16 binary transitions, one table per date across ALL 2^T words."""
    words=list(it.product(range(2), repeat=T))
    mask = (1<<len(words))-1
    digits=[sum(w[i]<<k for k,w in enumerate(words)) for i in range(T)]
    def apply(t,z,j):
        x=digits[j]
        return (((~z&~x) if t&1 else 0)|((~z&x) if t&2 else 0)|
                ((z&~x) if t&4 else 0)|((z&x) if t&8 else 0)) & mask
    def code(tape):
        z=0
        for j,t in enumerate(tape):
            z=apply(t,z,j)
        return z
    # Arbitrary initialization and complementing the decoder are covered by
    # name changes and complementing the output, respectively.
    fixed={code([t]*T) for t in range(16)}
    stationary=fixed|{mask^f for f in fixed}
    assert 0 in stationary and mask in stationary
    def active(f):
        return next((j+1 for j in range(T)
                     if any((f>>i^f>>(i^(1<<(T-1-j))))&1 for i in range(1<<T))),T+1)
    if T==2:
        pair={}
        for a,b in it.product(range(16),repeat=2):
            f=code([a,b])
            L,R=pair.setdefault(f,(set(),set()))
            L.add(a);R.add(b)
        assert all(not (u&v) for f,(u,v) in pair.items() if f not in stationary)
        assert sum(code(tape)==digits[0] for tape in it.product([10,12],repeat=2))==1
    if T%2==0:
        # toggles x_t xor state (table 6) and its complement (table 9).
        want=mask^__import__('functools').reduce(int.__xor__,digits)
        assert code([6]*T)!=want and code([9]*T)!=want
        assert 2*sum(code(tape)==want for tape in it.product([6,9],repeat=T))==2**T
    result=Counter({0:1})
    for j in range(T):
        nxt=Counter()
        for z,num in result.items():
            for t in range(16):
                nxt[apply(t,z,j)] += num
        result=nxt
    assert sum(result.values())==16**T
    essential={f:active(f) for f in result}
    laws=0
    largest=Q(0)
    for k in [2,3]:
        for support in it.combinations(range(16),k):
            for weights in ([(1,3),(1,1),(3,1)] if k==2 else [(1,1,1)]):
                laws+=1
                den=sum(weights)**T
                m=Counter({0:1})
                for j in range(T):
                    nxt=Counter()
                    for z,num in m.items():
                        for t,w in zip(support,weights):
                            nxt[apply(t,z,j)] += num*w
                    m=nxt
                assert sum(m.values())==den
                for f,num in m.items():
                    if f not in stationary:
                        largest=max(largest,Q(num,den))
                        assert (4 if T==2 else 2)*num <= den
                    if 2*num > den and essential[f]<T:
                        mode=support[weights.index(max(weights))]
                        assert code([mode]*T)==f
    return dict(T=T,words=len(words),tapes=16**T,distinct_truth_tables=len(result),
                autonomous_functions=len(stationary),laws=laws,largest_nonstationary=str(largest))


def lower_cover(m,T):
    # Every deterministic lower-width machine induces a multiset of prewrite
    # occupancy masks. Enumerate all such multisets, no recurrence estimates.
    # Initial name is distinguished. Other names can be permuted freely.
    W=m*(T-1)
    valid=[]
    for x in range(1<<(T-1)):
        if m**(x.bit_count())<=W:
            valid.append(x*2)
    lower=[m**j for j in range(T+1)]
    variants=survivors=0
    for b in it.combinations_with_replacement(valid, W-1):
        for a in valid:
            if m**(1+a.bit_count())>W:
                continue
            variants+=1
            masks=(a+1,)+b
            def pass_fan():
                for r in masks:
                    successors=(2*r)% (1<<T)
                    # Give every physical label a terminal role, a relaxation.
                    if sum(h&successors==successors for h in masks)<lower[r.bit_count()]:
                        return False
                return True
            if pass_fan():
                survivors+=1
    assert survivors==0
    return dict(T=T,m=m,rejected_width=W,patterns=variants,passed=survivors)


def upper(m,T):
    # Compare a concrete autonomous table to all words, using merged pairs
    # of (machine state, exact reference sum) at each cut.
    digits=list(it.product(range(m),repeat=T))
    initial=(T-1)*m
    def step(z,x):
        j,r=(0,0) if z==initial else (1+z//m,z%m)
        return (j%(T-1))*m+(r+x[j])%m
    pairs={(initial,0)}
    seen={initial}
    for t in range(T):
        pairs={(step(z,x),(ref+x[t])%m) for z,ref in pairs for x in digits}
        seen.update(z for z,_ in pairs)
    assert len(seen)==initial+1 and all(z%m==r for z,r in pairs)
    # Exact aggregate check on all projection tapes: on a wrong date the
    # response pair ranges over the full m-by-m square; after that it stays so.
    changes=[]
    for t in range(T):
        changes.append([{(x[i],x[t]) for x in digits} for i in range(T)])
    count=0
    for tape in it.product(range(T),repeat=T):
        pairs={(0,0)}
        for t,i in enumerate(tape):
            pairs={((z+x)%m,(r+y)%m) for z,r in pairs for x,y in changes[t][i]}
            if len(pairs)==m*m:
                break
        if all(z==r for z,r in pairs):
            count+=1
    assert count==1
    return dict(T=T,m=m,accepted_width=len(seen),words=m**(T*T),projection_tapes=T**T,good=count)


def prices():
    count=0
    for m in range(2,12):
        for a in range(1,16):
            for b in range(1,16):
                s=Q(m**a,b)+Q(m,2)*(b-a)-m
                assert s>=0
                if m==2:
                    if a==3: assert s>=Q(2,3)
                    if a>=4: assert s>=1
                    if s==0: assert (a,b) in {(1,1),(1,2),(2,2)}
                elif a>=2:
                    assert s>=Q(m,2)
                count+=1
    return count


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions.')
    print(dumps(dict(full_cubes=[tables(T) for T in range(2,7)],
        lower=[lower_cover(m,T) for m,T in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(4,3)]],
        upper=[upper(m,T) for m,T in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,3),(3,4),(4,3)]],
        price_checks=prices()),sort_keys=True,indent=2))
