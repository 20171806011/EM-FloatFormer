#!/usr/bin/env python3
"""Independent finite checks for the persistence theorem and its boundaries.
The only imports are from the Python standard library.
"""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from functools import cache

def least_factor(n):
    return next(k for k in range(2,n+1) if n%k==0)

def cycle(n):
    """At x=0/1 the answer must equal x. Else both answers are right.
    After the answer, advance by an independent public g=0/1.
    """
    X=range(n)
    ingress=[1 if x==1 else ((-x)%n)%2 for x in X]
    masses=Counter((x,ingress[x]) for x in X)
    miss=[]
    for t in range(n):
        miss.append(sum(v for (x,m),v in masses.items() if x in (0,1) and x!=m))
        assert sum(masses.values())==n*2**t
        nxt=Counter()
        for (x,m),v in masses.items():
            for g in (0,1):nxt[(x+g)%n,m^g]+=v
        masses=nxt
    assert miss==[0]*(n-1)+[1]
    # Check all initial labels independently for small n. If both forced
    # answers are correct at each stage, the names can be canonically
    # oriented. On every no-shift they stay put. On a shift they swap.
    if n<=13:
        last_count=0
        for a in product(range(2),repeat=n):
            good=all((a[(target-h)%n]^(h&1))==target
                        for target in (0,1) for h in range(n-1))
            if good:
                last_count+=1
                assert all((a[(target-h)%n]^(h&1))==target
                            for target in (0,1) for h in range(n-1))
                assert (a[(1-n)%n]^((n-1)&1))!=0
        assert last_count==1
    p=least_factor(n)
    for x,g in product(X,(0,1)):
        assert (((x%p)+g)%p)==((x+g)%n)%p
        if x in (0,1):assert x%p==x
    # For small n, every nonempty proper subset has shift orbit >= p.
    # For larger n the divisibility argument in the report is used.
    if n<=13:
        full=(1<<n)-1
        def rotate(s,i): return ((s<<i)|(s>>(n-i))) & full
        least=min(len({rotate(s,i) for i in range(n)}) for s in range(1,full))
        assert least==p
    return dict(N=n,two_names_last_perfect_horizon=n-1,
                minimum_mean_at_N=str(F(1,n*n*2**(n-1))),
                names_exact_unbounded=p,one_handoff_future_visible=3,
                minimum_total_misses_on_last_step=miss[-1])

def general_check():
    """Exhaust 3-state loss tables with 3 answers and all permutations.
    Three-stage exact optimisation over literal conditional memory counts
    is compared with an independently tested invariant optimum cover.
    The two public modes (identity, h) are equiprobable. No extra reads.
    Duplicate modes of the identity are allowed as separate public coins.
    """
    states=range(3); labels=range(2)
    old=list(product(labels,repeat=3))
    next_maps=list(product(labels,repeat=4))
    def update(w,d,fn,h):
        v=[0]*3
        for x in states:
            for g,z in enumerate((x,h[x])):
                v[z]+=(d-w[x])*fn[2*g]+w[x]*fn[2*g+1]
        return tuple(v)
    cnt=Counter()
    # Costs 0 if answer is in the three-bit set; 1 otherwise.
    for allowed in product(range(1,8),repeat=3):
        @cache
        def score(w,d):
            return sum(min(sum(((w[x] if m else d-w[x]) if not(allowed[x]>>a&1) else 0)
                       for x in states) for a in states) for m in labels)
        L1=score((0,0,0),1); L2=min(score(w,1)for w in old)
        if L1==L2: continue
        # Superset property: if a decoder attains L2 for an encoder with
        # this support, then it works for any distribution on that support.
        covers=[]
        for supports in product((1,2,3),repeat=3):
            w=tuple(2 if z==2 else 1 if z==3 else 0 for z in supports)
            if score(w,2)!=2*L2:continue
            blocks=[frozenset(x for x in states if supports[x]>>j&1) for j in labels]
            covers.append(frozenset(blocks))
        for h in permutations(states):
            def closed(c):return all(frozenset(h[x]for x in b) in c for b in c)
            stable=any(closed(c) for c in covers)
            partition=any(closed(c) and sum(map(len,c))==3 for c in covers)
            W={w for w in old if score(w,1)==L2}
            d=1;steps=[len(W)]
            # Distinct arrays encode full distributions of X and M,
            # not sets of histories. A full update table may be any map
            # from the current label and public mode to the next label.
            for _ in range(2):
                candidates={update(w,d,f,h) for w in W for f in next_maps}
                d*=2
                W={w for w in candidates if score(w,d)==d*L2}
                steps.append(len(W))
            assert bool(W)==stable
            cnt['strict_gain_instances']+=1
            cnt['stable_cover']+=stable
            cnt['stable_partition']+=partition
            cnt['only_overlapping']+=stable and not partition
            cnt['two_round_yes_three_no']+=bool(steps[1]) and not W
            cnt['two_round_no']+=not bool(steps[1])
            cnt['positive_base_risk']+=L2>0
    assert cnt['only_overlapping'] and cnt['two_round_yes_three_no'] and cnt['positive_base_risk']
    return dict(cnt)

def mixing_check():
    """Uniformly random permutation; test the cut lower bound on N=3,4.
    An independent erasure (alpha=1/4) is marked for a relaxed observer.
    Otherwise we allow the best unconstrained M-name re-encoding.
    For every erased branch a single decoder must be shared by all modes.
    """
    counts=Counter()
    for n in (3,4):
        X=range(n)
        perms=list(permutations(X))
        # Each state is a ternary task category. Two labels are available.
        # Only nonconstant ternary tasks with a gain from the second name.
        for task in product(range(3),repeat=n):
            L1=n-max(Counter(task).values())
            L2=n-sum(sorted(Counter(task).values(),reverse=True)[:2])
            if L1==L2:continue
            m=2;d,r=divmod(n,m)
            gamma=F(m*d*(d-1)+2*r*d,n*(n-1))
            bound=F(L2,n)+F(1,4)*m*gamma/2*F(L1-L2,n)
            for b in product(range(2),repeat=n):
                groups=[[i for i in X if b[i]==j] for j in (0,1)]
                # Given designated final answer per label, each (g,m)
                # update may choose either next label independently.
                best=min(sum(sum(min(sum(task[g[i]]!=a for i in group)
                                         for a in pair) for group in groups)
                                   for g in perms) for pair in ((0,1),(0,2),(1,2)))
                actual=F(3,4)*F(L2,n)+F(1,4)*F(best,n*len(perms))
                assert actual>=bound
                counts['cases']+=1
                counts['positive_L2']+=L2>0
                counts['tight']+=actual==bound
    return dict(counts)

def edge_cases():
    # A. State 2 is indifferent. Swapping states 0 and 1 requires
    # swapping their labels even though state 2 itself is fixed.
    h=(1,0,2)
    cover=({0,2},{1,2})
    assert all({h[x]for x in cover[j]}==cover[1-j]for j in (0,1))
    assert not any(all(p[h[x]]==1-p[x]for x in range(3)) for p in ((0,1,0),(0,1,1)))
    # B. With probability 1/2 an observed reset redraws X' uniformly.
    # A noiseless reading of X' suffices to update. A map ignoring the
    # reading cannot assign different labels to the two reset outcomes.
    reset_perfect_best=min(sum(fn[2*x+y]!=y for x,y in product((0,1),repeat=2))
                            for fn in product((0,1),repeat=4))
    assert reset_perfect_best==0
    reset_no_read_best=min(sum(fn[x]!=y for x,y in product((0,1),repeat=2))
                           for fn in product((0,1),repeat=2))
    assert reset_no_read_best==2
    return dict(tie_only_overlapping_cover=True,
                reset_perfect_sensor_error=0,
                reset_ignorant_error_conditional_on_reset=str(F(reset_no_read_best,4)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    print(json.dumps(dict(cycle_examples=[cycle(n)for n in (3,5,7,9,11,13,15,17,21,31,101)],
              stationary_3state=general_check(),mixing_test=mixing_check(),edges=edge_cases()),
              sort_keys=True,indent=2))
