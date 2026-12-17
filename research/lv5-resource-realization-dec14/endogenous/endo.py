"""Exact finite checks: rational factors encode entropy, no floating-point decision."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
import json


def power(n):
    return n**n if n else 1


def power_cost(counts, weights):
    return prod(power(n)**w for n,w in zip(counts,weights))


def lift(n,weights):
    """Greedy allocation by exact multiplicative increments."""
    x=[0]*len(weights)
    for _ in range(n):
        j=min(range(len(x)),key=lambda j: Q(power(x[j]+1),power(x[j]))**weights[j])
        x[j]+=1
    at=max((Q(power(z),power(z-1))**w for z,w in zip(x,weights) if z),default=Q(1))
    assert all(z==n or at<=Q(power(z+1),power(z))**w for z,w in zip(x,weights))
    return tuple(x),power_cost(x,weights)


def split(n,k):
    if k==1:
        yield (n,)
    else:
        for y in range(n+1):
            for xs in split(n-y,k-1):
                yield (y,)+xs


def scalar_certificates():
    n_cases=0
    for k in range(1,6):
        for weights in combinations_with_replacement(range(6),k):
            for n in range(2,11,2):
                _,g=lift(n,weights)
                assert g==min(power_cost(x,weights) for x in split(n,k))
                n_cases+=1
    return n_cases


def incidence():
    cases=menu_cases=0
    for M in range(2,7):
        for K in range(1,4):
            for h in range(M+1):
                sets=tuple(combinations(range(M),h))
                a,b=1,5
                N=6
                fs=[lift(N,(a,)*d+(b,)*(K-d))[1] for d in range(K+1)]
                assert all(fs[i+1]**2<=fs[i]*fs[i+2] for i in range(K-1))
                predicted=prod(fs[d] for d in [K*h//M+(i<K*h%M) for i in range(M)])
                g=tuple(tuple((j*h+s)%M for s in range(h)) for j in range(K))
                assert all(len(set(a))==len(a) for a in g)
                degrees=Counter(i for L in g for i in L)
                assert sorted(degrees[i] for i in range(M))==sorted(
                    K*h//M+(i<K*h%M) for i in range(M))
                assert prod(fs[degrees[i]] for i in range(M))==predicted
                optimum=None
                for menus in combinations_with_replacement(sets,K):
                    d=Counter(i for L in menus for i in L)
                    loss=prod(fs[d[i]] for i in range(M))
                    if optimum is None or loss<optimum:
                        optimum=loss
                    menu_cases+=1
                assert optimum==predicted
                cases+=1
    return dict(grids=cases,menus=menu_cases)


def group_entropy(rows):
    """Exponentiated target entropy; numerator, denominator no logs."""
    out=Counter()
    hist=Counter()
    p=Counter()
    n=0
    for group,target,repeat in rows:
        hist[group,target]+=repeat
        out[group]+=repeat
        p[target]+=repeat
        n+=repeat
    return Q(prod(power(x) for x in out.values()),prod(power(x) for x in hist.values()))


def perfect_pilot():
    # All 2^12 maps of three modes / four payloads, all nine ordered menus.
    # Unopened decoder cannot reread pilot. Successful branch knows payload.
    M,N,K=3,4,2
    val=None
    controllers=0
    for L in product(range(M),repeat=K):
        for enc in product(range(K),repeat=M*N):
            outcome=[]
            for J,Y in product(range(M),range(N)):
                Lbl=enc[J*N+Y]
                group=(1,Y) if L[Lbl]==J else (0,Lbl)
                outcome.append((group,Y,1))
            e=group_entropy(outcome)
            if val is None or e<val:
                val=e
            controllers+=1
    assert val==16  # log2(16) / (3*4) = 1/3 bit
    return dict(controllers=controllers,risk='1/3',exponent=str(val))


def noisy_pilot(eta_num=1,eta_den=4):
    M,N,K=3,4,2
    alpha=(M-1)*eta_num
    beta=eta_den*(M-1)-eta_num
    D=eta_den*(M-1)
    best=raw=None
    # Count world-level missed-word weights from actual noisy pilot, then
    # compare all encoder assignments (conditional on given pilot).
    for L in product(range(M),repeat=K):
        total=total_raw=1
        for P in range(M):
            fs=[]
            fr=[]
            for enc in product(range(K),repeat=N):
                e=group_entropy([
                    (((1,Y) if L[enc[Y]]==J else (0,enc[Y])),Y,
                     D-(M-1)*eta_num if P==J else eta_num)
                    for J,Y in product(range(M),range(N))])
                fs.append(e)
                if sum(enc) in (0,2,4):  # superset of raw one-bit / constant
                    fr.append(e)
            weights=tuple(alpha if P==j else beta for j in L)
            assert min(fs)==lift(N,weights)[1]
            total*=min(fs)
            total_raw*=min(fr)
        best=total if best is None else min(best,total)
        raw=total_raw if raw is None else min(raw,total_raw)
    return best,raw,M*N*D


def noise_case():
    x,y,D=noisy_pilot()
    assert x==2**28*3**12 and y==2**60 and D==96 and x<y
    # Chance-usefulness boundary: every action still has prior hit 1/3.
    a,b,N=noisy_pilot(2,3)
    assert a==b and a==2**48 and N==72
    return dict(noisy=['7/24 + log2(3)/8','5/8'],common_exponent_scale=D,
                exact_risk_product=str(x),raw_risk_product=str(y),
                uniform_uninformative_risk='2/3',single_action_prior_success='1/3')


def strictly_noisy_product():
    # q=3 receipts; each hidden target is a random pair containing its
    # receipt. Cache either the first receipt on uncovered modes, or
    # a navigation label on covered modes. Check full joint log score.
    outcomes=[]
    oracle=[]
    for J,a,b in product(range(5),range(3),range(3)):
        m=J if J<3 else a
        unlocked=m==J
        state=('open',a,b) if unlocked else ('closed',m)
        for x,y in product((z for z in range(3) if z!=a),
                           (z for z in range(3) if z!=b)):
            target=(tuple(sorted((a,x))),tuple(sorted((b,y))))
            outcomes.append((state,target,1))
            oracle.append(((a,b),target,1))
    g=group_entropy(outcomes)
    opt=group_entropy(oracle)
    assert len(outcomes)==180 and g/opt==Q(3,2)**72
    return dict(world_target_pairs=len(outcomes),prior_covered='3/5',
                exact_joint_excess_bits='(2/5) log2(3/2)')


def parity_checks():
    ranges=[]
    for d in range(2,9):
        modes=[[],[]]
        for b in product(range(2),repeat=d):
            modes[sum(b)%2].append(b)
        tests=0
        for s in range(d):
            for actions in combinations(range(d),s):
                base,alt=(Counter(tuple(p[a] for a in actions) for p in worlds)
                          for worlds in modes)
                assert base==alt==dict.fromkeys(product(range(2),repeat=s),2**(d-1-s))
                tests+=1
        sums=[sum(any(p) for p in worlds) for worlds in modes]
        assert sums==[2**(d-1)-1,2**(d-1)]
        ranges.append(dict(d=d,proper_subsets=tests,full_cover=sums,denominator=2**(d-1)))
    return ranges


def threshold_checks():
    n=0
    for M in range(1,15):
        w=[(i*19+M*17)%31+1 for i in range(M)]
        for h in range(5):
            @lru_cache(None)
            def best(lo,hi,t):
                if hi==lo:
                    return 0
                if not t:
                    return max(w[lo:hi])
                return max(best(lo,k,t-1)+best(k,hi,t-1) for k in range(lo,hi+1))
            expect=lambda c: sum(sorted(w,reverse=True)[:c])
            ad=best(0,M,h)
            st=0
            for xs in combinations_with_replacement(range(M+1),h):
                cells=zip((0,)+xs,xs+(M,))
                st=max(st,sum(max(w[l:r],default=0) for l,r in cells))
            assert ad==expect(2**h)
            assert st==expect(h+1)
            # Synthesize partitions, both adaptive and static, up to K labels.
            for K in range(1,4):
                def med_search(S,j):
                    if len(S)==1:
                        return S[0]
                    q=len(S)//2
                    return med_search(S[:q] if j<S[q] else S[q:],j)
                for cap,adaptive in ((2**h,True),(h+1,False)):
                    chosen=sorted(range(M),key=lambda j:(-w[j],j))[:K*cap]
                    lists=[tuple(sorted(chosen[i:i+cap])) for i in range(0,len(chosen),cap)]
                    actual=set()
                    for S in lists:
                        for j in range(M):
                            guess=med_search(S,j) if adaptive else (
                                max((k for k in S if k<=j),default=S[0]))
                            if guess==j:
                                actual.add(j)
                    assert sum(w[j] for j in actual)==expect(K*cap)
            n+=1
    return dict(dp_and_static_cases=n,partition_cases=n*6,eleven_read_example=[
        dict(kind='adaptive',covered_modes=2048),
        dict(kind='static',covered_modes=12)])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions enabled')
    print(json.dumps(dict(cost_allocation_cases=scalar_certificates(),
                          cyclic=incidence(),perfect=perfect_pilot(),
                          noisy=noise_case(),strict_noisy_target=strictly_noisy_product(),
                          parity=parity_checks(),threshold=threshold_checks()),indent=2))
