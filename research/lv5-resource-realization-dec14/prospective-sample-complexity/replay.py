"""Exact CPU checks for the prospective resource-certificate theorem."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod, comb
import json

SIGN = (-1, 1)
HALF = Q(1, 2)
GAMMA = Q(1, 20)
R = 2*GAMMA
Q_TASK = Q(1, 8)
NU = 1-2*Q_TASK
ALPHA = Q(1, 20)


def bitwords(L):
    return product(SIGN, repeat=L)


def full(L, rho, lam=Q(0), at=0):
    out = {(v,y): (1+rho*v*prod(y)+lam*v*y[at])/2**(L+1)
           for v in SIGN for y in bitwords(L)}
    assert all(p > 0 for p in out.values()) and sum(out.values()) == 1
    return out


def pushed(d, fn):
    o = defaultdict(Q)
    for key, p in d.items():
        o[fn(*key)] += p
    return dict(o)


def noise_weights(j, p):
    return [(j,1-p),(-j,p)]


def directly_generate(L, rho, lam, at, p):
    """Independent latent-C, per-coordinate noise, late truth/receipt route.
    Factor the task-independence from T only after enumerating signed Z=TCE.
    """
    kappa = 1-2*p
    theta, lx = rho/(NU*kappa**L), lam/(NU*kappa)
    assert abs(theta)+abs(lx)<1
    ans = defaultdict(Q)
    ans_full = defaultdict(Q)
    ny = {x: tuple((tuple(y for y, _ in seq), prod(m for _,m in seq))
                   for seq in product(*(noise_weights(xj,p) for xj in x)))
          for x in bitwords(L)}
    for c in SIGN:
        for x in bitwords(L):
            prior = (1+c*(theta*prod(x)+lx*x[at]))/2**(L+1)
            for y, mass in ny[x]:
                for e, pe in noise_weights(1,Q_TASK):
                    for t in SIGN:
                        z = t*c*e
                        w = prior*mass*pe/2
                        ans[(t*z,y)] += w
                        ans_full[(t,z,y)] += w
    assert dict(ans)==full(L,rho,lam,at)
    assert all(ans_full[(t,z,y)] == ans[(t*z,y)]/2
               for t,z in product(SIGN,repeat=2) for y in bitwords(L))
    return dict(ans_full), len(ans_full)


def lower_read_dp(d, L, b):
    """Exhaust all adaptive one-read-per-position decisions on exact masses."""
    @lru_cache(None)
    def inferr(mask, b):
        m = [sum(p for (v,y),p in d.items()
                 if v==s and all(u == 0 or u == u1 for u,u1 in zip(mask,y)))
             for s in SIGN]
        best = min(m)
        if b:
            for j in range(L):
                if mask[j] == 0:
                    cand = sum(inferr(mask[:j]+(u,)+mask[j+1:], b-1) for u in SIGN)
                    best = min(best,cand)
        return best
    value = inferr((0,)*L,b)
    return value,inferr.cache_info().currsize


def direct_mixture_chi(d0, others, n):
    """Enumerate all complete n-group outcomes for small checks."""
    alphabet = list(d0)
    ratios = [{z:d[z]/d0[z] for z in alphabet} for d in others]
    acc = Q(0)
    terms = 0
    for word in product(alphabet,repeat=n):
        avg = sum(prod(d[z] for z in word) for d in ratios)/len(ratios)
        acc += prod(d0[z] for z in word)*(avg-1)**2
        terms += 1
    return acc,terms


def walsh(y, support):
    return prod(y[j] for j in support)


def full_dictionary(L,rho,lam,support):
    return {(v,y):(1+rho*v*prod(y)+lam*v*walsh(y,support))/2**(L+1)
            for v in SIGN for y in bitwords(L)}


def general_dictionary(L):
    rho,amp=3*GAMMA,3*GAMMA
    d0=full(L,rho)
    supports=[tuple(j for j,x in enumerate(mask) if x==1)
              for mask in bitwords(L) if any(x==1 for x in mask) and any(x==-1 for x in mask)]
    alts=[full_dictionary(L,rho,amp,J) for J in supports]
    expect=amp**2/(1-rho**2)
    gram=0
    for j,k in product(range(len(supports)),repeat=2):
        dot=sum(alts[j][z]*alts[k][z]/m for z,m in d0.items())
        assert dot==1+(expect if j==k else 0)
        gram+=1
    # An untested second-order shortcut evades all individually scored
    # first-order moments, despite a genuinely successful 2-read controller.
    j=(0,L-1)
    bad=full_dictionary(L,rho,amp,j)
    assert pushed(bad,lambda v,y:v*prod(y)) == pushed(d0,lambda v,y:v*prod(y))
    for i in range(L):
        assert pushed(bad,lambda v,y:v*y[i]) == pushed(d0,lambda v,y:v*y[i])
    no,n1=lower_read_dp(bad,L,1)
    yes,n2=lower_read_dp(bad,L,2)
    assert no==HALF and yes==HALF-amp/2
    return {"supports":len(supports),"gram_entries":gram,
            "two_slot_escape":["1/2",str(yes),n1+n2],
            "upper_and_all_singletons_marginals_match":True}


def rank_view_checks(L, rho, amp, d0, others, low, full_truth):
    # The entire unlabelled waveform or truth/receipt pair alone is invisible.
    obs_checks = 0
    w0 = pushed(d0, lambda v,y: v*prod(y))
    base_y = pushed(d0, lambda v,y: y)
    base_v = pushed(d0, lambda v,y: v)
    for a in [low,*others]:
        assert pushed(a,lambda v,y:y) == base_y
        assert pushed(a,lambda v,y:v) == base_v
        obs_checks += 2
    for j,d in enumerate(others):
        assert pushed(d,lambda v,y:v*prod(y)) == w0
        # If the jth coordinate is physically absent, its drift vanishes
        # as long as the other protocol observables are not a side channel.
        assert pushed(d,lambda v,y:(v,y[:j]+y[j+1:])) == pushed(
            d0,lambda v,y:(v,y[:j]+y[j+1:]))
        obs_checks += 2
    for mask in bitwords(L):
        if all(u==1 for u in mask):
            continue
        fn = lambda v,y:(v,tuple(w for w,k in zip(y,mask) if k==1))
        assert pushed(d0,fn)==pushed(low,fn)
        obs_checks += 1
    # Late labels and full old IQ must be parent-linked. These one-record
    # marginals are separate from independently sampled, mispaired records.
    p_yz = defaultdict(Q)
    p_ty = defaultdict(Q)
    for (t,z,y),p in full_truth.items():
        p_yz[(z,y)] += p
        p_ty[(t,y)] += p
    assert set(p_yz.values()) == set(p_ty.values()) == {Q(1,2**(L+1))}
    obs_checks += 2
    # Pairing features (W,B_1..B_L) keep all likelihoods in this model.
    hit = {}
    for (v,y),m in d0.items():
        key = (v*prod(y),tuple(v*i for i in y))
        likelihoods = tuple(d[(v,y)]/m for d in [low,*others])
        if key in hit:
            assert hit[key]==likelihoods
        hit[key]=likelihoods
    assert len(hit) == 2**(L+(L%2==0))
    return obs_checks


def bin_tail_counts(n, a, d, k):
    """Numerator of Pr[Bin(n,a/d)>=k]. Use exact integer PMF recurrence."""
    if k<=0:
        return d**n
    if k>n:
        return 0
    b = d-a
    w = comb(n,k)*a**k*b**(n-k)
    u = w
    for i in range(k,n):
        numerator = w*(n-i)*a
        w,rem = divmod(numerator,(i+1)*b)
        assert rem==0
        u += w
    return u


def bound_at(n, mean, k, upper=True):
    p = HALF+mean/2
    if upper:
        return Q(bin_tail_counts(n,p.numerator,p.denominator,k),p.denominator**n)
    return Q(bin_tail_counts(n,p.denominator-p.numerator,p.denominator,n-k),
             p.denominator**n)


def ceil_q(x):
    return -(-x.numerator//x.denominator)


def bracket(x, zeros=8):
    v = (x*10**zeros).numerator//(x*10**zeros).denominator
    return [v,v+1,10**zeros]


def prospective_example(L=4,n=50000):
    e = GAMMA/4
    lo = ceil_q(n*(HALF+(-R+3*e)/2))
    hi0 = n*(HALF+(R-3*e)/2)
    hi = hi0.numerator//hi0.denominator
    high = ceil_q(n*(HALF+(R+3*e)/2))
    # Acceptance robust at positive margin: a certificate claims high >=R+2e
    # and |leak|<=R-2e. If that is false, acceptance implies one bad tail.
    sound_top = bound_at(n,R+2*e,high,True)
    sound_leak = max(bound_at(n,R-2*e,hi,False),
                     bound_at(n,-R+2*e,lo,True))
    sound = max(sound_top,sound_leak)
    complete_top = bound_at(n,R+GAMMA,high-1,False)
    # Two-sided worst case for any signed good leak: use correct monotonic
    # endpoint for each tail, conservatively allow every coordinate to drift.
    complete_leak = bound_at(n,R-GAMMA,hi+1,True)+bound_at(n,-R+GAMMA,lo-1,False)
    complete = complete_top+L*complete_leak
    assert sound<ALPHA and complete<ALPHA
    return {"independent_groups":n,"L":L,"high_positive_count_at_least":high,
            "all_low_positive_counts_between_inclusive":[lo,hi],
            "soundness_union_interval":bracket(sound),
            "incompleteness_union_interval":bracket(complete),
            "high_risk_upper_when_certified": str((1-R-2*e)/2),
            "cheap_risk_lower_when_certified": str((1-R+2*e)/2),
            "alpha":str(ALPHA),"share_one_group_denominator":True}


def main():
    assert __debug__
    results = {"exact_arithmetic": True, "case":{}, "prospective":prospective_example(),
               "full_dictionary":{L:general_dictionary(L) for L in range(3,6)}}
    for L in range(2,7):
        p=Q(1,8*L)
        rho,amp=3*GAMMA,3*GAMMA
        d0 = full(L,rho)
        low = full(L,GAMMA)
        others = [full(L,rho,amp,j) for j in range(L)]
        full_truth,checks = directly_generate(L,rho,-amp,L-1,p)
        compare,checks0 = directly_generate(L,rho,0,0,p)
        assert pushed(d0,lambda v,y:v*prod(y))[1] == HALF+rho/2
        view = rank_view_checks(L,rho,amp,d0,others,low,full_truth)
        assert compare != full_truth
        adaptive = []
        for b in range(L):
            # Unknown alternate address is fixed; stronger oracle knows it.
            val,n = lower_read_dp(others[-1],L,b)
            assert val==(HALF if not b else HALF-amp/2)
            adaptive.append([b,str(val),n])
        gram = [[sum(others[i][z]*others[j][z]/m for z,m in d0.items())
                 for j in range(L)] for i in range(L)]
        expect = amp**2/(1-rho**2)
        assert all(gram[i][j] == 1+(expect if i==j else 0)
                   for i,j in product(range(L),repeat=2))
        low_chi = sum((d0[z]-low[z])**2/low[z] for z in d0)
        assert low_chi == (rho-GAMMA)**2/(1-GAMMA**2)
        if L<=5:
            n=min(3,12//(L+1))
            chi,terms = direct_mixture_chi(d0,others,n)
            assert chi==((1+expect)**n-1)/L
            mix=[n,str(chi),terms]
        else:
            mix=None
        assert sum(d for (v,y),d in d0.items() if v!=prod(y)) == (1-rho)/2
        assert min(min(a.values()) for a in [d0,low,*others])>0
        results["case"][L]={"latent_path_masses_compared":checks+checks0,
                            "adaptivity_dp":adaptive,"view_equalities":view,
                            "gram_entries_verified":L**2,
                            "mixture_replay":mix,"binary_chi_square":str(low_chi),
                            "l2_lr_diagonal_excess":str(expect)}
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
