"""Independent exact fixtures for a causal covering audit (no external libraries)."""
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import prod
import json

BITS = (0,1)
ALPH = tuple(product(BITS, repeat=2))
ROOTS = (0,1)
BRANCHES = tuple(product(BITS,repeat=2))
STRINGS = tuple(product(BITS,repeat=4))  # x0,x1,v0,v1
BETA = F(3,5)


@cache
def probabilities(v, truth, error):
    return (1-error) if v == truth else error


@cache
def prior(t, c, old=None):
    return F(1,2) if not t else probabilities(c,old,F(1,4))


@cache
def kernel(x,c,z,v):
    return probabilities(z,x^c,F(1,4))*probabilities(v,c^(x&z),F(1,8))


@cache
def visible(t,x,v,old):
    return sum(prior(t,c,old)*kernel(x,c,z,v) for c,z in ALPH)


@cache
def row_prob(sig):
    x0,x1,v0,v1 = sig
    return visible(0,x0,v0,None)*visible(1,x1,v1,x0)


@cache
def ratio(t,x,c,z,v,old):
    f=visible(t,x,v,old)
    assert f > 0
    return kernel(x,c,z,v)/f


def codebooks():
    # Two root centers; per root, one fresh center for each x0/z0 child.
    for choice in product(BITS,repeat=10):
        book = {r:(choice[r],dict(zip(BRANCHES, choice[2+4*r:2+4*(r+1)]))) for r in ROOTS}
        w = prod(prior(0,t[0])*prod(prior(1,c,x) for (x,_),c in t[1].items()) for t in book.values())
        yield book,w


def book_values(B,sig):
    x0,x1,v0,v1=sig
    tot=kept=F(0)
    parent_checks=return_from_heavy=0
    for r in ROOTS:
        c0,b=B[r]
        for z0 in BITS:
            W0=ratio(0,x0,c0,z0,v0,None)/2
            cp=b[x0,z0]
            subtree=F(0)
            track=F(0)
            for z1 in BITS:
                W1=W0*ratio(1,x1,cp,z1,v1,x0)
                subtree+=W1
                if W0<=BETA and W1<=BETA:
                    track+=W1
                if W0>BETA and W1<=BETA:
                    return_from_heavy+=1
            if W0<=BETA:
                assert track<=subtree<=BETA/visible(1,x1,v1,x0)
                parent_checks+=1
            tot+=subtree
            kept+=track
    return tot,kept,parent_checks,return_from_heavy


def annealed(sig):
    # Direct sampling of fresh centers with conduct fixed (not posterior
    # conditioning on the visible transcript to claim independence).
    x0,x1,v0,v1=sig
    denom=row_prob(sig)
    p=F(0)
    for c0,c1,z0,z1 in product(BITS,repeat=4):
        q0=kernel(x0,c0,z0,v0)
        q1=kernel(x1,c1,z1,v1)
        W0=q0/(2*visible(0,x0,v0,None))
        W1=q0*q1/(2*denom)
        if W0<=BETA and W1<=BETA:
            p+=prior(0,c0)*q0*prior(1,c1,x0)*q1
    return p/denom


def universal():
    for old,x,c in product(BITS,repeat=3):
        assert sum(kernel(x,c,z,v) for z,v in ALPH)==1
        assert sum(visible(1,x,v,old) for v in BITS)==1
    anneal={s:annealed(s) for s in STRINGS}
    mean_full={s:F(0) for s in STRINGS}
    mean_trim={s:F(0) for s in STRINGS}
    mass=F(0)
    parents=return_from_heavy=0
    best=None
    tester_tapes=tuple([(x0,(x_if0,x_if1)[v0],v0,v1) for v0,v1 in ALPH]
                         for x0,x_if0,x_if1 in product(BITS,repeat=3))
    adaptive_advantages=0
    for book,w in codebooks():
        mass+=w
        vals={}
        for s in STRINGS:
            L,T,p,h=book_values(book,s)
            mean_full[s]+=w*L
            mean_trim[s]+=w*T
            vals[s]=L
            parents+=p
            return_from_heavy+=h
        tol=max(F(0),max(anneal[s]-vals[s] for s in STRINGS))
        stats=(tol,max(F(0),max(1-vals[s] for s in STRINGS)), vals)
        if best is None or stats[:2]<best[:2]:
            best=stats
        v=tuple(sum(row_prob(s)*max(F(0),1-vals[s]) for s in ts) for ts in tester_tapes)
        adv=max(v)-max(v[i] for i in (0,3,4,7))
        if adv>0:
            adaptive_advantages+=1
    assert mass==1
    assert all(z==1 for z in mean_full.values())
    assert all(mean_trim[s]==anneal[s] for s in STRINGS)
    assert return_from_heavy>0
    cover_error, pointwise_gap, likelihood=best
    assert cover_error<=pointwise_gap
    stops=[]
    for x0, x_if0, x_if1 in product(BITS,repeat=3):
        branch=(x_if0,x_if1)
        ts=[(x0,branch[v0],v0,v1) for v0,v1 in ALPH]
        assert sum(row_prob(s) for s in ts)==1
        assert sum(row_prob(s)*likelihood[s] for s in ts)==1
        tv=sum(row_prob(s)*max(0,1-likelihood[s]) for s in ts)
        heavy=sum(row_prob(s)*(1-anneal[s]) for s in ts)
        assert tv<=heavy+cover_error
        stops.append((tv,heavy))
    nonadaptive={i:j for i,j in enumerate(stops) if (i//2)%2==i%2}
    assert len(nonadaptive)==4
    return dict(codebooks=1024,forced_strings=len(STRINGS),adaptive_tests=len(stops),
                conditional_parent_bound_checks=parents,
                dropped_prefix_later_below_threshold=return_from_heavy,
                books_where_adaptivity_strictly_helps=adaptive_advantages,
                all_words_expected_full_ratio_1=True,all_words_expected_truncated_exact=True,
                globally_selected_book=dict(pointwise_cover_slack=str(cover_error),
                        largest_untruncated_deficit=str(pointwise_gap),
                        worst_adapted_tv=str(max(z[0] for z in stops)),
                        worst_fixed_input_tv=str(max(z[0] for z in nonadaptive.values())),
                        worst_adapted_fresh_crossing=str(max(z[1] for z in stops))))


def compress_tree():
    # Latent test labels (j,m,b), fixed ideal noise-tape y varies with j.
    # Q_t's normalization is at each node, *before* current y_t.
    alphabet=tuple(product(BITS,repeat=3))
    names=(0,1)
    checked=accepted=0
    max_count=0
    threshold=F(1,16)
    for root,xs,us in product(names,BRANCHES,BRANCHES):
        paths={((),()):F(1)}
        for t,(x,u) in enumerate(zip(xs,us)):
            nxt={}
            for (triples,vis),w in paths.items():
                preferred=tuple(((root+x+sum(vis))%2, (len(vis)+sum(vis)+x)%2,x))
                for a in alphabet:
                    # one weight 9/16 + seven weights 1/16
                    q=F(9 if a==preferred else 1,16)
                    j,m,b=a
                    y=(j^x^u)   # ideal y, never used in the *current* Q row
                    nxt[triples+(a,),vis+(y,)]=w*q
            paths=nxt
            assert sum(paths.values())==1
            checked+=1
        selected={tuple(j for j,m,b in a) for (a,_),w in paths.items() if w>=threshold}
        assert len(selected)<=1/threshold
        accepted+=len(selected)
        max_count=max(max_count,len(selected))
    # If current address were conditioned on, each branch probability is 1.
    wrong_current_report_total=sum(F(int(j==v)) for j,v in [(0,0),(1,1)])
    assert wrong_current_report_total==2
    return dict(normalized_layers=checked,accepted_addresses=accepted,
                max_accepted_over_each_forced_tape=max_count,
                post_report_conditioning_wrong_total=str(wrong_current_report_total))


def adaptive_witness():
    # Time 0: public v is fair, latent shared letter z matches v with prob 3/4.
    # Time 1: fresh center in {0,1,2} is uniform. The particular deterministic
    # book uses center c=z. The tester sees only v, not z or any future tape.
    def fresh_chance(x):
        return sum(F(1,2) + F(int(x==c)-int(c==2),4) for c in range(3))/3
    def chosen_chance(x,v):
        return sum(probabilities(z,v,F(1,4))*(F(1,2)+F(int(x==z),4)) for z in BITS)
    assert all(fresh_chance(x)==F(1,2) for x in BITS)
    def TV(f):
        return sum(abs(chosen_chance(f[v],v)-fresh_chance(f[v]))/2 for v in BITS)
    fixed=max(TV((x,x)) for x in BITS)
    adapt=max(TV(f) for f in BRANCHES)
    assert fixed==F(1,8) and adapt==TV((0,1))==F(3,16)
    return dict(fixed_tv=str(fixed),adaptive_tv=str(adapt))

def wrong_conditioning():
    p={v:F(1,4)*F(1+sum(v),4) for v in ALPH}
    assert sum(p.values())==F(1,2)
    left=sum(p[v] for v in ALPH if v[0])/F(1,2)
    joint=p[1,1]/F(1,2)
    assert left==F(5,8) and joint==F(3,8) and joint-left*left==F(-1,64)
    # Reporter uses a BSC(1/4) applied to hidden center; secret-aware tester
    # chooses x=C. Product of marginal fresh mixtures incorrectly gives 1/2.
    joint = {(x,v):F(1,2)*probabilities(v,x,F(1,4)) for x,v in ALPH}
    wrong = {(x,v):F(1,4) for x,v in ALPH}
    gap=sum(abs(joint[k]-wrong[k]) for k in ALPH)/2
    assert gap==F(1,4)
    return dict(conditioned_centers_marginal="5/8",conditioned_centers_covariance="-1/64",
                visible_center_test_adaptive_tv_gap=str(gap))


def approach():
    T=F(2225,512)
    tau=(F(5139,1024),F(3761,1024))
    cost=(F(1457,256),F(3))
    kappa=1
    B=1/T
    cap=1/min(tau)
    assert all(g==2*a-T for a,g in zip(tau,cost))
    checked=0
    max_n=7
    def play(t,a,b):
        nonlocal checked
        if t>max_n:
            return
        lam,mu=max(F(0),a), max(F(0),b)
        sig = min(lam/(2*mu),cap) if mu else (cap if lam else 1/T)
        assert 0<=sig<=cap
        for x in BITS:
            y=1-sig*tau[x]
            v=sig*sig*cost[x]-B
            assert lam*y+mu*v<=0
            assert max(F(0),a+y)**2+max(F(0),b+v)**2 <= lam*lam+mu*mu+y*y+v*v
            checked+=1
            play(t+1,a+y,b+v)
    play(1,F(0),F(0))
    assert checked==2**(max_n+1)-2
    # Static optimum cost at unit row credit uses s=1/min(tau).
    assert cap*cap*max(cost)>B
    return dict(static_scaling_fails=True,exact_inequalities=checked,largest_prefix=max_n,
                per_path_direction_cap=str(cap),target_cost=str(B))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use assertions.')
    print(json.dumps(dict(fresh_codebook=universal(),compression=compress_tree(),
                          invalid_conditions=wrong_conditioning(),
                          strict_adaptivity=adaptive_witness(),approachability=approach()),
                     sort_keys=True,indent=2))
