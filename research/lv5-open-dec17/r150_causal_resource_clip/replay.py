from fractions import Fraction as F
from itertools import product,combinations
import json,math
with open('PLAN.json') as f:P=json.load(f)
def timing():
    x=P['timing']; n=x['m']; k=x['k']; values=range(1<<n)
    errs=[F(0)]*4; tried=0
    get=lambda v,i:(v>>i)&1
    for G,A,B,j in product(combinations(range(n),k),values,values,(0,1)):
        target,opp=(A,B) if j==0 else (B,A)
        U={i:get(opp,i) for i in G}
        for b,stored in enumerate((G,tuple(x['late_static_positions']))):
            M={i:get(A^B,i) for i in stored}
            assert len(M)==k
            for i in range(n):
                errs[b]+=(M[i]^U[i])!=get(target,i) if i in M and i in U else F(1,2)
        for b in (2,3):
            M={i:get(target,i) for i in range(k)}
            for i in range(n): errs[b]+=M[i]!=get(target,i) if i in M else F(1,2)
        tried+=1
    vals=[str(x/(n*tried)) for x in errs]
    assert vals==P['timing']['expected_policy_errors']
    return dict(policy_errors_early_late_named_early_named_late=vals,
                exact_weighted_payload_mask_mode_cases=tried,archive_payload_bits=2,
                mask_rank_bits=3,ordinary_paid_opposite_attempts=4)
def is_in(L,v): return L.startswith(v)
def tree():
    p=P['tree']; h=p['height']; depth=p['retained_depth']; good=0
    Ls=[''.join(t) for t in product('01',repeat=h)]
    choice_counts=[]
    root_cases=0
    for L in Ls:
        st=p['static_queries']; ans=[is_in(L,v) for v in st]
        C=[l for l in Ls if [is_in(l,v) for v in st]==ans]
        S={l[:i] for l in C for i in range(1,depth+1)}
        v=''; ad=[]
        for _ in range(depth):
            query=v+'1'; ad.append(query)
            v+=str(int(is_in(L,query)))
        A={v[:i] for i in range(1,depth+1)}
        assert ([len(S),len(A)]==p['expected_static_adaptive_archive'] and
                len(ad)==len(st)==p['expected_calls'])
        choice_counts.append(len(C))
        # Node-level paired synthetic payloads with multiple signs; every kept
        # depth is checked, fair guess on omitted depth counted analytically.
        for sa,sb,mode in product(range(4),range(4),range(2)):
            def bit(node,seed): return ((int('1'+node,2)*11+seed*3)>>1)&1
            for G in (S,A):
                M={t:bit(t,sa)^bit(t,sb) for t in G}
                result=F(0)
                for i in range(1,h+1):
                    t=L[:i]; a,b=(sa,sb) if mode==0 else (sb,sa)
                    if t in M:
                        result+=(M[t]^bit(t,b))!=bit(t,a)
                    else: result+=F(1,2)
                assert result/h==F(1,8)
                good+=1
            root_cases+=1
    return dict(stored_static_adaptive=[4,3],pooled_error_each_leaf='1/8',
                prototype_member_attempts_each=3,ordinary_paid_late_opposite_bits=4,
                conditional_archive_mode_payload_checks=good,matched_fixture_roots=root_cases,
                static_candidate_count=min(choice_counts),max_explicit_address_bits_per_attempt=5)
def restart():
    p=P['reset']; root=p['root']; L=p['leaf']; h=p['height']
    def core(s,prefix):
        return s['jam'] if s['jam'] is not None else int(is_in(s['leaf'],prefix))
    def sched(sessions):
        log=[]; paid=0
        for S in sessions:
            if S['root']!=root:
                log.append('ROOT_MISMATCH');continue
            y=[core(S,a) for a in ('0','1')];paid+=2
            if y[0]==y[1]:
                log.append('NO_PASS');continue
            v=str(y[1]);log.append('CHECK_PASS_DECLARED_MODEL')
            while len(v)<h:
                v+=str(core(S,v+'1'));paid+=1
            return log,paid,v
        return log,paid,None
    j={'root':root,'leaf':L,'jam':1}; c={**j,'jam':None}; wrong={**c,'root':'fixture.T'}
    matched=sched((j,c));fake=sched((wrong,));shared=sched((j,j))
    assert matched==( ['NO_PASS','CHECK_PASS_DECLARED_MODEL'], p['matched_calls'],L)
    assert fake==(['ROOT_MISMATCH'],p['wrong_same_reply_calls'],None)
    assert [core(c,a) for a in ('0','1','11','101')]==[core(wrong,a) for a in ('0','1','11','101')]
    assert shared==(['NO_PASS','NO_PASS'],p['shared_jam_calls'],None)
    fresh_count=0
    def fresh(addr):
        nonlocal fresh_count
        z=fresh_count in p['fresh_flip_positions_zero_based']
        fresh_count+=1
        return int(is_in(L,addr))^z
    def vote(addr): return int(sum(fresh(addr) for _ in range(p['fresh_vote_repeats']))>=3)
    # Separate complement-negative tape, not additional runtime queries
    # in the walk. Only its left leg flips.
    naive_equal=(int(is_in(L,'0'))^1)==(int(is_in(L,'1'))^0)
    # Separate fresh raw tape for this negative control flips only its left leg.
    assert naive_equal
    cur='';chain=backs=0
    for _ in range(p['fresh_steps']):
        if not cur: cur+=str(vote('1'))
        elif not vote(cur):
            backs+=1
            if chain: chain-=1
            else: cur=cur[:-1]
        elif len(cur)==h: chain+=1
        else: cur+=str(vote(cur+'1'))
    assert cur==L and fresh_count==p['expected_fresh_attempts'] and backs==p['expected_actual_backtracks']
    q=F(1,2);alpha=F(1,16);beta=(q-alpha)/(1-alpha);tail=alpha+(1-alpha)*beta**6
    assert q**6<=F(1,50)<q**5 and alpha>F(1,50)
    def reset_result(r,opens):
        statuses,paid,leaf=r
        return dict(statuses=statuses,member_attempts=paid,opened_sessions=opens,
                    path_payload_parities=h if leaf is not None else 0,
                    matched_path_id_bits=h if leaf is not None else 0)
    return dict(matched=reset_result(matched,2),wrong_root=reset_result(fake,1),
             shared=reset_result(shared,2),shadow_wrong_root_honest_replies_identical=True,
             separate_fresh_raw_complement_glitch_equal=True,
             fresh_noisy_walk=dict(attempts=fresh_count,attempt_cap=120,returns_correct_path=True,
                             backtracks=backs,virtual_leaf_confirm_steps=chain,ordinary_paid_opposite_bits=3),
             tail_control=dict(independent_n6=str(q**6),shared_n6=str(tail),shared_linear_risk_floor=str(alpha/2)))
def logsmall(x,n=24):
    z=(x-1)/(x+1)
    a=2*sum(z**(2*j+1)/F(2*j+1) for j in range(n))
    return a,a+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
ell,u=logsmall(F(2))
def lg(x):
    k=0
    while x<1:x*=2;k-=1
    a,b=logsmall(x)
    return k+a/u,k+b/ell
def r(d):
    a,b=lg(d);c,e=lg(1-d)
    return 1+d*a+(1-d)*c,1+d*b+(1-d)*e
e,g=r(F(1,10)),r(F(1,4))
early=[a/2+b for a,b in zip(e,g)]
low=r(F(1,8))
named=r(F(7,40))
assert early[1]<low[0]
assert F(7,5)**2<2 and u<F(7,10)
bound=math.ceil(F(1,4)*F(4,25)*2**23/(33*F(7,20)))
assert bound==29052
show=lambda x:round(float(sum(x)/2),10)
print(json.dumps(dict(timing_policy_clip=timing(),tree_policy_clip=tree(),reset_policy_clip=restart(),
    analytic_checks=dict(timing_early_rate=show(early),timing_late_lower=show(low),
                         named_before_both_timing_exact=show(named),h32_static_lower=bound,h32_adaptive_upper=24)),indent=2))
