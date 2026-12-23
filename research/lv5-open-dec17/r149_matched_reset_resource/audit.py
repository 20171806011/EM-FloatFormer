from itertools import product
from fractions import Fraction as F
from collections import Counter
import json

def scheduler(h,leaf,states,root='R'):
    calls=0
    for j,(jam,coin,handle) in enumerate(states):
        if handle!=root: continue
        def probe(prefix):
            nonlocal calls
            calls+=1
            return coin if jam else int(prefix==leaf[:len(prefix)])
        a=probe((0,))
        b=probe((1,))
        if a==b: continue
        assert not jam
        guess=(b,)
        while len(guess)<h: guess+=(probe(guess+(1,)),)
        return j,guess,calls
    return None,(),calls
def verify(q,n=4,h=3):
    total=Counter(); paths=0
    for L in product((0,1),repeat=h):
        for jam in product((0,1),repeat=n):
            pj=F(1)
            for j in jam: pj*=q if j else (1-q)
            for S in product((0,1),repeat=n):
                out,guess,cost=scheduler(h,L,tuple(zip(jam,S,['R']*n)))
                wt=pj/(2**(h+n))
                total['calls']+=wt*cost
                total['failed']+=wt*(out is None)
                if out is not None:
                    assert guess==L
                    assert cost==2*(out+1)+h-1
                else:
                    assert all(jam) and cost==2*n
                paths+=1
    assert total['failed']==q**n
    assert total['calls']==2*(1-q**n)/(1-q)+(h-1)*(1-q**n)
    return total,paths
x,paths=verify(F(1,2))
y,p2=verify(F(7,15))
alpha=F(1,16);q=F(1,2); beta=(q-alpha)/(1-alpha)
shared=alpha+(1-alpha)*beta**6
assert alpha+(1-alpha)*y['failed']==alpha+(1-alpha)*beta**4
D=F(1,100)
assert q**6<=2*D<q**5 and shared>alpha>2*D
delta=alpha+(1-alpha)*beta**2-q**2
assert delta==F(1,60) and delta==alpha*(1-q)**2/(1-alpha)
# Wrong authenticated root, even when an honest membership trace would match.
L=(1,0,1)
assert scheduler(3,L,[(0,0,'WRONG')])==(None,(),0)
assert scheduler(3,L,[(0,0,'R')])==(0,L,4)
assert scheduler(3,L,[(0,0,'WRONG'),(1,1,'R')])==(None,(),2)
h=64;n=6
expect=2*(1-q**n)/(1-q)+(h-1)*(1-q**n)
assert expect==F(4221,64) and 2*n+h-1==75
print(json.dumps({'h64_D_1_100_independent_n_min':n,'hard_attempts':75,'expected_attempts':str(expect),
 'independent_six_all_jam':str(q**6),'shared_upstream_six_all_jam':str(shared),
 'shared_pair_excess_both_jam':str(delta),'shared_floor_risk_with_linear_archive':str(alpha/2),
 'weighted_small_scheduler_histories':paths+p2,
 'wrong_root_honest_membership_rejected':True},indent=2))
