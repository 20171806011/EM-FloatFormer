from fractions import Fraction as F
from itertools import product
import json
n=2;c=F(1,4);gamma=1-F(1,2**n);p=c/gamma
T=12;d=3;S=3
def C(B):return c*B+p*n*(1-F(2**B,2**n))
cost=[C(i) for i in range(n+1)]
assert cost==[F(1,2),F(7,12),F(1,2)]
oracle=p*c*n;gap=min(cost)-oracle
def paid_last(z):
    old=[0]*d+list(z)
    return sum((c*n if not w else n*gamma-c*n) for t,w in enumerate(z) if w!=old[t])
allowed=[w for w in product(range(2),repeat=T) if sum(a!=b for a,b in zip(w,w[1:]))<=S]
assert max(map(paid_last,allowed))<=n*max(c,gamma-c)*min(T,d*(S+1))
prior_paths=[tuple(y for b in v for y in [b]*d) for v in product(range(2),repeat=4)]
assert all(v in allowed for v in prior_paths)
assert gap*T==4
a=F(1,2); k=F(1,4);G=gap*d
ticket=k+(1-a)*G
assert G==1 and ticket==F(3,4)
print(json.dumps(dict(mixed_prior=str(p),costs_by_width=list(map(str,cost)),
  allowed_fixed_paths=len(allowed),blind_mixture_paths=len(prior_paths),exact_blind_bayes_regret=str(T*gap),
  last_report_worst_regret=str(max(map(paid_last,allowed))),last_report_stable=[
    str(paid_last([0]*T)),str(paid_last([1]*T))],
  perfect_notice_ticket_block_cost=str(ticket),wrong_root_if_purchased=str(G+k),
  relaxed_escrow_peak_bits=n*d, relaxed_escrow_per_word_bit_time=n*d),indent=2))
