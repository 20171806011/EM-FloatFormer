from fractions import Fraction as F
from itertools import product,combinations
import json
W=list(product(range(5),repeat=2))
def near(x,y):return (x-y)%5 in (1,4)
def strong(x,y):return x!=y and all(a==b or near(a,b) for a,b in zip(x,y))
def col(w):return (w[0]+2*w[1])%5
assert all(col(x)!=col(y) for x,y in combinations(W,2) if strong(x,y))
def indep(S):return all(not strong(x,y) for x,y in combinations(S,2))
assert all(not indep(S) for S in combinations(W,6))
assert indep([(j,2*j%5) for j in range(5)])
ind1=max(k for k in range(1,6) if any(all(not near(a,b) for a,b in combinations(s,2)) for s in combinations(range(5),k)))
assert ind1==2
or_cover_lower=(25+(ind1**2)-1)//(ind1**2)
C=[{0,1},{0,2},{1,2}]
assert all(any(a in s and b in s for s in C) for a,b in product(range(3),repeat=2))
assert 2*4<9
def loss(B):return F(B,4)+2*(1-F(2**B,4))
hard=loss(1); mixed=(loss(0)+loss(2))/2
assert (hard,mixed)==(F(5,4),F(1))
print(json.dumps(dict(c5_strong_square_colors=5,c5_or_square_cover_lower=or_cover_lower,
 prior_ternary_two_lane_labels=3,hard_width_one_active=str(hard),same_mean_width_lottery=str(mixed)),indent=2))
