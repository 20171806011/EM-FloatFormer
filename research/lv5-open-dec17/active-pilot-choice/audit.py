from fractions import Fraction as F
from itertools import combinations,product
from cmath import exp
from math import pi,sqrt
import json
N=[0,10,15,21]; P=[2,3,5]
words={n:tuple(n%p for p in P) for n in N}
assert list(words.values())==[(0,0,0),(0,1,0),(1,0,0),(1,0,1)]
miss=[]
for s in combinations(range(3),2):
    bad=[(n,m) for n,m in combinations(N,2)
         if all(words[n][i]==words[m][i] for i in s)]
    assert len(bad)==1
    miss.append([s,bad[0]])
leaves={}
for n,z in words.items():
    leaf=(z[0],z[1 if z[0]==0 else 2])
    assert leaf not in leaves
    leaves[leaf]=n
assert len(leaves)==4
for p in P:
    assert F(8,p*p)>F(4,25)
# Numerical check of nearest profiled bundle on boundary/interior noisy fixtures.
def e(t):return exp(2j*pi*t)
def residual_sq(y,r,p):
    return sum(abs(z)**2 for z in y)+2-2*abs(y[0].conjugate()+y[1].conjugate()*e(r/p))
profile_checks=0
noise=[(0,0),(.2+0j,0),(0,.2j),(.12+.08j,-.08+.08j)]
for p,r,phi,w in product(P,[0,1],[0,.11,.7],noise):
    assert sum(abs(x)**2 for x in w)<=.04+1e-12
    y=[e(phi)+w[0],e(phi+r/p)+w[1]]
    assert min([0,1],key=lambda j:residual_sq(y,j,p))==r
    profile_checks+=1
# Arc endpoints are exact in units pi/3. Midpoints use odd half-units.
endpoints=[F(i,2) for i in range(12)]
def circ(t):return min(t%6,(-t)%6)
arcs=[{x for x in endpoints if circ(x-c)<=1} for c in (0,2,4)]
assert all(len(a&b)==1 for a,b in combinations(arcs,2))
assert not set.intersection(*arcs)
print(json.dumps(dict(delay_numerators=N,residues=words,fixed_pair_collisions=miss,
   adaptive_leaves={"".join(map(str,k)):v for k,v in leaves.items()},
   exact_complex_sample_costs=dict(adaptive=4,fixed=6),profile_fixture_checks=profile_checks,
   pairwise_closed_arc_overlap_sizes=[len(a&b) for a,b in combinations(arcs,2)],
   triple_overlap=0),indent=2))
