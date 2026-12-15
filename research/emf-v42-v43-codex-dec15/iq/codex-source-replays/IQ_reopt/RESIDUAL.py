#!/usr/bin/env python3
"""Check the residual and one consequence without running an optimizer."""
from math import comb, factorial
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
b=json.loads(Path(__file__).with_name('certificate.json').read_text())
r=b['cases']['after']
z=F(r['objective'])
c=F(r['dual']['cut'])
a21=F(r['dual']['2,1'])
a30=F(r['dual']['3,0'])
d={k:F(w)for k,w in r['low_shells'].items()}
assert d['2,1']==d['3,0']==0 and d['1,2']==z and d['1,3']>0
assert r['cut_slack']=='0'
assert z==F(575332832362486508384301,339841812861443674136)
assert z<5*384
def mills(x):
    return F(2,5)/x/sum((x*x/2)**i/factorial(i)for i in range(50))
assert F(894,100)**2<80
assert 384*(mills(F(43,10))+5*mills(F(464,100)))<F(768,10**5)
# Among ordered word pairs at symbol distance 3, centers at a one-bit
# difference from the root contribute Xi P only if one change cancels.
# Exhaust the 27 possible amplitude triples, including both single directions.
coeff={(3,0):9,(2,1):2,(1,2):-1,(0,3):0}
for changes in product((1,2,3),repeat=3):
    j=changes.count(3)
    value=0
    for i,s in product(range(3),(1,2)):
        u=list(changes)
        u[i]^=s
        key=(u.count(1)+u.count(2),u.count(3))
        value+={(2,0):3,(1,1):1,(0,2):-1}.get(key,0)
    assert value==coeff[3-j,j]
assert 1>8*c>0 and a21>32*c and a30>96*c
extra=(z-6144*c)/(1-8*c)
assert 8*z-6144==F(b['next_x_row_violation'])
assert extra==F(b['next_bound_without_new_solve'])
assert 1694<extra<1695
print('Original chain: T*/384 < 5; 384 h(5) < 0.00768.')
print('All 27 three-symbol change patterns yield the X contribution.')
print('Added necessary row is violated by',8*z-6144)
print('Same dual, conditional lower bound for actual min-distance-3 sets:',extra)
