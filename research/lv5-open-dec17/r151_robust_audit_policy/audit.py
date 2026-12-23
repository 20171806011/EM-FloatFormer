from fractions import Fraction as F
from functools import cache
from itertools import combinations,product
import json
types=('S','V0','V1')
def validate(a,b):
    def likelihood(t,j,z):
        q=(b if j else 1-b) if t=='S' else a*int(str(j)==t[1])
        return q if z else 1-q
    def step(t,v,z):return tuple(v[j]*likelihood(t,j,z) for j in (0,1))
    @cache
    def go(v,n):
        if not n:return min(v)
        return min(sum(go(step(t,v,z),n-1) for z in (0,1)) for t in types)
    v=(F(1,2),F(1,2))
    adapt=go(v,2)
    fixed=min(sum(min(step(t2,step(t1,v,z),zz)) for z,zz in product((0,1),repeat=2))
              for t1,t2 in product(types,repeat=2))
    confirm=sum(sum(min(step('V'+str(z),step('S',v,z),zz)) for zz in (0,1))
                for z in (0,1))
    assert adapt==min((1-a)*(1-b),(1-a)**2/2)
    assert fixed==min(1-b,(1-a)**2/2,((1-b)*(1-a)+min(b*(1-a),1-b))/2)
    assert (adapt<fixed)==(b>(1+a)/2)
    # A standalone report and a surrogate independently shuffled truth label
    # cannot carry any calibrated meaning, whatever law/instrument was used.
    for j,t in product((0,1),types):
        out=F(0); shuf=F(0)
        for e,truth,fake in product((0,1),repeat=3):
            w=likelihood(t,j,e)/4
            out+=w*int(truth^e)
            shuf+=w*int(truth^e^fake)
        assert out==shuf==F(1,2)
    return adapt,fixed,confirm
grid=0
for a in (F(1,7),F(1,4),F(1,2),F(3,4),F(6,7)):
    for b in (F(4,7),F(2,3),F(3,4),F(4,5),F(9,10),F(19,20)):
        validate(a,b);grid+=1
q,v,c=validate(F(1,2),F(4,5))
assert (q,v,c)==(F(1,10),F(1,8),F(1,5))
points=list(range(16))
D=[]
for b in range(5):
    n=1<<b
    total=min(sum(min((x^z).bit_count() for z in C) for x in points)
              for C in combinations(points,n))
    D.append(F(total,64))
assert D==[F(1,2),F(5,16),F(3,16),F(1,8),F(0)]
assert q*D[1]<=F(7,200)<v*D[1] and v*D[2]<F(7,200)
print(json.dumps({'rational_validation_cases':grid,'adaptive_fixed_confirm_planning_miss':list(map(str,(q,v,c))),
    'm4_backup_risk_by_payload_bits':list(map(str,D)),
    'one_payload_bit_adaptive_fixed_risk':[str(q*D[1]),str(v*D[1])],
    'risk_target':'7/200','necessary_payload_bits_adaptive_fixed':[1,2],
    'max_preseal_paid_reports':2,'max_separate_preseal_paid_truth_labels':2,'production_calls':1},indent=2))
