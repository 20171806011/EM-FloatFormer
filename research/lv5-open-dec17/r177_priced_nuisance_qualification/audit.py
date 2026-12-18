from fractions import Fraction as F
import json
def mix(p,theta):return 2*p*(1-p)+(1-2*p)**2*theta
def r(p,pi):return (pi-2*p*p)/(2*(1-2*p))
eps=F(1,5);p0=F(1,10);pi0=F(17,50)
assert r(p0,pi0)==eps
ps=[F(2,25),F(3,25)]
axis_p=[r(x,pi0) for x in ps]
pi=[F(83,250),F(87,250)]
axis_pi=[r(p0,x) for x in pi]
assert all(x<eps<y for x,y in (axis_p,axis_pi))
assert all(F(0)<(pi0-2*p*(1-p))/(1-2*p)**2<F(1,2) for p in ps)
A=(F(1,20),F(1,5));B=(F(1,10),F(77,640))
assert mix(*A)==mix(*B)==F(257,1000)
remote=[r(A[0],mix(*A)),r(B[0],mix(*B))]
assert remote[0]<F(29,200)<remote[1]
assert mix(F(1,20),F(17,162))==mix(F(1,10),F(0))==F(9,50)
print(json.dumps(dict(p_unknown_axis_fixed_pair=str(pi0),p_axis_risks=list(map(str,axis_p)),
    pi_unknown_axis_fixed_truth=str(p0),pair_axis_risks=list(map(str,axis_pi)),
    remote_truth_untransferable_local_risks=list(map(str,remote)),
    confounded_common_reference_disagreement='9/50'),indent=2))
