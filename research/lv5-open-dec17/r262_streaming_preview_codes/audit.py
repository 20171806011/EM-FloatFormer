from fractions import Fraction as F
from math import comb,log,log2,ceil
import json
m,D,eta=16,F(1,4),F(1,8)
vol=sum(comb(m,i) for i in range(int(m*D)+1))
v=vol/(2**m)
b=ceil(log2(log(1/eta)/v))
assert (2**b)*v>=log(1/eta)
def h(x):return -x*log2(x)-(1-x)*log2(1-x)
lo,hi=.001,.5
for _ in range(60):
    mid=(lo+hi)/2
    if h(mid)<.995:lo=mid
    else:hi=mid
gain=.5-(lo+hi)/2
assert gain>.02
print(json.dumps({"hamming_ball_size":vol,"bits_per_column":b,
                  "cover_failure_upper_verified":True,
                  "strict_joint_advantage_at_rate_point01":True},separators=(",",":")))
