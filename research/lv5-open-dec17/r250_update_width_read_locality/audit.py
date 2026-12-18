import json
d,n=3,7
def syn(z):
    s=0
    for j in range(n):
        if z>>j&1:s^=j+1
    return s
centers=[z for z in range(1<<n) if syn(z)==0]
checks=0
for c in centers:
    for k in range(d):
        assert sum(((syn(c^(1<<j))^syn(c))>>k)&1 for j in range(n))==4
        checks+=1
j=3; z=1<<(j-1)
assert j&(j-1)
def f(z):
    s=syn(z)
    return ((z^(1<<(s-1) if s else 0))>>(j-1))&1
assert f(z)==0
forced=[i for i in range(1,n+1) if f(z^(1<<(i-1)))!=f(z)]
print(json.dumps({"syndrome_ball_checks":checks,"reads_forced_per_syndrome_bit_at_center":4,
                  "systematic_query_forced_addresses":forced},separators=(",",":")))
