from fractions import Fraction as Q
import json
rows=[]
for m in (3,5,7):
    n=m+1; N=1<<n
    a=[0,N-1]
    b=[v for v in range(N) if (v>>1).bit_count()%2==0]
    plans=[(0,0)]
    for mask in range(1,N):
        left={v&mask for v in a}; right={v&mask for v in b}
        size=mask.bit_count()
        overlap=len(left&right)
        d0=(len(left)//overlap).bit_length()-1
        d1=(len(right)//overlap).bit_length()-1
        assert d1==size-1 and d0<=d1
        plans.append((size,d1))
    def trace(v):
        return v & ((N-2) if v&2 else ((N-1)^(1<<m)))
    common=[v for v in b if trace(v) in {trace(y) for y in a}]
    assert common==[0] and len(b)==2**m
    dp=[0]
    for budget in range(1,4*n):
        dp.append(max(dp[budget-cost]+rank for cost,rank in plans[1:] if cost<=budget))
        assert dp[-1]==budget-(budget+n-1)//n
    rows.append([m,str(Q(m,n)),len(common)])
print(json.dumps(rows))
