from fractions import Fraction as F
from itertools import product,combinations
import json

def points(h,B):
    out=set()
    for early in product((0,1),repeat=2):
        for late in product((0,1),repeat=4):
            false=rec=F(0)
            for x,y in product(range(2),repeat=2):
                a=x if h else 0
                b=y if h==2 else 0
                t=1 if early[a] else 2 if late[2*a+b] else 3
                def prob(p):
                    return (p if x else 1-p)*(p if y else 1-p)
                false+=prob(F(1,4))*(t<=2)
                rec+=prob(F(3,4)) *((3-t) if not B else 1+(t<=2))
            out.add((false,rec))
    return out
def cap(P):
    a=F(1,8)
    V=[y for x,y in P if x<=a]
    for (x,y),(u,v) in combinations(P,2):
        if x==u:continue
        m=(a-x)/(u-x)
        if 0<=m<=1:V.append((1-m)*y+m*v)
    return max(V)
def main():
    table=[[(2-cap(points(h,B)))/4 for h in range(3)] for B in range(2)]
    assert table==[[F(7,16),F(5,16),F(9,32)],[F(7,32),F(5,32),F(3,32)]]
    P=points(2,0)
    assert max(rec-5*old for old,rec in P)==F(1,4)
    w=list(product(range(2),repeat=2))
    cost=min(sum(min(sum(m==b and w[i][j]==bit for i,m in enumerate(f)) for bit in range(2))
        for b in range(2) for j in range(2)) for f in product((0,1),repeat=4))
    assert F(cost,8)==F(1,4)
    return dict(error_by_backup_and_label_cap=table+[[F(0)]*3],
        deterministic_policy_pair_count=len(P),dual_intercept=F(1,4),best_no_escalation_one_bit=F(cost,8))
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,default=str,indent=2))
