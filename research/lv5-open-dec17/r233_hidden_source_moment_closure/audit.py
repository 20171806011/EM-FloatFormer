from collections import Counter, defaultdict
from itertools import product
import json
ss = (1,-1)
base = list(product(ss,ss,ss,range(4),range(4)))
pairs = list(product(ss,repeat=2))
def score(a):
    return sum(max(v[1],v[-1]) for v in a.values())

out = {}
for name in ("coupled","control"):
    pre, yes, no = [defaultdict(Counter) for _ in range(3)]
    hs,xs,moment = Counter(),Counter(),Counter()
    for x,h,u,drop,flip in base:
        s = x*h if name=="coupled" else u
        pre[s][x] += 1
        hs[h,s] += 1
        xs[x,s] += 1
        moment[h,s] += x
        f = -1 if flip==0 else 1
        y = 0 if drop==0 else h*f
        yes[s,y][x] += 1
        for u2 in ss:
            no[s,0 if drop==0 else u2*f][x] += 1
    pred = {(s,y): sum(moment[h,s]*(4 if y==0 else 9 if y==h else 3) for h in ss)
            for s,y in product(ss,(0,1,-1))}
    assert all(n%16==0 for n in pred.values())
    assert {k:n//16 for k,n in pred.items()} == {k:v[1]-v[-1] for k,v in yes.items()}
    assert [hs[p] for p in pairs] == [xs[p] for p in pairs] == [32]*4
    def receipts(table):
        return {y:sum(sum(table[s,y].values()) for s in ss) for y in (0,1,-1)}
    assert receipts(yes)=={0:32,1:48,-1:48}
    assert receipts(no)=={0:64,1:96,-1:96}
    assert score(pre)==score(no)//2==64
    assert score(yes)==(88 if name=="coupled" else 64)
    out[name]={"moment":[moment[p] for p in pairs],"no_reference_correct":score(pre),
               "matched_correct":score(yes),"wrong_root_correct_rescaled":score(no)//2,
               "buy_at_cost_1_over_8":score(yes)-score(pre)>16,"kernel_check":True}
print(json.dumps(out,separators=(",",":")))
