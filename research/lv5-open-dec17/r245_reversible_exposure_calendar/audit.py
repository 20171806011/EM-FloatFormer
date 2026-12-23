from fractions import Fraction as F
import json
h=F(1,2); t=6
def weights(lengths):
    return sorted(1-(1-h)**i for a in lengths for i in range(1,a+1))
def cost(u,lengths):
    w=weights(lengths); i=int(u)
    return sum(w[:i])+((u-i)*w[i] if i<len(w) else 0)
def real(a):
    return sum(weights((a,)))+(1-h)**a*sum(weights((t-a,)))
w=weights((3,3))
assert cost(4,(3,3))==min(cost(4,(i,t-i)) for i in range(1,t))==F(5,2)
assert cost(4,(1,5))==F(21,8)
assert cost(F(4001,1000),(3,3))>F(5,2)
assert sum(w)==F(17,4) and real(3)==F(153,64) and real(2)==F(129,64)
assert min(range(1,t),key=real)==2
print(json.dumps({"restarted_weights":list(map(str,w)),
                  "restarted_balanced_at_4":str(cost(4,(3,3))),
                  "restarted_unbalanced_at_4":str(cost(4,(1,5))),
                  "restarted_balanced_full":str(sum(w)),
                  "single_switch_balanced_full":str(real(3)),
                  "single_switch_best_full":str(real(2)),
                  "single_switch_best_first_interval":2},separators=(",",":")))
