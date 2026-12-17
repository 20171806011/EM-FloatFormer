from fractions import Fraction as F
from functools import cache
from itertools import product
import json

def theory(B,q):return (q,min(2*q/3,F(1,4)),q/3,F(0))[B]
def partitions(n,k,parts=()):
    if n==0:
        yield parts
        return
    bit=1<<(n-1)
    for j in range(len(parts)):
        yield from partitions(n-1,k,parts[:j]+(parts[j]|bit,)+parts[j+1:])
    if len(parts)<k: yield from partitions(n-1,k,parts+(bit,))
def shape(P):
    s=[]
    for mask in P:
        n=mask.bit_count()
        for j in range(3):
            c=sum((x>>j&1) for x in range(8) if (1<<x)&mask)
            s.append((n,min(c,n-c)))
    return s
N=0
for B in range(4):
    P=[shape(s) for s in partitions(8,1<<B)]
    grid=sorted({F(0),F(1,2),F(3,8)}|{F(c,n) for s in P for n,c in s})
    for q in grid:
        opt=min(sum((min(q*n,m) for n,m in s), F(0))/24 for s in P)
        assert opt==theory(B,q), (B,q,opt,theory(B,q))
    N+=len(P)
T=('S','V0','V1')
def post(b,a,t,j,y):
    p=(b if j else 1-b) if t=='S' else a*int(str(j)==t[1])
    return p if y else 1-p
def maker(B,a,b):
    @cache
    def val(weights,n):
        w=sum(weights)
        stop=w*theory(B,min(weights)/w) if w else F(0)
        if not n:return stop
        return min([stop]+[trial(weights,t,n-1) for t in T])
    def trial(w,t,n):
        return sum(val(tuple(w[j]*post(b,a,t,j,y) for j in (0,1)),n)
                   for y in (0,1))
    return val,trial
a=F(1,5);b=F(11,20)
v,t=maker(1,a,b)
assert (t((F(11,20),F(9,20)),'V0',0),t((F(11,20),F(9,20)),'V1',0))==(F(89,400),F(91,400))
assert v((F(1,2),F(1,2)),2)==F(1,5)
def witness(a):
    return (1-a/2)*theory(1,(1-a)/(2-a))
for i in range(1,100):
    q=F(i,100)
    assert (witness(q)<F(1,6))==(q>F(1,2))
    if q>F(1,2): assert (theory(1,1-q)<F(1,6))==(q>F(3,4))
prior=(F(1,2),F(1,2))
def static2(B,a,b,t0,t1):
    out=F(0)
    for y,z in product((0,1),repeat=2):
        w=[prior[j]*post(b,a,t0,j,y)*post(b,a,t1,j,z) for j in (0,1)]
        s=sum(w)
        if s:out+=s*theory(B,min(w)/s)
    return out
p=[static2(B,a,b,'V0',t0) for B in (0,1) for t0 in ('V0','V1')]
assert p==[F(8,25),F(2,5),F(41,200),F(1,5)]
print(json.dumps({'exact_archive_partitions_checked_over_budgets':N,
 'posterior_45_confirm_challenge_risks':['89/400','91/400'],
 'two_witness_repeat_alternate_planning_then_silent':[str(x) for x in p],
 'adaptive_B1_cap_two_optimum':'1/5','one_extra_backup_risk':'1/6',
 'weak_a_1_5_one_witness_B1':str(witness(F(1,5))),
 'strong_a_3_4_one_witness_B1':str(witness(F(3,4))),
 'strict_audit_purchase_thresholds':['a>1/2','beta>3/4']},indent=2))
