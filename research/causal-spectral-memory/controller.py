"""Stationary finite tables for the two-state actuator. Python standard library only."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt

GAIN = F(1,4)
DIRECTION = (F(3,5), F(4,5))
LAM = GAIN*GAIN/2


def depth(names):
    assert names >= 1
    return (names+1).bit_length()-2


def append(name, bit, n):
    """Internal one-based prefix code, with a single leading marker."""
    word = 2*name+bit
    return word if name < 2**n else 2**n + word % 2**n


def history(name):
    return tuple(int(c) for c in bin(name)[3:])


def representative(name):
    x = F(0)
    for bit in history(name):
        x = (x + 3*(2*bit-1))/4
    return x


def suffix(name, m):
    return name if name < 2**m else 2**m + name % 2**m


def root_floor(x, bits):
    scale = 1 << bits
    a = isqrt((x.numerator * scale * scale)//x.denominator)
    assert F(a,scale)**2 <= x < F(a+1,scale)**2
    return F(a,scale)


def rational_axis(t, bits):
    # Stereographic parameter t/(1+sqrt(1+t^2)). Find the lower dyadic
    # approximation in absolute value using the monotone inverse 2s/(1-s^2).
    unit = 1 << bits
    left, right = 0, unit
    while left+1 < right:
        mid = (left+right)//2
        if 2*mid*unit <= abs(t)*(unit*unit-mid*mid):
            left = mid
        else:
            right = mid
    s = F(left if t>=0 else -left,unit)
    return (1-s*s)/(1+s*s), 2*s/(1+s*s)


def build(theta, names, late, bits):
    if not (F(0) <= theta <= F(1,2) and names >= 1 and late >= 2 and bits >= 1):
        raise ValueError("Need 0 <= theta <= 1/2, M >= 1, L >= 2, bits >= 1.")
    g = 1-2*theta
    n, m = depth(names), min(depth(late//2),depth(names))
    # If post memory is abundant, stop at n. No finer value is available there.
    if g == 0:
        n = m = 0
    a = []
    d = []
    for i in range(1,2**(n+1)):
        axis = rational_axis(g*representative(i)/3, bits)
        j = suffix(i,m)-1
        a.append({"step": [append(i,b,n)-1 for b in (0,1)],
                  "probe":list(map(str,axis)), "on_receipt":[2*j,2*j+1]})
    for i in range(1,2**(m+1)):
        t = g*representative(i)/3
        amp = root_floor(1+t*t,bits)
        for z in (-1,1):
            d.append([str(z*GAIN*amp*b) for b in DIRECTION])
    return {"theta":str(theta),"budget":[names,late],"precision":bits,
            "depth":[n,m],"start":0,"names":a,"late_answers":d}


def analyze(table):
    """Exact supremum over all finite histories via both limiting endpoints."""
    g = 1-2*F(table["theta"])
    n,m = table["depth"]
    M,L = table["budget"]
    b = table["precision"]
    worst = F(0)
    witnesses = []
    for i,row in enumerate(table["names"]):
        length = len(history(i+1))
        mid = representative(i+1)
        width = F(0) if length<n else F(1,4**n)
        axis = tuple(map(F,row["probe"]))
        assert sum(a*a for a in axis)==1
        neg,pos = (list(map(F,table["late_answers"][j])) for j in row["on_receipt"])
        assert all(x==-y for x,y in zip(neg,pos))
        amp = pos[0]/(DIRECTION[0]*GAIN)
        assert pos[1]==GAIN*amp*DIRECTION[1]
        for x in set((mid-width,mid+width)):
            r = LAM*((axis[0]*amp-1)**2+(axis[1]*amp-g*x/3)**2)
            if r > worst:
                worst, witnesses = r, []
            if r == worst:
                witnesses.append((i,str(x)))
    # m=n makes the second quantization free, even if the post budget is much larger.
    pre = g/(3*4**n)
    post = F(0) if m == n else g*g/(9*4**m)
    rounding = F(0) if not g else F(5,2**b)
    guarantee = LAM*(pre+post+rounding)**2
    optimal_lower = LAM*max(g*g/(36*M**4),g**4/(82944*L**4))
    assert optimal_lower <= worst <= guarantee
    return {"pre_used":len(table["names"]),"post_used":len(table["late_answers"]),
            "rational_table_supremum":str(worst),"analytic_upper":str(guarantee),
            "all_controller_lower":str(optimal_lower),"maximizing_endpoints":sorted(witnesses)}


def evaluate(table, word, receipt, query):
    """The only online interface. All names and question indices are zero based."""
    state = table["start"]
    for bit in word:
        state = table["names"][state]["step"][bit]
    row = table["names"][state]
    after = row["on_receipt"][int(receipt==1)]
    return row["probe"], table["late_answers"][after][query]


def example():
    table = build(F(1,8),15,6,12)
    return {"table":table,"bounds":analyze(table)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--theta",type=F,default=F(1,8))
    p.add_argument("--pre",type=int,default=15)
    p.add_argument("--post",type=int,default=6)
    p.add_argument("--bits",type=int,default=12)
    p.add_argument("--word",help="Binary history for a lookup instead of a full dump")
    p.add_argument("--receipt",type=int,choices=(-1,1),default=1)
    p.add_argument("--query",type=int,choices=(0,1),default=0)
    args = p.parse_args()
    t = build(args.theta,args.pre,args.post,args.bits)
    if args.word is None:
        result = {"table":t,"bounds":analyze(t)}
    else:
        if set(args.word)-set("01"):
            p.error("The history must be binary.")
        command,answer = evaluate(t,map(int,args.word),args.receipt,args.query)
        result = {"probe":command,"estimate":answer}
    print(json.dumps(result,indent=2,sort_keys=True))
