"""Independent finite Bayes and interval checks for the hidden actuator."""
import itertools
from fractions import Fraction as F
import controller
import frontier


def bayes(p,theta,y):
    """Enumerate the old state, actual action, next state and noisy observation."""
    joint = [F(0),F(0)]
    for i,b,j in itertools.product((0,1),repeat=3):
        stay = F(1+i+b,4)
        joint[j] += (p if i else 1-p)*(stay if j else 1-stay)*(
            1-theta if b==y else theta)/2
    assert sum(joint)==F(1,2)
    return joint[1]/sum(joint)


def raw_loss(p,axis,minus,plus):
    risk = F(0)
    for i,t1,t2,z,j in itertools.product((0,1),(-1,1),(-1,1),(-1,1),(0,1)):
        val = (t1,t2)[j]
        bias = (axis[0]+axis[1]*(2*i-1))*F(3*t1+4*t2,20)
        assert -1 < bias < 1
        prob = (1+z*bias)/2
        answer = (minus if z==-1 else plus)[j]
        risk += (p if i else 1-p)*prob*(answer-val)**2/8
    return risk


def greedy(points,r):
    right = -10
    n = 0
    for x in points:
        if x>right:
            right = x+2*r
            n += 1
    return n


def width(r):
    if r>=1:
        return 1
    if r>=F(1,2):
        return 2
    if r>=F(1,4):
        return 3
    return 1+2*width(r*4)


def greedy_check():
    grid = {F(-1),F(0),F(1)}
    for _ in range(8):
        grid = {F(0)} | {(x+s)/4 for x in grid for s in (-3,3)}
    support = sorted(grid)
    counts = []
    for j in range(15):
        for c in (F(99,100),F(1),F(101,100)):
            r = c/(2**j)
            n = greedy(support,r)
            assert n == width(r)
            counts.append(n)
    return {"points":len(grid),"radii":len(counts),"at_dyadic_radii":counts[1::3]}


def controller_audit():
    histories = traces = probes = 0
    for theta in map(F,("0","1/8","1/4","3/8","31/64","1/2")):
        g = 1-2*theta
        projected = [(F(1,2),F(0),())]
        for n in range(10):
            following = []
            for p,c,w in projected:
                assert 6*(p-F(1,2))==g*c
                histories += 1
                for b in (0,1):
                    following.append((bayes(p,theta,b),(c+3*(2*b-1))/4,w+(b,)))
            if n:
                lo = sorted(c for p,c,w in projected)
                assert min(y-x for x,y in zip(lo,lo[1:])) >= F(4,4**n)
            projected = following
        for M,L in ((1,2),(2,3),(3,2),(7,4),(8,8),(9,2),(15,6),(31,8),(31,64),(127,18)):
            table = controller.build(theta,M,L,16)
            limits = controller.analyze(table)
            assert limits["pre_used"]<=M and limits["post_used"]<=L
            bound = F(limits["rational_table_supremum"])
            n,m = table["depth"]
            # Independent traversal in public receipt order. Each reached name
            # represents exactly the suffix read from the input word.
            seen = set()
            paths = [(0,(),F(0))]
            for _ in range(n+3):
                more = []
                for idx,w,x in paths:
                    seen.add(idx)
                    last = w[max(0,len(w)-n):]
                    assert idx+1 == int("1"+"".join(map(str,last)),2)
                    row = table["names"][idx]
                    for label,z in zip(row["on_receipt"],(-1,1)):
                        assert label%2 == int(z==1)
                        assert label//2+1 == int("1"+"".join(map(str,w[max(0,len(w)-m):])),2)
                    for bit,new in enumerate(row["step"]):
                        more.append((new,w+(bit,),(x+3*(2*bit-1))/4))
                    traces += 1
                paths = more
            assert seen == set(range(len(table["names"])))
            # Independently integrate the unnormalized hidden-sign experiment at
            # both limiting endpoints of every reachable label.
            empirical = []
            for i,row in enumerate(table["names"]):
                digits = bin(i+1)[3:]
                endpoints = {F(-1),F(1)} if len(digits)==n else {F(0)}
                for bit in digits:
                    endpoints = {(x+(3 if bit=="1" else -3))/4 for x in endpoints}
                for x in endpoints:
                    a = list(map(F,row["probe"]))
                    b,c = (list(map(F,table["late_answers"][l])) for l in row["on_receipt"])
                    p = F(1,2)+g*x/6
                    risk = raw_loss(p,a,b,c)
                    excess = risk-1+(1+(2*p-1)**2)/32
                    empirical.append(excess)
                    probes += 1
            assert max(empirical)==bound
    return {"Bayes_prefixes":histories, "checked_lookups":traces,
            "exact_kernel_endpoints":probes, "table_configurations":60}


def verify_special():
    checks = 0
    for n in (7,9):
        data = frontier.build(n)
        # Reconstruct the unique successor names from physical words, without
        # using the interval compiler to decide membership.
        jobs = [(data["initial"],F(1,2))]
        hit = set()
        for t in range(12):
            more = []
            for index,p in jobs:
                a = data["pre"][index]
                lo,hi = a["range64"]
                X = 12*(p-F(1,2))
                assert lo <= X*64 <= hi
                v,w = map(F,a["w"])
                assert (v-1)**2+(w-(2*p-1))**2<=F(1,96)**2
                hit.add(index)
                for bit in (0,1):
                    more.append((a["step"][bit],bayes(p,F(1,4),bit)))
                checks+=1
            jobs=more
        assert hit==set(range(n))
    return checks


def check():
    return {"isolated":greedy_check(),"compiled":controller_audit(),
            "sharp_physical_prefixes":verify_special()}


if __name__=="__main__":
    import json
    print(json.dumps(check(),indent=2,sort_keys=True))
