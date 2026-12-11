"""Exact, CPU-only falsification tests for the causal innovation bounds."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import lcm, ceil, prod


def advance(a, eta, M, w):
    L = min(F(1), a*w+2*eta)
    return L+(1-L)/M


def clipped(t, d):
    return min(d,max(0,t))


def terminal_test(d, rows, m, width):
    # All terminal intervals represented by their integer left endpoint.
    # Masks identify which (old label, physical report) rows they service.
    if any(r-l>width for l,r in rows):
        return False
    maskset = set()
    for start in range(0,d-width+1):
        maskset.add(sum(1<<k for k,(l,r) in enumerate(rows)
                        if start<=l and r<=start+width))
    goal = (1 << len(rows))-1
    def solve(remaining, count):
        if not remaining:
            return True
        if count==0:
            return False
        one = remaining & -remaining
        return any(solve(remaining & ~mask,count-1)
                   for mask in maskset if (mask & one))
    return solve(goal,m)


def exhaustive_one():
    # Finite state and input lattices. All initial encoders, including
    # disconnected fibers, and all permissible terminal covers are allowed.
    maps = tests = disconn = 0
    for m0,m,a,eta in product((1,2,3),(1,2,3),
            (F(0),F(1,2),F(1)), (F(0),F(1,8),F(1,2))):
        d = 2*m*lcm(m0*a.denominator,eta.denominator)
        x0 = tuple(i*d//m0 for i in range(m0+1))
        scaled = tuple(int(a*x) for x in x0)
        e = int(d*eta)
        initials = []
        for labels in product(range(m0), repeat=len(x0)):
            maps += 1
            if any(labels[i]==labels[k]!=labels[j]
                   for i,j,k in combinations(range(len(x0)),3)):
                disconn += 1
            # Equivalent relabelings induce the same terminal set cover.
            pattern = tuple(tuple(x for x,h in zip(scaled,labels) if h==g)
                            for g in sorted(set(labels),key=labels.index))
            if pattern not in initials:
                initials.append(pattern)
        banks = []
        for pattern in initials:
            rows = set()
            for fiber in pattern:
                for y in range(-d-e,d+e+1):
                    u0,u1 = max(-d,y-e),min(d,y+e)
                    # Integer hypotheses include the extremes exactly.
                    rows.add((clipped(min(fiber)+u0,d),clipped(max(fiber)+u1,d)))
            banks.append(tuple(rows))
        low,high = -1,d
        while low+1<high:
            test=(low+high)//2
            if any(terminal_test(d,rows,m,test) for rows in banks):
                high=test
            else:
                low=test
        assert F(high,d)==advance(a,eta,m,F(1,m0)),(m0,m,a,eta,low,high,d)
        tests+=1
    return tests,maps,disconn


def width(mask):
    if not mask:
        return 0
    return mask.bit_length() - (mask & -mask).bit_length()


def exhaustive_two():
    # Saturating integrator two updates after the initial write.
    # A row has one successor label, not one choice per hidden x.
    d=8
    @lru_cache(None)
    def expand(mask):
        return frozenset(sum(1<<x for x in {
            clipped(j+u,d) for j in range(d+1) if (mask>>j)&1})
            for u in range(-d,d+1)) if mask else frozenset()
    cells=set()
    for kinds in product(range(2), repeat=3):
        a=sum(1<<(4*i) for i in range(3) if kinds[i]==0)
        b=sum(1<<(4*i) for i in range(3) if kinds[i]==1)
        cells.add(tuple(sorted((a,b))))
    result=[]
    for stage in range(3):
        best=min(max(width(a),width(b)) for a,b in cells)
        assert best == d-2**(2-stage)
        result.append((len(cells),best))
        if stage==2:
            break
        new=set()
        for a,b in cells:
            # Rows are not deduplicated: two equal possible-state sets
            # may still be sent to distinct labels.
            rows=[]
            for mask in (a,b):
                if mask:
                    rows += [sum(1<<x for x in {
                         clipped(j+u,d) for j in range(d+1) if (mask>>j)&1})
                         for u in range(-d,d+1)]
            assert set(rows) == (expand(a)|expand(b))
            # For this fixture row choices with the same current and
            # next supports are equivalent for all later updates.
            acc={(0,0)}
            for row in sorted(rows,key=lambda m:-m.bit_count()):
                nxt=set()
                for p,q in acc:
                    nxt.add(tuple(sorted((p|row,q))))
                    nxt.add(tuple(sorted((p,q|row))))
                acc=nxt
            new |= acc
        cells=new
    return result


def physical_witnesses():
    # Incl. zero gain, saturation, endpoints and perturbations near unattained extrema.
    trials = saturations = 0
    for den in (2,3,5,7):
        for i,j in combinations(range(den+1),2):
            l,r = F(i,den),F(j,den)
            for a,eta in product((F(0),F(1,3),F(1,2),F(1)),(F(0),F(1,16),F(1,4),F(3,4))):
                L=min(F(1),a*(r-l)+2*eta)
                for k in range(10):
                    s=F(k,9)*(1-L)
                    ul,ur = s-a*l,s+L-a*r
                    y=(ul+ur)/2
                    assert -1<=ul<=ur<=1
                    assert abs(y-ul)<=eta and abs(y-ur)<=eta
                    assert clipped(a*l+ul,1)==s and clipped(a*r+ur,1)==s+L
                    for δ in (F(1,1024),F(1,2**32)):
                        assert abs(clipped(a*(l+δ)+ul,1)-s)<=δ
                        assert abs(clipped(a*(r-δ)+ur,1)-s-L)<=δ
                    trials += 1
                    saturations += int(L==1)
    return trials,saturations


def interval_grid():
    cases = 0
    for a,eta,m,w in product((F(0),F(1,4),F(2,3),F(1)),(F(0),F(1,6),F(1,2)),range(1,7),
                              (F(0),F(1,3),F(5,8),F(1))):
        L=min(F(1),a*w+2*eta)
        width=advance(a,eta,m,w)
        d=(1-L)/m
        for k in range(4):
            x=F(k,3)*(1-w)
            for y in (F(u,12) for u in range(-18,19)):
                low=clipped(a*x+y-eta,1)
                high=clipped(a*(x+w)+y+eta,1)
                cell=0 if not d else min(m-1,low//d)
                assert 0<=cell*d<=low<=high<=cell*d+width<=1
                cases+=1
    return cases


def product_drift():
    a=F(19,20)
    E,e=F(790,839),F(780,839)
    threshold=(1-a*E)/(E-a*E)
    assert threshold == F(177,79) and 5<threshold**2<6
    assert advance(a,0,2,e)==E and advance(a,0,3,E)==e
    A,B=F(1,2),F(1,3)
    for _ in range(200):
        assert A<=E and B<=e
        A,B=advance(a,0,2,B),advance(a,0,3,A)
    checks=0
    for a1,a2,t1,t2,e1,e2,x1,x2 in product(
           (F(0),F(1,2),F(7,8)),(F(1,3),F(3,4)),
           (F(0),F(1,128)),(F(0),F(1,80)),
           (F(1,4),F(2,3)),(F(1,3),F(3,5)),
           (F(0),F(1,2),F(1)),(F(0),F(1,3),F(1))):
        gains=(a1,a2);errors=(t1,t2);caps=(e1,e2);before=(x1*e1,x2*e2)
        g=[e*(1-p)-2*t for p,t,e in zip(gains,errors,caps)]
        assert min(g)>0
        minprod=prod((1-p*e-2*t)/c for p,t,e,c in zip(gains,errors,caps,g))
        for q in ((F(2),F(3)),(F(7,2),F(5,2)),(F(1),F(4)),(F(6),F(1))):
            if prod(q)>=minprod:
                continue
            after=[advance(a,t,z,x) for a,t,z,x in zip(gains,errors,q,before)]
            shift=sum((y-x)/c for y,x,c in zip(after,before,g))
            assert shift>0 and (shift/2+1)**2>=minprod/prod(q)
            checks+=1
    return threshold, checks


def two_bit_inventory():
    words=set(range(4))
    total=stable=0
    for mask in range(1,16):
        old={i for i in words if (mask>>i)&1}
        for tags in product(range(4),repeat=4):
            # unused, touches left only, touches right only, touches neither
            active={i for i in words if tags[i]}
            left={i for i in words if tags[i]==1}
            right={i for i in words if tags[i]==2}
            if not all((left-{i^3}) and (right-{i^3}) for i in old):
                continue
            assert len(old)<=len(left|right)<=len(active)
            total+=1
            if len(old)==len(active):
                assert active==left|right
                stable+=1
    return total, stable


def graph_checks():
    colorings=[]
    for b in (1,2,3):
        valid=0
        for table in product(range(b+1),repeat=2**b):
            if all(len({table[x]}|{table[x^(1<<i)] for i in range(b)})==b+1 for x in range(2**b)):
                valid+=1
        colorings.append(valid)
    assert colorings==[2,0,24]
    def syndrome(w):
        i=1;out=0
        while w:
            if w&1:
                out^=i
            i+=1
            w>>=1
        return out
    checks=0
    for r in (1,2,3,4):
        b=2**r-1
        for w in range(2**b):
            old=syndrome(w)
            for t in range(2**r):
                j=old^t
                new=w if j==0 else w^(1<<(j-1))
                assert new<2**b and (new^w).bit_count()<=1 and syndrome(new)==t
                checks+=1
    return colorings,checks


def slack_audit():
    checks=0
    for D,r,a in product(range(2,17),range(1,13),(F(0),F(1,3),F(1,2),F(7,8))):
        c=(D-1)*a
        H=sum(c**i for i in range(r+1))+c**(r+1)/(D-c)
        s=1/(2*H)
        d=s/(D-c)
        for _ in range(r+1):
            d=s+c*d
            assert 0<=d<1
        assert d==F(1,2)
        checks+=1
    return checks


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    print("one-step finite optima, raw initial encoders, noninterval encoders:",exhaustive_one())
    print("integrator 3 stages (reachable pairs, diameter in eighths):",exhaustive_two())
    print("report placements, including saturation:",physical_witnesses())
    print("clipped enclosure and common successor checks:",interval_grid())
    u,c=product_drift()
    print("two-coordinate threshold, drift checks:",u,c)
    print("admissible four-word endpoint inventories, stable:",two_bit_inventory())
    print("full 1-flip colorings B=1,2,3; individual syndrome writes:",graph_checks())
    print("diameter-slack identities:",slack_audit())
