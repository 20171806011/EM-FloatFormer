"""Small exact checks for the smooth contraction and staggered counting proof.

No samples of floating-point bump functions are used.  Only their values
at finite words are needed and all of these are rational.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json


def separation(d,depth):
    B = 2**d+2
    states = {F(0):0}
    frontier = [F(0)]
    for n in range(1,depth+1):
        frontier = [(x+L)/B for x in frontier for L in range(1,B-1)]
        assert set(frontier).isdisjoint(states)
        assert len(set(frontier)) == (2**d)**n
        states.update((x,n) for x in frontier)
    coords = sorted(states)
    smallest = min((y-x)*B**(min(states[x],states[y])+1) for x,y in zip(coords,coords[1:]))
    assert smallest>=1
    for x,y in zip(coords,coords[1:]):
        assert x+F(1,B**(states[x]+2)) < y-F(1,B**(states[y]+2))
    return [d,depth,len(coords),str(smallest)]


def inner(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))


def sphere(w,f):
    x = (w/2,)+tuple(v/(2*len(f)) for v in f)
    n = inner(x,x)
    assert n <= 1
    u = ((1-n)/(1+n),)+tuple(2*t/(1+n) for t in x)
    assert inner(u,u)==1
    return u


def audit_risk(d):
    # First pulse of the actual family, including d=2.
    T = 2**(d+2)
    eta = F(1,(2**d+2)**T)
    q = F(3,5),F(4,5)
    data = [(F(0),(F(0),)*d),(F(1),(F(0),)*d)]
    for w in (F(0),F(3,4)):
        for p in product((0,T//2,T),repeat=d):
            data.append((w, tuple(eta*(1+F(i,T)) for i in p)))
    seen = 0
    for (w,f),(v,g) in product(data,repeat=2):
        U,V = sphere(w,f),sphere(v,g)
        radius = max([abs(w-v)]+[abs(x-y) for x,y in zip(f,g)])
        dist2 = sum((a-b)**2 for a,b in zip(U,V))/32
        assert radius**2/(128*d*d) <= dist2 <= radius**2/8
        risk = F(0)
        for z,a,b,j in product((-1,1),(-1,1),(-1,1),(0,1)):
            truth = (a,b)
            mass = (1+z*inner(U,V)*inner(q,truth)/4)/2
            assert 0<mass<1
            risk += mass*(z*q[j]/4-truth[j])**2/8
        assert risk-F(31,32)==dist2
        seen += 1
    return seen


def clock_marks(d,k,D,n):
    # A real deterministic controller ignores the initial D bits per coordinate.
    # Enumerate the full relation of retained and actual counts at each layer.
    # The date, the auxiliary suffix and the relative age will be added below.
    bits = list(product((0,1),repeat=d))
    zero = (0,)*d
    add = lambda x,b:tuple(i+j for i,j in zip(x,b))
    rel = {(zero,zero)}
    floor = {}
    for t in range(2*k+1):
        support = defaultdict(list)
        for m,x in rel:
            support[m].append(x)
        if t>=k:
            for m,vectors in support.items():
                lo = tuple(map(min,zip(*vectors)))
                hi = tuple(map(max,zip(*vectors)))
                assert lo==m and all(b-a<=D for b,a in zip(hi,lo))
                floor[t,m] = lo
        if t==2*k:
            break
        rel = {(m if t<D else add(m,b),add(x,b)) for m,x in rel for b in bits}
    schedules = list(product((0,3),repeat=n))
    labels = {}
    for seq in schedules:
        u = F(0)
        for date in range(1,n+3*k+1):
            u = (u+seq[(date-1)%n])/4
            if date>=n:
                labels[seq,date] = u
    for date in range(n,n+3*k+1):
        values = sorted(labels[seq,date] for seq in schedules)
        assert min(b-a for a,b in zip(values,values[1:])) >= F(2,4**n)
    marks = set()
    paths = 0
    least = k
    for seq,s,p in product(schedules,range(k),product(range(k+1),repeat=d)):
        # The first D digits carry as many ones as possible.
        m = tuple(max(0,x-D) for x in p)
        x = p
        marked = 0
        for t in range(k,2*k):
            date = n+s+t
            lo = floor[t,m]
            assert all(u<=v for u,v in zip(lo,p))
            if lo==p:
                # Extract recent n digits by integer truncation.
                label = (t,m,int(4**n*labels[seq,date]))
                assert (date,label) not in marks
                marks.add((date,label))
                marked += 1
                b = zero
            else:
                i = next(j for j in range(d) if lo[j]<p[j])
                b = tuple(int(i==j) for j in range(d))
            m,x = add(m,b),add(x,b)
            assert all(a<=c for a,c in zip(floor[t+1,m],add(lo,b)))
        assert (m,x) in rel
        assert marked+sum(x)==k+sum(p)
        assert marked>=k-d*D
        least = min(least,marked)
        paths += 1
    need = len(schedules)*k*(k+1)**d*(k-d*D)
    assert len(marks)>=need>0
    assert least==k-d*D
    return {"d_k_D_n":[d,k,D,n],"paths":paths,"minimum_marks_per_path":least,
            "marks":len(marks),"proved_floor":need,
            "mark_dates":len({t for t,m in marks}),"terminal_pairs_without_aux":len(rel)}


def check():
    return {"finite_data_digit_gaps":[separation(1,10),separation(2,5),separation(3,3)],
            "rational_experiment_pairs":[audit_risk(1),audit_risk(2)],
            "auxiliary_schedule_audits":[clock_marks(*p) for p in
                                         ((1,6,2,4),(2,6,2,3),(3,4,1,2))]}


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
