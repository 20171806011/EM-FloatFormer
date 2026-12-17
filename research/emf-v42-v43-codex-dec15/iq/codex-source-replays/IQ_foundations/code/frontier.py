#!/usr/bin/env python3
"""Exact Bayes certificates for the eight-state delayed-reference model.

Standard library only. No model weights, signals or network. Coordinate i is
bit i (least-significant bit first). G flips bit 2 iff bit 0 is set.
P is a partition of x=0..7. An integer s represents the set of x with bit
x of s equal to 1. Tuples of s are canonical, ordered by least element.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

N = 8
ALL = (1 << N) - 1
Q = range(N)
BASIS = (1,2,4)
def parity(x): return x.bit_count() & 1
def shear(x): return x ^ ((x & 1) << 2)
def members(s): return [x for x in Q if s >> x & 1]
def image(s): return sum(1 << shear(x) for x in members(s))
def vec(s): return tuple(s >> x & 1 for x in Q)
def ratio(x): return str(F(x))
def partitions(s):
    if not s:
        yield ()
        return
    lead, rest = s & -s, s & (s-1)
    u = rest
    while True:
        for p in partitions(rest ^ u):
            yield (lead | u,) + p
        if u == 0: break
        u = (u-1) & rest

PART = {m:[] for m in range(1,9)}
for part in partitions(ALL):
    PART[len(part)].append(part)
assert [len(v) for v in PART.values()] == [1,127,966,1701,1050,266,28,1]

# Each leaf returns unnormalised loss, number of readings weighted by mass,
# and a tree. A leaf is a predicted parity bit. At an internal tuple its
# entries are (1-based probe address, child for receipt 0, child for 1).
# Price and probability calculations are integer. In every return,
# numerator units are source weight times 8**number_of_remaining_slots.
@cache
def bayes(w,q,k,available,price4=0):
    total = sum(w)
    pos = sum(v for x,v in enumerate(w) if parity(q & x))
    scale = 8**k
    best = min(pos,total-pos)*scale, 0, int(2*pos>total)
    if not k or not best[0]: return best
    for a in available:
        nxt = tuple(j for j in available if j!=a)
        children = []
        for b in (0,1):
            mass = tuple(v*(7 if parity(x & a)==b else 1) for x,v in enumerate(w))
            children.append(bayes(mass,q,k-1,nxt,price4))
        (e0,c0,t0),(e1,c1,t1) = children
        e,c = e0+e1, c0+c1+total*scale
        if (4*e+price4*c,c) < (4*best[0]+price4*best[1],best[1]):
            best = e,c,(a.bit_length(),t0,t1)
    return best

@cache
def cell(s,k,price4=0):
    errors = reads = 0
    for h in (s,image(s)):
        for q in Q:
            e,c,_ = bayes(vec(h),q,k,BASIS,price4)
            errors += e
            reads += c
    return errors,reads

def signed(w,q):
    return sum(v * (-1 if parity(x&q) else 1) for x,v in enumerate(w))

# Independent formula for K=1, allows a nonbinary weight vector.
def wloss(w):
    a = [abs(signed(w,q)) for q in Q]
    return 64*sum(w) - sum(max(4*a[q],3*max(a[q^i] for i in g))
                for g in ((1,2,4),(1,2,5)) for q in Q)

def table(k,price4=0):
    den = 128*(8**k)
    tab = {}
    for m,ps in PART.items():
        scores = []
        for p in ps:
            e = sum(cell(s,k,price4)[0] for s in p)
            c = sum(cell(s,k,price4)[1] for s in p)
            scores.append((4*e+price4*c,c,e,p))
        best = min(scores)
        inv = min(v for v in scores if set(v[3])==set(map(image,v[3])))
        tab[m] = dict(risk=F(best[2],den), expected_reads=F(best[1],den),
                      value=F(best[0],4*den), minimizers=sum(x[0]==best[0] for x in scores),
                      witness=best[3], invariant_risk=F(inv[2],den),
                      invariant_reads=F(inv[1],den), invariant=inv[3])
    assert all(tab[m]['value']>=tab[m+1]['value'] for m in range(1,8))
    return tab

def all_at_most(m):
    for j in range(1,m+1): yield from PART[j]

def erased_bound(m):
    """For a marked erasure of probability 1/4, minimise
    [R1-L] + [R2 | marked - L]/4. R2 has a single common decoder,
    which does not see the first G. Both update maps may collapse names.
    """
    @cache
    def combine(a,b): return wloss(tuple(i+j for i,j in zip(vec(a),vec(b))))
    def mappings(p):
        return [tuple(sum(s for s,t in zip(p,fn) if t==j) for j in range(m))
                for fn in product(range(m), repeat=len(p))]
    scores = sorted((sum(wloss(vec(s)) for s in p),p) for p in all_at_most(m))
    l = scores[0][0]
    best,visits,skipped = None,0,0
    for s,p in scores:
        # On the residual channel the incoming memory is arbitrary, but
        # X is still uniform. Hence no component can score below l.
        if best and 8*(s-l) >= best[0]:
            skipped += 1
            continue
        maps0,maps1 = mappings(p),mappings(tuple(map(image,p)))
        for f0,f1 in product(maps0,maps1):
            v = sum(combine(a,b) for a,b in zip(f0,f1))
            assert v>=2*l
            candidate = (8*(s-l) + (v-2*l),p,f0,f1)
            if best is None or candidate<best: best=candidate
            visits+=1
    return dict(base=F(l,1024),excess_per_pair=F(best[0],8192),
                certificate=best[1:],pairs_visited=visits,partitions_pruned=skipped)

def encoded_table(p):
    """Generate and literally replay the 24-entry stationary controller."""
    assert all(image(s)==s for s in p)
    labels = [next(j for j,s in enumerate(p) if (s>>x)&1) for x in Q]
    out = []
    for s in p:
        row = []
        for q in Q:
            e,c,t = bayes(vec(s),q,1,BASIS,1)
            if isinstance(t,int):
                item = 4*t
            else:
                i,a,b = t
                assert a!=b
                item = i | (a<<2)
            row.append(item)
        out.append(row)
    # B is the fair target, U = B xor parity(q & x_now).
    err = read = mass = 0
    histogram = Counter()
    for x0,g,q,b,noise in product(Q,(0,1),Q,(0,1),(0,1)):
        x = shear(x0) if g else x0
        assert labels[x0]==labels[x]
        u = b ^ parity(q&x)
        v = out[labels[x0]][q]
        i,phase = v&3,v>>2
        z = 0 if not i else ((x>>(i-1))&1)^noise
        guess = u ^ phase ^ z
        weight = 1 if noise else 7
        err += weight*(guess!=b)
        read += weight*(i!=0)
        mass += weight
        histogram[(i,guess!=b)] += weight
    assert F(err,mass)==F(9,64) and F(read,mass)==F(3,8)
    return dict(cells=list(map(members,p)),initial_labels=labels,table=out,
                entry_encoding="bits 0-1 address (0 skip, 1..3 probe), bit 2 xor phase",
                static_data_bits=16+24*3, live_labels=3, fixed_width_bits=2,
                error=F(err,mass), expected_reads=F(read,mass),
                weighted_mass=mass,weighted_errors=err,weighted_reads=read,
                histogram={str(k):v for k,v in sorted(histogram.items())})

def timing_checks():
    """Pay at most once per turn. Select coordinate before versus after q.
    Late: the same mask U is a fair independent coin and gives no benefit.
    Early: charge one read regardless of whether the decoder ignores it.
    """
    def sub(s,late,known):
        def one(h):
            a = [abs(signed(vec(h),q)) for q in Q]
            f = lambda q,i: max(4*a[q],3*a[q^i])
            reward = (sum(max(f(q,i) for i in BASIS) for q in Q) if late
                      else max(sum(f(q,i) for q in Q) for i in BASIS))
            return 32*h.bit_count()-reward
        return one(s)+(one(s) if known else one(image(s)))
    results = {}
    for late,known in product((False,True),repeat=2):
        cost = {s:sub(s,late,known) for s in range(1,256)}
        results[('q_then_probe' if late else 'probe_then_q') +
                ('_G_preannounced' if known else '_G_delayed')] = {
            m:F(min(sum(cost[s] for s in p) for p in all_at_most(m)),1024)
            for m in range(1,9)}
    return results

def main():
    tables = {k:table(k) for k in range(4)}
    for s in range(1,256):
        assert cell(s,1)[0]==wloss(vec(s))
        assert cell(s,0)[0]*8==sum((4*(s.bit_count()-abs(signed(vec(h),q))))
                        for h in (s,image(s)) for q in Q)
    price = {k:table(k,1)[3] for k in (1,2,3)}
    assert all(rec['value']==F(15,64) for rec in price.values())
    controller = encoded_table((65,34,156))
    assert controller['error']+controller['expected_reads']/4==price[1]['value']
    gaps = {m:erased_bound(m) for m in (2,3)}
    assert gaps[2]['excess_per_pair']==F(3,256)
    assert gaps[3]['excess_per_pair']==F(1,512)
    assert tables[1][2]['minimizers']==2 and tables[1][3]['minimizers']==12
    inverse = {}
    for eps in (F(9,64),F(13,128)):
        once,repeat = [],[]
        for k in range(4):
            t=tables[k]
            single=min(m for m in t if t[m]['risk']<=eps)
            stable=min(m for m in t if t[m]['invariant_risk']<=eps)
            if single!=stable:
                assert stable==single+1 and k==1
                assert gaps[single]['base']==eps and gaps[single]['excess_per_pair']>0
            once.append(single); repeat.append(stable)
        inverse[str(eps)] = dict(one_round=once,any_T_ge_2=repeat)
    assert inverse=={'9/64':{'one_round':[6,2,2,2],'any_T_ge_2':[6,3,2,2]},
                     '13/128':{'one_round':[6,3,3,3],'any_T_ge_2':[6,4,3,3]}}
    timing=timing_checks()
    assert timing['q_then_probe_G_preannounced'][2]==F(3,32)
    print(json.dumps(dict(model='binary 3D, iid I/shear, uniform q in 0..7, BSC 1/8, no repeats per round',
              partitions_per_size={m:len(ps) for m,ps in PART.items()},
              table=tables, price_one_quarter_M3=price,controller=controller,
              erased_gaps=gaps,min_labels=inverse, timing=timing),
              ensure_ascii=False,sort_keys=True,indent=2,default=ratio))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    main()
