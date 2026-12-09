#!/usr/bin/env python3
"""Exact replay from the five latent population bits. No external inputs."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

SIGNS = (-1, 1)


def worlds(s):
    table = defaultdict(list)
    for x,y,f,u0,u1 in product(SIGNS, repeat=5):
        a,b,t = x+u0,y+f,x+F(s*(y-f)+u1,2)
        table[a,b,t].append((x,y))
    return table


def direction(x):
    return int(x>0)-int(x<0)


def proposed(r):
    a,b,t = r
    step = abs(t-a)
    if step == 0:
        return F(0)
    if abs(b) == 2:
        return min(F(1),step)
    if a != 0 and t == 3*F(a,4):   # feasible support: |a|=2 and b=0
        return step
    if step >= F(3,2):
        return F(1,8)
    return F(0)


def conditional_gain(table,r,contrast,step):
    a,b,t = r
    xhat = a+direction(t-a)*step
    return sum((a+contrast*b-x-contrast*y)**2 - (xhat+contrast*b-x-contrast*y)**2
               for x,y in table[r])/F(len(table[r]))


def audit():
    tables = {s:worlds(s) for s in SIGNS}
    counts = {s:Counter({r:len(truth) for r,truth in rows.items()})
              for s,rows in tables.items()}
    assert counts[-1] == counts[1]
    fibres = counts[1]
    assert (len(fibres),sum(fibres.values())) == (30,32)

    # Chosen once, independent of the particular report and policy.
    mixture = {(s,t): F(15 if t==-s else 1,32)
               for s,t in product(SIGNS, repeat=2)}
    assert sum(mixture.values()) == 1

    def dual_cell(r,step):
        return sum(w*conditional_gain(tables[s],r,t,step) for (s,t),w in mixture.items())

    # Derive each dual quadratic independently by evaluating exact original
    # squared-error differences; unit increment is a polynomial probe, not
    # counted as an admissible policy for a cell with cap <1.
    classes = Counter()
    upper = F(0)
    for r,mass in fibres.items():
        a,b,t = r
        cap = abs(t-a)
        assert cap > 0
        coefficient = dual_cell(r,F(1))+1
        assert dual_cell(r,F(0)) == 0 and dual_cell(r,F(2)) == 2*coefficient-4
        max_step = min(cap,max(F(0),coefficient/2))
        assert proposed(r) == max_step
        assert dual_cell(r,max_step) == coefficient*max_step-max_step**2
        # Report classes allow different cap even when the optimum is interior.
        classes[cap,coefficient,max_step] += mass
        upper += mass*dual_cell(r,max_step)/32

    expected = {
        (F(1,2),F(2),F(1,2)): 8, (F(3,2),F(2),F(1)): 8,
        (F(1,2),F(15,4),F(1,2)): 2, (F(1,2),F(-15,4),F(0)): 2,
        (F(1,2),F(0),F(0)): 4,
        (F(3,2),F(1,4),F(1,8)): 4, (F(5,2),F(1,4),F(1,8)): 4,
    }
    assert classes == expected
    print("Identical report law: 32 equiprobable states/world, 30 raw cells.")
    for (cap,coefficient,max_step),mass in sorted(classes.items()):
        print("cap=%s, dual coefficient=%s, step=%s, count=%s" %
              (cap,coefficient,max_step,mass))

    def gains(policy):
        return {(s,t): sum(mass*conditional_gain(tables[s],r,t,policy(r))
                           for r,mass in fibres.items())/32
                for s,t in mixture}

    got = gains(proposed)
    assert all(g == F(139,256) for g in got.values()) and upper == F(139,256)
    constant = gains(lambda r: F(2,7)*abs(r[2]-r[0]))
    aligned_only = gains(lambda r: proposed(r) if r[1] else 0)
    assert min(constant.values()) == F(1,7)
    assert min(aligned_only.values()) == F(7,16)
    assert conditional_gain(tables[1],(2,0,F(3,2)),1,F(1,2)) == F(-1,4)
    print("Policy-independent dual ceiling:",upper)
    print("Exact (s,contrast) gains:",[(key,str(g)) for key,g in sorted(got.items())])
    print("Best constant benchmark: 1/7 (lambda=2/7); aligned-only policy: 7/16.")
    print("A reachable old-exact cell does worsen by 1/4 under the optimal population policy.")


if __name__ == "__main__":
    audit()
