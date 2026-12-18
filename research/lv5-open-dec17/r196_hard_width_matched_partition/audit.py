import itertools as it
import json
from fractions import Fraction as F

N = 4
A = F(3, 4)
words = range(N)
modes = range(1, N)
encoders = list(it.product(range(2), repeat=N))

def ticket(x, j):
    return 0 if x in (0, j) else x

def optimum_error(enc, j, a, choices, wrong=False):
    law = {}
    for x in words:
        m = enc[x]
        g = choices[m]
        tickets = [(None, 1 - a * g)]
        if wrong:
            tickets += [(ticket(v, j), a * g / N) for v in words]
        else:
            tickets += [(ticket(x, j), a * g)]
        for y, mass in tickets:
            hist = law.setdefault((m, y), [F(0)] * N)
            hist[x] += mass / N
    return 1 - sum(map(max, law.values()))

def cost(enc, gate):
    return sum(gate[m] for m in enc) / N

def gate_vertices(enc, cap):
    # The gate depends on the announced j, so each context can optimize independently.
    p = [F(enc.count(m), N) for m in range(2)]
    g = set()
    for i in range(2):
        for fixed in map(F, range(2)):
            base = [F(0), F(0)]
            base[1-i] = fixed
            for u in (F(0), F(1), (cap-p[1-i]*fixed)/p[i] if p[i] else F(0)):
                base[i] = u
                if 0 <= u <= 1 and cost(enc, base) <= cap:
                    g.add(tuple(base))
    return g

def capped(enc, cap, a=A, wrong=False):
    return tuple(min(optimum_error(enc,j,a,g,wrong) for g in gate_vertices(enc,cap)) for j in modes)

def affine(enc):
    return not enc[0]^enc[1]^enc[2]^enc[3]

def population(values):
    return sum(values) / len(values)

def main():
    caps = [F(0), F(3,8), F(3,4), F(1)]
    minima = [min(max(capped(e,c)) for e in encoders) for c in caps]
    assert minima == [F(1,2),F(5,16),F(1,8),F(1,8)]
    binary = [e for e in encoders if affine(e) and len(set(e)) == 2 and not e[0]]
    affine_risks = [capped(e,F(1)) for e in binary]
    assert all(sorted(row) == [F(1,8),F(1,8),F(5,16)] for row in affine_risks)
    mixed = list(map(population, zip(*affine_risks)))
    assert mixed == [F(3,16)]*3
    wrong = min(max(capped(e,F(1),wrong=True)) for e in encoders)
    assert wrong == F(1,2)
    zero = max(capped((0,0,0,0),F(1)))
    plateau = min(c for c in [F(i,4) for i in range(5)]
                if min(max(capped(e,c,F(1))) for e in encoders) == 0)
    assert zero == F(3,8) and plateau == F(3,4)
    assert all(sorted(ticket(x,j) for x in words) == sorted(ticket(v,j) for v in words) for j in modes)
    return dict(matched_minima=minima, fixed_affine=affine_risks, public_affine=mixed,
       wrong_root=wrong, drop=zero, endpoint_mean_width_lottery=zero/2, noiseless_zero_minimum=plateau,
       encoders=len(encoders), caps=caps)

if __name__ == '__main__':
    print(json.dumps(main(), default=str, indent=2, sort_keys=True))
