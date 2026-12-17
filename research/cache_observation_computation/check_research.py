#!/usr/bin/env python3
"""Seeded construction checks; these do not estimate an optimal bit rate."""
import json
import math
import random
import sys

SEED = 2026112902
rng = random.Random(SEED)
L = math.log(2)
def F(s):
    return s + math.exp(s)

rows = []
for k in (12, 20, 28):
    r = 2.0 ** (-k)
    sigma = math.sqrt(r)
    step, step_z = r / 16, r / 8
    K = math.ceil(4 + (4 * sigma / step) * math.sqrt(math.log(64 / r**2)))
    period = K * step
    mse = [0.0] * 5
    guarded, failed = 0, 0
    samples = 12000
    for _ in range(samples):
        s, v, z = math.log1p(rng.random()), math.log1p(rng.random()), rng.random()
        j = math.floor(s / step)
        message = (math.floor(z / step_z), j % K)
        n0, n1 = rng.gauss(0, 1), rng.gauss(0, 1)
        y0, y1 = v + sigma*n0, v-s + sigma*n1
        estimate = y0-y1
        jq = message[1] + K * round((estimate / step - message[1]) / K)
        sq = min(L, max(0.0, step * jq))
        zq = step_z * message[0]
        good = abs(sigma * (n0-n1)) < period/2-step
        if good:
            assert jq == j, (k, j, jq)
            guarded += 1
        else:
            failed += 1
        for it, t in enumerate((0.0, .25, .5, .75, 1.0)):
            error = (zq-t*F(sq)) - (z-t*F(s))
            if good:
                assert abs(error) <= r/2 + 2e-14
            mse[it] += error*error / samples
    tail_bound = 2*math.exp(-(period/2-step)**2/(4*sigma*sigma))
    assert tail_bound <= r*r/32
    assert max(mse) <= r*r  # Sample check only; the proof is in TWO_READS.md.
    nz = math.floor(1/step_z)+1
    ns = min(K, math.floor(L/step)+1)
    rows.append(dict(r=r, sigma=sigma, K=K, period=period,
                     message_bits=math.ceil(math.log2(nz*ns)),
                     normalized_bits=math.ceil(math.log2(nz*ns))/(2*k),
                     max_empirical_mse_over_r2=max(mse)/(r*r),
                     samples=samples, guarded=guarded, unguarded=failed,
                     theoretical_tail_bound_over_r2=tail_bound/(r*r)))

aliases = []
for n in (8, 16, 32, 64, 128):
    sigma, r, H = 1/n**2, 1/n**4, 1/n
    s1, s2 = H/2, H/2+sigma
    v1, v2 = L/2, L/2+sigma/2
    z1, z2 = .5, .5+sigma
    assert 0 <= s1 < s2 < H < L
    assert math.floor(s1/r) % n**2 == math.floor(s2/r) % n**2
    assert math.floor(z1/r) % n**2 == math.floor(z2/r) % n**2
    assert math.isclose(z1-2*v1, z2-2*v2, abs_tol=1e-15)
    assert math.isclose(v1-s1/2, v2-s2/2, abs_tol=1e-15)
    sep = abs((z2-F(s2)/2)-(z1-F(s1)/2))
    assert sep/r >= n/4
    aliases.append(dict(n=n, separation_over_r=sep/r, proved_lower_ratio=n/4))

for i in range(3):
    for j in range(3):
        if i != j:
            assert any((i == a) != (j == a) for a in range(3))
for a in range(3):
    assert len({int(i == a) for i in range(3)}) == 2
circle_error = 0.0
for j in range(1000):
    th = 2*math.pi*(j+.37)/1000
    x,y = math.cos(th),math.sin(th)
    recovered = math.copysign(math.sqrt(max(0,1-x*x)),y)
    circle_error = max(circle_error,abs(recovered-y))
assert circle_error < 1e-10

for a,b,c in ((0,0,0),(.2,-.7,.6),(2,3,-1)):
    err = sum((a*x+b*y+c-x*y)**2 for x in (-1,1) for y in (-1,1))/4
    assert math.isclose(err,1+a*a+b*b+c*c,abs_tol=1e-12)
for j in range(-100,101):
    w=j/20
    assert not ((w-1)**2 < 1 and (w+1)**2 < 1)

def silu(x):
    return x/(1+math.exp(-x)) if x >= 0 else x*math.exp(x)/(1+math.exp(x))
product_error = 0.0
for x in (-100,-10,-1,0,.3,1,10,100):
    for y in (-2,.5,3):
        product_error=max(product_error,abs(silu(x)*y+silu(-x)*(-y)-x*y))
assert product_error < 1e-12
print(json.dumps(dict(python=sys.version,seed=SEED,two_read_code=rows,
                      tangent_residue_aliases=aliases,
                      circle_recovery_max_error=circle_error,
                      silu_product_max_error=product_error,
                      finite_cell_and_feedback_checks="pass",
                      scope="numerical construction checks, not optimal-rate evidence"),indent=2))
