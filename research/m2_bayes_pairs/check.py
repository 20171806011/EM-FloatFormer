"""Exact three-row checks and finite-window Bayes diagnostics for common tags."""
from cmath import exp as wave
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import exp, expm1, floor, pi, sqrt
from pathlib import Path

# Reuse only the frozen sign sequences and ordinary Gaussian quadrature kernels.
base_path = Path(__file__).resolve().parents[1] / "m2_bayes_continuum" / "check.py"
spec = spec_from_file_location("single_query_kernels", base_path)
base = module_from_spec(spec)
spec.loader.exec_module(base)
density, noise_moments, rows = base.density, base.noise_moments, base.rows


def exact_frame():
    coords = list(product(range(-2, 3), repeat=2))
    counts = Counter()
    for (a, b), (c, d) in product(coords, repeat=2):
        energy = a*a + b*b + c*c + d*d
        if energy == 0:
            continue
        raw = ((a+c, b+d), (a-c, b-d), (a-d, b+c))
        # (P+eta Q)/2 has squared magnitude >= energy/16.
        good = tuple(4*(x*x+y*y) >= energy for x,y in raw)
        assert sum(good) >= 2
        counts[good] += 1
    pairs = 0
    for (a, count_a), (b, count_b) in product(counts.items(), repeat=2):
        assert any(x and y for x, y in zip(a,b))
        pairs += count_a * count_b
    print(f"Exact three-row check: {sum(counts.values())} nonzero integer inputs, {pairs} ordered pairs with a common row.")


class PhysicalGrid:
    """A single genuine complete tangent cell and its actual compact v-window."""
    def __init__(self, n, g_steps=48, subcells=3):
        D = sqrt(19/3)
        self.r = (D/n)**(7/3)
        self.sigma = self.r/D
        self.h = n*self.sigma/4
        self.delta = self.r**(8/7)/4
        self.s0 = floor(.28/self.h)*self.h
        self.Q = (floor(.09/self.delta)+.5)*self.delta
        self.d = 1+exp(self.s0)
        self.n = n
        self.g_steps = g_steps
        p, q = rows(n)
        self.mixed = [((x+y)/2, (x-y)/2, (x+1j*y)/2) for x,y in zip(p,q)]
        self.layers = []
        for k in range(n):
            for j in range(subcells):
                ds = (k+(j+.5)/subcells)*self.h/n
                rem = exp(self.s0)*(expm1(ds)-ds)
                self.layers.append((ds, rem, self.mixed[k]))

    @lru_cache(maxsize=64)
    def amplitudes(self, t):
        # Finite uniform sum in the physical s anchor. These are integrals of
        # the source likelihood/target, not evaluations of the leading formula.
        den = [0j]*3
        curv = [0j]*3
        mean = 0.
        for ds, rem, coefs in self.layers:
            phase = wave(1j*t*ds/self.sigma)
            offset = -t*rem/self.sigma
            mean += offset
            for k, coeff in enumerate(coefs):
                den[k] += coeff*phase
                curv[k] += offset*coeff*phase
        return len(self.layers), mean, den, curv

    def posterior(self, y, t):
        """(g(y)-Q+t*c_i-d_i*y)/sigma, by quadrature of physical Bayes ratios."""
        # Verify that the truncated Gaussian integration window is inside
        # the physical v support simultaneously for every integration layer.
        assert 1/8 <= y+t*self.s0-8*self.sigma
        assert y+t*(self.s0+self.h)+8*self.sigma <= 1/4
        m0,m1,c0,c1 = noise_moments(-8.,8.,self.g_steps)
        count,mean,den,curv = self.amplitudes(t)
        phase = wave(1j*(y+t*self.s0)/self.sigma)
        return [(count*self.d*m1+mean*m0+
                 .25*(phase*(self.d*c1*amp+c0*remainder)).real)/
                (count*m0+.25*(phase*c0*amp).real)
                for amp,remainder in zip(den,curv)]

    def read(self, s, v, t):
        mean,score = [0.]*3,[0.]*3
        for i in range(self.g_steps):
            g = -8+(i+.5)*16/self.g_steps
            mass = density(g)*16/self.g_steps
            correction = self.posterior(v-t*s+self.sigma*g,t)
            for j,val in enumerate(correction):
                mean[j] += mass*val
                score[j] += mass*g*val
        # The affine part contributes exactly d_i to q'. Using d_i instead
        # of d(s)>=d_i makes the finite common-event threshold conservative.
        return [(-val/self.d*sqrt(self.n), self.sigma*bias)
                for val,bias in zip(score,mean)]

    def weights(self,s,v):
        cell = floor((s-self.s0)/self.h*self.n)
        phase = wave(1j*v/self.sigma)
        tags = [exp(-s-v)*(1+.25*(b*phase).real)/4 for b in self.mixed[cell]]
        assert min(tags)>0 and sum(tags)<1
        return tags


QUERY_PAIRS = (("equal", .25, .25), ("near", .25, .250002),
               ("middle", .25, .34), ("far", .125, .875))
QUERIES = sorted({t for _,t,u in QUERY_PAIRS}|{u for _,t,u in QUERY_PAIRS})
THRESHOLD = .008


def sample_check(n):
    grid = PhysicalGrid(n)
    total = worst_bias = 0.
    paired_mass = [0.]*len(QUERY_PAIRS)
    # Deterministic s and v strata in a fixed interior rectangle. At each
    # (s,v) the signed residual is integrated as its three full tag bands.
    for k in range(16):
        ds = (k+.37)*grid.h/16
        s = grid.s0+ds
        rem = exp(grid.s0)*(expm1(ds)-ds)
        for j in range(24):
            v = 5/32+(j+.39)/24*(2/32)
            weight = exp(s+v)
            total += weight
            tags = grid.weights(s,v)
            assert grid.r**(2/7) < grid.Q+grid.d*v-grid.delta/2
            assert grid.Q+grid.d*v+grid.delta/2 < 1
            info = {t:grid.read(s,v,t) for t in QUERIES}
            # The following sampled-query bias bound covers all residuals
            # in the old cell, hence the same residual across both reads.
            bias_bound = [max(abs(info[t][row][1]+t*rem)
                              for t in QUERIES)/grid.delta+.5 for row in range(3)]
            worst_bias = max(worst_bias,max(bias_bound))
            for num,(_,t,u) in enumerate(QUERY_PAIRS):
                for row,w in enumerate(tags):
                    if (min(info[t][row][0],info[u][row][0]) >= THRESHOLD
                            and bias_bound[row] < 2):
                        paired_mass[num] += weight*w
    return [mass/total for mass in paired_mass], worst_bias


def main():
    exact_frame()
    print("Finite physical-posterior diagnostic, exponential V prior, gamma=1/4.")
    print("Each mass uses the same tag and residual for both queries.")
    print(f"Common threshold sqrt(n)*(1-q'/d_i) >= {THRESHOLD:g}; sampled bias cutoff 2*Delta.")
    print("n   equal      near       middle     far        largest bias bound/Delta")
    for n in (128,256):
        masses,bias = sample_check(n)
        assert min(masses)>.03 and bias<2
        print(f"{n:<3d} " + " ".join(f"{mass:.6f} " for mass in masses) + f"   {bias:.6f}")
    coarse,fine = PhysicalGrid(128),PhysicalGrid(128,96,6)
    s,v = coarse.s0+.314*coarse.h,.19
    gap=max(abs(a[0]-b[0]) for t in QUERIES for a,b in zip(coarse.read(s,v,t),fine.read(s,v,t)))
    assert gap < .002
    print(f"Mesh doubling: maximum change in scaled gain at one state = {gap:.8f}.")


if __name__ == "__main__":
    main()
