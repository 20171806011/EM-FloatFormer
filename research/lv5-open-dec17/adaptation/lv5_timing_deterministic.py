"""Independent CPU-only exact-distribution validation of the locked I/Q timing prediction."""
import json
import math
import numpy as np

SPEC = ((.04, 2718281830, -1), (.5, 2718281831, 1))
N, BATCH, ALPHA = 10_000_000, 100_000, .05

def run(d, seed, direction):
    r = np.random.Generator(np.random.PCG64(seed))
    bins = np.zeros(4, dtype=np.int64)
    checks = np.zeros(2, dtype=np.int64)
    reset_n = 0
    def signs(shape):
        return 1-2*r.integers(0,2,shape,dtype=np.int8)
    def cnoise(shape):
        return r.standard_normal(shape) + 1j*r.standard_normal(shape)
    sgn = lambda z: np.where(z.real >= 0,1,-1)
    for j in range(0,N,BATCH):
        n=min(BATCH,N-j)
        x = signs((n,2))
        phase = signs(n)
        reset = r.random(n) < d
        phase_late = phase*(1-2*reset)
        reset_n += int(reset.sum())
        stored = np.arange(j, j+n) & 1  # public alternating packet clock, not data-dependent
        query = r.integers(0,2,n,dtype=np.int8)
        index=np.arange(n)
        truth = x[index,query]
        old = phase[:,None]*x+.25*cnoise((n,2))
        pilot_noise=.25*cnoise(n)
        # Same noise across the potential arms couples outcomes only; correct per-arm Gaussian marginals.
        early_latch=sgn(phase+pilot_noise)
        late_latch=sgn(phase_late+pilot_noise)
        fresh=phase_late*truth+cnoise(n)
        sealed=sgn(old[index,stored])*early_latch
        early=np.where(query==stored,sealed,sgn(fresh)*early_latch)!=truth
        late=(sgn(fresh)*late_latch)!=truth
        bins+=np.bincount(2*early.astype(int)+late.astype(int),minlength=4)
        fake_early=sgn(signs(n)+pilot_noise)
        fake_late=sgn(signs(n)+pilot_noise)
        checks+=np.array([(np.where(query==stored,sgn(old[index,stored])*fake_early,sgn(fresh)*fake_early)!=truth).sum(),
                          ((sgn(fresh)*fake_late)!=truth).sum()])
    def rad(width):
        return width*math.sqrt(math.log(12/ALPHA)/(2*N))
    e,l=(bins[2]+bins[3])/N,(bins[1]+bins[3])/N
    diff=e-l
    assert direction*diff > rad(2)
    assert all(abs(x/N-.5) <= rad(1) for x in checks)
    return {"d":d,"seed":seed,"roots":N,"reset_observed":reset_n/N,
            "counts_neither_late_only_early_only_both":bins.tolist(),
            "early_error":e,"late_error":l,"early_minus_late":diff,
            "simultaneous_paired_interval":[diff-rad(2),diff+rad(2)],
            "unrelated_pilot_error":[x/N for x in checks],
            "unrelated_pilot_interval_radius":rad(1),"direction_matches_lock":True}
print(json.dumps({"scope":"synthetic complex Gaussian sufficient-statistic samples only, no full waveform acquisition and no Qwen",
                  "rng":"NumPy PCG64","alpha_family":ALPHA,"results":[run(*x) for x in SPEC]},indent=2,sort_keys=True))
