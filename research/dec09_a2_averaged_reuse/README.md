# Intermediate A2 grids: a quantitative near-action reuse obstruction

An intermediate growing grid need not already cost direct-cache rate.
But any protocol still saving a power of the cache alphabet must
spread almost all of its actions apart at the Gaussian guard scale.
The new statement here is a **finite averaged upper bound on the
amount of nearby-action reuse**, with no minimum mass condition on
each message and only average grid risk. It measures how rapidly the
near-action fraction must vanish for a proposed cache budget. The
qualitative obstruction for a fixed positive matching fraction was
already established; this note does not claim a sharper unrestricted
grid exponent, nor a new leading exponent from bin occupancy alone.

## 1. Pinned frontier and what was already matched

All coefficients in this table normalize cache bits by log2(1/epsilon),
with r=sqrt(epsilon), sigma=sqrt(r), F(s)=s+exp(s), and one exact-state
pre-query cache followed by one noisy physical read.

| Model or query path | Pinned status |
|---|---|
| P=ceil(epsilon^(-κ)), 0<κ<1/4, unrestricted uniform grid | [No-log grid converse](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md) gives r^(-2) sqrt(P sigma) for P sigma≤2. [Sharp M3 guard-scale bounds](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md) give lower c r^(-2) min(1,sqrt(P W)) and upper C r^(-2) min(1,P sqrt(W)), W comparable to sigma sqrt(log(1/r)). Leading interval remains [7/8+κ/2,min(1,7/8+κ)]. |
| Dense uniform mesh, all real queries | The logarithmic saturation above applies once P W is bounded below. All-real queries include every such grid and have matched coefficient 1. This is not an unresolved continuum endpoint gap. |
| Fixed grid and a fixed real endpoint-containing triple | [Fixed rational grids and real triples](https://github.com/20171806011/EM-FloatFormer/blob/5396999567076eea25ea9a7e5d99c20fbb5f5cf9/research/one_read_continuum/README.md) attain 7/8. Constants for a fixed triple need not be uniform in the interior query as it moves. |
| Moving triple {0,sigma,1} | [Older 17/19–15/16 range](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/README.md) has been replaced by the matched [11/12 theorem](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/README.md) for unrestricted protocols on that particular path. |
| Restricted grids and worst moving menus | The [graph-band and moving-menu results](https://github.com/20171806011/EM-FloatFormer/blob/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f/research/m3_grid_frontier/README.md) match min(1,7/8+κ) under their convex/concave narrow-carrier assumption, and give coefficient 1 for certain worst moving menus with uniformly Lipschitz actions or separated levels. These are not arbitrary-encoder grid converses. |

The closest prior result is [GRID_ADVANCES](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/GRID_ADVANCES.md).
It proves a per-query-risk dispersion theorem from a positive-mass event
on messages with fixed pair-incidence control; at action distances
O(W) it already forces direct-cache order for a positive-fraction
matching. It also obtains a curvature-based separation result farther
from the near-action scale. Above and below, action-seed semantics
and the original continuous source are unchanged.

## 2. Finite averaged theorem

Let Q={j/P:0≤j≤P}, P≥2, n=P+1, with the independent uniform query measure.
The source has a normalized density bounded above by rho on
[0,L]^2×[0,1] with 0<L≤1. The target function F on [0,L] has lower
Lipschitz expansion ell>0 and upper Lipschitz constant Lambda; the
original A2 has ell=2, Lambda=3. One complete cache message M of at
most N possibilities is fixed before Q is revealed. Each query and
message chooses one action in [0,1] before Y=v−a s+sigma Z. All protocol
seeds are independent of source and sensor noise, and can be conditioned
on for the purpose of defining all hypothetical query rules.
Assume only that the average grid squared risk is at most r².

For each complete message and seed, choose any deterministic
or independently seeded partial matching pi of the query indices.
Pi is a fixed-point-free involution on its participating indices
and is not allowed to depend on an unencoded state component
or on Y. Let
```
Gamma = Pr[source/seed-induced message, uniform grid index i:
           i belongs to its message's matching].
```
In particular Gamma averages the fraction of matched indices with
the **actual state-weighted message and seed distribution**, not uniformly
over the codebook and not as a message-wise lower assumption. For
every matched pair i,j require the common finite envelope
```
Xi >= exp((1+L|a_i−a_j|/sigma)²/8)/|t_i−t_j| .
```
This allows query gaps and action distances to vary by pair as long
as the same envelope covers them. For a pure action-distance bound
|a_i−a_j|≤B one can take Xi=P exp((1+LB/sigma)²/8).
For 0<sigma≤1, there are constants independent of r,sigma,P,N,pi
such that
```
Gamma <= max(C_1 r sqrt(N), [32 r Xi/(ell sigma)]²),
C_1 = sqrt(16 rho C_s C_z/3),
C_s = 128 exp(1/2)/ell,
C_z = 16 exp(1/2)+Lambda C_s .
```
In particular the term involving Xi is a **strict transition condition**:
if sqrt(Gamma)>32rXi/(ell sigma), the envelope is strong enough to
localize within a sensor-width row, and N≥3 Gamma²/(16 rho C_s C_z r²).
Below that threshold one cannot use this proof to infer row localization.

### Relative retention, including vanishing Gamma

There is nothing to prove for Gamma=0. Otherwise mark a query
bad at a source/seed if its squared conditional risk over the
one Gaussian exceeds 32r²/Gamma. Its product grid/source/seed
mass is at most Gamma/32. Restrict to the matched indices.
Delete an index if its own query is bad (loss≤Gamma/32) or its
partner is bad (same bound, since pi is a bijection on its domain
for each state/seed). Finally delete each state/seed with more than
one quarter of all grid queries bad; this costs product mass at
most 4 Gamma/32 by Markov, whether or not it meets the matching.
Hence retained product mass is ≥13 Gamma/16. Select a **single**
primary query t0 with retained source/seed mass >3 Gamma/4.
For a fixed message and seed its partner t1, if defined, is now
also fixed. There is no favorable-seed choice.

### From two nearby actions to a short horizontal row

For a good state the root conditional MSE is ≤8r/sqrt(Gamma).
If its true sensor mean is mu, the mean-shifted expected clipped
readout g(y) obeys
```
|g(y)−T| <= (8r/sqrt(Gamma)) exp((y−mu)²/(2sigma²)).
```
Indeed the squared likelihood ratio has Gaussian expectation
exp((y−mu)²/sigma²); Cauchy–Schwarz yields this statement about
**expected outputs**, not an assertion that the MSE of an original
reader at the wrong action stays small. Targets are bounded on the
source, so clipping is harmless. For two good states with means
separated by Δmu, evaluating at their midpoint bounds the difference
of true targets by 16r exp(Δmu²/(8sigma²))/sqrt(Gamma).

For this message and seed use the shear w=v−a0 s and tile w in
strips of width sigma. Its range is [-L,L]. For two retained states
in the same strip, their mean differences at t0 and t1 are ≤sigma
and ≤sigma+L|a0−a1| respectively. Subtract their two target-gap
inequalities: z cancels and ell |t0−t1| |s−s'| is bounded by
the sum of the gap magnitudes. This gives
```
|s−s'| <= 32r Xi/(ell sqrt(Gamma)).
```
Under the strict transition inequality this is <sigma. Now at
**every** grid query their mean gap is ≤sigma+|s−s'|<2sigma.
Each state lost ≤1/4 of the entire uniform grid as bad, so the
two share at least half the n good queries. Since P≥2, their
indices span at least ceil((P+1)/2)−1≥P/4. Pick two common
good queries separated by ≥1/4, apply the midpoint bound with
2sigma, and subtract again. We get |s−s'|≤C_s r/sqrt(Gamma).
At the good primary query, one target-gap bound gives
|z−z'|≤C_z r/sqrt(Gamma). This fine step uses no special status
of endpoints 0 and 1 and works even if both are bad on average.

A w strip thus carries at most rho sigma C_s C_z r²/Gamma
retained mass, by the unit shear Jacobian and the two diameters.
There are at most 2+2L/sigma≤4/sigma strips meeting support.
Sum over messages and average seeds, then compare with retained
mass >3 Gamma/4 to get the claimed finite bound. If the strict
transition inequality does not hold, the other term is already
an upper bound on Gamma. Neither phase assumes connected cells,
smooth action schedules, a common lattice code, or a derivative
of F beyond the two Lipschitz inequalities.

## 3. Named intermediate regime and an auditable reuse statistic

Fix 0<κ<1/4, P=ceil(epsilon^(-κ)), and set
```
B = sigma sqrt((1−4κ) ln(1/r)),  sigma=sqrt(r).
```
In the pure action-distance match, the second term above is
```
[r P exp((1+L B/sigma)²/8)/sigma]²
    <= r^((3/4)(1−4κ)+o(1)),
```
because before using L≤1 the exponent is
(1−4κ)(1−L²/4); the sqrt(log) cross term is subleading.
Thus at leading cache budget beta<1 in epsilon,
Gamma≤r^(min(1−beta,(3/4)(1−4κ))+o(1)). At κ=1/8
the unrestricted window is [15/16,1]. A hypothetical code
attaining its lower edge (up to subleading bits) must have
Gamma≤r^(1/16+o(1))=epsilon^(1/32+o(1)) for this B.
That is a concrete requirement on the code, not a proof it
exists or that every code pays the upper endpoint.

An easily logged quantity is C_B, the number of action bins of width
B occupied by the message/seed's grid schedule. Pair indices
arbitrarily within each bin. An odd bin leaves at most one
unmatched index; an even bin leaves none. Hence the maximum
matched fraction at threshold B is at least (n−C_B)/n.
Consequently 1−E[C_B]/n≤Gamma_max and the expectation is with
the actual source-induced message/seed law. A message-wise
claim does not follow. If desired, exact maximum matching for
pure action proximity needs only sorting: match the two
smallest actions when close, otherwise the smallest is isolated.
The exchange is safe because if they were each paired outward
then both old mates are between the second-smallest action and
that action plus B; these mates can now pair. Choosing a simple
bin matching only underestimates possible reuse.

## 4. Comparison with earlier hypotheses and honest boundary

For a fixed common matching fraction on an event of positive
probability, the obstruction is not new. The older theorem
allows large action scales via its sqrt(H) curvature factor
and can be stronger than the present near-action lemma.
In particular the example's *leading* exponent for expected
occupancy can also be recovered from the old per-query theorem:
stratify the schedule's matching fraction X into dyadic layers
down to any negligible polynomial cutoff. One obtains an
event of mass rho and a threshold x with rho x at least a
constant times Gamma/log(1/r). On that event use the uniform
matching incidence cap Lambda≤2/x and d=1/P in GRID_ADVANCES.
When the polynomial balance has positive slack, the old Q
condition holds, its W is comparable to B in the named regime,
and the layer bound Nr²≳rho²≥c Gamma²/log²(1/r) has the same
leading consequence. This does not give the stated direct
finite formula without stratification, nor the average-only
proof with no special endpoints. We do not attribute a new
rate exponent to removing that logarithmic stratification.

The result falsifies a specific intermediate-grid design shortcut:
reusing one sensing location (or locations within the guard scale)
on a positive expected fraction of paired queries, while claiming
a strict cache exponent saving. A schedule like a(t)=t has adjacent
distance 1/P≫B and is **not** ruled out. An action-aware interpolation
using such separated queries or a nonlocal address redesign still
faces the open unrestricted intermediate rate problem. No waveform
experiment or narrower unconditional [15/16,1] interval is claimed.

## Replay

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true AveragedReuse.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Python independently exhausts small maximum matchings and common-good
grid separations, exact shear and gap arithmetic, and 64 rational
panels obeying only average risk (the input matchings are chosen
before the data state). Eleven Lean statements pass the actual
kernel: relative retention, grid spread, two-target subtraction,
shear identity, coarse transition, likelihood square, odd-bin
handling, greedy exchange and named-scale arithmetic. Gaussian
integration/likelihood transport, continuous volume and operational
coding assembly are **written proofs**, not theorems fully checked
by Lean. No new waveform, model or paid computation was used.
