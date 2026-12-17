# A2 reader smoothness: bounded slope is not bounded bending

**Matching separation, on the original source.** A globally bounded,
nondecreasing, C-infinity reader with a uniformly bounded Lipschitz
constant attains the **7/8** cache coefficient on any fixed rational
query grid. In contrast, if the reader's **derivative** has a uniform
Lipschitz constant K, an arbitrary encoder needs coefficient **1**.
More generally the necessary and achievable leading exponent of
K at cache coefficient beta is **2(1−beta)** for 7/8≤beta≤1 on
fixed rational grids. The converse uses only two endpoint queries
and therefore also applies to the full continuum. The upper
does not. For the full continuum, the separate uniform-growing-grid
converse already forces coefficient 1, without a reader restriction.

## Baselines and unchanged experiment

Pinned prior calculations: [joint 7/8 Gaussian/noise lower
bound](https://github.com/20171806011/EM-FloatFormer/blob/c1cac030e44977b923accfd86cb7fd83c2b573c2/research/cache_observation_computation/JOINT_NOISE_CURVATURE.md);
[rational-grid cache and bounded affine formula obstruction](https://github.com/20171806011/EM-FloatFormer/blob/5396999567076eea25ea9a7e5d99c20fbb5f5cf9/research/one_read_continuum/README.md);
[arbitrary encoder / raw polynomial degree frontier](https://github.com/20171806011/EM-FloatFormer/blob/802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996/research/joint_cache_degree/UNIVERSAL_DEGREE.md);
[actual-cell counterexample to the sufficiency of fixed true bins](https://github.com/20171806011/EM-FloatFormer/blob/fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22/research/sensor_bin_certificates/POSTERIOR_AND_LIMITS.md).
**All-real-query status.** The separate [uniform-grid converse](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md)
applies to this exact source, observation model, and per-query
mean-squared risk, allowing arbitrary measurable readers. It gives
\(N\ge c\varepsilon^{-1}\sqrt{\sigma P}\) for a uniform grid with
\(P\ge256\) and \(\sigma P\le2\). The continuum contains the grid
with \(P=\lceil1/\sigma
ceil\); direct storage of quantized
\(z,F(s)\) supplies the matching upper bound. Thus the unrestricted
continuum bit cost is \(\log_2(1/\varepsilon)+O(1)\), not the
older endpoint-only gap. That separate continuous proof is written.
The new claim here is a matching fixed-grid / reader-regularity
frontier and an endpoint-only obstruction.

The new control is derivative regularity, not a count of roots,
affine formulas, approximation parameters, or network units. A
fixed bounded output-variation assumption is also insufficient:
the constructed reader is globally monotone and bounded.

Let L=ln 2; (s,v,z) is supported on [0,L]^2×[0,1] with density
exp(s+v). An encoder observes the exact state, sends one of at most
N messages before t is revealed, and does not know sensor noise.
For each message and revealed t, choose one a in [0,1] before
observing Y=v−a s+sigma Z, with independent standard Gaussian Z.
Estimate T_t=z−t F(s), F(s)=s+exp(s). No replay, additional measurement
or uncounted side information. We use r=sqrt(epsilon), sigma=sqrt(r),
and require E(error_t²)≤r² for each permitted t. For the lower
bound the only required queries are 0 and 1. Source and receiver
seeds may be independent of state/noise; all message counts and
reader regularity bounds must hold uniformly under permitted seeds.
An arbitrary source-dependent choice of reader is accounted for
by the complete message. Actual encoder cells may be measurable,
unbounded in component count and disconnected.

## 1. Arbitrary-encoder lower bound with no curvature crossing count

Assume every deployed reader f is differentiable on the real line and
its derivative satisfies |f'(x)−f'(y)|≤K|x−y| globally. This allows
unbounded slopes and outputs individually (at most quadratic growth
for a fixed f), but restricts how fast the slopes bend. For a
constant c>0 independent of r,K,N, coefficients, actions and seeds,
```
N r² [1+log(1/r)+sqrt(1+K)] >= c
```
at sufficiently small r. This is not imposed on an encoder geometry
or a reader fitted only on each actual cell. The same theorem holds
if just the Gaussian-averaged endpoint readers defined below have
the displayed derivative Lipschitz bound.

### Gaussian smoothing supplies the low-slope region

For each fixed endpoint, message and seed, write mu=v−a s,
q(mu)=E f(mu+sigma Z). Then q' is K-Lipschitz by dominated
differentiation and coupling translates, and
```
E_Z[(f(mu+sigma Z)−T)²] >= (q(mu)−T)² + sigma² q'(mu)².
```
Indeed Gaussian integration by parts gives E[Z f(mu+sigma Z)]
=sigma q'(mu); apply Cauchy–Schwarz to the centered output and Z.
These manipulations hold with the whole Gaussian and at-most-quadratic
growth, with constants for each individual f. On a good state, require
each endpoint bias ≤w=4r in magnitude and each |q'(mu)|≤1/8.
By Markov over source and seeds the bad mass is at most
2/16+128r²/sigma²=1/8+128r≤1/4 for r≤1/1024.
Potential endpoint protocols may be coupled for this proof; a deployed
query still gets only one physical read. We do not choose an easy seed.

### Replace the hard low-slope set by a taper

Take a fixed compact Lipschitz taper eta(y), equal to one on [-L,L],
between zero and one, supported on [-L−1,L+1]. Take a fixed Lipschitz
function chi with 0≤chi≤1, equal to one on [-1/8,1/8] and zero
outside (-1/4,1/4). For a given q set A(y)=eta(y) chi(q'(y)).
No assumption on the number of slope threshold crossings is made.
For example x/8−cos(nx)/n² has a uniformly Lipschitz derivative
but crosses the 1/8 slope level O(n) times on a fixed interval,
also after Gaussian smoothing since the sinusoid receives a strictly
positive attenuation factor.

The amplitude satisfies
```
||A(·)−A(·−h)||_1 ≤ C (1+K)|h|,   ||A||_1≤C.
```
Split the product difference into translation of eta, bounded by
its total variation times |h|, and translation of chi(q'), bounded
pointwise by Lip(chi) K |h| and integrated against eta. The constants
do not depend on crossings or coefficients.

Let P_R(y)=A(y) exp(i R q(y)) for R≥1. Use the fixed low-pass kernel
from the pinned polynomial proof: hat{k}(xi) is the convolution of
1_[-3/8,3/8] with the density of the sum of six independent uniform
[-1/48,1/48] variables. In the convention hat f(xi)=integral f(y)
exp(−i xi y)dy this gives
```
k(h) = sin(3h/8)/(pi h) * [sin(h/48)/(h/48)]^6,
```
with continuous value at zero. Its absolute moments of orders 0,1,2
are finite. Its multiplier is one on [-1/4,1/4] and zero on
|xi|≥1/2. Put k_R(h)=R k(Rh). Thus the exact identity
```
P_R(y)−(k_R*P_R)(y)
 = integral k_R(h)[P_R(y) exp(−i R q'(y)h)−P_R(y−h)] dh
```
holds even at A(y)=0 (where the first term vanishes).
Taylor's integral remainder is ≤K h²/2, with no dependence on the
location y. By separating the two amplitudes and using
|exp(iu)−exp(iv)|≤|u−v|, the integrated absolute bracket is bounded
by ||A−A(·−h)||_1 + (R K h²/2)||A||_1.
Therefore the convolution error has L1 norm ≤C(1+K)/R and uniform
norm ≤1+||k||_1. Plancherel and the filter cutoff show
```
integral_(|xi|>=R/2) |hat P_R(xi)|² dxi
       <= C min(1,(1+K)/R).
```
The full L2 Fourier mass is O(1) from the compact amplitude. The
same estimates hold at negative R by conjugation. The taper avoids
any claim that arbitrary smooth readers have a bounded number of
switching intervals.

### Positive-mass source assembly

For fixed message and seeds, the good set at any (s,v) has a z
section of length ≤2w. Its nonemptiness implies
|q_0(v−a_0s)−q_1(v−a_1s)−F(s)|≤2w. Both true means belong to
[-L,L], where the tapers equal one on the good set. Enlarge the
residual indicator to e^(1/2) times the Gaussian
exp(−residual²/(8w²)), multiply by the two tapers, discard membership
in the actual cell and extend v to the line **at this nonnegative
stage**. The original density is ≤4. Expand the residual Gaussian by
Fourier, bringing an additional factor O(w) and a weight
exp(−2w² lambda²). Integrating in v by Plancherel gives a product
of the two tapered phase Fourier transforms against
```
J(lambda,xi) = integral_0^L exp(i[xi(a_1−a_0)s−lambda F(s)]) ds.
```
With |lambda|≥1, F'≥2 and monotonicity give O(1/|lambda|) on
|xi|≤|lambda|/2 by integration by parts. The uniform estimate
is O(|lambda|^(−1/2)) because F''≥1: remove the interval where
the phase derivative has magnitude at most sqrt(|lambda|), of length
O(|lambda|^(−1/2)), and integrate by parts on the at most two
remaining intervals with monotone derivative. This never divides
by a positive action gap. All rearrangements are justified by
compact cutoffs prior to the v integral, the uniformly bounded
Fourier L2 norms and the integrable Gaussian weight in lambda.

Splitting at |xi|=|lambda|/2 and applying Cauchy–Schwarz to each
frequency part yields a bound by
```
C [1/R + R^(−1/2) min(1,(1+K)/R)], R=|lambda|≥1.
```
The high-band integral over R≥1 is ≤4C sqrt(1+K) even without
the outer Gaussian, by splitting at 1+K. The low-band integral
with Gaussian cutoff is O(1+log(1/w)). At |lambda|≤1 use the full
L2 bound. Restoring both w factors bounds the good mass of one
message by C w²[1+log(1/w)+sqrt(1+K)]. Sum over messages and then
average allowed seeds: good mass ≥3/4, proving the theorem. The
polynomial proof's oscillatory step is reused in this explicit
form; the new taper/Lipschitz-derivative estimate needs no polynomial
assumption or low-slope interval count. For bounded K, even the
elementary fixed-v slicing argument improves the additive log-log
term: subdivide s into O(1+K) equal pieces so slopes can grow
from the first good state by at most 1/8 across a piece. On any
occupied piece F−(q_0−q_1) has derivative at least 3/2, so its
allowed residual set has diameter O(r) and permitted z length O(r).
Summing slices proves N r²(1+K)≥c separately.

## 2. Same lattice code, smooth monotone guard plateaus

Fix any rational grid t=p/Q, p=0,…,Q, Q fixed. For a coarse scale
tau≥sigma U, U=sqrt(2 ln(512/r²)), take h=sqrt(tau/4), s0=h floor(s/h),
c=1+exp(s0)∈[2,3], and tau-step midpoint Wq of W=z−c v. For
sufficiently small tau the number of anchor/quantizer values is
O(tau^(−3/2)). Read at a=t. The coarse real answer
B_t=Wq+cY+t(c s0−F(s0)) has |B_t−T_t|≤tau+3sigma|Z| by the
tangent Taylor remainder and quantizer precision.

Let Delta=r/4 and choose the least positive integer K_grid with
H=K_grid Delta≥4(tau+r)+12sigma U. Store
floor(z/Delta) modulo K_grid and floor(F(s)/Delta) modulo Q K_grid.
These have at most Q K_grid² possible pairs. If
R=(Q floor(z/Delta)−p floor(F(s)/Delta)) modulo Q K_grid, the
quantized target Tq lies in the known lattice (Delta/Q)R+H Z_int,
and |Tq−T_t|≤r/2. The numerator R is computed from the counted
residues. No readout receives the exact source-derived lattice index.
On |Z|≤U, the true lattice point is within **strictly H/4** of B_t,
since tau+3sigma U+r/2<H/4. Tau≥sigma U implies 4tau≤H≤21tau.

For offset b=(Delta/Q)R, define a nondecreasing degree-one-trend
map P on every period [b+nH,b+(n+1)H], phase u in [0,1]. It sends
the first 3/8 to b+nH, the last 3/8 to b+(n+1)H, and connects them
on [3/8,5/8] with the cubic smoothstep 3x²−2x³ rescaled by 4 and
multiplied by H. At each seam the derivatives vanish. Thus
0≤P'≤6 and Lip(P')≤96/H globally, regardless of the number of periods.
Convolve P with any fixed-shape normalized C-infinity mollifier
supported in [-H/8,H/8]. The resulting P_smooth is still monotone,
obeys the same bounds, and is *exactly constant at the lattice
value* within H/4 of each lattice point: the whole mollifier support
stays inside its original 3H/8 plateau. This smoothness step uses
no truncation approximation. The mollifiers specify offline scalar
functions of the single observed value; they do not average new
sensor samples or grant the decoder any additional observation.

For a uniform tail bound, compose with a bounded monotone saturation.
On x≥0 let S(x)=x up to x=4, then S(4+u)=4+u−u²/2 for 0≤u≤1,
then S(x)=9/2; extend oddly. It has slope in [0,1] and derivative
Lipschitz constant 1. Convolve with a centered symmetric smooth
probability mollifier supported on [-1/4,1/4]. The smoothed saturation
is the identity on [-15/4,15/4], with range [-9/2,9/2] and the
same derivative bounds. All true targets have magnitude <3; all
quantized targets have magnitude ≤3+r/2<15/4 for small r. So
f(Y)=S_smooth(P_smooth(B_t)) is *exactly Tq* on |Z|≤U, monotone,
C-infinity, uniformly Lipschitz ≤18, and globally bounded.
Derivative Lipschitz constant is at most 864/H+324≤1188/H for
H≤1 (chain rule and c≤3). Total output variation is at most 9.

Off the good noise event the squared error is less than 64 and
Pr(|Z|>U)≤2 exp(−U²/2)=r²/256. Thus each query risk is at most
r²/4+64r²/256=r²/2 on the full Gaussian. No tail is dropped or
assumed to have bounded Y; it contributes bounded squared loss.
Cubic (not mollified) maps also work with this wider guard collar,
but the C-infinity version demonstrates smoothness alone is not
a bridge to the degree/reader restrictions.

## 3. Tight leading rate / derivative Lipschitz frontier

For fixed beta in [7/8,1), choose
tau=max(epsilon^(2(1−beta)), sigma U). As r→0 this tends to zero
and all construction conditions hold. The complete cache count and
derivative bound satisfy
```
N <= C_Q tau^(−3/2) (H/r)^2 <= C_Q sqrt(tau)/epsilon,
K <= C/H <= C/tau.
```
At beta=7/8, tau=sigma U eventually; the explicit number-of-messages
overhead is O(sqrt(U))=O((log(1/epsilon))^(1/4)), i.e. at most
(1/4) log2 log(1/epsilon)+O_Q(1) extra bits in this construction.
For each fixed beta strictly between 7/8 and 1, tau is eventually
epsilon^(2(1−beta)) and the upper has only O_Q(1) extra bits then.
These statements compare leading coefficients, not an exact finite
budget with overhead forbidden. The exponents follow without
assuming a rate limit: if N≤epsilon^(−beta+o(1)), the converse
forces liminf log(max(1,K))/log(1/epsilon)≥2(1−beta) for beta<1;
the construction attains the value. Direct storage at beta=1
needs no nonconstant readout.

Hence constancy of output slope bound, output total variation and
qualitative smoothness does not emulate fixed-degree or fixed-formula
readout; a shrinking plateau spacing carries genuine increasing
derivative regularity cost. This rules out an **endpoint-only**
argument that uses just those weaker regularity assumptions to
improve 7/8. It does not provide a fixed-grid bound uniformly in
Q→infinity, an alternative proof of the unrestricted continuum converse, or a bound
on latency, finite coefficient precision, network parameters, or
energy consumption.

## Replay and formal boundary

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true ReaderRegularity.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The Python oracle checks rational cubic slope/curvature constraints,
plateau translations and signed residues, plus 90-digit Decimal
evaluations of the original A2 encoder/action/target interface
over 36 scale/grid settings. It checks the individual supported
translations on the guards, not an approximate integration of
the mollifier or Monte Carlo risk. The written proof is uniform
over the whole source and Gaussian distribution. Twelve Lean
declarations pass strict kernel checking: actual integer cubic
range and seam/slope/curvature algebra, retained plateau support,
both lattice collars, strict guard, saturation support and tail
accounting, and algebra for the cutoff and small-slope geometry.
The Fourier estimates, continuous differentiation/mollification,
probability assembly and operational rate are **written**
proofs, not stated as fully kernel-verified. No experimental
recordings, models or paid computation are used.
