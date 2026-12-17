# Dynamic A2 query meshes: dense irregular sets already force direct-cache rate

**Reconciliation first.** The bracket [7/8,1] from the older
[endpoint/fixed-query continuation](https://github.com/20171806011/EM-FloatFormer/blob/5396999567076eea25ea9a7e5d99c20fbb5f5cf9/research/one_read_continuum/README.md)
is not the state of the all-real-query model. The independent
[pinned uniform-grid converse](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md)
applies to the same original source, exact-state encoder, arbitrary
measurable cell/readout, message-dependent action, and
sigma=epsilon^(1/4). Put P=ceil(1/sigma): its hypotheses P≥256
eventually and 1≤sigma P≤2 hold. The uniform grid is a subset of
[0,1], so the original supremum risk requirement implies its
per-query and average requirements. This proves b≥log₂(1/epsilon)−O(1)
and direct two-target storage gives equality through O(1) for the
continuum. The sharper
[uniform-grid log saturation](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md)
already reaches coefficient one at the smaller scale
P of order 1/(sigma sqrt(log(1/r))). Neither implies a rate
greater than 7/8 for a fixed finite grid. The fixed-grid smooth
reader/derivative-regularity separation consequently remains valid.

**What is new here.** Dense-mesh saturation extends to arbitrary
(nonuniform or irrational) query sets having an interval
anti-concentration law, even when only **average query risk**
is controlled for that law, and holds for bi-Lipschitz targets
without curvature. In particular a constant multiple of
1/(sigma sqrt(log(sigma/r))) independently uniform real queries
suffices with exponentially high probability. The proof does not
use Fourier, action-pair ordering, adjacent-query selection, an
encoder anchor, or any constraint on the reader's shape. This
does not settle the intermediate unrestricted uniform-grid
exponent between the existing bounds.

## 1. Independent audit of the published inclusion argument

The scope in the pinned no-log theorem is exact-state source density
bounded above over [0,ln 2]^2×[0,1], F(s)=s+exp(s), one read with
a(M,t)∈[0,1], and squared loss r² where r=sqrt(epsilon) and
sigma=sqrt(r). Logarithmic coordinates of the original A2 source
have density exp(s+v)≤4, so no source rescaling or change of risk
is needed. Clipping to a known target range only decreases risk.
Independent seeds can be fixed at average grid risk at most r²
as used there; the argument below instead averages seeds directly.
The proof never grants the receiver both of the compared queries.

For P=ceil(1/sigma), only sections 1–2 of the no-log proof are
needed. Their action-neighbor deletions cost ≤1/P+1/8; the two
bad endpoints and contamination bins cost ≤6/256; sparse bins
cost ≤1/8. Over 1/2 joint mass selects one common primary query.
A retained sheared rectangle has horizontal size H=sigma P/256≥1/256
and vertical size sigma. Its pairs share two suitably separated
good queries from one dyadic action ancestor, with means at
distance ≤2 sigma at each chosen query. The Gaussian overlap
inequality then bounds min(|Δs|,sigma) by O(r). Because r/sigma→0,
diameters in s and z are O(r). Each retained tile thus has mass
O(sigma r²), and only O(1/sigma) tiles of constant horizontal
width meet fixed support. This gives O(r²) mass per cache message
without even using the Fourier section. The argument has no hidden
lower bound on action separation (actions may coincide).
For smaller P, the additional Fourier section is a genuine
improvement over merely counting all horizontal tiles; it is
not required for the continuum reconciliation.

Isolation of arbitrary encoders from rational modular restrictions
is essential here. The existing [message-specific rational
period barrier](https://github.com/20171806011/EM-FloatFormer/blob/71fca9910c2b3f2a334958a638591d076bc7ae4e/research/transcendental_query/RATIONAL_BARRIER.md)
is a different restricted result and the general all-real conclusion
does not rely on it. Nor is it obtained by extending a sufficient
[finite-address projection guard](https://github.com/20171806011/EM-FloatFormer/blob/acf03eacdabb4c5337b425031281f5820259e715/research/liouville_clusters/UNIFORMITY.md)
to all t. Such guard failures alone do not certify any positive-mass
source risk. Going to dense query measures produces an actual
whole-source lower bound instead.

## 2. Interval-law theorem

The source has a normalized density bounded above by rho on
[0,L]^2×[0,1] with 0<L≤1. Let F obey
ell |s−s'|≤|F(s)−F(s')|≤Lambda |s−s'|, with fixed ell>0.
The protocol is the original one-read model:
M of size at most N before t; choose a(M,t)∈[0,1] before one
Y=v−a(M,t)s+sigma Z; independent Gaussian Z; estimate T_t=z−tF(s).
Independent protocol seeds are allowed; all maps are measurable.
There is no free source-dependent side data. Let nu be a fixed
probability law of queries supported on the queried set, and
suppose for all intervals I⊂[0,1], including singletons,
```
nu(I) ≤ D |I| + delta,        D≥1 fixed,   0≤delta≤1/64 .
```
Assume squared risk averaged over source, query nu and seeds is
at most r². For 0<r<sigma≤1 put R=sigma/r and
```
W = min(1, (sigma/4) sqrt(ln R)),
H = 1 if delta=0, otherwise min(1, W/(64 delta)).
```
For R sufficiently large depending only on D,ell, we prove
```
N ≥ c H/r² ≥ c' r^(-2) min(1,W/delta),
```
with the ratio branch read as 1 if delta=0.
In particular delta≤W/64 forces coefficient one (indeed
2log₂(1/r)+O(1) if two direct targets can be stored). The lower
constants are independent of the protocol, sigma,r and query law
once D,ell,Lambda,rho are fixed. At the critical A2 scale, W has the
same leading order as sigma sqrt(log(1/r)). For smaller meshes
the displayed elementary bound can be weaker than the published
curvature-based bounds; it is not offered as their replacement.

### A. Exact screening losses

Condition on an independent seed and message for describing the action
map, but do not select a seed with low risk. At each source and seed
call t bad if its conditional squared risk (over the new Gaussian)
is >256r². The overall bad mass under the product of source,
seed and nu is ≤1/256. Clip the reader first to a fixed interval
containing all targets if needed.

On [0,1] use the dyadic action-bin tree with half-open bins except
for including the right endpoint in the last bin. For fixed seed
and message, let mu be the pushforward of nu under t↦a(M,t). For
a fixed state using that message and seed, discard t if its
action has an ancestor I satisfying either:
1. mu(I)<|I|/8;
2. its bad-query mass in I is >mu(I)/4.

Within each test, maximal violating bins are disjoint: every
discarded point lies in its highest failing ancestor. The sparse
test deletes at most 1/8 (sum of disjoint bin lengths/8).
The second deletes at most four times that state's bad-query
mass (sum in disjoint maximal bins). On average this costs
4/256, independent of how actions depend on the message.
Discarding t itself bad costs ≤1/256. Total retained mass
is therefore at least **219/256**; choose one t0 with retained
source/seed mass ≥3/4 by Fubini. For a fixed message and seed
the primary action a0=a(M,t0) is fixed for all its retained
source points, including the points compared below.

### B. Coarse localization and uniform likelihood control

Fix that message and seed. Set w=v−a0 s. The shear preserves
three-dimensional volume, and its w-range lies in [-L,L].
Make coarse strips of w-width W and bins of s-width H.
For two retained points in one coarse rectangle, let
u=|s−s'|≤H. If u=0 there is nothing to localize. Otherwise let
h be the largest dyadic width ≤min(1,W/u) and take the action
ancestor I of a0 at that width. Then h is >half of that minimum.
For delta>0, H≤W/(64delta) and delta≤1/64 imply
min(1,W/u)≥64delta, so h≥32delta. This last claim is immediate
when delta=0.

Each point loses at most one quarter of mu(I) to its own
bad queries in the bin. Thus the set of queries in I good at
both points has nu-mass ≥mu(I)/2≥h/16. By anti-concentration
its diameter is ≥(h/16−delta)/D≥h/(32D): use the closed interval
between its infimum and supremum. Choose two such queries
separated by at least h/(64D). At each chosen query the
two means differ by at most |w−w'|+h u≤2W.

For one good state with mean y and target T, let
g(y')=E f(y'+sigma Z) for that message/query/seed. The exact
second moment of the likelihood ratio from mean y to y' under
the original Gaussian is exp((y'−y)²/sigma²), by completing
the square. Cauchy–Schwarz then gives
```
|g(y')−T| ≤ 16 r exp((y'−y)²/(2 sigma²)).
```
Use the midpoint between two means to compare the targets
at a common good query, giving difference ≤32 r exp(W²/(2 sigma²)).
Subtract the two target differences, canceling z−z', and divide
by their query separation using ell:
```
min(u,W) ≤ C0 r exp(W²/(2 sigma²)),      C0=8192 D/ell .
```
Indeed h ell u/(64D)≤64 r exp(W²/(2 sigma²)), and h is at
least half the smaller allowed scale. The exponentiation is
uniform, with no P- or delta-dependent penalty:
```
r exp(W²/(2 sigma²)) ≤ r R^(1/32) = sigma R^(-31/32).
```
Take R>max(e^16,(2C0)^(32/31)). Then W≥sigma and the right
side of the bound for min(u,W) is <sigma/2, hence u<sigma/2.
This also covers the branch W=1, since W never exceeds the
uncapped scale in the exponential. In particular the shifted
error is o(sigma), and consequently o(W), as R→infinity
with fixed D,ell. We have not assumed R fixed near 1.

### C. Fine localization and whole-message count

Inside each coarse rectangle divide the w strip into widths
at most sigma. For two retained points in the same fine piece,
the just-proved u<sigma/2 means that at **every** query the
two means differ by <2 sigma. The root action bin is good
for both states, so at least half the total query mass is
good at both. Anti-concentration and delta≤1/64 give a pair
separated by ≥1/(8D). The same midpoint comparison, now with
sigma instead of W, and subtraction imply
```
u ≤ Cs r,      Cs=512 D exp(1/2)/ell.
```
At t0 both points are good and the primary means are in
the same fine w bin. The target comparison and upper Lipschitz
bound give |z−z'|≤Cz r with Cz=32 exp(1/2)+Lambda Cs.
So the occupied part of a fine tile has measure at most
rho Cs Cz sigma r² in the original source. This is a
diameter-to-carrier argument, not a claim that encoder cells
are connected or each point is typical.

There are at most 3/H coarse horizontal bins meeting [0,L].
In each, at most (2+2L/W)ceil(W/sigma)≤8/sigma fine w pieces
meet [-L,L]. Thus one complete message carries at most
24 rho Cs Cz r²/H of the retained mass. The t0 retained mass
is ≥3/4 over seeds and source; summing over ≤N messages and
averaging seeds proves the displayed lower bound. The source
density, scale cut, and bin counts precede integration; no
averages of a pair-dependent sensing action are used.

## 3. Consequences for interpolation and actual random query draws

- **Whole continuum:** nu uniform, D=1 and delta=0. For any
  sigma/r→infinity with sigma≤1, the theorem gives direct-cache
  rate for the original bi-Lipschitz F, without a curvature
  argument. In particular it independently confirms the
  published grid-inclusion argument at sigma=epsilon^(1/4).
- **Arbitrary grids qualifying by interval mass:** for the
  uniform discrete grid of denominator P, the empirical law
  satisfies nu(I)≤|I|+1/P. Any P≥64/W is sufficient; exactly
  rational sites are not required. Close clusters with very
  high query count but no broad interval mass control need
  not satisfy this criterion. A code using message-dependent
  periods or interpolated target answers still faces this
  bound on a qualifying mesh. It is not a validation or
  invalidation of those constructions on thinner meshes.
- **IID uniform real grid with no forced regular spacing:** take
  P=ceil(512/W) and draw P IID uniform queries, independently
  of source and sensing. Divide [0,1] into P equal bins.
  Probability fewer than P/4 bins are occupied is at most
  2^P (1/4)^P = 2^(−P): all draws would lie in some set of
  at most floor(P/4) bins, and there are at most 2^P such
  possible bin sets. On the complementary event, keep one
  query per occupied bin. The **uniform empirical law on this
  thinned subset**, conditional on the realized query set,
  has nu(I)≤4 |I|+8/P because an interval meets at most
  P|I|+2 bins. Now delta≤W/64 and the theorem applies with
  fixed D=4. Thus with probability ≥1−2^(−P), every code
  achieving the uniform per-point risk on the raw query set
  needs at least 2log₂(1/r)−O(1) bits, even if constructed after
  the query set is drawn. Direct storage matches through O(1).
  The raw empirical draw and the conditional thinned
  law are not equated. If only *raw average* risk is promised,
  thinning can enlarge it by a factor ≤4; apply the theorem
  with target RMS 2r and thresholds sized for that choice.
  All these queries are irrational almost surely, but the
  proof uses their spread, not number theory or a special
  interpolation near an irrational argument.

This isolates density of prospective tasks, rather than qualitative
smoothness of a reader or arithmetic complexity of a fixed query,
as a bottleneck at saturation. There is no measured RF claim and
no improvement alleged to the exact exponents in the open sparse
and intermediate mesh regimes.

## Reproduce

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true MeshSaturation.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The independent exact Python diagnostic checks empirical interval
laws, separate and common dyadic-bin screenings across collapsed
and irregular actions, exact occupancy tails by ordered draws,
likelihood-ratio polynomials and the included-grid denominator.
Eleven declarations pass the Lean kernel (integer forms of mass
screening, diameter and occupancy bounds, scale and power-margin
algebra, Gaussian exponent square, and exact ceiling
calculation). The real Gaussian exponential/expectation,
Lebesgue carrier and protocol assembly, and probability of
the input query draw are **written proofs**, not fully formalized.
No recording, model call or paid computation was used.
