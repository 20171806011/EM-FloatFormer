# Which question families can share optimal old memory?

Supplement to the post-question cut; this note is self-contained. It does not
modify the frozen first protocol. No sensor measurement, training run or
hardware authorization is claimed.

**Result.** For scalar noisy questions on a uniform packet with twice as
many symbols as late responses, attaining the elementary entropy floor at
any interior old-memory rate is equivalent to a *common cut* of the
minimum-gap question matchings. One incompatible odd cycle costs a
strictly positive excess even in the infinite-block limit. This separates
joint late-response requirements from all single-question histograms
and even the entire family of question-blind squared-risk scores.

## 1. Language and the operational single-letter law

Draw J independent packets Y_i with common finite alphabet of size n and
law π, positive on that alphabet. An old encoder sees all packets and
saves at most 2^m labels M. Subsequently an independent question
Q = (i,t) arrives: i is uniform and t has fixed positive weights w_t on a
finite library. Given M and Q a sensor with access to the archive returns
a response among L symbols. The sensor may use *any* function of the entire
archive; only the response alphabet is charged here. This includes fixed
finite transcripts with at most L distinguishable leaves given M and Q,
with no free timing, question-dependent side memory or external tape
containing archive information. The terminal prediction can depend on
(M,Q,response). The encoder and sensor may use independent-of-source
random tapes, shared or private. The query is not known at encoding.

A fresh verifier B in [−1,1] has conditional mean g_t(Y_i) given the entire
archive, Q and the independent random tapes. Thus the excess squared
prediction loss over the full-history conditional mean is precisely the
expected square error against g_t(Y_i). In particular neither a sensor
nor a forecaster can peek at B. We minimize prior-average excess, not
worst-question risk. The model does NOT charge for the codebook, offline
block encoding, decoder work or local sensor computation, and is not a
solution for all bounded-work streaming machines.

For each probability vector v on packet symbols let

    d_t(v) = min_{z in [−1,1]^L} Σ_y v_y min_l (g_t(y) − z_l)^2,
    d(v)   = Σ_t w_t d_t(v).

These are continuous (the distortion is at most four, so the absolute
difference under two packet distributions is at most four times their
ℓ₁ distance). Use natural logarithms for H and rates R in **bits**. If
m/J → R ≥ 0 as J grows, the optimal excess tends to

    D(R) = min E d(V)
           subject to E V = π and E H(V) ≥ H(π) − R ln 2.        (1)

The optimization is over a single common random posterior V, not a
different posterior per question. An optimizer with at most n+2 values
suffices: the graph of (v_1,...,v_{n−1}, H(v), d(v)) is compact. Every
point of its convex hull uses at most n+2 terms, by subtracting a suitable
multiple of an affine dependence from the weights to remove one term if
necessary. Thus the convex hull is compact; expectations, being limits
of simple approximations, belong to it, and the constrained minimum exists.

**Converse.** Give all independent tapes to every party and condition
on them. Given M and (i,t), possible outputs form a menu of at most L
reals, clipped into [−1,1] without increasing risk. Replacing a global
sensor by the nearest menu choice for each queried y can only improve
the output. The lower bound is d_t(v) at the posterior of Y_i given M,
tapes and i. Mixing over M, tapes and i gives E V = π. Conditional
subadditivity and the m-bit cap give

    Σ_i H(Y_i | M, tapes) ≥ H(Y^J | M, tapes) ≥ J H(π) − m ln 2.

So (1) with rate m/J lower bounds each finite block. Compactness of the
same hull justifies passage to a liminf for arbitrary rate sequences.

**Achievability.** At R = 0 strict entropy concavity forces V = π,
achievable with a single old label. For R > 0 take a finite optimizing
mixture and mix in an arbitrarily small amount of the posterior π if
needed, so I = H(π) − E H(V) < R ln 2. For each v and t fix optimal
centers and define ℓ(y,v) as the w-weighted distortion of the nearest
centers. Let (Y,V) have this mixture law with Y | V = v drawn from v.
Its Y marginal is π. Call a pair of J-words good when the mean distortion
is at most E d(V)+η and the average log likelihood ratio
ln(V_i(Y_i)/π(Y_i)) is at most I+η, with all factors positive. Choose
η>0 so I+η<R ln 2. Under the iid joint law the weak law gives good pairs
with probability tending to one (finite supports; null pairs never occur).
Outside a set of source words of vanishing mass, a conditionally sampled
V-word given that Y-word is good with probability at least 1/2. Therefore
an independent V-word drawn from its marginal is good with probability
at least exp(−J(I+η))/2 on these source words. For 2^m independent
codewords the probability of no good choice goes to zero. Bounded fallback
loss implies that a deterministic codebook exists with the stated
asymptotic performance, letting η and the mixing amount decrease after
taking the limit. The encoder stores a good index *before* Q, the sensor
returns the nearest center index for the queried packet under that
codeword, and the forecaster returns the center. One code serves all t.

This is a classical rate-distortion covering argument, applied here to
query-indexed menus as reproduction symbols. We make no priority claim
for the coding method. For context see Kostina & Verdú,
[Fixed-length lossy compression in the finite blocklength regime](https://arxiv.org/abs/1102.3944);
their finite-block excess-distortion criterion is not our average-risk law.

## 2. Exact attainability criterion

Now π is uniform on 2L packet symbols and, for each t, all distinct
g_t values have pairwise gaps at least 2c>0, with **no ties**. Let
0<R<1. Write h(s) = −s ln s − (1−s) ln(1−s), using 0 ln 0 = 0. Take
the unique p in (0,1/2) with h(p)=(1−R) ln 2. Then

    D(R) ≥ c² 4p(1−p).                                        (2)

**Equality holds iff** each t has a perfect matching of the 2L symbols
by gaps exactly 2c, and the union of those matchings is bipartite. When
the matchings exist they are unique in this scalar setting: the lowest
remaining target has at most one neighbor at gap 2c, so remove the two
and continue. The equality criterion does not depend on the interior R.
The endpoints really differ. At R=0 the posterior is π, so pairwise
equality in the same distance identity below forces a perfect minimum-gap
matching for each t, with both distances 1; no common coloring is needed.
At R≥1 the asymptotic optimum is zero regardless of matchings: a fixed
split of the alphabet in two groups of L costs one old bit per packet,
and the late response indexes the queried element of the known group.
At rates approaching 1 from below one may omit a vanishing fraction.

**Proof.** Fix v and t; assign each symbol to one nearest optimal center
(ties broken arbitrarily). Record the absolute residual distances divided
by c. In every center group keep the two nearest symbols or all if fewer.
Each surplus symbol has distance at least 2: an open interval of radius 2
in these units contains at most two levels at separation ≥2. Fill groups
with fewer than two members arbitrarily from the surplus pool to form L
virtual pairs, **retaining the original residuals**. For every pair the
sum of its two nonnegative distances u,v' is at least 2: either one was
surplus or both were assigned the same center. Write α_l for pair mass,
s_l for the fraction of that mass on the first endpoint (arbitrary if the
mass vanishes). Entropy decomposes as H(v)=H(α)+Σ_l α_l h(s_l). Also

    s u² + (1−s) v'² = s(1−s)(u+v')² + (s u − (1−s)v')² ≥ 4s(1−s).

The curve h(s) ↦ 4s(1−s) is strictly convex. On 0<s<1/2 its derivative
4(1−2s)/ln((1−s)/s) increases strictly by z−1/z>2 ln z for z=(1−s)/s>1
(the derivative of z−1/z−2 ln z is (1−1/z)²). Symmetry covers the other
half. Set λ = 4(1−2p)/ln((1−p)/p) > 0 and

    T_p(s) = 4s(1−s) − 4p(1−p) − λ(h(s) − h(p)) ≥ 0.

Its zeros are exactly p and 1−p. For normalized excess define the slack

    G_t(v) = d_t(v)/c² − [4p(1−p) + λ(H(v) − ln L − h(p))]
           = λ(ln L − H(α))
             + Σ_l α_l [T_p(s_l) + s_l u_l² + (1−s_l) v'_l²
                                      − 4 s_l(1−s_l)] ≥ 0.      (3)

Averaging (3) and using (1) proves (2). If equality holds, a minimizing
mixture exists; on a common full-measure set all G_t vanish because every
weight is positive. For any v there, each pair has mass 1/L and s_l is
p or 1−p. The residuals are positive, sum to 2 and balance in the square
identity, so no surplus is possible. All pairs really share a center;
their levels must be separated by exactly 2c. Posterior masses are
(1−p)/L and p/L on opposite endpoints, thus a *single* high-low coloring
splits every edge. Conversely given a common coloring, take the two
posteriors assigning high mass to one color and low mass to the other,
swapping colors with probability one half. The mean is π, both entropies
are ln L+h(p), and the within-pair weighted means give menus attaining
the floor. Equation (1) supplies a causal implementation. If either test
fails, compact attainment excludes equality, not just exact finite-block
saturation. This proves a strictly positive asymptotic obstruction.

## 3. A quantified counterexample hiding from all blind comparisons

Let X,Y be independent fair signs, Z=XY, L=2. A packet is one of these
four jointly labeled triples. There are 16 equiprobable question slots.
A slot (U,V,η) has target (2U+ηV)/4 and an independent fresh sign B
with that mean; all channels are strictly noisy. In the listing below
(U,V,n) means n slots for **each** sign η=±1.

    Compatible C:    (X,Z,4), (Y,Z,4).
    Frustrated F:    (X,Y,3), (Y,X,3), (Z,X,1), (Z,Y,1).

Every scalar histogram is (−3,−1,1,3)/4 with equal mass. The individual
question problems are isomorphic after relabeling symbols. More strongly,
for any question-blind statistic T of the archive, including stochastic
statistics, write x,y,z for the posterior means of the queried packet's
X,Y,Z under T and the independent packet index. Both libraries give the
identical question-averaged Bayes squared gain

    E_t [ (E[B | T,i,t])² ] = (2x²+2y²+z²)/16.

This follows by cancelling the signs η and collecting weights. Full
Bayes risk is 11/16. The identity applies to any fixed blind statistic
or any shared optimization over such statistics. It is **not** equality
of question-labeled laws, nor of scores for question-aware responses.

For each t the gap-1/2 pairs group the two symbols with the same U sign.
In C all edges cross the Z sign. In F all three perfect matchings occur,
so the union is K₄ and contains a triangle. Put

    p=1/5,   R₀=1−h(1/5)/ln 2 ≈ 0.278071905 bits per packet,   c=1/4.

The asymptotic C optimum is exactly 1/25. The F optimum is at least

    1/25 + 1/7680.

The latter bound also holds for every finite J with m/J ≤ R₀. Thus at
any tolerance strictly between these constants C succeeds eventually at
rates tending to R₀, whereas F must fail asymptotically at those rates.
The limit alone does not give a usable block length; the next construction
gives one explicit finite separation, not necessarily the smallest.

**Explicit slack proof.** Use λ=12/(5 ln 4), τ=1/120 in (3). Suppose
G_t(v)<τ. The two pair masses are in (7/16,9/16) and each minority
fraction r=min(s,1−s) is in (1/12,2/5). Indeed the three barriers

    λ(ln 2−h(7/16)),   (7/16)T_p(1/12),   (7/16)T_p(2/5)

all exceed τ (respectively >0.01356, >0.01543, >0.00926), and h is
monotone up to 1/2 while T_p decreases then increases there. The script
exact.py proves the barriers using exact rational enclosures: for
t=(x−1)/(x+1), the first N=80 odd terms of 2 atanh(t) have remainder
bounded by 2|t|^(2N+1)/[(2N+1)(1−t²)]. A surplus endpoint of fraction s
would contribute at least 4α s² ≥ 7/576>τ beyond the binary floor.
With no surplus, a noncanonical pairing has a pair spaced by ≥4c, hence
extra at least 12α s(1−s) ≥ 12(7/16)(1/12)(11/12)>τ. Thus the matching is
canonical. Its larger atom exceeds (7/16)(3/5)>1/4 and the smaller lies
below (9/16)(2/5)<1/4.

Consequently, if every one of the three U families possessed even a
single slot below τ for this same v, the threshold 1/4 would split every
edge of K₄, an impossibility. At least one whole family is at or above τ.
The family weights are 3/8, 3/8 and 2/8, so E_t G_t(v)≥1/480 pointwise.
Integrating (3) and multiplying by c² gives the additional 1/7680.
Compactness or the tangent term itself gives the same limiting lower bound
when rates converge to R₀ from either side.

**Explicit finite prediction with no codebook search in the proof.**
Freeze J=100,000, m=27,807, r=20,025, L=2. Exact integer arithmetic and
the logarithm enclosures in exact.py verify m/J<R₀ and

    2^m binom(J,r) > J 2^J.

A deterministic binary covering of radius r with ≤2^m words therefore
exists. If a fraction f of the cube is uncovered, averaging over centers
finds one covering at least a fraction q=binom(J,r)/2^J of the remaining
vertices. Take the lexicographically first maximizer. After 2^m steps
at most 2^J exp(−q 2^m)<1 vertices remain. In C save the covering index
for the old Z-word. Given the question, send the corresponding U sign,
and forecast (2U + η (3/5) Ẑ_i)/4, where Ẑ is the chosen word. Averaging
over the independent index, the excess for **every archive** is at most

    [(2/5)² + ((8/5)²−(2/5)²) r/J]/16 = 3203/80000.

Thus at the fixed cut 3077/76800 the C law is feasible and F is not:
3203/80000 < 3077/76800 < 1541/38400. This is a *finite* strict
resource separation. The greedy covering is an existence construction;
the resulting codebook can be enormous. No practical encoding-time or
working-space bound, explicit optimal C value at this J, or realization
of that greedy code in a laboratory is claimed.

## 4. What must be newly observed?

A question-averaged comparison is inadequate even if repeated noiselessly
for every possible blind encoder. The missing observation is **which
records are neighbors for each question in a common reference frame**.
Under the sharp two-library promise (possibly unknown slot ordering), a
prospective procedure for this structure is:

1. Freeze the common packet coding, task IDs and order-independent scoring
   rule before any verifier outcomes. Use an independent calibration
   source, never a tuning split of the evaluation sessions, to fix the
   sign frame. Lock the map. Require deployment to implement the same
   symbol law and library. Do not reveal the query during old encoding.
2. In a separate diagnostic cohort use 2,048 independent fair packets
   per slot with signed verified outcomes. Preserve a row per independent
   session: session ID, locked frame ID, slot ID, X, Y, B, plus batch/time
   and signed acquisition receipt; recompute Z=XY. Missing answers, split
   overlap, frame discrepancies or duplicated sessions invalidate the
   fixed-denominator test. This diagnostic estimates channel structure;
   it is not a benchmark of finite-block code performance.
3. Compute the three slotwise signed correlations E[BX], E[BY], E[BZ]
   by their sample averages. Their magnitudes in population are 1/2 for
   U, 1/4 for V and 0 otherwise. Identify U by the unique largest magnitude.
   A tie or impossible family counts gives no declaration. Infer the
   corresponding graph, or abstain outside the promise. Deployments for
   independent performance validation must be separate from calibration
   and this diagnostic cohort. Do not tune the graph on evaluation scores.

When all 48 averages err by strictly less than 1/8, the graph is recovered.
For ±1 products the two-sided [Hoeffding bound](https://doi.org/10.1080/01621459.1963.10500830)
and a union bound give failure probability at most 96 exp(−16)<1/90,000.
The three features within each row need not be independent. Reused time
windows from one session do not count as independent sessions. The
nominal calculation is conditional on the sharp model, not a statistical
test proving that model. Changing the slot-specific frame after calibration
can turn one matching into any other while preserving the per-slot
histograms. More fundamentally, allowing arbitrary diagnostic-to-deployment
drift gives two worlds with identical diagnostic observations but C versus F
deployment laws. No method based on those observations can make a uniformly
valid and informative choice. A hidden common packet frame is a scientific
assumption, not authenticated by row identifiers alone.

For fixed archive and query laws, a target perturbation of L² norm δ
moves the square root of the optimum excess by at most δ: apply the
triangle inequality to every feasible prediction and take infima both
ways. This passes to limits. The two model intervals above remain disjoint
at δ=1/8000 because (1/5+2δ)² < 1/25+1/7680. For the finite separated values use δ=1/10000 instead: the C square
root is <0.2001 and the F square root is >0.2003 before perturbation,
so the perturbed intervals remain disjoint (this does not assert the
old cut remains fixed). Recovering the dominant
correlation by itself does **not** establish such a small misspecification
bound. This separates a tractable structural diagnostic from the much
harder claim of empirically resolving the actual energy-free memory-risk
gap. No measured data were collected.

### Optional prospective diagnostic reader

    python3 -B diagnose.py roster.csv receipts.csv PRECOMMITTED_ROSTER_SHA256

Use ASCII CSV, exact field order, distinct opaque session IDs across all
three roles, and one shared frame ID. The external custodian must draw
packets independently and precommit the roster bytes (including the
order and locked frame) before outcomes. Keep future packets and the
query assignment inaccessible to the old encoder except for the ordinary
archive observations at their proper time.

    session,role,frame,slot,x,y
    cal001,calibration,locked1,,,
    val001,deployment,locked1,,,
    d001,diagnostic,locked1,0,-1,1

Include every already reserved calibration and deployment ID, with all
three trailing fields blank. The reader checks the disjoint ID sets and
their presence only; these rows are *not* an evaluation of those cohorts.
Supply exactly 2,048 diagnostic sessions per slot numbered 0 through 15,
with x,y,b taking integer sign tokens 1 or -1. Receipts for diagnostic
sessions only have the header

    session,frame,slot,x,y,b,time,receipt

The time field is a nonempty ASCII token, and receipt is a unique 64-digit
lowercase hex digest pointing to an externally verified signed record
binding all fields and the precommitment. Session, frame and time tokens
use only ASCII alphanumeric characters, underscore and hyphen (1–100
characters). The reader rejects roster digest or row mismatches, repeated
receipt digests, reused or missing sessions and incorrect denominators;
it does not authenticate records, verify wall clocks, test source
randomness, test the exact-template promise, or prove exclusion of
unlisted overlapping sessions. Verify those outside this parser before
interpreting its output. Its numerators are signed sums in X,Y,Z order,
divided by N per slot. Its conditional verdict relies on dominant slot
counts (X,Y,Z) of (8,8,0) for C versus (6,6,4) for F and abstains
otherwise. The deterministic fixtures exercise schema and logic; they
deliberately do not simulate random trials or provide physical evidence.

## 5. Reproducibility and trust boundary

Run from this directory, with stock Lean 4.36.0 Linux x86_64 on PATH and
Python 3.11 or later (standard library only):

    sha256sum -c SHA256SUMS
    python3 -B exact.py > /tmp/joint-exact.json
    cmp exact.json /tmp/joint-exact.json
    python3 -B test_diagnose.py > /tmp/joint-fixture.log
    cmp fixture.log /tmp/joint-fixture.log
    python3 -B verify.py > /tmp/joint-lean.log
    cmp lean.log /tmp/joint-lean.log

Joint.lean checks 13 rational or Boolean helper theorems: blind polynomial
identity, weighted two-point lower bound, threshold, surplus, wide-pair and
triangle implications, weighted obstruction and normalized shift, plus
signal identities. The verifier checks named declarations for standard
axioms, compiles with --trust=0 and checks the module both ordinarily and
with --fresh. exact.py separately checks rational logarithm barriers,
the integer covering bound, Gram equality, slot correlations and both
finite graphs by enumeration. test_diagnose.py checks both verdicts and
seven malformed inputs.
The single-letter reduction, limiting arguments, entropy calculus,
general graph criterion and sampling argument are **written mathematics**,
not an end-to-end Lean proof. All numbers in exact.json are derived
model quantities, not real measurements or synthetic estimates.

