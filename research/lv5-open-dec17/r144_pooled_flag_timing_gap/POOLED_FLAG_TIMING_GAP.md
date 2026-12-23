# R144｜即使只看整体错误率，提前知道哪些参考会失效仍能省封存
## Fixed interface and genuine pooled objective
There are m independent fair signs in each of two streams A,B. A mask G is
uniform over the k-subsets of [m], independent of both streams; γ=k/m fixed.
Receiver A wants all A, and receives only B_G and explicit erasure flags
elsewhere in one paid opposite-read attempt per position; receiver B wants
all B with its own A_G. One late receiver is selected for the block
independently of realized payload. No ticket pooling, raw replay, or extra
paid side acquisitions. The authenticated mask is provided at the same
logical size but at different times: before archive installation in EARLY,
only after an irreversible common seal M in LATE. Decode knows its mode
and mask in either protocol. Both pay the same m ordinary opposite attempts
and the same mask metadata if transported separately. Encoder/decoder may
share independent randomness and store arbitrary nonlinear joint blocks.

We require each mode's **overall average** sign error ≤D, averaging over the
mask, source, and positions. No constraint is imposed on scoring the
visible and erased strata separately. This is the exact artificiality check
on R143. The two stratum errors below are merely internal accounting for
any codec, not extra performance requirements. A model with independent
hidden scored-label flips κ<1/2 scales the same pooled objective to
κ+(1−2κ)D; it neither changes the proof nor asserts an analog side measurement.
Resource counts are abstract bits and explicit attempts, no physical cost.

Let r(x)=1−h₂(x) on [0,1/2]. Define feasible
    Ω(D)={(x,y)∈[0,1/2]^2 : γx+(1−γ)y≤D}
and E_γ(x,y)=γr(x)+2(1−γ)r(y).

## Exact early pooled optimum and a strictly larger late lower
For fixed density γ and asymptotic fixed-length common archive bits per
source root,
    R_early(D) = min_{Ω(D)} E_γ(x,y),
    R_late(D) ≥ min_{Ω(D)} max{ E_γ(x,y), r(x) }.
These statements are nontrivial because both minimizations can choose
*different* visible/erased allocations. The late expression is a lower
bound, not asserted to be the rate-distortion function.

**An arbitrary-code pooled reduction.** Replace each decoder by per-bit
conditional Bayes decisions, bringing average errors in either stratum
to ≤1/2 without harming its own objective. Write d_Ag,d_Ab etc. for actual
conditional stratum averages, and set x=(d_Ag+d_Bg)/2, y=(d_Ab+d_Bb)/2:
each mode's pooled budget implies (x,y)∈Ω. Condition on independent shared
coins. Under the lawful side B_G,G, the joint payload entropy is 2m−k.
By entropy of reconstruction errors the residual A uncertainty is ≤
k h₂(d_Ag)+(m−k)h₂(d_Ab). For the remaining B_{G^c} entropy, further
condition on true A_G; the other receiver's legal estimator then bounds it
by (m−k)h₂(d_Bb). This is mathematical conditioning, not a second acquired
late ticket or an estimator using inaccurate simulated A. Swap modes and
average the resulting bounds; Jensen for h₂ yields rate≥E_γ(x,y)
with x,y actual symmetric averages, even if an encoder knows G.

If LATE, supply the entire opposite stream B to a proof-only genie for mode
A. For each i sample an auxiliary mask from the stipulated law conditioned
on i∈G, use (M,B_G,G) with that synthetic mask, and use its ith estimate.
The mask is independent of source and archive in the late protocol, so the
mean error of this collection of m estimators is d_Ag by inclusion symmetry.
The proof may use different random masks for coordinates; this is
not a deployable read or a task constraint. Thus H(A|M,B)≤m h₂(d_Ag) and
rate≥r(d_Ag). Symmetrically rate≥r(d_Bg); hence rate≥r(x) by convexity.
This is precisely where an actual early mask in the archive breaks the
genie argument. Late coded strategies can still trade errors between
strata; the max lower remains valid after optimizing that trade.

**Early attainment.** With G supplied before sealing, use an ordinary binary
Hamming rate-distortion code for the parity stream A_G xor B_G at distortion
x, and independent codes for both erased streams at distortion y.
The requested decoder uses only its legal paid opposite bits to recover
the visible estimates after parity decoding. Rate sums to E_γ and each
mode's pooled distortion is the stipulated weighted sum. Fixed k permits
fixed sublabel offsets. Positive slack is enough for deterministic finite
codebook existence, and a finite implementation can keep distinct
temporary input buffers by mask before final seal. Installed codebook,
retained mask, scratch and decoder search must still be paid by any
deployment resource model; no claim of low computational cost.

## A certified strict pooled example and a broad criterion
Take γ=1/2 and D=7/40. The unique early minimizer is x=1/10, y=1/4,
since γx+(1−γ)y=D and r'(x)=2r'(y) (the odds are squared). Hence
R_early=.4542240787…. In any late allocation:
- if x≤1/8, the late genie forces R≥r(1/8)=.4564355568…;
- if x>1/8, maximizing y under the budget gives y≤7/20−x, and
  E_γ(x,7/20−x) increases beyond the early minimizer x=1/10 by strict
  convexity. Rate≥E_γ(1/8,9/40)=.4590249494….
Both are strictly above the early optimum. The best scalar max lower is
actually .4587206575… at x=.124187584…, solving r(x)=2r(7/20−x).
The simpler 1/8 split and rational log enclosures already certify a
strict gap without numerical root-finding.

For any fixed 0<γ<1 and 0<D<1/2 the early optimum is unique, interior and
uses its budget (strict convexity and decreasing r; derivative is infinite
in magnitude at zero and zero at 1/2). Write d(s)=1/(1+exp(s)), s>0.
Then x=d(2s), y=d(s). A sufficient criterion for a strict late gap:
    r(x)>2r(y).
Indeed then the second late lower is strictly above the early minimum at
its unique attaining allocation; compactness/continuity force the *minimum*
of the max to be strictly larger. If this criterion fails our two lower
bounds reduce to the early minimum at that allocation; this is **not a
proof of equality**. To locate the scope put Q(s)=r(d(s)). Its derivative
is proportional to s/cosh²(s/2). Therefore Q(2s)/Q(s) is a weighted
average on [0,s] of the strictly decreasing ratio
2Q'(2u)/Q'(u)=4cosh²(u/2)/cosh²u, and itself strictly decreases from
4 to 1 as s increases. There is a unique s* with ratio 2; all
    D > γ d(2s*) + (1−γ)d(s*)
and below 1/2 have a certified strict gap. For γ=1/2 the threshold for this
proof is approximately .083961 (not a claim of the actual onset of the gap).
At D=0 the vanishing-block-error infimum instead agrees: 2−γ. Store the
m parity bits and a shared linear random-bin syndrome of the opposite
stream of (m−k)+o(m) bits; each receiver derives its needed opposite
syndrome via parity and resolves its 2^(m−k) candidates using only its paid
good values. Independent hash collision bound gives vanishing errors; for
literal finite zero error uniform over every mask a separate field/code
condition would be needed. At D≥1/2 zero archive works. The intermediate
small-positive-D region below this sufficient threshold remains open here.

## Certified finite deployment *existence*, not an installed codec
At m=400,000 and k=200,000 choose early parity and erased-stream
test distortions .09995 and .24995, the latter for each of the two streams.
With n=200,000 signs per subcode, take good index length 106,300 and
each bad length 37,790. Rates .5315 and .18895, respectively; total rate
.4547, **strictly below the certified late .456435… for every m**.
For any x=j/n, a Hamming ball has volume at least
2^(n h₂(x))/(n+1): its layer weight probability under Bin(n,x) is a maximal
atom, hence ≥1/(n+1). A uniform random codebook of the specified length
has no-hit probability at most exp(−2^(length−n r(x))/(n+1)) for every
input. Rational log enclosures certify slack ≥60 and ≥26 bits respectively,
so each no-hit probability <.00005; mean distortion ≤ its radius fraction
plus that probability. Average over codebooks gives fixed good and bad
codebooks attaining these marginal risk bounds, with the bad codebook
reused for the identically uniform streams. Both modes then have pooled
error ≤7/40. This is a rigorous finite **existence** witness, not sampled
or efficient codebooks. Naively the encoder buffers n good parity signs
and 2n bad signs (along with the mask), scans installed subcode tables
of n bits per candidate, and can discard originals only after its chosen
block seal. A claimed real advantage must include those timing and
temporary-space costs; this result separates persistent archive bits only.

## Boundaries and synthesis
This is the same complementary side erasure interface analyzed in R143,
but no artificial distortion strata are demanded. It also avoids applying
R140's finite single-record error law to fixed-mode blocks (R141 refuted
that). Classical binary rate distortion and
[complementary delivery](https://arxiv.org/abs/0802.1567) supply coding
ingredients; the strict separation here is a resource timing contrast with
identical late tickets. A source-correlated validity pattern, data-adaptive
task, perfect knowledge of mask from hidden metadata, or unflagged noise in
the ticket would invalidate stated steps. Any future test would need to
preregister actual paid-ticket flags, independent source identity/truth and
both timing protocols on paired held-out roots. No device, I/Q waveform,
native model or physical cost was used. Reproduction: `python3 audit.py | cmp - audit.json`.
This replay certifies rational entropy and covering inequalities and
independently verifies the pooled genie estimator on a finite deterministic
policy; it does not claim an evaluated large code or universal converses.
