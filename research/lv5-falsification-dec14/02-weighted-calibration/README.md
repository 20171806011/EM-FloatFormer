# Can a fixed calibration panel certify a paired score?

**Prospective mathematics and synthetic CPU only.** No physical row, field
recording, model fit, held-out data, GPU or acquisition. This is an optional
calibration-population diagnostic, **not** a change to the
[locked design](https://github.com/20171806011/EM-FloatFormer/blob/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier/PREREG.md)
or the
[voltage preflight](https://github.com/20171806011/EM-FloatFormer/tree/6ba57aef63d462482773d26e76fed4d55084ce02/research/lv5-calibration-robustness-dec14/02-voltage-preflight).
The design SHA-256 is `0568798fa8659be5dd0eb5f32a9f13ccd5c7f90949ebfbd219fabf706df1724a`.
No claim of a real-world transfer, memory-label transition or a universal LV5 theorem.

**Answer.** With independently randomized positions, independent paired
units, trusted pre-dither error information and a verified chronological
dither law, it is possible to test the *single loss that matters* at this
budget. One need not estimate 14 unknown conditional rates to ±0.01 each.
The sharper static test requires a stronger physical assumption. With only
a deterministic finite voltage grid and no regularity, even perfect logged
replies cannot give a distribution-free population guarantee.

At 1,024 independently randomized paired positions **per physical bin** and
equal target mixing, a one-sided 5% test gives the following cutoffs. Count
positive **row penalties**, not flipped bits, branches, issued mismatches or
all three arms as separate trials. The quantities below are derived design
limits, not numbers of observed failures.

| Prespecified model and target | Row cap (bits) | Largest guaranteed count k | Worst false pass at k | At k+1 |
|:--|--:|--:|--:|--:|
| Static paired, total penalty | 1.80132649 | 46 | .04275567 | .05732631 |
| Guaranteed matched raw first, otherwise arm-dependent | 2.14367402 | 38 | .04865505 | .06643285 |
| Chronological dither, arm-dependent | 2.72310143 | 28 | .03743309 | .05439660 |
| Static weighted errors **only**, not total | 1.20680436 | 73 | .04960034 | .06254573 |
| **New design only**, static cap-weighted positions | 1.64966268 | 51 | .04433449 | .05855450 |

Rows are alternative assumptions or designs, **not** a menu from which to
pick a passing result. Use one prespecified rule. “Largest” means for a rule
obliged to clear *every* panel up to that many positive rows, without other
filters. Severity can certify some larger counts. The sharp null includes
very faulty mechanisms; this is a standalone calibration study, not a
claim that such mechanisms pass the original model gates. If the previous
population bounds on effective crossover were already known to hold, the
prior dither argument would itself give a passing population floor.

## 1. Estimand, sufficient observation and missing information

Within each known old half-bin let remapped truth \(x\) be uniform on
\([0,1)\); \(t=1\{x<9/28\ {\rm or}\ x\ge 19/28\}\), \(s=E t=9/14\).
Use the pinned commands and frozen nominal density decoder. F is feedback;
W swaps only the second command, keeping its actual first receipt; the
static diagnostic arm is separate from the “static table” assumption below.
Priors, truth predicates, hold, timestamps, controller isolation and actual
thresholds must agree with the frozen comparison. All logs are base two.

Let \(P,Q,R=2/9,8/39,2/7\) respectively, and
\(b=1-2P,\ c=1-2Q,\ d=1-2R\). Write
\(T=1-Q-cPs=194/273,\ B=\log_2(158/273),\ C=\log_2(194/79)\)
and \((L,M,N)=(\log_2(7/2),\log_2(31/8),\log_2(5/2))\).
Let \(e_i^X\) be issued reply disagreement with the actual command's
truth bit for arm X, and \(Z=1\{Y_1^W=Y_2^W\}\).
The pinned normalizer calculation gives the pointwise F-minus-W gain

\[
 D=B+CZ+L(e_1^W-e_1^F)+M(e_2^W-e_2^F)+N(e_3^W-e_3^F).
\]

Thus the *population mean* is identified from mean W agreement and
three signed stage-error contrasts. Exact branch error rates **with
their actual prefix weights** plus W receipt frequencies suffice for this
mean. The prior counterexample concerned tolerances, not a failure of
identification given all exact moments. Missing truth or unrelated
denominators cannot be repaired by averaging branch percentages. The
joint per-position trace matters for variance, identification of common
failures and the sharper raw test below. Full joint logs are not logically
necessary for every possible estimate of the mean.

Define \(d_0=B+CT=0.1320845092\ldots\),
\(\Delta=d_0-0.08=0.0520845092\ldots\).
Our null for the *total* test is \(E D\le0.08\).
The separate weighted-error target is \(E U\ge\Delta\) as null, with
\(E U\) the negative of the expected signed error part of D. It is not
the total: invert both first raw bits on all outer strips, leaving later
comparators perfect. Then \(E U=0\) but
\(E D=d_0-Ccb s=-0.14091035\ldots\). Given just the weighted contrasts,
one additional scalar, W agreement (or its equivalent), is sufficient
and in general necessary for the total. Conversely an equal third-stage
raw inversion in both arms cancels with shared third dither, while both
individual expected log gains fall by \(Nd=0.56654\ldots\) bit. To
diagnose that pair, retain at least one absolute third-error rate by
block in addition to the contrast; no contrast-only rule detects it.

## 2. Three different raw certificates

For each arm X write \(a_X,u_X,f_X\) for **pre-dither** comparator
mismatch bits at the actually executed first, second and third commands.
Use an independently logged raw bit, or reconstruct it by XOR only when
the authenticated tape and actual XOR path are independently verified.
Verify receipt = raw XOR tape whenever both exist. The tape remains
unavailable to the controller. All three results assume each current
sealed flip has its stated rate conditional on the corresponding
pre-flip information, including truth, actual raw error and within-arm
history. A nominal marginal flip rate is insufficient. Repeated sealed
bits across arms at the same stage are permitted; arm-order effects that
make the current tape predictable or alter the stated conditional law
invalidate this argument.

### 2a. Chronological model (broad fallback)

Put \(e=e_1^W\). With no equality assumed between arms,

\[
 U_d=bL(a_F-a_W)+cM(u_F-u_W)+dN(f_F-f_W),\qquad
 J_d=U_d+Cc\{bt a_W+(1-2te)u_W\}.
\]

Then \(E D=d_0-E J_d\). This is **not** a pointwise score identity.
Indeed the conditional effective error at read i is its nominal rate
plus the raw error times one minus twice that rate. Before the second
flip the W truth bit differs from the first reply exactly when \(te=1\).
Therefore \(Z=1-te-(1-2te)e_2^W\), so
\(E Z=1-Q-c E[te+(1-2te)u_W]\), and \(E[te]=Ps+bE[t a_W]\).
This also allows shared hidden causes within a unit as long as the
current dither remains exogenous.

The W coefficients in \(J_d\) are nonpositive since \(L\ge Cc\)
and \(M\ge C\). Hence \(J_d\le bL+cM+dN\), with equality for
all raw F bits wrong and all W bits right. If \(a_F=a_W\) **by
design**, possibly with different issued flips, then
\(J_d\le cM+dN+Ccb\); take \(t=a_F=a_W=1,\ u_F=f_F=1,\ u_W=f_W=0\)
for equality. These are deliberately generous fault classes: the
extremizers may involve arm-dependent behavior, not valid ideal hardware.

### 2b. Static potential table at the same position

Suppose all raw potential results at this held x are drawn **before** and
independently of the sealed tape, with one common raw value for each
(stage, command) across arms. A deterministic fixed response surface is
included. Random tables may share latent causes across commands, but a new
independent unit gets a fresh table conditional on its own x. F and W
share their first flip here, hence share raw first fault \(a\) and issued
first mismatch e. The two second arms query complementary commands:
let u be the raw fault on W's command after a **correct** first receipt,
v on the other. Both are observed; take \((u,v)=(u_W,u_F)\) if e=0
and \((u_F,u_W)\) otherwise. Write \(p=P+ba,\ f=f_F,\ w=f_W\). Then

\[
 U_s=Mbc(1-2a)(v-u)+Nd(f-w),\quad
 J_s=U_s+Cc\{bt a+(1-p)u+p(1-2t)v\}.
\]

Again \(E D=d_0-E J_s\). Integrate the **first** issued mismatch
over its Bernoulli(p) law with the second table fixed. Do not replace
the third outcomes by counterfactuals; the actual \(Nd(f-w)\) terms
remain untouched. Equivalently the following pointwise bias identity
holds whenever the first raw and issued bits match across arms:

\[
 J_d-J_s=(e-p)c[-2M(v-u)+C((1-2t)v-u)].
\]

Zero expectation of this observable correction is the exact bridge for
the mean; static consistency is sufficient, not necessary. The physical
static assumption is stronger than ordinary within-arm dither independence.
Raw first disagreement, tape mismatch or noncomplementary commands reject
the specified shortcut. Conditional dependence of recovered (u,v) on the
randomized first flip at fixed x and a is another warning; a finite data
test cannot prove independence. For example, if F2 is always wrong and W2
always right by arm, with the same clean first raw bit and clean third,
the true weighted penalty is \(Mc=1.15247\ldots\), but the static shortcut
returns \(Mcb^2=0.35570\ldots\) in expectation. Identical first logs
alone do not suffice. Conversely a fair hidden bit H used for u can be
replaced by H XOR first flip, with v and all other raw bits fixed. The
full observed law, including sealed flips, is identical although the
second mechanism is not pathwise independent of the first flip.
Absent a physical argument use the broad rule, **not** a post hoc switch.

Let \(V=Mbc+Nd\). Then \(U_s\le V\), and the **sharp** cap for total loss is

\[
 J_s\le \Lambda(t)=V+Cc(P+bt).
\]

For a quick check divide the residual cap after bounding \(f-w\le1\)
by \(c/9\). The M coefficient is \(5[1-(1-2a)(v-u)]\), in
\(\{0,5,10\}\); the C coefficient is
\(2+5t-[5ta+(7-5a)u+(2+5a)(1-2t)v]\).
For zero M coefficient the C coefficient is nonnegative; otherwise it
is at least −7. Use \(5M\ge7C\). Equality holds at
\((t,a,u,v,f,w)=(1,1,1,0,1,0)\) or \((0,0,0,1,1,0)\).
These can be implemented as static command-dependent tables for every
tape: only the first and indicated second commands need the specified
inversions, and the four F3 commands are disjoint from the four W3
commands in the frozen tree. Thus severe defects can be localized on a
measurable truth subset without an arm identifier. A perfect table gives
zero raw penalty.

## 3. Sharp balanced-panel test

Prespecify J and its **global** cap \(\Lambda\), taking \(\Lambda(1)\)
in the static uniform design or V for the U-only question. Each old
physical bin supplies n=1,024 independent paired calibration units sampled
iid within that bin; bins can have entirely different response surfaces.
The estimand mixes their laws 1:1. Write
\(I=1\{J>0\},\ \pi_b=\Pr_b(I=1),\ \theta=\Delta/\Lambda\).
Since \(J\le\Lambda I\), under the null
\((\pi_0+\pi_1)/2\ge\theta\). For all cutoffs used above,

\[
 \Pr_{\rm null}\{\textstyle\sum I_i\le k\}\le
 A_k=\Pr\{\operatorname{Bin}(2n,\theta)\le k\},
 \qquad k\le 2\theta(n-k),\quad 2\theta\le1.
\]

**Proof without pooling identical rates.** Shrink the two probabilities
coordinatewise to p and q with \(p+q=2\theta\); this only increases the
lower tail. Smooth one pair at a time to \(\theta,\theta\). If \(r_j\)
is the probability of j successes among the other n−1 pairs, the increase
in the CDF is
\((p-\theta)^2(r_k-r_{k-1})\), \(r_{-1}=0\), by expansion.
Each remaining probability is at most \(2\theta\). Summing over the
k−1-success configurations, the sum of still-available success probabilities
is at least \(2\theta(n-k)\). The probability-weighted sum of these
available probabilities is at most \(k r_k\): for each possible extra
success the omitted failure factor is at most one, and every k-success
configuration has k predecessors. Thus
\(k r_k\ge2\theta(n-k)r_{k-1}\). This proves the required sign
(k=0 immediate), including zero or unit probabilities without division.

**Sharpness.** In each physical bin use the corresponding cap-attaining
mechanism on an outer subset of uniform mass \(\theta\), perfect elsewhere.
Every tape on the subset attains the cap; all other rows give zero. This
is feasible since \(\theta<s\). The null holds at equality and the count
is exactly binomial. The argument uses the broader fault class for the
two nonstatic rows of the table. For U-only the same static outer witness
attains V. Thus a rule that must certify *all* exact panels with at most
k+1 positive rows cannot be level .05 at the displayed k. Other tests may
certify particular such panels. Failure to certify is not evidence the
physical effect is below threshold.

**All-clean selection.** With a single frozen panel the sharp unconditional
false-pass probability for requiring every raw comparator correct (or no
positive penalty) is \(A_0=(1-\theta)^{2048}\), about
\(8.00331\,10^{-27}\) static, \(6.65361\,10^{-18}\) dynamic. Without
requiring all-clean, use \(A_{46}=.04275567\ldots\) static or
\(A_{28}=.03743309\ldots\) dynamic. These are *not* posterior or
selection-conditional error rates. Conditional on retaining only clean
panels, this standalone rule passes with probability **one** at the same
null. Searching r independent panels and keeping any pass costs
\(1-(1-A_k)^r\) at the sharp witness. Repeating to success, deleting bad
rows or choosing the best model after inspection is invalid.

**Magnitude-sensitive deterministic version.** Fix one k before data.
Set \(Y_i=\max(0,J_i)/\Lambda\), and compute the conditional probability
\(\Phi_k\) that independent virtual Bernoulli draws of probabilities
\(Y_i\) have at most k successes. This is a polynomial, not another
acquisition. Marginally these draws are independent within the design,
with bin means averaging at least \(\theta\) under the null. Therefore
\(E\Phi_k\le A_k\). Certify if \(\Phi_k>20 A_k\); Markov gives
level ≤.05, **not** an exact size equality for this version. It contains
the entire sign-count pass region since then \(\Phi_k=1\). With only
F3 raw defects and all other cells clean, the static test at k=46 has
threshold .85511341; 130 such rows give .85524329 (certify), 131 give
.84069913 (inconclusive). This is not a license to waive any other gate.
`audit.py` implements the bounded-count polynomial by exact convolution.

## 4. What the panel cannot buy; a different design

* **Fixed grid.** For any finite deterministic grid, place the static
  outer witness on a subset of mass \(\theta\) disjoint from every grid
  point. All calibration transcripts, including truth and tapes, have
  exactly the clean law, yet the population is at the null. Any .05-level
  rule under this class therefore clears the perfect sensor with probability
  at most .05. Even arbitrarily many repeats at those points do not help.
  More generally an unobserved support set with integrated cap at least
  \(\Delta\) suffices. Randomized coverage or a justified restriction on
  between-point behavior is indispensable. For an independent iid draw
  from the mixed target, 103 clean positions are necessary and sufficient
  for a uniform static test required to certify every all-clean trace
  (156 dynamic); this follows from \((1-\theta)^m\le .05\). The lower
  witness can avoid any finite prior grid. These minima concern this one
  testing obligation, **not** the locked run counts.
* **Unequal bin coverage.** The 2,048 denominator alone is not enough.
  With 2,047:1 positions but 1:1 target mass take
  \((\pi_0,\pi_1)=(0,2\theta)\) in the static severe construction.
  The all-clean null probability is .94217094, and with no sample from
  the second bin it is one. A common latent across the entire panel can
  break independence even at 1,024:1,024: with probability \(\theta/s\)
  corrupt all outer positions severely, otherwise none. The marginal
  null holds; the all-clean chance is at least .95502184. This is **not**
  an independent-unit null. One uncontrolled batch is not 2,048 trials.
* **New prospective minimax design, not the locked protocol.** Keep the
  same sample size. At each bin let \(\mu\) be the uniform target and
  \(\bar\Lambda=\int\Lambda(t)\,d\mu\). For calibration only, draw from
  \(d\nu^*=\Lambda(t)\,d\mu/\bar\Lambda\) and score
  \(J^*=\bar\Lambda J_s/\Lambda(t)\). This targets the original mean,
  provided placement changes no conditional response law. The outer
  probability becomes .70195902 instead of 9/14. Use the test above with
  global cap \(\bar\Lambda\), giving k=51, not 46. No held-out change.
* **Why minimax?** For the fresh-per-unit stochastic table class, at every
  x independently use its severe table with probability
  \(\theta^*=\Delta/\bar\Lambda\), clean otherwise. This is a null,
  giving iid signs at rate \(\theta^*\) even under adaptive placement
  of a fixed number of positions before each new hidden draw. No design
  that must accept all panels up to k positives improves on the binomial
  worst case. This adversary does **not** use a global latent. For
  deterministic fixed surfaces and independent iid placement within each
  bin, the same minimax result holds: use the CDF of \(\nu^*\) to map x
  onto a circle. Each arc of length \(\theta^*\) has integrated target
  cap \(\Delta\). For **any** proposed placement law, averaging its
  probability of hitting this arc over uniform rotations gives
  \(\theta^*\). Pick a rotation with hit probability at most that, separately
  in each bin. Make exactly the corresponding deterministic locations
  severe. The count lower tail is then at least the displayed binomial
  lower tail, with equality under \(\nu^*\). This second proof does not
  claim a deterministic adversary defeats every adaptive strategy.

### Companion arithmetic, not new observations

For the independent scoring lane's reported synthetic counts, the
post-dither excess from m raw inversions on a previously clean stage,
of which j overlap its sealed flip, is exactly \(m-2j\). A common
F3/W3 defect on 4,045 of the second 8,192 positions, 1,178 overlaps,
costs **each** arm \(1689N/16384=0.13627542\ldots\) bit but zero paired
score even row by row. A local F3-only defect with 2,487 inversions and
715 overlaps instead costs \(1057N/16384=0.08528308\ldots\) bit in the
paired score. These are arithmetic checks of supplied counts, not a new
ingestion or an independent cohort. The actual realized signed error
contribution need not equal minus the raw U on a particular panel.

## 5. Operational limits and reproducibility

* A trusted covering interval, wholly in one old bin, may replace exact
  truth: upper-bound J jointly over the possible common truth cells
  (including outer strip and every commanded threshold). Round upper
  penalty signs outward; count unresolved signs adverse. For the severity
  version use upper-clipped probabilities and a lower bound on the CDF.
  Overly wide intervals reduce power. Unknown old bin, missing pairing,
  invalid tape law or breach of acquisition rules blocks the diagnostic.
  The sharp probabilities refer to exact truth; conservative envelopes
  retain upper bounds only. A probabilistic coverage guarantee needs its
  own failure budget. An observed 0.005 discordance rate is not such a
  guarantee. If at most h signs are provably wrong on a fixed panel,
  add h to the observed adverse count, capped at the denominator.
* Neither future transport nor uniformity is inferred from a good score.
  If only \(s\le s_{\max}\) is guaranteed, for the uniform-design test
  replace the margin by \(\Delta-CcP(s_{\max}-9/14)\) and recompute the
  cutoffs. A positive known upper bound on score deterioration in transfer
  must likewise be subtracted; no useful certificate follows here if the
  residual margin is nonpositive. A clean calibration law and an unobserved
  later F3-only defect on fraction .09193430 already straddle the boundary.
  A synchronized common drift can instead leave the contrast unchanged.
  No calibration-only statistic guarantees stationarity.
* Preserve all original crossover, truth, calibration, chronology, no-retune
  and provenance guards. The separate 16,384 held-out independent episodes,
  four 99.5% branch intervals, one-sided 95% conservative paired
  empirical-Bernstein lower bound, and 4,096 independent XOR controls
  remain separate. This is neither a simultaneous familywise claim for
  all endpoints nor evidence those gates passed. The count criterion
  must be preregistered separately before acquisition. The severity
  function consumes already-audited penalty histograms; it is not a
  raw-ledger validator.

Run from this folder, Python 3.12 standard library, no network:

~~~sh
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -B audit.py | diff -u audit.txt -
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
python3 -B verify.py | diff -u kernel.txt -
~~~

* `audit.py` bounds logs by a rational atanh series with a positive
  geometric remainder. It rounds each endpoint outward, evaluates
  binomial tails by integer recurrence using success-probability brackets,
  verifies both cutoff neighbors, and runs exact synthetic checks.
  The rounded values above are for reading only; see `audit.txt`.
* `Calibration.lean`: 34 named results. `verify.py` checks Linux release
  binary digests, compiles the single source with trust 0 in a fresh
  directory, audits the axiom lists and runs both `leanchecker` and
  `leanchecker --fresh`. No Mathlib required. `Cal` proves scaled integer
  dither identities, bias, caps, attaining rows and the sign majorant.
  `Tail.worst_tail` proves the balanced-bin lower-tail inequality for
  arbitrary n and k satisfying the stated condition, with integer
  numerators and common denominator. Rational-to-real extension is by
  polynomial continuity: use rational \(\theta\) from below (at equality
  of the cutoff condition use the rational boundary \(k/[2(n-k)]\)),
  approximating the bin rates from above. For n=0 the statement is trivial; the applications have strict
  slack. These are not Lean proofs of the physical assumptions, real logs,
  probability model, stochastic coupling, transport, confidence or
  minimax design. Those arguments are written; numerical brackets and
  enumerations are CPU checks; `kernel.txt` records the formal replay.
