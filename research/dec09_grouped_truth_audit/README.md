# Parent-wise rollout with scarce independent disagreement truth

**Two distinctions.** When every selected audit really returns independent
truth, a global “all registered parents safe” decision is a conjunction
problem: it does **not** require a Bonferroni penalty for that one release
event. We give an exact optimal monotone deterministic count gate and a
sharp example where coordinating local boundary coins avoids unnecessary
power loss. In contrast, randomly requesting a truth label from a source
that selectively withholds it does not randomize the **returned** truth.
Two finite 12-row worlds have identical returned records at every ID and
opposite gains even under a factor-two response-risk-ratio bound. No
allocation or repeat scheduling of the same censored audit fixes that.

This extends the project's
[M7 randomized single-window comparison and single-panel concentration](https://github.com/20171806011/EM-FloatFormer/blob/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math/README.md)
and [single-panel selective-missingness revision](https://github.com/20171806011/EM-FloatFormer/blob/56d5030e2a5392adeb78a2abf87126ada3fb01b4/research/dec09_change_proof/README.md).
It does not rederive either single-panel minimax read-cost theorem.
The [Q8 prospective-support audit](https://github.com/20171806011/EM-FloatFormer/blob/f73a81190b5a129a46017775facb2aefe851198d/research/dec09_q8_prospective_support/README.md)
and [Q12/Q13 grouped release gate](https://github.com/20171806011/EM-FloatFormer/blob/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26/research/dec09_q12q13_release_gate/README.md)
explain why a paired archive, a source ID and an independent truth
label are different objects. Standard
[intersection-union testing](https://doi.org/10.1080/00401706.1982.10487790)
and its [confidence-set distinction](https://www.public.asu.edu/~rlberge1/papers/statsci96.pdf)
are not claimed new. The finite grouped contract, exact rule comparison,
and provenance-sensitive examples specify where this idea does and
does not transfer to rollout.

## 1. Fixed eligible frames, not an IID-source shortcut

For parent g freeze its n_g eligible records and **both** old and new
binary decisions on each record without seeing its independent truth.
Train policies and choose the parent list and metrics elsewhere.
On a parent agreement the score difference is exactly zero without
a truth label. On one of its d_g disagreements exactly one binary
decision is correct; a favorable truth sign means the new one wins.
Let K_g be the number of favorable signs among d_g. The whole-parent
finite-record gain is (2K_g−d_g)/n_g. A nonbinary case where both
distinct outputs can be wrong needs a neutral category and is not
this binary hypergeometric experiment. A parent with no disagreements
has known gain zero: whether it qualifies depends on the predeclared
target, and it needs no audit to establish this equality.

For each parent with d_g>0 choose in advance a fixed quota q_g
and draw a simple random subset **without replacement** from the
entire disagreement frame. Selected truth always returns in this
first model, from an independent source. Then favorable audit
count X_g has law Hyp(d_g,K_g,q_g), conditional on every fixed
truth label. Independently randomizing the **design** across
parents makes the joint counts independent conditional on the
frames, without assuming actual RF records were IID or that
truths within or across parents are independent draws. These are
finite-frame guarantees, not guarantees for unseen parents or a
later arbitrary source shift. It is not the M7 live design where
one must randomize between physically executing two different
measurement actions.

Choose an unsafe boundary K0_g and a safe-power margin K1_g>K0_g
before looking (for example require strictly positive gain, so
K0_g=floor(d_g/2); a non-inferiority tolerance would induce another
boundary). A false *global release* means releasing when **some**
registered parent has K_g≤K0_g. Want the probability of such a
release ≤alpha under every qualifying adverse frame. For power
compare minima when every K_g≥K1_g.

## 2. Exact grouped count gates and what alpha controls

For parent g let tau_g be the smallest threshold c such that
P_{K0_g}(X_g≥c)≤alpha; c=q_g+1 (never passes) is permitted.
Hypergeometric counts are stochastically increasing in K_g:
hold the uniform indices fixed and nest favorable ID sets. Then
**release only if every X_g≥tau_g** is level alpha for the global
union null. If the true frame has an unsafe parent, global release
implies that particular parent's local rule falsely passes. This
bound does not need independence between the parent audit designs
if their stated marginal designs still hold. It does **not** give
simultaneous individual confidence intervals, nor level-alpha
joint coverage for individually published safety calls; those
are different events and require appropriate adjustment.

More strongly, the gate is **pointwise maximal among deterministic
coordinatewise nondecreasing count gates** at the same quotas and
global alpha (not among arbitrary ID-dependent deterministic
policies). If another gate accepts a count vector, then for every
parent g it still accepts after replacing the other counts by their
maxima q_h. This top-face rule for g alone is a monotone binary
threshold. Under a feasible adverse frame K_g=K0_g and all other
parents fully positive, the other counts really equal those
maxima deterministically. The gate's validity therefore forces
every top-face threshold to be at least tau_g. So no accepted vector
can lie outside the conjunction. The admissible family here allows
all combinations of parent count states; known structural coupling
that forbids these adverse faces could change the comparison.

For stochastic monotone count gates a(x) in [0,1], the exact size
constraints are the linear inequalities
```
E_{K0_g} a(q_1,...,q_(g−1),X_g,q_(g+1),...,q_G) <= alpha, for every g.
```
They are necessary by the same adverse faces, sufficient by
monotonicity. Under independent designs the minimum safe power
is its expected acceptance at the product of the K1_g boundary
populations. Thus a finite LP (one acceptance probability per
count vector, plus order constraints) computes optimal
monotone power for the given quotas. This is an audit-gate
design problem, not a new accuracy estimator.

### Sharp scarcity example, including coins and scope

Two parents, four disagreement IDs per parent, independently
audit **one** per parent. Unsafe K≤2 (ties are not enough for
release) and safe K≥3. Set illustrative alpha=1/4, not a
recommended deployment tolerance. If the two audits are positive,
accept with one shared fair release coin; otherwise do not accept.
Then worst false-release probability is exactly 1/4 (one unsafe
parent with K=2, the other perfect), and minimum all-safe power
is (1/2)(3/4)^2=**9/32**.

If instead each parent runs its own alpha-level test with its
own independent fair tie coin on a positive audit, minimum
all-safe power is **9/64**, and actual worst false-release is
only 1/8. **The comparison uses the same allowed global alpha
and the same local alpha validity, not equal attained global
size.** The independent implementation leaves part of the
allowed global bound unused. Product gates calibrated directly
to global size can emulate the shared rule if local alpha
validity is dropped. Each individual local test still has size
1/4 when its fair coin is common across the two parents; no
randomized inference from untrusted labels is made.

For exact optimality, put x=a(−,−), y=a(+,−), z=a(−,+),
w=a(+,+). Level alpha on adverse corners gives
x≤1/4, y+w≤1/2, z+w≤1/2. All-safe boundary power is
(x+3y+3z+9w)/16. If monotone, x≤min(y,z)≤(y+z)/2, giving
upper bound 9/32, attained above. Every deterministic monotone
nonempty acceptance set would accept at (+,+) with probability
one, failing size at the boundary K=2 in one parent; hence
its best safe power is zero with these quotas.

Without the monotonicity requirement the exact optimum is
**19/64**, attained by also releasing on (−,−) with probability
1/4, while still never releasing on mixed cases. Indeed
x≤1/4 and (y+z)+2w≤1 give the matching linear upper bound;
all adverse configurations are checked by the corners of
the union of two rectangles of allowed probabilities, since
the objective is affine in each probability separately.
On the *entire* safe square p1,p2≥3/4 the policy power
(1/4)(1−p1)(1−p2)+(1/2)p1p2 is increasing in both, so
its minimum equals 19/64, not just an unverified boundary score.
It is intentionally a perverse statistical optimum if
release should be evidence-monotone, not a recommended policy.
Even an arbitrary ID-dependent randomized rule cannot improve
this minimax optimum with these quotas and unconstrained
truth placement: permute every parent's disagreement IDs
uniformly before applying it; this averages over truth
placements of the same counts, preserving or improving the
worst-case risk and power. A symmetrized randomized rule
depends only on the observed count. We did not assert this as
a deterministic symmetrization.

For context at G equal parents, one Bernoulli audit per parent,
unsafe favorable probability at most p0>0, safe at least p1>p0,
and alpha≤p0, the symmetric monotone optimum is
max(alpha,(alpha/p0)p1^G). Permute parent names to equalize
the gate under the symmetric null and alternative. Its top
two acceptance values y=a(G−1), z=a(G) obey
(1−p0)y+p0 z≤alpha. At the all-safe boundary the probability
of all positives is p1^G; all lower acceptance values are ≤y.
Setting them to y attains the resulting bound, maximized by
y=0 or by y=z=alpha. If positive evidence from every parent
is required before release, the second (data-free) option
is forbidden and the exact optimum is (alpha/p0)p1^G.
A one-audit-per-parent budget can therefore have very low
power even when it gives a formal level guarantee.

## 3. Why randomized invitations do not repair censored returns

If truth inclusion probabilities pi_i>0 are **actual design**
probabilities, known conditional on the fixed truth configuration,
inverse weighting is valid for the parent target: the audited
signed score times 1/pi_i in each disagreement has expectation
equal to that signed score. Dividing the sum by n_g estimates
the true fixed-frame gain. This expectation identity does not
give a confidence interval by itself; inclusion variance/joint
design or an exact sampling law must also be justified. In
particular an invitation probability is not the probability
that a label is actually returned.

The following sensitivity model is conditional on one parent
and its **full** disagreement frame, or on a uniformly selected
invitation in it. Let p be the true favorable fraction and
pi_plus, pi_minus the actual class-conditional return
probabilities, averaged over the corresponding truth signs.
Observed masses are
```
a = p pi_plus,    b = (1-p) pi_minus,     1-a-b = nonreturn mass.
```
Suppose the return **risk ratio** (not odds ratio) is bounded
by a known finite Gamma≥1, in the closed form
pi_plus≤Gamma pi_minus and pi_minus≤Gamma pi_plus. The
propensities lie in [0,1], may differ by sign, and when a
class is absent its hypothetical propensity may be chosen
freely subject to the ratio. Then for a+b>0 the **sharp**
identified set from these masses is
```
[a, 1-b] intersect [ a/(a+Gamma b),  Gamma a/(Gamma a+b) ].
```
For a,b>0, solve pi_plus=a/p, pi_minus=b/(1-p);
the unit upper bounds give the first interval and cross
multiplying the two risk-ratio inequalities gives the second.
Every p in the intersection comes with those legal propensities,
so the bound is attained, not just an error bar. If no finite
ratio is assumed, only [a,1-b] remains under this model.
With Gamma=1 and at least one return mass positive, p=a/(a+b)
(ignorable return conditional on the parent under the stated
restriction). Parent net gain takes the same interval under
the increasing affine transform (d_g/n_g)(2p−1).

**Zeros:** if a>0,b=0, the finite two-sided ratio forces
p=1, because pi_minus cannot vanish while pi_plus is positive.
The opposite case forces p=0. A finite sample with zero
observed negatives does not establish exact b=0. If a=b=0,
all p∈[0,1] are compatible by both propensities zero; a
separately assumed strictly positive return mechanism would
instead make exact all-zero return mass incompatible.

**Same-ID finite impossibility.** On a 12-ID disagreement
frame the same three positive and three negative IDs return
truth, and the same six IDs always withhold. One completion
has four favorable IDs (one favorable among the six hidden);
another has eight (five favorable hidden). Their p are 1/3
and 2/3; the return rate pair is (3/4,3/8) or reversed, so
Gamma=2 is honored. Both attain the sharp interval endpoints
for a=b=1/4. If all twelve rows disagree the parent gain is
−1/3 vs +1/3. Hold all other parents fixed and safe. Every
invitation returns the same value for the same ID across
worlds, so even adaptive or exhaustive invitation schedules
have identical observable laws. Any level-alpha rollout gate
has power at most alpha in that safe completion. More of the
same censored source cannot resolve this; an independent
actual return path, strong additional selection information, or
a sufficiently conservative interval certificate is needed.

## Reproduce and use

Do not pool parent labels for release, replace missing truth by
agreement, or rerank the policies after seeing the test labels.
Archive frozen decisions, denominator and disagreement IDs,
predeclared quotas and actual inclusion/response provenance,
the chosen global or local confidence claim, and an external
truth source. Report full-frame gain, coverage and failure to
obtain truth separately. Where only censored truth is possible,
test whether all parents' worst compatible gains meet the target;
if not, the deployment effect is unresolved. No independent
claim about new receiver sessions follows from the finite frame.

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true GroupAudit.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The exact Python audit enumerates small monotone hypergeometric
count gates, all two-parent rational gate values on a quarter grid,
and sharp risk-ratio feasible fractions including zero returns.
It checks same-ID completions independently of the bound formula.
Eighteen Lean statements pass the kernel for monotone top-face
reduction, AND event containment, exact size/worst-safe-power
and optimum arithmetic at the fixture, the finite risk-ratio
cross multiplication/zero-support case, and identical-ID feasible
censor worlds. The real statistical composition, hypergeometric
coupling, and response-model partial identification remain written
proofs, not stated as kernel-checked end to end. No new record,
model call, live rollout, or paid computation was run.
