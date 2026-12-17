# Q8: five labels spent adaptively beat the best fixed quota, but certification often abstains

**Result.** In a declared finite audit for the disputed one-read task,
five independently referenced labels can give minimax route success
\(287/512\), while the best fixed allocation of those same five labels
gives \(559/1024\). The gain is \(15/1024\), not larger throughput.
If instead every issued route must meet a predeclared 35% posterior
route-error cap, the **maximum coverage** at five labels is only
\(323/2048\); the retained routes have error \(225/646\) in this
model. This compares actual allocations, not confidence intervals
from an asymptotic concentration formula.

## Declared physical and audit model

Use the independent truth and disputed-prefix model of
[b293898](https://github.com/20171806011/EM-FloatFormer/commit/b293898).
On \(A=a,B=-a\), the baseline has signed preference \(\delta a\),
\(\delta=1/16\), and the pending candidates are C and D, with live
budget exactly one new candidate read. Calibration uses separate
coherent, stable matched parents and an audit can either label a
paired agreement or a paired disagreement row. Its one scored bit
is \(Z=YC\), using genuinely independent truth \(Y\) bound to that
parent and epoch (e.g. independently keyed TX sign), not the other
correlated report. The paired windows and truth instruments are
calibration resources, **not** supplied to the live one-read chooser.

Restrict to four stable calibration laws, with known equal absolute
moment magnitudes \(m\) and unknown signs \(\sigma_+,\sigma_-\in\{\pm1\}\):
\[
 q_{\rm agree}=m\sigma_+,\qquad q_{\rm disagree}=m\sigma_- .
\]
Use \(m=1/4\) for exact finite numbers below. The general five-label
comparison also applies to \(\delta<m<3/8\) in the stated family.
The earlier model's candidate reliabilities are
\(e_C=(q_{\rm agree}+q_{\rm disagree})/2\),
\(e_D=(q_{\rm agree}-q_{\rm disagree})/2\).
Exactly one candidate has \(|e|=m>\delta\) while the other has zero:
equal signs select C, opposite signs select D, and the useful
candidate's correct interpretation has polarity \(\sigma_+\).
These four worlds are feasible with all cells positive in the
previous exact cube model: take \(r=1/8,s_A=3/32,s_B=1/32,h=j=0\)
and \(u=r-e_C,v=r-e_D\). On either disputed prefix the conditional
mean has absolute value at most \(\delta+m<1\); on old agreement
it is at most \(s_A+s_B+4r+m=5/8+m<1\).

The audit can select which branch to label, but only before seeing
that label. Within each branch its eligible opportunities are distinct
independently calibrated parents from the same law; repeated scores
or copies of one burst cannot be treated as independent. The
allocation process sees only branch membership and, on paying for a
label, the **signed checksum** \(Z\); it does not peek at other
truth/phase covariates for selection. Thus for the two branches its
paid bits are conditionally independent with
\(\Pr(Z=1\mid\sigma)= (1+m\sigma)/2\).
This is a fixed four-world benchmark with calibrated magnitudes,
not a statement for an arbitrary finite population sampled without
replacement, correlated audit errors, or unknown magnitude range.
Costs are one sealed truth label per chosen eligible row; the
five-label design is feasible with at least three unused opportunities
on **each** branch. Raw opportunity availability is discussed below.

## Route minimax and where the fifth label is worth using

The loss in this comparison is choosing the **wrong window**.
For the equally weighted four sign worlds the posterior stays a
product under adaptive sampling: each likelihood factor concerns
only its chosen branch, and the allowed branch choices depend on
the already revealed transcript but not otherwise on the hidden
signs. For a branch with absolute sign-balance \(j\), let
\[
 p=(1+m)/2,\qquad
 a_j=\frac{p^j-(1-p)^j}{p^j+(1-p)^j}.
\]
Its posterior reliability is \(a_j\). The exact posterior error for
choosing the more likely route is \((1-a_i a_j)/2\) for balances \(i,j\).
The next audit bit matches the current leading sign in its branch
with probability \((1+m a_j)/2\), producing balance \(j+1\);
otherwise it produces \(|j-1|\) (either output gives balance 1 from
zero). Use a fair action on posterior ties. These formulas give a
finite Bellman recursion: use leaf reward \(a_i a_j\) and maximize
expected reward over the branch choices at each remaining label.
Uniform sign-world Bayes risk lower bounds the worst-world risk.
Conversely a policy that chooses on the absolute balances, then
takes the signed product with fair ties, has exactly the same success
in every true sign world, by independent sign flips of the reports
and of the route label. This turns its Bayes optimum into the
**minimax** optimum; a policy with arbitrary state-dependent choices
or randomization cannot improve the bound.

A simple optimal rule at five labels is:

1. Take two agreeing-stratum labels and one disagreement-stratum label.
2. If the first two labels **within the agreement stratum** agree in
   sign, take both remaining labels in the other stratum.
3. If those two audit signs tie, spend one further label on each
   stratum instead.

The inner agreement in step 2 is agreement of the *audit bits*, not
the branch definition \(C=D\). This rule always takes five labels,
and never needs more than three eligible rows in either stratum.
The branch names can be swapped.

Here is an analytic verification of the optimum. Put
\(s=(1+m^2)/2\), the two-label unanimity probability in one stratum;
\(t=a_2=m/s\); and \(b=m(2-s)\), the **ex ante** three-label majority
reliability. The latter equals \((3m-m^3)/2\), not the unanimous
three-label posterior \(a_3\). Whenever its balance is already positive,
the expected absolute reliability after one additional audit in that
stratum is unchanged (the posterior mean martingale cannot change
sign in one step, only hit zero). At zero balance one audit gives
reliability \(m\). Write \(V_k(i,j)\) for the optimal expected leaf
product with \(k\) more labels. The one-step rule just given implies
\[
 V_2(1,0)=m^2,\qquad V_2(3,0)=m a_3,\qquad
 V_2(2,1)=t b .
\]
For the last identity, updating the first balance gives \(tm\);
updating the second gives \(s t^2+(1-s)tm=tb\), which is larger.
Then \(V_3(0,0)=m^2\), \(V_3(2,0)=tb\), and
\(V_3(1,1)=s t b+(1-s)m^2\).
At \(V_3(2,0)\), spending one on the zero balance attains \(tb\);
spending it on the nonzero balance only gives \(tm\) by the preceding
two-step cases. From \(V_4(1,0)\) either opening branch yields the
same optimal value, using these \(V_3\) entries. Thus the initial
\(V_5(0,0)=mb+(1-s)m^2\), which the listed rule attains.

With a fixed quota at budget five, positive splits are \(1+4\) or
\(2+3\) and their reflections; fair tie handling gives the same
unconditional forecasting reliability for two labels as one and
for four as three. Each split has product \(mb\). Allocating only
to one branch leaves the other sign fair and cannot beat \(1/2\),
regardless of the number of disagreement labels. The exact five-label
success gain from adaptation is therefore \(m^2(1-m^2)/4\).
At \(m=1/4\), these give adaptive \(287/512\) and fixed \(559/1024\).
This example does not claim that five labels are enough for a
high-confidence receiver release.

## When to abstain: exact route coverage, not sign-inversion assurance

For a conservative certificate, predeclare a **per-history posterior**
route-error cap \(7/20=0.35\): issue a recommendation only when
\(a_i a_j\ge3/10\). This is not the looser problem of constraining
mean error while mixing in uncertified histories. At \(m=1/4\) and
five labels, a certificate is possible **only** for a \(2+3\) allocation
with unanimous paid signs *within both* strata. Indeed the largest
product at fixed stratum counts comes from all equal signs; direct
comparison gives \(a_2 a_3=98/323>0.30\), while \(a_1a_4<0.30\)
and every non-unanimous or earlier history falls below. Consequently
the smallest posterior route error obtainable is
\(225/646\); below that threshold no five-label design issues a route.

This also proves the **optimal coverage over adaptive allocations**.
Use an auxiliary history law that picks the first paid sign in each
stratum uniformly, and forces later signs in that same stratum to
agree with it. Every qualifying history has \(2+3\) or \(3+2\) labels,
all unanimous. Its likelihood under the actual equal-prior mixture,
relative to the forced law, is
\[
 [p^2+(1-p)^2][p^3+(1-p)^3]
     =(17/32)(19/64)=323/2048 .
\]
The factors telescope along within-stratum subsequent draws; selecting
their order from earlier data does not change the ratio, even with a
shared independent policy coin. Summing only qualifying histories
bounds coverage by that number. A fixed \(2+3\) allocation with
unanimous-only release attains it. By independent sign symmetry its
coverage and conditional error \(225/646\) on issued routes hold
under each fixed sign world. This is neither a probability guarantee
at every possible true world for a *particular* output history nor
evidence that a model interpreted the physical read correctly.

**Route correctness is not correctness of polarity or of the final
answer.** To invert the report in the right direction also requires
correct \(\sigma_+\). Joint correctness of both instructions
(route and polarity) at balances \(i,j\) is
\((1+a_i)(1+a_j)/4\) for their corresponding MAP signs, not
\((1+a_i a_j)/2\). In the best five-label history here, the joint
posterior error is about 39.5%, so the 35% *route* gate does
not certify route-plus-inversion at 35%. Even a perfectly selected
and interpreted live window succeeds on the noisy response with
probability \((1+m)/2\), not certainty; the matching old answer
without an informative read succeeds at \((1+\delta)/2\).

## Opportunities, prior work and reproducibility

Five labels are not five necessarily sufficient raw captures. In the
synthetic source, independently gathered **eligible disputed parents**
are equally likely in the two candidate-agreement strata before
labeling. If \(N\) such unlabeled opportunities can be sorted by
branch, the probability of having at least three in each is exactly
\[
    2^{-N}\sum_{k=3}^{N-3}\binom Nk .
\]
For example \(N=12\) gives \(1969/2048>95\%\), while 11 does not.
This is an availability calculation *before* truth costs, not a
confidence bound from the five labels. Starting from unfiltered
parents makes the pool larger still; fewer or non-independent
eligible opportunities need an inventory-aware design. In the fixed
finite replay, only one agreeing-stratum opportunity makes the
five-label posterior gate unable to issue any route.

[M7 finite calibration library](https://github.com/20171806011/EM-FloatFormer/blob/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math/README.md)
studies fixed policy benefits, transport and paired scoring.
[Q20 evidence elicitation](https://github.com/20171806011/EM-FloatFormer/commit/9a81ca9)
separates a scored randomized probe audit from the business decision;
the [Q15 paired truth audit](https://github.com/20171806011/EM-FloatFormer/commit/8c39ad6)
concerns deterministic certification with exact grouped truth.
Here branch choice can respond to **previously sealed independent
labels**, both moments are necessary for calibrated routing, and an
exact finite budget separates adaptive and fixed schedules as well as
certified from merely forced answers. No new field study is claimed.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true FiniteAudit.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks eight pieces: the exact integer unnormalized
finite-horizon dynamic optimum, all fixed five-label allocations,
the exact optimal certificate coverage and zero early coverage, plus
mass/rational conversion identities. It does not formalize the
physical matched-label model or the posterior/minimax equivalence:
those proofs are written above. The independent Python replay uses
normalized rational posterior transitions and validates both explicit
policies in all four true sign worlds. No actual labels, recordings,
deployed score, sealed file or host run were used.
