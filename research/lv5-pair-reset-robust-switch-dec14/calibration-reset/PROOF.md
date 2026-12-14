# Identification by a randomized reset

## 1. Which claim is being tested?

This is a falsifiable design for a scalar in a specified class of noise
mechanisms. It does not measure a sensor. Use two commands whose correct
bits are known to the experimenter. Code the response to each as
$D$ (dropout), $C$ (correct), or $I$ (inverted) **relative to its own
truth**. A valid $D$ is an observed fault, not a missing log. The
ordered labels are important. With display probability $s=1-e$ and
conditional inversion probability $p$, set

$$
\pi=(1-s,s(1-p),sp),\quad
J_\pi=\operatorname{diag}(\pi),\quad
M_\pi(l)=(1-l)\pi\pi^\top+lJ_\pi .
$$

$M_\pi(l)$ is the pair law for reuse of the **whole** first draw with
probability $l$, otherwise redrawing independently. The match probability
exceeds $l$ even for completely fresh faults. In the
[parent decision problem, §4](https://github.com/20171806011/EM-FloatFormer/blob/d00a2cbae62db103e20afcd52835f290eaeba5bd/research/lv5-shared-noise-audit-dec14/controller/PROOF.md)
the baseline is fully fresh versus this competing law, not a test of which
mode holds on the current episode. The hard and expected caps both equal
two at full budget. The feedback switch for strict value of a pilot is

$$
\theta=\frac{d}{1+d},\quad d=s(1-2p)=\pi_C-\pi_I.
$$

With $s=3/4,p=1/8$ this gives $\pi=(8,21,3)/32$ and $\theta=9/25$.
The fixed-command switch $21/37$ is a different endpoint. We test
$l$ against the **nominal** threshold $\theta$; we do not infer the
old minimax theorem for a different mixture of deployment laws.

## 2. What can a complete unreset pair table tell us?

**Theorem A (sharp identified set).** Suppose one pair per hidden
session is observed with no covariates revealing its difficulty, no
reset intervention and no repeated independent replication within
the same session. The population law is *exactly* $M_\pi(L)$ for
$0\le L\le1$. In session $i$ the two calls have conditional law
$M_{P_i}(l)$, with common $0\le l\le1$, and
$P_i=(1-S_i,S_i(1-T_i),S_iT_i)$ for $0<S_i<1$, $0<T_i<1/2$.
Session types may have any distribution. Assume also $0<s<1$,
$0<p<1/2$ for the pooled parameters. For $l<1$ feasibility is equivalent to

$$
l\le L,\qquad L-l < (1-l)\theta . \tag{1}
$$

For $l=1$ feasibility is equivalent to $L=1$.
At most four hidden session types suffice for any feasible point.

*Necessity.* Marginalizing the table gives $\mathbb E P_i=\pi$.
For $l<1$ put $r=(L-l)/(1-l)$. Then

$$
R:=\mathbb E[P_iP_i^\top]=(1-r)\pi\pi^\top+rJ_\pi .
$$

The variance of the dropout probability is $r(1-s)s$, so $r\ge0$.
Every session has strictly more correct than inverted mass and strictly
positive inverted mass. Hence

$$
0<\mathbb E[P_{i,I}(P_{i,C}-P_{i,I})]
  =\pi_I[(1-r)(\pi_C-\pi_I)-r] .
$$

This is precisely $r<\theta$. For $l=1$ there is no off-diagonal mass.

*Sufficiency.* Draw independent hidden variables $S,T$ with means
$s,p$ and variances

$$
v_S=r s(1-s),\qquad
v_T=\frac{r p(1-p)}{s+(1-s)r}.
$$

The first variance is below $s(1-s)$, the second below $p(1/2-p)$
exactly when $r<\theta$. For a mean $\mu\in(0,U)$ and variance
$0\le v<\mu(U-\mu)$ take $a=(\mu+v/(U-\mu))/2$, $b=v/a$.
Use points $\mu-a,\mu+b$ with probabilities $b/(a+b),a/(a+b)$.
Both are interior, the mean is $\mu$, and the variance is $ab=v$.
Use $U=1$ and $1/2$ respectively. Thus all atoms obey the strict
sensor constraints, including in the zero-variance case.

For $P=(1-S,S(1-T),ST)$ we have $\mathbb E P=\pi$,
$\mathbb E S^2=s[s+(1-s)r]$ and
$\mathbb E[S^2 T^2]=(1-r)(sp)^2+rsp$. Also
$\mathbb E[(1-S)ST]=(1-r)(1-s)sp$, and the dropout square has
the required value by construction. Symmetry and the row sums now
fix all nine entries of $R$. Inserting $l$ recovers $L=l+(1-l)r$.

**Consequences.** The sharp ceiling on spurious radial dependence
from better-than-random sessions alone is the very same $\theta$
that governs the pilot's strict usefulness in the homogeneous game.
At $L=\theta$ this excludes a perfectly fresh mechanism, but $l$ may
be arbitrarily small. In general, $L\le\theta$ rules out $l>\theta$;
$\theta<L<2\theta-\theta^2$ admits both strict sides; and
$L\ge2\theta-\theta^2$ forces the positive side. The closed last
endpoint relies on strict interior session laws. This is a statement
about a **population table in the stipulated family**, not a plug-in
test of an empirical agreement estimate.

At the nominal point, $L=1/2$ gives $7/32<l\le1/2$. Use the
interior construction with $l=1/3,r=1/4$ in one world and
$l=1/2,r=0$ in another. Both produce identical full tables, not only
identical match rates. Draw session types independently at each trial.
Any number of such unreset pairs then has identical laws. Equal-prior
forced decisions have error exactly $1/2$; a randomized guess attains
the same worst-case bound on this pair of worlds. A test controlling
each wrong declaration at $\alpha$ in these two worlds must abstain with
probability at least $1-2\alpha$ in each. This impossibility does not
cover extra session covariates, third reads, or a verified reset.

## 3. The smallest intervention used here

One experimental unit is a session of two known, paid calls. Start the
second with a concealed fresh assignment: KEEP with probability
$a=25/41$ and RESET otherwise. The reset interrupts only carry-over,
not the two-call task, delay, background or marginal sensor law. There
are **two potential second calls and one realized second call**, not two
separate specimens assumed to be comparable. The counterfactuals share
the first command, first fault and session. No matching across sessions
or exactly balanced blocks are required. The proposed marks are justified
by independent randomization, not by a comparison of unrandomized days.

Let $v_i$ be the conditional probability of a disagreement after a genuine
reset, given the past before session $i$. In the original model with
possibly different $P_i$, this is the conditional average of
$1-\sum_z P_{i,z}^2$. We allow the law of the next session to depend
on all preceding observations. At that history, a KEEP call is a
copy with probability $l$, and otherwise has the same disagreement
probability as the reset. The two informative masses are therefore

$$
k_i=\Pr(\text{KEEP and unequal})=a(1-l)v_i,\qquad
b_i=\Pr(\text{RESET and unequal})=(1-a)v_i .
$$

Only the arm of an unequal pair becomes a **mark**. If $v_i>0$,

$$
q(l):=\Pr(\text{KEEP}\mid\text{unequal})
=\frac{25(1-l)}{16+25(1-l)} .
$$

At $l=\theta$ the mark is fair. Above the threshold, fewer marks
are KEEP. No value of $v_i$ needs to be estimated. With $v_i=0$ no
mark is available and the procedure cannot learn from this session.
For common $l$, a positive aggregate reset disagreement probability
is necessary and sufficient for point identification from the two
population mismatch probabilities: $l=1-\Pr(\ne\mid K)/\Pr(\ne\mid R)$.
If the reset never disagrees, both arms always match and even the full
table carries no copy-rate information under this model. At the nominal
homogeneous prevalence the mismatch probability after reset is $255/512$.

For independent sessions, conditional on a fixed set of unequal
positions, marks are independent with common KEEP probability $q(l)$:
factor the product of their masses, extracting the disagreement rate
at each such position. For adaptive histories that conditioning
argument is **not** generally valid. A session rule might make further
mismatches much rarer after the first RESET mark. Conditioning on
completion would select for first KEEP marks. The following bound
avoids conditioning on completion.

### A finite-tree tail lemma

Orient a mark as success or failure according to the tail of interest.
At every node let $u,w$ be the respective unconditional masses; the
remaining probability is a skip. Assume $u\le p_0(u+w)$ at every
node reached, including nodes with no possible marks. For a nonnegative
nondecreasing function $f$ of success count, pay it only after $m$
marks; an abstention or timeout pays zero. Whatever finite branching,
additional history or predictable stopping the experiment permits,

$$
\mathbb E[\text{payment}]\le B_m(0),\quad
B_0(x)=f(x),\quad B_{n+1}(x)=p_0 B_n(x+1)+(1-p_0)B_n(x).
$$

Indeed, the functions $B_n$ are nondecreasing. At $n+1$ marks remaining
and $x$ successes, induction from the children gives an upper bound

$$
u B_n(x+1)+w B_n(x)+(1-u-w) B_{n+1}(x).
$$

Subtract $B_{n+1}(x)$; the result is
$[u-p_0(u+w)] [B_n(x+1)-B_n(x)]\le0$.
Mixtures preserve the bound. The recursion is exactly expectation for
$m$ independent Bernoulli marks of parameter $p_0$. It is attained
in that abstract experiment. Taking a threshold indicator gives an
exact binomial-tail **upper bound**, even under outcome-dependent delays.
Unused rows are not counted as trials. For a shortage of informative
pairs by a fixed session cap, use the same lemma with **every** session
counted, the skip event relabelled a success, and no further skips.

The pointwise versions hold if each next copy rate, conditional on the
entire preceding history and relevant session context, is on the tested
side throughout. A declaration under such a composite null rejects
the assertion that *all* rates lie on the opposite weak side. It does
not show that all rates lie on the declared side.

## 4. Exact design, including lost opportunities

Define $F(n,p,k)=\Pr[\operatorname{Bin}(n,p)\le k]$. The count thresholds
and cap are frozen **before** measurement. In particular these are not
confidence sequences to inspect repeatedly.

1. Assign one arm per session as in §3. Every valid unequal pair adds
   one mark. An equality still costs two calls. At the 865th mark
   certify **ABOVE** if at most 403 of these marks are KEEP. Stop on
   certification. Otherwise this look is exhausted.
2. If still active, at the 2,085th mark, including the initial 865,
   certify **BELOW** if at most 997 of the 2,085 are RESET. Otherwise
   abstain. Stop either way.
3. At session $N=6331$ process any scheduled look first, then abstain
   if unresolved. At most 12,662 sensor calls and 6,331 assignments;
   resetting itself may require additional physical work. These calls
   belong to a calibration study across many sessions, not an option to
   spend thousands of calls on one operational two-read question.

If $l\le\theta$, each mark favors RESET with probability at most $1/2$.
The lemma with success RESET bounds a false ABOVE by
$F(865,1/2,403)<0.024271$. Similarly if $l\ge\theta$ the chance
of a false BELOW is at most $F(2085,1/2,997)<0.024349$.
The union bound at equality is less than $0.048619$; no independence
between looks is assumed. These probabilities bound false declarations
in one predeclared study, not the conditional error among certificates.

**Power including the cap.** This part requires valid records throughout
and $v_i\ge2/5$ before each session, conditional on earlier sessions.
It suffices to have this bound until the design stops. It is **not**
a required lower bound after conditioning on the first fault itself.
For analysis only, extend a stopped trajectory by arbitrary valid
sessions obeying the same bounds. At $l\ge1/2$ the probability of
an informative pair is at least $32/205$ even when every KEEP copies.
Conditional KEEP mass among informative pairs is at most $25/57$.
Failure to declare ABOVE is bounded by mark shortage plus completion
with too many KEEP marks. Hence

$$
\Pr(\text{ABOVE})\ge
F(865,25/57,403)-F(6331,32/205,864)>0.950539 .
$$

For $l\le1/4$ the informative rate is at least $139/410$ and conditional
RESET mass at most $64/139$. A declaration of BELOW can also be prevented
by early false certification at the first look, so

$$
\begin{aligned}
\Pr(\text{BELOW})\ \ge\ &
F(2085,64/139,997)\\
&-F(6331,139/410,2084)-F(865,75/139,403)>0.900198 .
\end{aligned}
$$

The second subtracted term is less than $0.000008366$. All bounds
follow by orienting success toward the relevant upper tail in the lemma.
No argument conditions on the deadlines being met. If diversity can
be arbitrarily small, even strictly interior sessions may make a finite
study almost surely uninformative; there is then no uniform two-sided
power guarantee.

For these two look sizes the least per-direction caps ensuring
at least 95% **mark availability** at the respective rate floors are
5,829 and 6,331. The CPU replay compares the shortage tails at both
neighboring integers. These bounds are sharp for availability alone:
independent sessions with $v=2/5$ exist (take $s=3/4$ and the smaller
root of $p(1-p)=1/45$), and equality in the rate floors occurs at
$l=1$ and $1/4$ respectively. A single common 2,085-mark requirement
would waste trials when KEEP nearly always copies. No claim of
globally minimal physical sample size is made.

## 5. How close to the switch can a mark test resolve?

Fix the arm probability, retain only the first $m$ informative marks,
and consider a **single** one-sided test with level $1/40$.
This comparison is in the uncensored independent mark experiment;
it does not optimize a physical fixture or a test using full tables.
Count the *adverse* arm: KEEP when testing above and RESET when testing
below. If its probability is $p'<1/2$, the likelihood ratio against
the fair coin for a sequence with $j$ adverse marks is
$(2p')^j[2(1-p')]^{m-j}$, nonincreasing in $j$. Under fairness every
sequence has equal mass. Moving any rejection probability from a
higher count to an available lower count cannot reduce power. Thus,
writing $c$ for the largest count with $F(m,1/2,c)\le1/40$, reject
for $j\le c$ and optionally at $j=c+1$ with probability

$$
\gamma=\frac{2^m/40-\sum_{j=0}^c {m\choose j}}{{m\choose c+1}}.
$$

This randomized rule maximizes power against *every* such alternative,
also for tests retaining the order of the marks. At $p'=0$ the same
rule remains optimal. Monotonicity gives validity on the whole null.
The best randomized power is nondecreasing in $m$ since extra marks can
be ignored. Binary search with exact comparisons therefore proves
the neighboring-integer lower bounds. The deterministic count cutoff
need not have monotone power in $m$; start at the randomized lower
bound and check **each** integer up to success.

| Direction | Target $l$ | Smallest $m$ at 95% power, randomized | Smallest $m$, deterministic count cutoff | Cutoff |
|---|---:|---:|---:|---:|
| ABOVE | $1/2$ | 858 | 865 | 403 |
| BELOW | $1/4$ | 2,071 | 2,085 | 997 |

The deterministic result concerns count cutoffs, not arbitrary uses
of order to simulate a boundary coin. No boundary coin is used in
the proposed study. Inverting the exact tests at these **deterministic
look sizes** gives the following brackets for the smallest distance
from $\theta$ at which 95% mark-only power is attained. The comparison
to the best randomized test uses the same number of marks.

| Direction | Deterministic distance | Best randomized distance |
|---|---|---|
| ABOVE, 865 | $[0.139818,0.139819]$ | $[0.139426,0.139427]$ |
| BELOW, 2,085 | $[0.109935,0.109936]$ | $[0.109585,0.109586]$ |

These are not confidence intervals on measured data. They locate the
inverse power curve on a rational grid of spacing $10^{-6}$.
The replay reports brackets for $l$ itself; subtract $9/25$ in the
appropriate direction. The power curves are continuous, so no bounded
fixed-size test can uniformly distinguish alternatives arbitrarily
near equality with high probability and small type-I error.

**Comparison.** For the independent mark experiment, a generic
[Hoeffding (1963)](https://www.tandfonline.com/doi/full/10.1080/01621459.1963.10500830)
one-sided exponential bound gives sufficient mark counts 1,769
and 4,259 by choosing a single empirical-proportion cutoff. Indeed
the log moment generating function of a centered Bernoulli has
value and derivative zero at the origin and second derivative at most
$1/4$ (a tilted Bernoulli variance). Exponential Markov and optimization
give $\exp(-2mt^2)$ for either tail. Separate the cutoff from
$1/2$ by $\sqrt{\log(40)/(2m)}$ and from $p'$ by at least
$\sqrt{\log(20)/(2m)}$. This suffices when

$$
2m(1/2-p')^2\ge(\sqrt{\log 40}+\sqrt{\log 20})^2 .
$$

The comparison is to this sufficient inequality, not to optimized
concentration methods. The CPU replay brackets each logarithm by
$2\sum_{j=0}^{255} z^{2j+1}/(2j+1)$ with $z=(x-1)/(x+1)$ and an
upper remainder $2z^{513}/(513(1-z^2))$, then squares after a sign
check. The paper is not used to assert the adaptive-tree lemma.

## 6. What the reset must actually do

The following conditions are **assumptions to validate** on a new
fixture. Neither aggregate pass rates nor the exact replay validate them.

1. **Known, matched truths.** Both commanded truths and timing must be
   fixed independently of hidden faults. Decode a full ternary symbol
   at each read. A missing command, unstable truth, lost session,
   unobserved outcome or duplicate is not a dropout and must not be
   filtered into a favorable denominator. Freeze an ordered session
   register and the fault decoder; invalidate on breaks.
2. **Intervention.** After the first call use an independent, concealed
   assignment of the stipulated probability (for example an unbiased
   integer in 1 through 41, KEEP on 1 through 25). The noncopy part of
   KEEP and the RESET redraw must have the same conditional distribution.
   The fixture must interrupt the persistent fault source without
   changing background conditions. Validate that reset neither selects
   easy sessions nor changes timing, temperature, operating point,
   command or readout. A genuine independent draw is an intervention
   assumption, not something randomized assignment alone ensures.
3. **Mechanism.** The shared component copies the entire first symbol,
   independently of which one occurred. A common $l$ is required to
   call the estimate a common copy rate. Under this model the arm tables
   must have common margins and $K=(1-l)R+lJ_\pi$. Every positive
   off-diagonal entry must contract by the same factor, and zeroes stay
   zero. Record both complete tables and relevant preset strata, not
   merely agreement. A prespecified separate model check can veto
   interpretation; do not treat finite table equality as an exact
   empirical criterion or claim the power guarantees survive such a veto.
4. **Transport.** Before using the earlier controller conclusion, verify
   separately that deployment has the nominal marginal, truly fresh
   competitor, copy mechanism invariant across data/reference command
   orders and truth values, and the same budgets and knowledge. Hidden
   session mixtures may invalidate these. A measurement of $l$ alone
   does not demonstrate a useful pilot or determine a real-world
   optimum. There are no observed validation results in this package.

### Three ways a superficially convincing study can fail

**Residual copying after RESET.** If RESET itself copies with
probability $\rho<1$ and otherwise draws independently, the disagreement
ratio identifies $l_{\rm eff}=(l-\rho)/(1-\rho)$, not $l$.
For known $0\le\rho\le\rho_{\max}<1$ and a constant residual,
$l_{\rm eff}\le l\le l_{\rm eff}+(1-l_{\rm eff})\rho_{\max}$,
intersected with $[0,1]$. The upper-side claim is conservative;
a below-threshold claim requires a stricter effective cutoff
$(\theta-\rho_{\max})/(1-\rho_{\max})$ and revised test.
If reset also changes prevalence, even the sign can reverse.

This is not just a limitation of the mismatch statistic. For the nominal
law, let $r$ denote the hidden radial heterogeneity from §2. A copying
rate $c$ induces apparent rate $c+(1-c)r$. The following *full* pair
tables are indistinguishable between worlds, even after randomization:

| World | $r$ | True KEEP $l$ | True RESET $\rho$ | Apparent KEEP | Apparent RESET |
|---|---:|---:|---:|---:|---:|
| A | $1/10$ | $1/3$ | 0 | $2/5$ | $1/10$ |
| B | 0 | $2/5$ | $1/10$ | $2/5$ | $1/10$ |

**Heterogeneous copy probability.** With independently sampled sessions,
a genuine reset, and varying matched $(v_i,l_i)$, the ratio identifies
$\mathbb E[v_i l_i]/\mathbb E[v_i]$, not generally $\mathbb E l_i$.
If the joint distribution is identical across independent sessions,
the same exact mark test targets that weighted parameter. In
nonstationary adaptive settings one cannot silently substitute a pooled
mean for the pointwise assumptions of §3.

For an exact witness, mix equal hidden groups with common pooled margin
$\pi$ and radial parameters 0 and $1/9$ respectively, realized by §2.
The reset table is identical across the following three models. The
KEEP table is also identical because it depends on the rates only
through $l_0+(8/9)l_1$. Both full arm tables are therefore uninformative
about which *mean* is on the correct side.

| $l_0$ | $l_1$ | Ordinary mean | Diversity-weighted rate |
|---:|---:|---:|---:|
| $7/12$ | $1/8$ | $17/48$ | $25/68$ |
| $1/36$ | $3/4$ | $7/18$ | $25/68$ |
| $25/68$ | $25/68$ | $25/68$ | $25/68$ |

**Agreement is not a structural model check.** Begin with the nominal
$K=M_\pi(1/2)$ and $R=M_\pi(0)$. Add $1/256$ to the three cyclic
off-diagonal KEEP entries $(D,C),(C,I),(I,D)$ and subtract it from
their reverses. Every probability remains positive, both margins
and the total disagreement are unchanged, and the mark law is
identical. But the perturbed table is asymmetric, hence incompatible
with whole-draw copying plus independent redraw. Even agreement of
all cells with the model would identify a parameter **in the model**,
not prove that a hidden physical device literally copies faults.

## 7. What is certified?

* **Lean `Sharp.lean`.** For finite rational mixtures at the nominal
  marginal, `sharp_visible` proves both directions of (1), including
  the constructive independent two-point realizations. `endpoint_one`
  covers the remaining boundary. Other theorems include the impossibility
  witnesses and radial identities. The `Population` relation tracks
  the pooled first marginal and the full pair table.
* **Lean `Marked.lean`.** Algebra of mark masses, cancellation,
  both threshold directions, alternative and cap floors, residual
  identity, and the arbitrary finite adaptive tree inequality
  `capped_bound` plus its attainment in the abstract mark experiment
  and general integer threshold specialization `gate_bound`.
  The branch weights are hypotheses. Experimental practices are
  not verified by the kernel.
* **Exact CPU.** `exact.py` checks 756 interior-construction cases,
  405 heterogeneous mark traces across five rates, three families of
  full-table witnesses, critical counts, randomized lower bounds,
  rational inverse-power brackets, neighboring cap counts, exponential
  comparisons and synthetic stopped-stream boundary/rejection checks.
  The replay does not read any external session records.
* **Written.** The general-$s,p$ and real-probability arguments, latent
  session interpretation and extension to general distributions,
  mapping histories to the tree, the combination of the two looks,
  the ordered-likelihood optimality proof, and the physical caveats
  are given above. Binomial integers and their numerical comparisons
  are computed by CPU, not certified as large numerals by Lean. The
  exact claim is scoped to this design, not a universal inference
  algorithm, identification of causal ontology, or a new physical law.
