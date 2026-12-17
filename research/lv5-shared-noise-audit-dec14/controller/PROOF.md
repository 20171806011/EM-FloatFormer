# A calibration read can be worth taking only after data

## 1. Experiment and resources

An arbitrary old finite history $h\in H$ is represented by **one**
deterministic name $E(h)$ in an alphabet of size $K$. A task $j$ is
then announced. It specifies a binary question $b=t_j(h)$, the
sensor parameters and the limits below. The task may be adversarial;
the history is not assumed random. A legal controller gets the name,
the announcement and its own new independent random coins. It gets
no hidden dependence flag, no pre-lock random seed, and no side record
of $h$. It must work for **every** history, task and dependence law.
All public parameters and program code are free, not a way to store
the input. One task per episode is scored.

Each acquisition is either **D**, returning a noisy version of $b$,
or **R**, returning a noisy version of a known zero pilot. Neither
failure nor calibration refunds a slot. A draw $N$ is one of

$$
\bot,\quad 0,\quad 1 \qquad\text{with probabilities}\qquad
e,\quad a(1-p),\quad ap,\qquad a=1-e,
$$

where $0<e<1$ and $0<p<1/2$. For input $z$, return $\bot$ on dropout
and $z\oplus N$ otherwise. The **same whole draw** includes dropout
and inversion. Dependence alternatives:

* **S**: reuse the entire draw on both commands, regardless of their kind.
* **F**: draw independently on each call.

A stronger imperfect-sharing version competes **F** against
$M_\lambda=\lambda S+(1-\lambda)F$ for a known $\lambda\in[0,1]$.
This chooses the coupling before the trial, independently of the
history and controller tape; it is not selected after seeing the first
receipt. In particular, each single-command marginal is identical under
all these laws, for every possible input. The conditional law **after**
a receipt need not be identical. A reference is informative about
inversion without observing the target directly. It neither reports
the dependence law nor forces the second draw to be independent.

Hard limit: zero, one or two paid calls along **every** realization.
In addition,
$$
\mathbb E[N_{\rm calls}\mid h,j,M]\le 1+\rho_j,\quad 0\le\rho_j\le1
$$
for **each** $h,j,M$ separately, averaging only over the sensor and
private tape. This is not a population, query or prior-average cap.
The first marginal is the same under all couplings, so the expected
call count for a fixed strategy and history is mode-independent.

The energy convention here is exactly unit acquisition cost (or a
common joule cost multiplied by the count). It is not a hardware power
law; no charge for retention, arithmetic or random generation is
asserted. Storage of the old name is a separate resource. Three
timings matter:

1. **Feedback:** the first receipt may choose both whether to stop and
   what to read next.
2. **Reservation:** after seeing the name and task but before observing
   data, commit to the command types. The second call can still be
   canceled after the first. Canceled calls cost nothing.
3. **Batch (parallel):** precommit actual commands and count, then see
   the receipts. Each call costs one, even if ignored. Timing means
   no informational feedback, not a physical latency claim.

Commands and terminal decisions can be randomized, independently of
the environment. Conditioning on an entire private tape gives an
ordinary deterministic causal tree. No randomization shared with the
sensor is permitted. A full-history reference observes $h$ under the
same command set, rates, budgets and task timing. It answers from $h$
with zero reads and zero error; it receives no special calibration or
mode oracle. The algorithm below need retain only the old name, task
identifier, current stage, finite flags and a ternary first receipt.
There is no claim that this working-memory implementation is minimal.

## 2. Exact two-mode achievable region

Fix one task. Write
$$
g=a(1/2-p),\qquad A=e/2+ap=1/2-g,\qquad d=ap,\qquad B=eg .
$$
A single D, guessing fairly on loss, has error $A$. Consider a name
cell containing both possible truths. For improvements $s,f\ge0$
over this baseline, require errors at most $A-s$ under S and $A-f$
under F, separately for each truth. Set
$$
x=f/g+2s,\qquad y=s/p.
$$

**Theorem 1 (useful quadrant).** On this cell the necessary and
sufficient constraints are:

| timing | constraints in addition to $x,y\ge0$ |
|---|---|
| feedback | $x\le e,\ y\le a,\ x+y\le\rho$ |
| reservation | $x/e+y/a\le1,\ x+y\le\rho$ |
| batch | $x/e+y/a\le\rho$ |

The table is for nonnegative requested improvements. It does not claim
to describe the entire region allowing arbitrary sacrifices in either
mode. The supporting inequalities proved below also apply to actual
negative gains, but need not suffice outside this quadrant.

### One controller, no mode oracle

Take D first. On loss, retry D with probability $u=x/e$; if no display
is ever obtained, use a fair guess. On a display, query R with
probability $v=y/a$. Flip the displayed bit exactly when R displays
one. No other receipt calls for correction. The feedback rule is a
single online controller for both laws and both truths.

For reservation, prechoose DD, DR or D with probabilities
$u,v,1-u-v$. Cancel the second D on an initial display and cancel R
on an initial loss. For a batch use the same lottery but pay both
calls on DD or DR; **ignore** a second D after a first display and ignore
R after a first loss. These are legal precisely under the corresponding
simplex bounds.

Per truth and independently of the unknown law the extra expected
cost is $eu+av$ in the first two protocols and $u+v$ in the batch.
Under S, the retry cannot help on a lost first draw, but the pilot
corrects all selected visible inversions. Under F a retry saves $g$
on a dropout, and a displayed pilot one, independent of the first
inversion, increases conditional error by $1-2p$. Thus
$$
s=apv=py,\qquad f=eg u-2g apv=g(x-2py).
$$
These are exact **simultaneous** gains for each truth, not values of
two separately optimized controllers.

### Why no other controller can improve this

Choose two histories of opposite truth with the same old name. Average
those two histories equally **only for the converse**. Under this test
the truth is fair. Pointwise guarantees imply the averaged guarantees,
not conversely. Let $S_0,F_0$ be the actual gains on this pair and
$c=\mathbb E[N_{\rm calls}]-1$. In this converse put
$X=F_0/g+2S_0,\ Y=S_0/p$. We prove
$$
X\le e,\quad Y\le a,\quad X+Y\le c,\qquad
aX+eY\le ae\ \text{if commands are fixed},\qquad
aX+eY\le ae\,c\ \text{for a batch}. \tag{1}
$$
The two coordinates increase weakly with either gain. It suffices to
dominate each pure tree by a point satisfying (1) with no higher cost.
Affine inequalities then survive any independent mixture.

**No first call.** A guess has pair error $1/2$ in either law. Therefore
$S_0=F_0=-g,\ X=-1-2g,\ Y=-g/p,\ c=-1$. All five inequalities hold;
in particular a mixture with skipped trials has not been omitted.

**D first, loss.** S can give no information. Under F only a second D
helps, by at most $g$. Let $u$ denote the chance of that retry on loss.

**D first, display $b'$.** Conditional on this display the chance it
is wrong is $p$ under either law by fairness of the truth. On a second
D the shared display repeats; two independent equal-quality displays
give a posterior tie on disagreement. Keeping $b'$ is therefore
simultaneously optimal for every branch of DD, including erasure.
On R lost or R zero, keeping $b'$ is optimal in both modes on events
of positive probability. Only R one presents a tradeoff. Agreeing in
advance to flip on that event, conditional on having taken R after
this display, contributes $p$ under S and $-ap(1-2p)=-2pg$ under F.
Let $v$ be the mean over the two displayed values of the probability
of choosing R and flipping if it shows one. This is the decision-tree
frequency, not the probability of actually seeing that one. Thus
$S_0\le apv,\ F_0\le egu-2gapv$, whence $X\le eu,\ Y\le av$.
The paid extra cost is at least $eu+av$. A reserved command implies
$u+v\le1$; in a batch $u+v\le c$. This proves (1) for D-first trees.

**R first.** A reference alone carries no information about the fair
truth. Conditional on the first pilot being lost, clean, flipped,
respectively, write $z,w,v$ for the chance of a D call. Put
$b_0=a(1-p)$ and $c_0=ez+b_0w+dv$. Conditional on a flipped pilot, let
$r\le v$ be the frequency of D and an inverted terminal response to
a visible D, averaged over the two possible displays. A branch **without** data is uninformative about the target.
Keeping D on a clean pilot and decoding D normally after pilot loss
weakly improves both risks. The resulting upper bounds are
$$
S_0\le d\left(r+\frac{1-v}{2}\right)-b_0\frac{1-w}{2},\qquad
F_0\le g(c_0-1)-2gdr.
$$
For example, a D after pilot one has conditional shared gain over
a fair guess $r-v/2$; it is never erased under S on this branch. In
F it is independent of the pilot, with loss of $2gr$ from inversion.
Substitution cancels $r$:
$$
X\le e(z-1)+2b_0(w-1)\le0,\qquad
Y\le a(1+v)/2\le a.
$$
Also $X+Y\le c_0-e-g(1-v)-b_0(1-w)\le c_0\le c$.
This proves the reservation bound as well. In a batch with two actual
calls $c=1$; if the second call is absent no datum is observed and both
gains are $-g$. Thus even a pilot-first controller with optional stopping
cannot improve the frontier.

**Conclusion.** For pointwise targets $s,f$ the pair gains are at
least $s,f$. Insert $x\le X,\ y\le Y,\ c\le\rho$ into (1). For
nonnegative coordinates, a reservation simplex implies the box
constraints, and the batch simplex implies all the others because
$\rho\le1$. This yields exactly the stated table. The converse used
only one colliding pair and did not enumerate algorithms.

**Optional menu extension (written).** Extra commands returning
arbitrary public Boolean functions of the old history through the
same corruption law cannot improve the optimal value if D and R
remain available. On the chosen witness pair each such command is
constant, the target or its complement. Complementing a visible
response without changing erasure reduces these to R or D. This
simulation preserves the command timing and charges on that pair.
The no-pilot comparison below, in contrast, specifically removes
R **and** any equivalent constant probes.

## 3. Minimax gain, stopping and memory

Let $t$ denote a common required improvement under S and F. Since
one D guarantees $A$, at optimum we can take $t\ge0$. Define
$$
L=1/g+2,\quad J=1/p,\quad
U=\min(e/L,a/J),\quad
\beta=\frac1{L+J},\quad
\theta=\frac{ea}{aL+eJ}.
$$
Theorem 1 applied to $x=Lt,\ y=Jt$ gives
$$
\boxed{
t^*_{\rm feedback}=\min(U,\beta\rho),\qquad
t^*_{\rm reserve}=\min(\theta,\beta\rho),\qquad
t^*_{\rm batch}=\theta\rho .
}
$$
The minimax error is $A-t^*$. For any interior $e,p$,
$0<\theta<U\le\beta$: at $\theta$ both scaled coordinates are
strictly inside their box because both are positive and their sum
after division by $e,a$ equals one. At $U$ both box constraints
hold and $LU+JU\le e+a=1$. Consequently:

* For $0<\rho\le\theta/\beta$, stopping alone realizes the entire
  adaptive benefit over a batch.
* For $\theta/\beta<\rho<1$, feedback beats reservation, which beats
  batch, strictly. At $\rho=1$ the two fixed-command protocols tie,
  and feedback remains strictly better.
* Achieving the best adaptive error $A-U$ uses expected count only
  $1+U/\beta$. A full two-call allowance does not require always
  spending two calls.

If R is forbidden and only D is offered, a shared fault makes every
repeat a duplicate, so no controller improves the worst-mode error
$A$. This is a strict loss for every $\rho>0$. The R command costs a
real call in both the upper and lower bounds. If the dependence law
itself were told to the controller at full budget, S would have optimal
gain $d=ap$ (DR), F gain $B=eg$ (DD). For S, initial loss cannot be
escaped, even with R; for F, the fresh bound below is sharp. In
particular the unknown-law optimum $U$ may be strictly smaller than
$\min(d,B)$; no mode oracle was smuggled into the upper bound.

### One deterministic old name, not a code for each later task

For task-dependent admissible errors $A_j-s_j,A_j-f_j$ with
$0\le s_j,f_j\le A_j$, call a task **hard** when its improvement pair
misses Theorem 1. At a common error cap $\varepsilon_j$, use the simpler
criterion $\varepsilon_j<A_j-t_j^*$, including caps looser than the
single-data baseline. Then exactly
$$
\boxed{\displaystyle
K_{\min}=\left|\left\{(t_j(h))_{j\ {\rm hard}}:\ h\in H\right\}\right|,
\qquad B_{\rm old}=\lceil\log_2 K_{\min}\rceil .}
$$
Here $t_j(h)$ denotes the target bit, not the starred gain.
If two histories differ on a hard answer they cannot share a name by
the colliding-pair converse. Conversely encode **only** the entire
profile of hard answers. At the late announcement recover the answer
without a call if it is hard; otherwise use the corresponding one-row
controller above. This one table, fixed before any sensor valuation,
works for every input and both modes. Empty labels may be assigned
arbitrary actions. The formula includes arbitrary nonlinear old codes;
it is not an asymptotic coding argument. With budget $K$ and common
error goal, the minimum error is the smallest cap for which that
profile has at most $K$ distinct values. Only zero and the finitely
many per-task ambiguity thresholds need be considered for a finite
task list. No claim is made here for a stochastic pre-lock encoder.

**Inverse resource curve.** With fixed task tolerances and one common
extra budget $\rho$, compute each task's smallest affordable extra cost
$q_j$ directly: $x+y$ for a feasible feedback box or reservation
simplex, $x/e+y/a$ for a feasible batch simplex, and $+\infty$ if
that protocol's full-budget constraints fail. Tasks already solved by
one datum use $q_j=0$. Now the required alphabet size as a function of
budget is exactly
$
K_{\min}(\rho)=\left|\{(t_j(h))_{q_j>\rho}:h\in H\}\right|.
$
It can change only at the explicitly computed finite breakpoints. As
the budget increases, the mandatory coordinate sets are nested.
Thus an encoder for a smaller budget can always be coarsened into
one for a larger budget by projecting the old tuple; no underlying
history is needed for that projection. This nesting concerns the
sets of profiles, not a promise that optimal bit strings are prefixes
of one another.

For a concrete witness use all eight binary triples and one late
coordinate, with $e=1/4,\ \rho=1/2$ and $\varepsilon=3/16$.

| conditional flip | feedback error | reservation error | batch error |
|---:|---:|---:|---:|
| $1/9$ | $421/2424$ | $253/1416$ | $137/708$ |
| $1/8$ | $355/1952$ | $223/1184$ | $241/1184$ |
| $1/6$ | $5/24$ | $7/32$ | $15/64$ |

Thus the mandatory coordinates are respectively the third, the last
two, and all three. With the full product of $m$ triples, allowing
the later choice of **one** coordinate anywhere, the profile counts
are $2^m,4^m,8^m$. This is a direct-product statement for old storage
and one late demand, not an assertion about simultaneous decoding or
about repeated adaptive demands with shared future faults.

## 4. A reference that only sometimes shares the fault

Now the unknown mode is F versus $M_\lambda$. For a fixed policy,
the gain in the latter is $\lambda S_0+(1-\lambda)F_0$ by linearity.
The costs are unchanged. Since the gain is affine in the mixing
parameter, the same criterion covers the entire interval of possible
reuse probabilities $[0,\lambda]$.

**Theorem 2 (partial sharing).** For any nonnegative robust target
$t$, it is feasible if and only if the useful region of Theorem 1
contains a point
$$
s\ge0,\quad f\ge t,\qquad \lambda s+(1-\lambda)f\ge t.
$$
This requires a proof: an admissible strategy for partial sharing
might sacrifice the pure S endpoint.

Indeed, for each pure tree the pair gains also obey
$$
F_0\le eg,\quad F_0\le gc,\qquad
F_0\le egc\quad\text{for a batch}. \tag{2}
$$
The D-first decomposition proves the bounds from its retry charge; a
pilot-first strategy has $F_0\le0$ and $c\ge0$. For no first call
$F_0=-g,\ c=-1$ and all three inequalities still hold. These are
affine and survive mixtures. If $S_0<0$, (2) makes $s=0,\ f=F_0$
attainable at the same budget and it weakly improves the mixed-mode
gain; $F_0$ is nonnegative for any admissible $t\ge0$. Otherwise use
(1) directly. Sufficiency holds pointwise by the same controller as
before. The same hard-profile argument therefore applies after
replacing the ambiguity threshold by the new optimum.

### Full budget: two different calibration thresholds

Set $\rho=1$ and define the cost in fresh-mode gain of improving S
by one unit:
$$
h_{\rm feedback}=2g,\qquad
h_{\rm reserve}=h_{\rm batch}=g(2+e/d).
$$
At a fixed useful shared gain $s$, Theorem 1 gives $s\le d$ and the
largest possible fresh gain is $B-hs$ whenever this is nonnegative.
For feedback use $x=e$; for either fixed timing use $x/e+y/a=1$.
Write
$$
s_{\rm cap}=\min(d,B/(1+h)),\qquad
\lambda_*=\frac{h}{1+h}.
$$
Past $s_{\rm cap}$ either the shared cap is exceeded or the fresh
gain is the smaller one and decreases strictly. Up to that point
the mixed-mode gain is worst and has slope $\lambda-(1-\lambda)h$.
The maximizing shared allocation and minimax gain therefore equal
$$
s_*=\begin{cases}
0&\lambda\le\lambda_*\\
s_{\rm cap}&\lambda>\lambda_*,
\end{cases}\qquad
t^*=\lambda s_*+(1-\lambda)(B-hs_*).
$$
At equality either endpoint (or an intermediate point) is optimal.
This formula is **not** restricted to a purely fixed replacement
schedule: it also competes against all pilot-first strategies and
all adaptive or randomized terminal actions in the respective class.

Without the pilot, $S_0\le0$ and (2) bounds the value by
$(1-\lambda)B$, attained by DD. Hence calibration strictly improves
the minimax result **if and only if** $\lambda>\lambda_*$. Since
$\lambda_*^{\rm feedback}<\lambda_*^{\rm fixed}$ for all interior
parameters, there is always an interval where a pilot is valuable to
the adaptive controller and worthless under precommitted commands.
At $e=1/4,\ p=1/8$ the two thresholds are $9/25$ and $21/37$.
At $\lambda=1/2$ the adaptive gain is $9/200$ and the fixed gain
$9/256$, yielding errors $139/800$ and $47/256$. The adaptive
controller uses $u=1,v=12/25$, i.e. $161/100$ paid reads in
expectation. The reserved DD controller uses $5/4$ by canceling
repeats after displays. The batch DD controller pays two.

### All smaller budgets: a constant-size envelope

The same argument does not require a parameter sweep at $\rho<1$.
The upper frontier in $f$ is the minimum of lines $b_i-h_i s$:

| timing | pairs $(b_i,h_i)$ |
|---|---|
| feedback | $(eg,2g), (\rho g,g(2+1/p))$ |
| reservation | $(eg,g(2+e/d)), (\rho g,g(2+1/p))$ |
| batch | $(\rho eg,g(2+e/d))$ |

Let $\phi(s)$ be this minimum and
$s_{\max}=\min(d,\min_i b_i/(1+h_i))$. On $[0,s_{\max}]$ we have
$\phi(s)\ge s$. Beyond this range either the storage-independent
shared bound $d$ fails, or the fresh gain is smaller and decreases
with $s$. Thus maximize $\lambda s+(1-\lambda)\phi(s)$ at zero,
$s_{\max}$ and any intersection of two unequal-slope lines inside
that interval. This finite list includes every kink of the objective.
It is a structural solution with no controller enumeration. This last
piecewise-linear evaluation is written and checked by exact arithmetic;
the preceding existential criterion and the full-budget closed form
are additionally in Lean.

## 5. Why this is not exact mode identification

A separate question is whether a reader could simply infer which
coupling holds. At full cost, two references display the actual pair
of noise symbols. Conversely any adaptive two-call transcript with
known history can be simulated from that pair and independent coins.
This dominates even an experiment in which the old target bit was
provided as side information. Knowledge of the history is not
additional evidence about the coupling here: the same history is
possible under either law.

Write $\pi=(e,a(1-p),ap)$. The pair probabilities are
$F_{ij}=\pi_i\pi_j$ and
$M_{ij}=(1-\lambda)\pi_i\pi_j+\lambda\pi_i{\bf1}_{i=j}$.
The equal-prior Bayes error for deciding the mode from two references
is
$$
\frac12\sum_{ij}\min(F_{ij},M_{ij})
=\frac{1-\lambda+\lambda\sum_i\pi_i^2}{2}>0.
$$
For exact minimax mode testing, let $q_{ij}$ be the chance of deciding
M in cell $(i,j)$. The two errors are
$\sum F_{ij}q_{ij}$ and $1-\sum M_{ij}q_{ij}$.
One can equalize the errors without increasing their maximum: if they
are unequal, interpolate toward the constant decision reducing the
larger one until they meet. Thus buy total mass one in weights
$F_{ij}+M_{ij}$, from cells sorted by increasing unit price
$F_{ij}/(F_{ij}+M_{ij})$, with fractional purchase in the last
cell. An exchange of equal purchased mass from a dearer to a cheaper
nonfull cell can only decrease cost. Equivalently, writing $r_*$ for the price of the last purchased cell, the
weight $\eta=1-r_*$ gives a matching lower bound
$\sum\min(\eta F_{ij},(1-\eta)M_{ij})$.

At $e=1/4,p=1/8$ the equal-prior and minimax errors are respectively
$257/1024,257/848$ for $\lambda=1$, and $769/2048,593/1520$ for
$\lambda=1/2$. The predictive policy is exact in minimax risk despite
irreducible ambiguity in the dependence mode; these classification
risks refer to a different task, not the error of reporting the bit.

## 6. How to audit this result

**Independent CPU test.** The finite script enumerates two zero-read
guesses plus
$2(2+2\cdot2^3)^3=11{,}664$ trees that start with D or R and, after
each of three receipts, stop at one of two guesses or choose a second
command and any of eight terminal maps. Reservation leaves 3,986
trees including no-read guesses; batch leaves 2,066. Every score is
computed by summing over both truth values and noise symbols, using
common integer denominators. The code tests (1) and (2) on every
distinct score, not on sampled good policies alone.

It then checks explicit policy mixtures separately for each truth and
coupling by a second transcript evaluator. Independently a polygon
intersection seeks dual weights directly from the enumerated score
cloud, not by evaluating the analytical threshold formula. With $s,f$
the actual uniform-pair gains and $c$ the extra charge, a certificate
at gain $v$ has $0\le\alpha\le\lambda$, $\delta\ge0$ and
$$
\alpha s+(1-\alpha)f + \delta(\rho-c)\le v
$$
for **all** deterministic trees. The bound survives mixtures. If
$c\le\rho$ then even this weighted average of the two competing
mode gains is at most $v$, hence so is the worse of them. For
$\lambda=0$ the only permitted $\alpha$ is zero. Nonnegative
multipliers justify Pareto removal prior to polygon clipping. The
search box $\delta\le1$ is only a witness search restriction; an
empty intersection raises a test failure, not an impossibility
claim. All 1,890 searches found exact matching certificates.

The three-bit check enumerates all 4,140 old-name partitions per
timing, using the already established pair values. It is an independent
finite count, not a new proof of those pair values. See the saved
rational outputs, including the six sample dual certificates.

**Kernel map.** Lean 4.36.0, Std, rational arithmetic:

* SharedNoise: reduced scores, support, affine mixtures, matching
  policy coordinates, diagonal optimum and strict timing gap; see
  exact_region, exact_gain, strict_band.
* TreeAudit: actual call/receipt/error semantics, branch reduction
  even for pilot-first decisions, rational randomization, pointwise
  costs, simultaneous attainment, all_trees_iff, all_trees_minimax;
  exact_online_table, online_profile and online_minimal connect
  arbitrary deterministic old maps to one legal controller table.
  full_reference certifies the no-call reference. Terminal response
  probabilities may be arbitrary rationals in $[0,1]$.
* Partial: fresh-mode inequalities, imperfect_region, imperfect_minimax
  at full budget, no_pilot_attains, blind_robust, pilot_helps_iff,
  switch_gap and the concrete threshold example.

There are 147 named theorem statements. The number includes auxiliary
lemmas, not 147 scientific discoveries. Program membership compiles
the timing and tape restrictions into the rules; no theorem is
claimed about arbitrary executable source code. The written extension
to real probabilities follows directly from the same finite sums and
inequalities: only finitely many deterministic decision trees exist
for the experiment, and conditioning on any independent private tape
induces a probability measure on that finite set. Each constructive
flag lottery uses valid real probabilities (rational when the inputs
are rational). The Lean result concerning minimality is the
separation-and-construction theorem; converting the number of image
elements to a bit count is done here on paper.

## 7. Relation and boundaries

The single-command experiments coincide literally across the two
couplings. Comparison of statistical experiments in the sense of
[Blackwell (1953)](https://doi.org/10.1214/aoms/1177729032) motivates
asking which joint experiment one procedure can simulate. We do not
infer equality of a multistep adaptive experiment from equality of
its one-step marginals. We derive a finite constrained decision
frontier, not a new general Blackwell ordering theorem.

Nearby project comparisons:

* [Late parity and independent read noise](https://github.com/20171806011/EM-FloatFormer/tree/0a4c7cef368a82c5580c97e3d7dd47e798f556e8/research/lv5-memory-measurement-exchange-dec14)
  optimizes a different sensing menu and old code. Here a reference
  is itself paid, and its value rests on unannounced coupling.
* [Near-resonance online memory](https://github.com/20171806011/EM-FloatFormer/tree/6ba57aef63d462482773d26e76fed4d55084ce02/research/lv5-calibration-robustness-dec14/01-near-resonance)
  treats sequential posterior memory with independent sensor errors,
  not this minimax decision about spending a read on a pilot.
* [One-swap drift](https://github.com/20171806011/EM-FloatFormer/tree/43cacb3f8d1366cc92fc02f1fa4771a6dd907396/research/causal-one-swap-drift-evidence)
  concerns a different latent change. No old empirical trace or
  calibration budget is reused as evidence for the present model.

There is no claim that a real sensor shares inversion and dropout in
this precise way. Separate persistence parameters, query-dependent
faults, inaccurate pilot levels, different costs by command, live
state restrictions beyond those stated, stochastic old codes,
multi-question transcripts, and nonbinary outputs require new
arguments. In particular, this is not a universal physical-law result,
a real RF/voltage experiment, or evidence of originality against all
prior work.
