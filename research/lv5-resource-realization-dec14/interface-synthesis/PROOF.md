# Sharp inventory and distortion laws for causal receipt handoffs

## 1. Contract and score

Fix a finite alphabet of size $q\ge2$, and $n$ independent uniform
immutable receipts $Y_1,\ldots,Y_n$. A hidden target at a test of coordinate
$i$ has conditional law $W(\cdot\mid Y_i)$ even given the other receipts;
it is never additional input to the agent. Channels and losses may differ
between tests. Equivalently generate the physical target first and then
the receipt by the reverse channel under the specified prior. **Rereading
does not refresh the noise.**

A fixed public calendar has stages $1,\ldots,T$. At stage $t$ the agent
starts with only its previous sealed memory, an independent immutable
public seed, and the public program and clock. It may probe up to $r_t$
addresses in $A_t$; decisions may be adaptive. Repetitions are allowed
and paid, but redundant. At each seal the full source-dependent state has
at most $q^{k_t}$ values. Set $k_0=r_0=0$ and $A_0=\varnothing$. Cap $k_t$
at $n$ without loss for the raw construction; if larger in the converse,
use the trivial bound of $n$ on the sum of gains at that cut.

A seal can be a working-memory boundary or persistent handoff. For
example, take one stage per probe (a unit meter), then a no-read
compression stage with a smaller capacity. That models peak labels
between individual probes and retained labels between sessions. At an
atomic transition the old state and the current permitted response are
inputs; there is no charged gate count, circuit scratch space, or
scratch-space bound **within** a stage unless additional seals are
specified. No transcript, data-dependent address, old answer, output
stream or elapsed-time signal can be read later except through the seal.
In the converse, revealing all private coins as additional independent
seed is harmless. In synthesis the immutable seed is explicitly available
at every stage. The seed contains no data.

After seal $t$ any listed singleton test may be revealed. Each test
receives a decision from the state and seed; it does not alter future
execution. A single policy must meet every listed **unconditional
expected** risk bound. This is neither a simultaneous exact-success
criterion nor risk conditional on a query selected from the realized
history. Multiple tests may score the same pair $(i,t)$.

For a test let $R(\mu)$ be the optimal Bayes risk under a posterior $\mu$
on its receipt (including the channel to the target). Assume finite,
continuous risk on the closed simplex and attaining actions, as for
finite bounded losses or finite-target logarithmic loss. Write $\pi$ for
uniform, $e_y$ for a point mass, and put

$$
g(\mu)=R(\mu)-\sum_y\mu_y R(e_y),\quad
\Delta=g(\pi)>0,\qquad
\rho(\mu)=g(\mu)/\Delta,\qquad h(\mu)=H(\mu)/\log q.
$$

$g$ is nonnegative and concave and vanishes at the vertices. The
full-history benchmark knows all receipts but not the hidden target;
its risk is $R_*=\sum_y\pi_y R(e_y)$. This is a declared full-receipt
oracle, not another sensor allowed to see the truth. With posterior
Bayes decisions the normalized excess error
$e=(\mathbb E\,\ell-R_*)/\Delta$ equals $\mathbb E\rho(\mu)$ and is
between 0 and 1. Any other decision has at least this risk. A tolerance
$e\le\delta$ requires gain $u=1-\delta$ for $0\le\delta\le1$.
Use the maximum required gain per cell for the exact class below;
$u_{it}=0$ where untested, also at the dummy start.

## 2. Main theorem

**Exact class.** Assume each tested channel/loss satisfies

$$
\tag{E} \rho(\mu)\ \ge\ h(\mu)\qquad\text{for every }\mu.
$$

Then the following are equivalent:

1. Some online agent, with arbitrary nonlinear writing and adaptive
   probes, meets all the tolerances under the hard resources.
2. A single table $z$ obeys $0\le z_{it}\le 1_{\{i\in A_t\}}$,
   $\sum_i z_{it}\le r_t$, and at **every** cut, including cut zero,

$$
\tag{C}
\sum_i \max_{d=t,\ldots,T}
\left[u_{id}-\sum_{s=t+1}^{d}z_{is}\right]_+\ \le\ k_t .
$$

3. Such an access table and an inventory table $f$ satisfy
$$
\tag{F}
f_{i0}=0,\quad u_{it}\le f_{it}\le1,\quad
\sum_i f_{it}\le k_t,\qquad
f_{it}\le f_{i,t-1}+z_{it}\quad(t\ge1).
$$

4. There is a distribution over *whole* feasible deterministic raw
   schedules, independent of receipts, storing $Y_i$ at $t$ with
   probability at least $u_{it}$. The marginal probability of a read is
   at most $z_{it}$. The schedule is selected once before any question.

Consequently nonnegative additive **expected** read-cost upper bounds
can be included as linear constraints on the common $z$ (first read per
coordinate per stage). There is no guarantee for a new hard weighted
knapsack in every realization. The integer meters and slot limits are
hard. Minimizing a common surplus error, a price, or any single capacity
needs no policy enumeration. For fixed integer caps the pure feasibility
problem is a lower-bounded circulation. For rational gains a denominator
$D$ suffices for the schedule probabilities. With no extra average-cost
constraints and only zero/one gain requirements, one deterministic
schedule suffices.

**Sharpness.** Fix one channel/loss and allow arbitrary finite numbers
of receipts and stages. If (E) fails, there is a finite two-seal calendar
where some coded controller strictly beats every raw schedule at equal
resources, even for equal individual tolerances. More generally, define

$$
\beta=\inf_{h(\mu)>0}\frac{\rho(\mu)}{h(\mu)}\ \in[0,1].
$$

The least universal factor $C\ge1$ such that a single raw schedule
mixture can always meet all the coded controller's normalized excess
risks multiplied by $C$ is $1/\beta$ (infinite when $\beta=0$).
Here **raw schedule** means a data-independent choice of addresses and
a subset of unmodified packets, with known slot layout, no extra
decision bits in the selection. The optimality assertion is against all
coded competitors, not just that raw class.

## 3. Why the cut works for arbitrary coded states

Let $M_t$ be the sealed state and $S$ all independent coins, and put
$v_{it}=1-H(Y_i\mid M_t,S)/\log q$. For a legal controller take
$z_{it}=\Pr(i\text{ is read at least once at }t)$. We prove (C) for
$v$, **without (E)**. No assumption that information about $i$ increases
only on reads of $i$ is valid: a parity and a read of another symbol
can recover $i$.

Fix a cut $t$, a subset $J$ of coordinates, and a possibly different
deadline $d_i\ge t$ for each $i\in J$, all chosen independently of
realized data and coins. For a fixed seed encode the entire uniform
database in a finite weighted decoding tree:

* Send the cut state as a padded $k_t$-digit header. Repair coordinates
  outside $J$ at once by sending each as a uniform digit.
* Simulate from that state. Before or at its deadline, a raw probe of
  an unrepaired $i\in J$ branches with weight $1/q$. Remember the value
  in the **simulator** to suppress repeated probes within the stage;
  discard that temporary cache between stages. Probes of repaired
  coordinates are free. No address bits are needed because the policy
  and all responses so far are known.
* At each selected seal (including the cut itself), repair every
  coordinate due there, using as branch weights the true marginal
  posterior $P(Y_i=\cdot\mid M_{d_i},S)$. Several simultaneous repairs
  may use separate marginals, not a fictitious independent posterior.
  The simulator keeps the repaired symbols forever, without supplying
  them to the policy unless actually probed. Off-path nodes may be
  filled with arbitrary valid distributions and dummy repairs.

All worlds terminate with every coordinate known, so their path weights
$w(y)$ sum to at most one, by repeated summation at branches. These are
weights, not rounded binary code lengths. Since there are $q^n$ equally
likely words, the arithmetic/geometric mean inequality gives
$\prod_y q^n w(y)\le1$. All realized weights are positive. Taking
logarithms and averaging over coins,

$$
n \le k_t+n-|J|+\sum_{i\in J}\left(
 \sum_{s=t+1}^{d_i} z_{is}+
 H(Y_i\mid M_{d_i},S)/\log q\right).
$$

Conditional on a fixed seed the finite posterior weights are rational,
so the exact finite Kraft and product lemmas apply even if the seed
law is real. Equivalently use the chain rule: the conditional entropy
of the next purchased digit is at most one and that of a repair is at
most its marginal conditional entropy. The extra simulator memory
exists only in the lower-bound proof.

Choose the maximizing deadline independently for each coordinate, then
include exactly the strictly positive summands in $J$. This is (C) for
$v$. Under (E), $u_{it}\le v_{it}$: conditioning on the extra coins can
only improve Bayes risk and
$\mathbb E\,\rho(\mu_{it})\ge\mathbb E\,h(\mu_{it})=1-v_{it}$.
This proves 1 implies 2. In general $\rho\ge\beta h$ proves the factor
upper bound by replacing each target error with $\min(1,\delta/\beta)$
when $\beta>0$.

For a common $z$, the summands of (C) are the componentwise least
inventory, with exact reverse recursion
$$
f_{iT}=u_{iT},\qquad
f_{it}=\max(u_{it},f_{i,t+1}-z_{i,t+1}).
$$
Every solution of (F) dominates that table by induction. The cut at
zero enforces an empty start. Thus 2 and 3 are equivalent. Separate
per-deadline optimized $z$'s, or one common deadline for the whole
sum, are not this test.

## 4. Implementing one controller

The graph uses a dummy stage 0 followed by the real stages and a wrap
back to 0. Write $K=n$. At each time use a free-slot pool $P_t$, a read
gate $G_t$, and item nodes $I_{it},O_{it}$. The arcs, with lower and
upper bounds, are:

| arc | tail → head | hard interval |
|---|---|---|
| idle | $P_t\to P_{t+1}$ | $[K-k_t,K]$ |
| meter | $P_t\to G_t$ | $[0,r_t]$ |
| read | $G_t\to I_{it}$ | $[0,1_{i\in A_t}]$ |
| hold | $I_{it}\to O_{it}$ | $[0,1]$; $[0,0]$ at dummy |
| keep | $O_{it}\to I_{i,t+1}$ | $[0,1]$ |
| evict | $O_{it}\to P_{t+1}$ | $[0,1]$ |

Indices here are cyclic. Put flow $f_{it}$ on hold,
$\min(f_{it},f_{i,t+1})$ on keep, evict the rest, admit
$[f_{it}-f_{i,t-1}]_+$ through read, put the sum of those admissions on
meter, and use $K-\sum_i f_{it}$ on idle. This is balanced and the reads
are at most $z$. Conversely conservation implies total idle plus held
is invariant and is $K$ by the dummy bounds. All inventory and access
constraints follow. For a pure feasibility test put the soft demand
$u_{it}$ as a lower bound on hold **only in the aggregate graph**. A
violating vertex cut with entering lower sum larger than outgoing upper
sum is an impossibility certificate. A standard lower-bounded max-flow
reduction decides feasibility in polynomial time for rational bounds.
The greedy residual augmenter in the companion script is a small exact
verifier, not a runtime claim.

For integer hard bounds $l,U$, an aggregate integral circulation $F$
of denominator $D$ has $Dl\le F\le DU$. Peel one layer subject to
$$
\max(l,F-(D-1)U)\le G\le\min(U,F-(D-1)l).
$$
The scaled witness $F/D$ satisfies these tightened bounds. Every cut
therefore passes and integral circulation gives an integer $G$.
Subtract, repeat. Every layer respects the original hard bounds and the
layers sum to $F$. In particular, if $u$ has denominator $D$, scale
the aggregate graph by $D$, find an integer witness, and peel it under
the original hard bounds. With extra expected-cost rows use a common
denominator of a feasible rational LP witness instead, not necessarily
the demand denominator. For real witnesses, the rational feasible
points of the **hard** circulation polytope are dense, all are in the
convex hull of a finite list of integer plans, and that convex hull
is closed. These statements also follow by decomposing into vertices
of a bounded rational polytope. Apply this to the actual hard flow,
preserving all its edge values; no approximation of final tolerances
is required.

Select the whole plan once. Layouts are known from the clock and seed.
Retain still-needed values, discard expired ones, and read admitted
values directly into free cells. A held value not read must have been
held one stage earlier. The agent cannot carry a hidden index channel.
For a tested stored packet use the Bayes action given its value; otherwise
use the prior Bayes action. Independence from the schedule ensures
expected normalized error exactly the miss probability. This proves
3 implies 4 implies 1. In a program that **charges** the seed index one
can use at most $1+2nT$ plans by convex reduction on hold/read marginals
and add $\lceil\log_q(1+2nT)\rceil$ slots for a persistent selector.
This last bound is an implementation overhead, not an exact theorem
for seed-charged devices. Sampling with arbitrary real probabilities may
require an ideal random source.

## 5. The factor is unavoidable, even with a single compression cut

Take $C\ge1$ and a posterior $\mu$ with $h(\mu)>C\rho(\mu)$. By
continuity take $\mu$ rational preserving the strict inequality. For
$n$ a multiple of its denominator let $p$ be the uniform-source
probability of its type class in blocks of length $n$. The elementary
type bounds give
$$
(n+1)^{-q}q^{-n(1-h(\mu))}\le p\le1.
$$
Indeed the mass of this class under $\mu^{\otimes n}$ is maximal among
types: moving one count from a coordinate above its prescribed count
to one below increases probability (compare the two multinomial masses;
zero-probability letters need not be considered). There are at most
$(n+1)^q$ types and each word of this type under $\mu^{\otimes n}$ has
mass $q^{-nh(\mu)}$.

Use $M=\lceil n^2/p\rceil$ independent blocks and $N=nM$ stored symbols.
Stage 1 may read and retain all $N$. Stage 2 permits no reads and has
only $B=N-n+b$ digits with $b=\lceil\log_q(M+1)\rceil$. Test every
coordinate at stage 2. A fixed-size coded state names the first block
of the designated type, or the no-hit flag, and copies all other blocks
verbatim (pad a no-hit record). Conditioned on success and the record,
the omitted block is uniform on its type class by independence. Each
of its symbols has posterior $\mu$. In the no-hit record, any posterior
has $\rho\le q$ because $\pi$ contains that posterior with mixture
weight $1/q$ and $g$ is nonnegative concave. Hence the sum of normalized
excess errors is at most
$$
n\rho(\mu)+qN e^{-n^2}.
$$
Here $M\le n^2q^n+1$ since the type is nonempty. Any raw mixture has
total miss at least
$$
N-B=n-b\ge n h(\mu)-O_q(\log n).
$$
For sufficiently large $n$ this exceeds $C$ times the coded error sum.
A public random permutation of the $N$ independent inputs before
compression and inverse relabeling at query makes the individual risks
equal without changing the sum or the caps. This proves the lower
bound on the factor and the necessity of (E) for universal exactness.
The large blocks are an existence proof, not a proposed efficient code.

## 6. A sharper nonlinear transfer for noncertified tasks

At one cell with one or several losses, let $\delta$ be its vector
of normalized risk ceilings. Define
$$
\Phi(\delta)=\max_{\lambda_j,\mu_j}
   \sum_j \lambda_j h(\mu_j),\quad
\sum_j\lambda_j\mu_j=\pi,\quad
\sum_j\lambda_j\rho_a(\mu_j)\le\delta_a\quad(\text{each }a).
$$
Here $\lambda$ is a probability vector. Compact convex hull in finite
dimension permits at most $q+\#\text{losses}+1$ atoms by Carathéodory.
The posterior distribution of any coded agent is feasible. Thus the
same proof gives a **single raw mixture** with miss probability at most
$\Phi(\delta)$ at each cell, all cells at once. In the certified class
$\Phi=\min_a\delta_a$ by (E) and the mixture of prior and point masses.

This transfer is sharp as a universal **per-cell bound in closure**, not
an assertion that an optimal multistage lossy code is obtained by
concatenating one-letter codes. To see sharpness, use one compression
stage after full access. A finite mixture specifies a channel from $Y$
to $J$ via $P(Y=y,J=j)=\lambda_j\mu_j(y)$ with $I(Y;J)$ in q-units
equal to $1-\Phi$. For a large block length $N$ use a codebook of
$\lceil q^{N(1-\Phi+\eta)}\rceil$ independent words from
$\lambda^{\otimes N}$, with any fixed $\eta>0$. For typical input
frequencies, round each conditional row $P(J\mid Y=y)$ to counts
summing to the observed count of $y$, never introducing an absent pair.
For an input with frequencies $\nu$ the probability a single codeword
has this joint type is at least
$$
(N+1)^{-q|J|} q^{-N \sum_y\nu_y D_q(\widehat P_{J|y}\Vert\lambda)},
$$
by the same multinomial bound per row. Remove any zero-mass atoms.
The exponent tends to $1-\Phi$ as frequencies approach the prior.
For example impose frequency tolerance $N^{-1/4}$; atypical probability
vanishes by Chebyshev. A matching codeword therefore fails with
probability tending to zero. Fix a codebook with vanishing average
failure probability. Send its first matching index or a failure flag.
All coordinate actions on success can use the Bayes action at the
indexed atom. Their mean risks converge to the mixture risks since the
joint type converges and the finite list of positive-probability
pairs has finite expected loss. For log loss no off-support pair is
introduced. Use the prior action on failure. Publicly randomize coordinate
positions to equalize individual risks. Taking $\eta$ down to zero,
capacity divided by $N$ tends to $1-\Phi$, so some raw miss probability
is at least $\Phi-o(1)$. The statement allows vanishing slack in risks;
it does not replace the exact finite-block lower bound of §5.

## 7. Log loss: channels that pass and channels that do not

Write $W_y$ for the target law given the sensor receipt and take natural
logarithms in this section. Then $g(\mu)=I_\mu(Y;X)$ and
$\Delta=I_\pi(Y;X)$. Put $a_y=D(W_y\Vert\pi W)$. The identity
$$
g(\mu)=\sum_y\mu_y a_y -D(\mu W\Vert\pi W)
$$
shows that (E) is equivalent to the relative-entropy contraction
$$
D(\mu W\Vert\pi W)\le
    (\Delta/\log q) D(\mu\Vert\pi).
$$
In fact under (E), $g-\Delta h$ has an interior minimum zero at $\pi$.
Its directional derivatives on the simplex give constant $a_y=\Delta$
(drop impossible output symbols before differentiation). Conversely
the contraction at each point mass implies $a_y\le\Delta$; averaging
forces equality, and the identity proves (E). Since this is a
one-letter input-restricted contraction, optimizing it for general
channels is separate from solving the calendar.

**Binary input.** Let $b_0,b_1$ be the masses under each input of
outputs possible only from that input. For prior weight $u$ of input 1
approaching zero, the ratio $I(Y;X)/H(Y)$ tends to $b_1$: the exclusive
outputs contribute the leading $b_1 u\log(1/u)$, all other terms are
$O(u)$ for a finite alphabet. At the other endpoint it tends to $b_0$.
Condition (E) forces both to be at least $\Delta/\log 2$. On the other
hand under uniform input the output-posterior expression for mutual
information gives $\Delta\ge (b_0+b_1)\log 2/2$, with equality only
if every shared output has uniform posterior. Thus $b_0=b_1$ and the
shared output sublaws coincide. Conversely such a channel reveals the
input with common probability $b_0$ and otherwise gives no information,
so $g=b_0 H$ as required. Except for the excluded zero-value case this
characterizes binary erasure-equivalence.

**Strictly noisy non-erasure family.** Take a uniform random hidden
$r$-subset $X$ of $[q]$ and observe one uniformly sampled member $Y$
once. Conditioned on $Y$, the hidden subset is a uniform $r$-subset
containing it. With $1<r<q$ every target is compatible with more than
one receipt and less than the whole alphabet. We show directly
$$
H_\mu(Y\mid X)\le \frac{\log r}{\log q} H(\mu).
$$
This implies (E) with $\Delta=\log(q/r)$. Here and below entropy is
taken under the postulated input prior $\mu$ to the conditional channel.

First eliminate one uniformly chosen *wrong* letter of an $m$-letter
alphabet. For $m=2$ the claim is equality. For $m\ge3$ put
$\phi(x)=-x\log x$, $\phi(0)=0$ and
$c=(m-1)\log(m/(m-1))/\log m$. The eliminated letter has law
$(1-x_i)/(m-1)$ given prior $x$. Subtracting the known conditional
entropy $\log(m-1)$, its mutual information with the input is
$\sum_i\phi(1-x_i)/(m-1)$. We require
$$
\sum_i F(x_i)\ge0,\qquad F(x)=\phi(1-x)-c\phi(x).
$$
At uniform and at a vertex the sum is zero. No other boundary point
minimizes it: shifting $\epsilon$ mass from an interior coordinate
to a zero coordinate decreases the sum by
$c\epsilon\log(1/\epsilon)+O(\epsilon)$. In the interior
$F''=c/x-1/(1-x)$ changes sign once, from positive to negative.
At a constrained minimum all derivatives agree. Thus either all
coordinates agree, or there is one larger coordinate and the rest
are equal (two coordinates on the strictly concave side violate the
second derivative test under a transfer between them).

Write $a$ for each smaller coordinate,
$b=1-(m-1)a$, $s=b/a$. The derivative of
$F(b)+(m-1)F(a)$ divided by $m-1$ is
$\log((s+m-2)/(m-1))-c\log s$. As a function of $\log s\ge0$
this is strictly convex, zero at 0, with initial slope
$1/(m-1)-c<0$ and limiting slope $1-c>0$. Indeed
$\log(1+1/(m-1))$ lies strictly between $1/m$ and $1/(m-1)$,
and $(m-1)^2/m>\log m$ for $m\ge3$ by the derivative and the value
at 3. Hence as $a$ increases from 0 to $1/m$ the derivative is first
positive then negative. Both endpoint values of the sum are zero;
the desired inequality follows.

Now eliminate wrong letters sequentially until $r$ remain. At each
step condition on the previous eliminations and apply the one-step
bound to the conditional prior, contracting residual entropy by at
most $\log(m-1)/\log m$. These factors telescope. The order of
eliminations conditional on the final subset is uniform and
independent of the true member, so the residual entropy with the
entire transcript equals that given the final subset. This proves
the claim. The case $r=1$ recovers an exact receipt, and mixtures
of certified experiments with an independent revealed experiment
tag are also certified by linearity of mutual information and $\Delta$.

**Failure at full support.** For finite strictly positive $W$ with
$\Delta>0$, a posterior approaching a vertex along an edge has
$g=O(u)$ but $H$ of order $u\log(1/u)$, so $\beta=0$. A similar
conclusion holds for finite bounded losses by using the optimal
action at the vertex. The factor statement concerns excess above
full-information risk, not the absolute physical error.

For an explicit strict finite binary gap take $Y$ uniform and
$X=Y\oplus\operatorname{Bern}(1/4)$. For 15 independent receipts,
copy all 15 initially, then keep only 11 bits and allow no more reads.
Use the four-bit Hamming syndrome with the fifteen nonzero columns to
map each word to its radius-one center. There are $2^{11}$ centers
and precisely 16 equiprobable words per center. Every bit differs
from its center with conditional probability $1/16$, so the posterior
crossover for the target is $9/32$. The gain ratio at every coordinate is
$$
\frac{1-h_2(9/32)}{1-h_2(1/4)}\simeq0.756942
\quad>\quad 11/15
$$
with $h_2$ binary entropy in bits. Clearing logarithms reduces this to
$3^6\,23^{345}>2^{1568}$, checked by the Lean kernel. Any raw mixture
has total gain at most 11. This does not contradict §2 because this
channel fails (E); it shows that a channel assumption is substantive.

## 8. Failure modes and transfer

* **Any bounded local audit can miss a global collision.** For $n$
  receipts let the first stage read and keep at most $n-1$, allow
  no subsequent probes and always keep the same capacity. At successive
  seals $1,\ldots,n$ ask a different coordinate at gain
  $1-1/(2n)$. Every proper subset of tests is feasible even by a
  deterministic raw schedule. All together need $n-1/2$ units already
  at seal 1, violating the bound. A one-deadline sum never detects the
  gap. The test is unchanged if the scores are the noisy subset
  experiment above.
* **Why fixed permissions and late interrogation matter.** Store
  just one bit about two independent fair bits $A,B$. A public branch
  subsequently gives only a $B$ reread when $A$ will be asked, and
  only an $A$ reread when $B$ will be asked. Parity is enough to
  answer either branch with zero error but a raw one-slot schedule
  cannot. The same obstruction holds for reporting both bits after
  the permitted reread with two final slots. This is classical
  side-information coding. A calendar common to all tests is essential;
  the new invariant is not a solution of arbitrary branching.
* **Source and score are part of the theorem.** Correlated replicas,
  graded recomputation costs, charged address tapes, fresh reread
  randomness, or tests conditioned on which transcript was seen can
  change the value. The result predicts finite resources from a
  declared law. Synthetic checks below are not independent physical
  validation of that law.

## 9. Context and provenance

The proof uses familiar ingredients; no literature-priority claim.
Relevant comparisons include the [input-restricted contraction
literature](https://arxiv.org/abs/1411.3575), the [information bottleneck
and related posterior characterizations](https://arxiv.org/abs/2011.06208),
[log-loss source coding](https://arxiv.org/abs/1110.3069), the
[Potts-channel entropy inequalities of Gu and Polyanskiy](https://people.lids.mit.edu/yp/homepage/data/nlsi_potts.pdf),
[offline caching via flows](https://www.cs.cmu.edu/~dberger1/pdf/2018PracticalBound_SIGMETRICS.pdf)
and [index coding with side information](https://cris.technion.ac.il/en/publications/index-coding-with-side-information/).
The comparison here is between adaptive coded memory and a single
data-independent inventory flow, with a different future deadline for
each coordinate, hard stage-wise meters, and *one* access vector for
all cuts. A cache flow alone is only the uncoded construction; a
one-shot channel inequality alone is not an online implementation.
