# A joint-task realization criterion and its converse

## 1. Scope and result

Use the fixed-calendar model in
[the receipt inventory law](../interface-synthesis/PROOF.md): independent
uniform $q$-ary immutable receipts $Y_1,\ldots,Y_n$, nonnegative integer
memory caps $k_t$ in $q$-digits, integer read meters $r_t$, arbitrary
address permissions $A_t$ per stage, arbitrary nonlinear adaptive
probing and writing, and an independent public seed and clock. The
initial state is empty. A late read-only test at a seal is not input
to later state updates. Tolerances are per-test *unconditional expected*
excess risks. The calendar is common to all tests. The benchmark knows
every receipt but does not see latent target noise. With no extra public
branching, a stage can itself be one atomic probe, so both persistent
and working-label cuts can be prescribed.

A test may depend on a vector of $m$ receipts indexed by $B$ in any
order. Different tests may overlap and a seal may have any finite menu.
Given its receipt vector the target law is independent of the remaining
receipts. Its Bayes risk $R(\mu)$ under input posterior $\mu$ is finite
and continuous on the closed joint simplex; actions attaining the risk
exist. The logarithmic score is allowed with standard support conventions.
For $\pi$ the joint uniform prior put
$$
g(\mu)=R(\mu)-\sum_y\mu(y)R(e_y),\qquad
R_*=\sum_y\pi(y)R(e_y).
$$
This is the excess over the affine full-receipt benchmark. The minimum
expected excess for a state is the expectation of $g$ at its posteriors.
For $S\subseteq B$ define the raw gain
$$
G(S)=g(\pi)-\mathbb E\,g(P(Y_B\mid Y_S)),\qquad c_i=G(\{i\}).
$$
Each $c_i$ is nonnegative by concavity. Entropies $H_q$ below are in
$q$-digits; the prices $c_i$ are in the units of the loss. Sort the
indices so $c_1\ge c_2\ge\ldots\ge c_m\ge c_{m+1}=0$. Write $P_j$
for the first $j$ in this order.

**Joint certificate.** The two conditions are
$$
\tag{M}G(S)=\sum_{i\in S} c_i\quad\text{for all } S\subseteq B,
$$
$$
\tag{J}g(\mu)\ \ge\ \mathcal J_c(\mu):=
 \sum_{j=1}^m(c_j-c_{j+1}) H_q^\mu(Y_{P_j})
 =\sum_{j=1}^m c_j H_q^\mu(Y_j\mid Y_{P_{j-1}})
 \quad\text{for every joint posterior }\mu.
$$
Ties do not matter. This tests a property of a loss and its hidden law,
not of a controller or calendar. In fact equality in (J) at the prior
and (J) itself already force **upper** bounds $G(S)\le\sum_{i\in S}c_i$;
(M) is still needed to realize the proposed raw schedule value.

**Theorem.** A repertoire of such tests, with disjoint copies, arbitrary
overlaps, and ordinary log-loss tests of individual receipts available
as side questions, has the following exact law for all finite
calendars **if and only if every repertoire member satisfies (M),(J)**:

*One controller meets the specified risk ceilings exactly when a common
LP is feasible.* Use one variable $f_{it}$ for each fact and seal,
with $f_{i0}=0$, $0\le f\le1$, $\sum_i f_{it}\le k_t$, and
acquisitions $0\le z_{it}\le 1_{\{i\in A_t\}}$,
$\sum_i z_{it}\le r_t$, $f_{it}\le f_{i,t-1}+z_{it}$. For each
joint test with allowed excess $e$, impose **one** row
$$
\tag{L}\sum_{i\in B} c_i(1-f_{it})\le e .
$$
There is no mixture selected anew for each question: the LP produces
one public mixture of complete hard-feasible raw schedules. The LP has
$O(nT)$ variables and one row per test besides the time-expanded
constraints. This complexity is for solving a given certified calendar
(with rational inputs for the usual bit complexity), not for deciding
a continuum of channel inequalities (J).

The qualifications about including copied tasks and ordinary singleton
side questions matter for the *only if* direction. This is a
classification of an additive-inventory **law across calendars**, not
a claim that every noncertified single instance has a coding gain.
For $m=1$ it is the previous one-letter law.

## 2. Converse against adaptive nonlinear controllers: one suffix tape

Take the controller and expose all independent random coins $S$ to
the analyst. At each cut $t$, starting from $M_t,S$, imagine replaying
the actual future probe transcript, padded to the public per-stage
meters by nulls, then reading **every** address in canonical order.
This last sweep is only a converse device. The simulated transcript
keeps all previously seen responses for conditioning; the actual
controller still obeys its memory limits. Repetitions cost no new
conditional entropy.

Immediately before a tape symbol let $\mathcal F$ consist of the
starting state and coins and all prior tape symbols. The next address
$A$ is already determined by $\mathcal F$. Credit coordinate $i$ the
amount
$$
a_i=\mathbb E\left[1_{\{A=i\}} H_q(P(Y_i\mid\mathcal F))\right]
$$
for this symbol, zero on nulls. Write $w_{it}$ for the sum over the tape.
Two facts give all the needed constraints.

**Subset bound.** For every subset $D$ of coordinates,
$$
\tag{1}
w_t(D):=\sum_{i\in D}w_{it}\le H_q(Y_D\mid M_t,S).
$$
Indeed, the drop of the conditional entropy of $Y_D$ on revealing
the next reply is nonnegative, and is exactly the paid entropy on
contexts with $A\in D$ because that reply is a function of $Y_D$
given the context. Sum over the tape. For the full set, equality
holds because the final sweep leaves zero residual uncertainty and
every real address is in the set. In particular $0\le w_{it}\le1$,
and $\sum_i w_{it}\ge n-k_t$. At the empty start each $w_{i0}=1$.

**Simultaneous transition.** Put $z_{it}$ equal to the probability
that $i$ is read at least once in stage $t$. Compare the tape at cut
$t-1$ to that at $t$. Stage $t$ contributes at most $z_{it}$ to
coordinate $i$, since only its first reading can have positive entropy.
For each later position the earlier tape has finer conditioning:
$M_t$ is determined by $M_{t-1}$, the coins and the intervening
responses. Both histories give the same next address, measurable under
the coarser context. Conditional entropy decreases **on average on
each such address event** under refinement, by concavity. Therefore
$$
\tag{2} w_{i,t-1}\le z_{it}+w_{it}.
$$
This comparison uses matching padded positions; it is not a pointwise
posterior-entropy monotonicity claim. Neither (1) nor (2) assumes that
memorized facts are independent or that coded memory cannot exploit
another address.

Set $f_{it}=1-w_{it}$. The full-set identity, singleton bounds and (2)
give all hard LP rows. By (1) applied to the high-price prefixes and
nonnegativity of the differences,
$$
\sum_{i\in B} c_i w_{it}
\le\sum_j(c_j-c_{j+1})H_q(Y_{P_j}\mid M_t,S)
\le\mathbb E\,g(P(Y_B\mid M_t,S))\le e.
$$
The last comparison allows a potentially better decoder using all
coins. This proves (L) **for all overlaps and prices with the same
inventory table**. In the language of submodular functions, $w_t$
lies on the base of conditional entropy. It is selected jointly across
time by the future tape, rather than chosen independently at each cut.

## 3. Achievability and why modularity is necessary

Use the [hard integral layering construction](../interface-synthesis/PROOF.md)
with no test rows imposed on the individual layers. It preserves the
whole fractional inventory $f$ and never increases the read vector.
In a layer holding a subset $S$ of a test's receipts, the other stored
coordinates are independent of the test. Averaged over receipt values,
(M) gives excess exactly $\sum_{i\in B\setminus S}c_i$. Thus averaging
layers gives (L) with equality for the layer-optimal decoder. New rows
are average risk constraints only; no integrality is needed for the
LP with those rows. Arbitrary real witnesses use the finite convex
hull of hard schedules, as in the companion proof.

Conversely, isolate a test in one stage with exactly a specified subset
$S$ accessible, enough slots and enough reads to retain all of it.
No controller can improve on the complete data $Y_S$. The LP minimum
is $\sum_{i\notin S}c_i$. For equality of optima for every $S$ the
empty subset first forces $g(\pi)=\sum c_i$ and subtracting the
other identities gives precisely (M).

## 4. Why the posterior inequality is necessary: force the allocation

Suppose (M) holds but at a rational joint posterior $\mu$,
$$
g(\mu)<\sum_i c_i h_i,\qquad
h_i=H_q^\mu(Y_i\mid Y_1,\ldots,Y_{i-1}),\qquad H=\sum_i h_i .
$$
If a real posterior violates (J), continuity gives such a rational
posterior with the same strict inequality. Make blocks of $b$ iid
uniform $m$-tuples, $b$ a multiple of the denominator. Let $p$ be
the probability a block has exactly type $\mu$ on the tuple alphabet.
The multinomial bound, as in the one-letter proof, gives
$p\ge(b+1)^{-q^m}q^{-b(m-H)}$. Use
$M=\lceil b^2/p\rceil$ blocks, $N=bM$ tuples, $mN$ individual receipts.

The first full-access stage is followed by a no-read compression
seal of capacity
$$
K=mN-mb+\lceil\log_q(M+1)\rceil .
$$
Store the index of the first type hit or no-hit flag and all other
blocks literally, padding on no hit. Given a hit the omitted block is
uniform on the type class, and every omitted tuple has marginal $\mu$.
Ask a separate joint test on every tuple at the compression seal.
Their total coded excess is at most
$$
E=b\,g(\mu)+o(b).
$$
The no-hit probability is at most $e^{-b^2}$ and $M\le b^2q^{mb}+1$;
all Bayes excess functions are bounded on the compact simplex.

**Pinning.** After this seal raise capacity to
$mN+\lceil\log_q(M+1)\rceil$ (a no-read transition may be inserted). For each coordinate role $i$ in decreasing-price
order, ask an ordinary individual log-loss question for each of the
$N$ instances of role $i$, **before** its own reread. Then allow
rereading all and only those role-$i$ receipts before the next role's
tests. The agent can retain its compressed record and append the
already reread omitted coordinates. The extra index allowance at those
later seals does not help a raw schedule recover an unread role. No compressed state is assumed
reversible. The first role can already be tested at the compression
seal without a new read.

In a hit, per omitted tuple, the marginal conditional entropy of role
$i$ given its own predecessors is $h_i$: averaged over those
predecessors the tuple law is $\mu$. Conditioning on *all* known
predecessors and retained data cannot increase this conditional entropy
in expectation. Thus the sum of side-test errors for role $i$ obeys
$U_i\le b h_i+o(b)$. Use the controller's actual individual risks as
tolerances. Only finitely many tests and stages occur in each instance.

If the LP were feasible, let $m_i$ be its total miss mass for role $i$
at compression. Its later inventory for this role cannot grow before
that role is tested. Consequently
$$
\sum_i m_i\ge mN-K\ge bH-O_{m,q}(\log b),\quad
m_i\le U_i,\qquad \sum_i c_i m_i\le E.
$$
Multiplying the side bounds by $L-c_i\ge0$, $L=\max_i c_i$, adding
the joint bound and using the first inequality gives
$$
L(bH-O(\log b))\le E+\sum_i(L-c_i)U_i
\le b(g(\mu)+LH-\sum_i c_i h_i)+o(b),
$$
a contradiction for sufficiently large $b$. The proof uses the
calendar restriction (later *roles*, not individual
values, are unavailable) to turn the entropy chain into observable
future demands. Without pinning, the LP could move misses onto its
cheapest roles. This completes the converse.

## 5. Which tasks qualify?

**Independent product hidden channels and full joint log loss.**
For each role let $X_i$ be drawn through a possibly different channel
from $Y_i$, independently conditional on all receipts. Require
the joint distribution of $X_B$, not a sum of marginal predictions.
Let each one-letter channel satisfy (E) of the companion proof and
let $c_i$ be its uniform mutual information. The raw gain is modular
under the product prior. Under any joint posterior $\mu$,
$$
\begin{aligned}
g(\mu)&=I(Y_B;X_B)\\
&=\sum_i I(Y_i;X_i\mid X_{<i})\\
&\ge\sum_i c_i H_q(Y_i\mid X_{<i})
\ge\sum_i c_i H_q(Y_i\mid Y_{<i}).
\end{aligned}
$$
The first line uses the same log units for risk and mutual information;
the second uses the product conditional channel; the last uses the
one-letter inequality for each conditional prior and the degradation
$Y_i-Y_{<i}-X_{<i}$. In particular arbitrary overlaps of the noisy
hidden-subset targets from the companion proof qualify. Joint test
families may include clear coordinates and noisy coordinates in the
same late question.

**A coupled example.** For binary $A,B$, the independent tag task
$U=(A,J,J B)$ with $J$ fair and independent of receipts has excess
$H(A)+\tfrac12 H(B\mid A)$ under every posterior, in bits. Its joint
criterion holds at equality; it is not a loss on just one receipt.

**Packet corollary without a free selector.** Partition the receipts
into disjoint packets of arbitrary integer sizes $B_i$. Each read is
of one lane. At stage $t$ at most $b_{it}$ arbitrary lanes of packet
$i$ are available to probe, with a common total meter as well. This
means a selectable lane quota, **not** a fixed hidden subset of
available lanes. Test a packet by the mean of a common certified
one-letter score over its lanes, or the corresponding product-channel
joint log loss. Demands are integer totals of normalized gain.
Summing the common LP over lanes yields packet levels
$0\le f_{it}\le B_i$, $z_{it}\le b_{it}$ and
$f_{it}\le f_{i,t-1}+z_{it}$ with the same total capacity and meter
rows. Conversely use the same graph with $K=\sum B_i$, replacing
the unit hold, keep and evict bounds by $B_i$ and read bounds by
$b_{it}$. Integer lower bounds on packet hold imply one integral
circulation. Store the first $f_{it}$ lanes of each packet, obtaining
newly needed ones by direct reads. Thus neither public nor private
randomness is necessary, even if capacities do not scale with the
packet sizes. For arbitrary gains, rounding each packet's required
total down loses strictly less than $1/B_i$ in normalized mean gain,
a sufficient deterministic guarantee rather than an exact
integer characterization for fractional totals.

## 6. Two tasks with the same isolated optima but different continuations

Use fair independent $A,B$ and log loss in bits. Compare
$$
T=(A,AB),\qquad U=(A,J,JB),\quad J\sim\operatorname{Bern}(1/2)
\text{ independent of }(A,B).
$$
Benchmark risks are zero and one respectively, so compare **excess**
risks. The four raw subsets $\varnothing,\{A\},\{B\},\{A,B\}$ have
the same excess values $3/2,1/2,1,0$. Both tasks have the same isolated
optimum for every integer memory cap: 0 slots costs $3/2$, 1 slot costs
$1/2$ (information gain at most one bit, attained by $A$), 2 or more
cost zero with full access. Restricting accessible addresses does not
distinguish them either in this one-stage test: if just one address can
be read, choose its best available raw value. Their separate one-input
marginal channels are exact or erasure-equivalent. However at a posterior
with $A=0$ and $B$ fair, $g_T=0$ while the staircase is $1/2$.

Allow an initial full read, retain one bit, pose the joint question,
then permit rereading only $A$ with two final slots and require an
individual $B$ answer at excess at most $1/2$. Since $U$ satisfies
(M),(J), it costs exactly $3/4$: at least half the original inventory
must be allocated to $B$, and the raw half-mixture attains equality.

For $T$ freeze the independent seed. A binary stored label $M$ is a
deterministic Boolean function. Let $d_a$ be one if $M(a,0)\ne M(a,1)$
and zero otherwise. Even granting full use of the reread, the best
second excess is $b=H(B\mid A,M)=1-(d_0+d_1)/2$. For the first
excess $t=H(T\mid M)=3/2-H(M)+d_0/2$, so
$$
t+b/2=2-H(M)+(d_0-d_1)/4.
$$
When $d_0\ge d_1$ this is at least one. Otherwise $H(M)=h_2(1/4)$
and the expression is $7/4-h_2(1/4)<1$. The strict inequality follows
from $3^3<2^5$. Averaging **before** imposing $b\le1/2$ therefore
gives $t\ge3/2-h_2(1/4)$. Storing $AB$ attains the bound. Hence
$$
\text{joint optimum for }T=3/2-h_2(1/4)\simeq0.688722
< 3/4=\text{joint optimum for }U.
$$
These are exact constrained optima against arbitrary randomized
controllers, not just a proposed pair of policies.

**Extensive separation.** With $n$ disjoint pairs, capacity $n$ at
the first seal, and all $A$ rereadable before the later $B$ tests,
the initial one-question-per-pair optimum for mean excess alone is
still $1/2$ for both families. Indeed the gain summed over independent
targets is at most the memory entropy, and storing all $A$ attains
the bound. The individual later constraints force total initial
excess at least $3n/4$ for $U$, with equality by a shared raw mixture.
For $T$ storing every $A_iB_i$ attains at most
$n(3/2-h_2(1/4))$. The difference is therefore at least
$n(h_2(1/4)-3/4)$; no claim that this last $T$ code is block-optimal.
This amplification is for the indicated capacity, not equality of
isolated optima for every block capacity.

## 7. Reproduction and trust boundary

- [joint.py](joint.py) is an independent exact finite replay. It
  represents conditional entropies by positive rational exponentials
  and never decides an inequality using floating point. All 16
  two-bit-to-one-bit maps reproduce the sharp supporting-line bounds
  and the exact value $2^{8t}=729/16$ for $T$. The four raw subsets
  agree. A second three-bit example compares
  $(A,B\text{ if }A=0\text{ else }C)$ with
  $(A,J,B\text{ if }J=0\text{ else }C)$: the raw subset values
  agree again, but storing two bits gives zero versus $1/2$.
  All 65,536 maps were covered by quotienting by output relabeling
  (2,795 partitions). Two copies of $T$ stored in three bits also
  give a concrete coded upper bound $1/4$ versus raw optimum $1/2$
  on total excess.
- The replay independently constructs **actual future tapes** for all
  36,864 three-bit to one-bit encoders with one adaptive reread and
  binary update, checking all eight subset bounds, all three high-price
  choices of the independent tag experiment, and all three temporal
  address constraints. It compares against direct posterior tables.
  Synthetic only. Results in [joint.json](joint.json).
- [Tape.lean](Tape.lean) and [Pinning.lean](Pinning.lean), 26 named
  statements, use exact **scaled integer linear certificates**.
  They prove the local-to-global aggregation of address-specific
  information drops, subset charges, exact total conservation, memory
  and empty-start consequences, the temporal implication from aligned
  refinements and a first-read bound, the weighted staircase identity
  and support inequality, and the complementary-price obstruction.
  [verify.py](verify.py) compiles both modules with Lean 4.36.0 at
  trust zero and warnings as errors; it audits all named axioms
  (only propext, Quot.sound, Classical.choice permitted), checks
  individual modules, and recompiles the concatenated body with both
  ordinary and fresh replay. See [lean-replay.txt](lean-replay.txt).
- **Written steps.** Conditional entropy itself, event construction from
  a policy, the first-read bound, Bayesian and real-valued arguments,
  all asymptotics and interpretation of the optional packet extension
  are written, not claimed as machine checked. Linear ledger operations
  are homogeneous: the integer lemmas apply to rational values by
  clearing denominators (fixed rational weights or rational approximation
  of the weights separately). The real inequalities were also proved
  directly above. There is no claim that general entropy values are
  integer, or that an actual controller has been encoded in Lean.
  The underlying circulation proof is in the companion package.
- This classification assumes a common calendar, conditional test
  structure and stated proper benchmark. It does not infer that a
  particular physical device has this law. Revealing an external
  branch before a probe can violate the common-calendar restriction.
  Optional measurement cannot draw a fresh independent noisy sample.
  No literature-priority claim. For orientation see the standard
  [multiterminal log-loss framework](https://arxiv.org/abs/1110.3069)
  and the [information bottleneck viewpoint](https://arxiv.org/abs/2011.06208).
