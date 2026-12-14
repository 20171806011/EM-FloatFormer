# Keeping the ability to measure: a noisy, finite-horizon converse

**Status:** a restricted structural theorem and reproducible synthetic checks. No RF
recordings, no empirical validation, no blanket LV5 or priority claim. The actual
Lean coverage is listed in [Verification](VERIFICATION.md); several essential
steps below are written mathematics.

A calibration can say **nothing about any answer**, yet determine which
measurement to make. In the three-slot example, with one old bit the controller
sometimes skips slot 1 and sometimes takes it. If it takes it, the actual noisy
sign selects slot 2 or 3. With **no** old bit, the first observation is weaker
on its own than either later one but is still worth taking. The one-bit
loss boundary is exactly $5/18432$ in squared-sign loss.

The scalable family has $2r$ time slots, $k$ extra reads and four possible
late questions. No strategy is an input to the resource formulas.

* The best risk with $M=2^B$ old labels is $1-C_{r,k}v_M$ for
  every $0\le k\le 2r$. The comparator seeing the original calibration faces
  **the same** pilots, clock and read cap. In a different, explicitly labeled
  exchange experiment, at $r=1000$ one needs 753 extra reads to replace
  all old memory but only 12 extra reads if one old bit is retained.
* At $k=r$, for $B\ge1$ the exact optimal success criterion forces precisely
  $M\,8^i$ live labels after each nonfinal completed pair and
  $(M/2)8^r$ at the terminal cut, with separate within-pair counts below.
  These are numbers of states, **not bits**. A single causal controller meets
  all cuts. Ignoring previous receipts is strictly worse for $r>1$, even
  granted all the pilot flags in advance.
* Over independent packets, with all queries deferred, these optimal
  profiles multiply even when previous and new memory may be arbitrarily
  re-encoded jointly. This has a precise ingress-cap hypothesis.
* The exact terminal count can be fragile. For positive excess allowance
  $\delta$ over the best $M$-label risk, the leading live-memory term, in
  **bits**, is $\min\{3r,\log_2^+(1/(r\sqrt\delta))\}$ to within
  $O(\log(r+1)+\log M)$. This includes a lower bound against strategies that
  change their measurements, not just quantizers of a prescribed output.
  The deliberately small radix tags are a mathematical stress test, not
  evidence that a physical receiver needs exponentially precise measurements.

For a nonshrinking error target the [fixed-scale stream](FIXED_SCALE.md)
changes the law to independent fresh signs with routed, noisy measurements.
For squared loss $7/8$ one old bit is necessary and sufficient with enough
reads and storage. With one old bit, at least $512/585$ of pairs must
be measured. Even reading every pair takes at least $0.7945171305$
live bits per pair; any limiting rate strictly larger than the exact
threshold (less than $0.7945171306$) is eventually attainable. This is a
**different theorem**, not a relative-error rephrasing of the first model.

The [model and general reduction](REDUCTION.md) derive a sharp score recursion
for a class of one-event experiments, give the three-slot example, state a scalar
high-rate result and spell out what breaks beyond this class. This file derives
the closed form, the online converse, and the multi-packet and precision laws.

## 1. Resource convention

A fresh packet begins with a real calibration $X$ uniform on $[-1,1]$.
It is available once, before any pilots, and becomes one of $M$ labels.
There is no other access to $X$. After that, each slot supplies one mandatory
binary pilot, then either no measurement or one paid binary measurement in
one of two orientations. The paid cap $k$ holds on **every** branch. Thus
$2r$ pilot bits are supplied equally to both sides, on top of $k$ possible
reads. No rewinds. The public, exogenous slot index is free; elapsed time,
prior actions, random seeds, scratch registers or prior answers cannot serve
as additional cross-slot storage. During one slot the current label, pilot,
selected action and current receipt may be processed together; only the next
label persists. A terminal label **precedes** the question.

The target $Z$ is uniform on $\{-1,1\}^4$, independent of $X$. The outputs
are forecasts in $[-1,1]$ for a late component $q$, with squared loss.
Write $\|u\|_Q^2=\sum_{q=1}^4u_q^2/4$. We first average equally over
four possible questions and over the prior and experiment; the optimal
controller attains the same expected loss for each component. Consequently
the same frontier holds for the worst **fixed** component, not an adversary
choosing after inspecting a realized packet, nor worst-case $X$. The same
label supports all four questions. There is no question-dependent sensing.
Lower bounds allow any measurable randomized controller: condition on
independent random tapes fixed in advance, including any common random tape,
prove the average bound, then average back. No persistent random tape is
required for the upper bounds. Random choices are indexed by the
public clock and the current available data: a mutable random-tape
cursor, if used, must be part of the charged state.

The unrestricted-history reference may retain $X$ and all its own inputs,
but may not read skipped slots, see hidden variables, spend more reads or
know the question early. The ghost tape below is a proof device, **not**
an extra sensor on either side.

## 2. A static hidden world with a dependent path

Pairs $i=1,\ldots,r$ have slots 0 (early) and 1 (late). The early pilot
is $D_i$, the late one $C_i$. All flags are independent fair bits.
Independently draw a uniform event pair $H$ and iid fair background signs
$R_{i,b}$. Define the nominated slot recursively, up to the event:

$$
J_1=D_1,\qquad J_i=D_i\mathbin{\mathrm{xor}}
                1\{R_{i-1,J_{i-1}}<0\}.
$$

At $H=i$ the actual event occurs in slot $J_i$ with probability $h_i$,
otherwise in $1-J_i$, where

$$
h_1=(11+4C_1)/16,\qquad
h_i=(10+(1+C_i)8^{1-i})/16\quad (i\ge2).
$$

The whole environment can be generated before the controller acts. A
confirmation flag can inform the reliability of a **past** receipt, but
the controller only sees it in the late slot. All slot probabilities
within a pair are strictly between zero and one. In particular all $h_i$
are between $5/8$ and $15/16$, and $h_i>h_{i+1}$ even under the least
favorable flags. The tags use fixed coefficients independent of $r$ and
$M$ but their difference decreases geometrically with $i$.

Use these mutually orthogonal Walsh directions, each of norm one in the
query-average norm:

$$
w_0=(1,1,1,1),\ w_1=(1,-1,1,-1),\
w_2=(1,1,-1,-1),\ w_3=(1,-1,-1,1).
$$

Write $v_{1,b}=w_b$ and $v_{i,b}=w_{2+b}$ for $i\ge2$. All non-event
measurements report their background sign. An event measurement with
orientation $o\in\{-1,1\}$ reports sign $s$ with probability

$$
\frac{1+s A_o(X)\langle v_{i,b}, Z\rangle/4}{2},
\qquad A_o(x)=(4+ox)/8,
$$

using the unnormalised dot product. Probability lies in $[3/16,13/16]$.
There is at most one measurement per slot. An event not read supplies no
observation. These are abstract one-bit measurements; no waveform or
real-host conclusion follows.

## 3. Structural converse and achieving controller

Condition on an old label of positive mass and write $u=E[X\mid m]$.
For any causal policy, complete its observed signs with independent fair
background signs at skipped slots. For each complete tape $s$, simulate the
policy without showing it any skipped signs. Calculate $J_i(s)$ as above,
replacing $R$ by $s$. Put $p_{i,J_i}=h_i$, $p_{i,1-J_i}=1-h_i$.

**Why this substitution is legal.** In the likelihood summand for $H=i$,
every earlier pair is background, including all earlier skipped slots.
The actual earlier readings and the ghost signs are therefore exactly the
background signs defining $J_i$. Later nominations in that summand do not
matter. In particular after a real event, the recursively computed
nominations for later pairs are *counterfactual likelihood coefficients*,
not knowledge that the event moved. At an unobserved event the factor is
one, since the ghost there is background. Predictability and the hard cap
are the only restrictions used on the chosen actions.

For fixed flags, the completed tape has density against iid fair signs,
conditional on $Z$, equal to

$$
1+\sum_{(i,b)\ {\rm read}}
 s_{i,b}\frac{p_{i,b} A_{o_{i,b}}(u)}{4r}\langle v_{i,b},Z\rangle.
$$

It is a **sum**, not a product, because exactly one slot can be informative.
Averaging over $Z$ makes the density one. Thus even after conditioning on
all flags and the old label, the completed tape is iid fair. The posterior
mean of $Z$ given this enlarged transcript is the same signed sum with
$\langle v,Z\rangle$ replaced by $v$. Its squared norm is the improvement
in expected loss over guessing zero. Distinct times' terms are orthogonal
in expectation: after fixing flags, the coefficient of each sign is
determined by earlier signs, so conditioning just before the later sign
kills each cross term. This step would not be justified by unconditional
independence of the observations alone.

Give this transcript to an oracle decoder **only for the lower bound**.
Every actual decoder does at least as badly. The most it can gain is

$$
\frac{1}{16r^2}
 \mathbb E\!\sum_{(i,b)\ {\rm read}} p_{i,b}^2 A_{o_{i,b}}(u)^2.
$$

For every tape the $k$ highest weights are the nominated slots of the first
$\min(k,r)$ pairs, plus the other slots in the last $(k-r)_+$ pairs, in
that order of priority. That priority is *not* the order of execution.
The rankings do not depend on unrevealed flags. Since $A_o(u)\le A(u):=
(4+|u|)/8$, the pathwise upper bound on gain averages to $C_{r,k}A(u)^2$,
with

$$
C_{r,k}=\frac{\sum_{i=1}^{\min(k,r)} E h_i^2+
                  \sum_{i=2r-k+1}^{r} E(1-h_i)^2}{16r^2}
$$

(empty sums vanish). This bound optimizes over all schedules and observation
orientations, not only over the displayed candidate.

**Attainment with no ghost information.** Set $o=\mathrm{sign}(u)$, with
either orientation when $u=0$. Follow the nominated slot in each of the
first $\min(k,r)$ pairs. If $k>r$, also read the alternative in the final
$k-r$ pairs. The previous nominated sign is always known whenever another
nomination matters. Store the data needed to evaluate the posterior sum;
for example, $M\,2^t3^t$ labels after slot $t$ suffice by storing the old
label, pilot bits and trits (skip, negative, positive). The orientation is
recoverable from the old label. At the end output the corresponding
component of the sum. No skipped sign is needed. The same orthogonality,
and $v_q^2=1$, give identical expected losses for each $q$.

**Feedback is necessary.** At $k=r$, even a scheduler given all the flags
in advance but prohibited from using past receipt signs to choose slots
can nominate at most $1+(r-1)/2$ correct slots in expectation. Indeed after
the first pair every $J_i$ is fair conditional on all flags, coins and old
label; if the first pair receives zero, one or two reads, its contribution
is respectively at most zero, one or one. A missed nominee loses at least
$((5/8)^2-(3/8)^2)(1/2)^2/(16r^2)=1/(256r^2)$ in gain. Thus even allowing
a different old encoder and an optimal receipt-aware decoder, the restricted
scheduler loses at least $(r-1)/(512r^2)$ compared to optimal feedback.
The timing advantage is strictly positive for all $r>1$; its *absolute*
size can shrink with $r$.

## 4. Optimal old memory, including arbitrary soft assignments

Let $G(x)=A(x)^2$. Write $v_M=\max E[G(E[X\mid m])]$ for at most $M$
labels. Then $v_\infty=E G(X)=61/192$, $v_1=1/4$, and for **even** $M$,

$$
v_M=\frac{61-M^{-2}}{192},\qquad
R^*_{M,k}=1-C_{r,k}v_M,\qquad
R^*_{M,k}-R^*_{\infty,k}=\frac{C_{r,k}}{192M^2}.
$$

The first three displayed expressions refer to the best controller with
sufficient downstream labels. Section 5 identifies the exact labels at the
important cut $k=r$. For any allowed bit budget, $M=2^B$ means the formulas
cover all $B$, with $B=0$ treated separately. In particular for $k>0$,
zero old bits suffice exactly when the same-budget excess tolerance is at
least $13C_{r,k}/192$; at smaller positive tolerances choose the least $B\ge1$ for which
$C_{r,k}/(192\cdot 4^B)$ does not exceed the tolerance. No finite $M$ achieves zero excess when $k>0$.

**Proof.** The Jensen loss in a cell is its variance divided by 64 plus
$(E|X|-|u|)/8$ conditional on that cell. For a soft assignment $w(x)\in[0,1]$
of mass $p=\int w(x)\,dx/2$, and any $c$, its unnormalised squared error
is at least $p^3/3$. Indeed integrate
$(w(x)-1_{|x-c|\le p})((x-c)^2-p^2)\ge0$ on the real line after extending
$w$ by zero. The equal-mass constant cancels. Equality for $p>0$ forces
that interval, up to null sets. Taking $c=u$ and summing yields a lower
bound $\sum_m p_m^3/192\ge1/(192M^2)$, padding empty labels if necessary.
Equality forces equal masses and no crossing of zero. For even $M$ this is
exactly the partition into $M$ equal intervals, unique up to renaming and
null sets. There are no zero centroids. Private or shared coins cannot
decrease the bound; equality holds for almost every fixed tape.

For completeness, [the reduction note](REDUCTION.md) gives the odd-$M$
scalar solution. No even-$M$ formula is silently extended to all integers.

## 5. Sharp live-state geometry, $k=r$, even $M$

Let $N_t$ denote the number of labels at a cut immediately after slot $t$,
where $N_0$ is the old encoder output. With ingress cap $M$, attaining the
optimal risk is possible **if and only if** each available capacity is at
least the corresponding count:

$$
N_0=M,\quad
N_{2i-1}=\begin{cases}3M\,8^{i-1}&i<r,\\2M\,8^{r-1}&i=r,\end{cases}
\quad
N_{2i}=\begin{cases}M\,8^i&i<r,\\(M/2)\,8^r&i=r.\end{cases}
$$

These match simultaneously. In particular $r=2,M=2$ needs
$(2,6,16,32,64)$, not merely two initial labels. The terminal count
corresponds to $B+3r-1$ bits for $M=2^B$.

**Necessity.** Equality throughout the previous proof forces the old
partition, the unique nominated reads, the maximizing orientation at each
read, and the exact posterior at every terminal transcript of positive
probability. This holds for almost every fixed random tape. Under the fair
null, every tuple of triples $(J_i,s_i,C_i)$, where $s_i$ is the nominated
sign, has probability $8^{-r}$: $D_i$ is fresh and the current sign is
fair. These triples are realizable without seeing the ghost tape. The
terminal vector is

$$
z_*=\frac{A(u)}{4r}\sum_{i=1}^r h_i s_i v_{i,J_i}.
$$

It identifies $|u|$ and **all** the triples. Project onto the first two
Walsh directions. The active direction and sign identify $J_1,s_1$,
and $A(u)h_1$ identifies $C_1$ because $(5/8)(11/16)<(1/2)(15/16)$;
it then identifies $|u|$. Project onto $w_2,w_3$ and divide by the
known scale $A(u)/(64r)$. Each projection is an integer multiple of 10
plus signed digits

$$
\sum_{i=2}^r d_i\,8^{1-i},\qquad d_i\in\{-2,-1,0,1,2\}.
$$

A difference of such fractional tails is at most $4/7<1$. If integer
parts agree, the first differing digit dominates all subsequent differences
by a factor with residual at least $1-4/7=3/7$. The two digit strings
identify the slot, sign and tag of each later pair. Thus terminal posterior
vectors are pairwise distinct except for the sign of $u$, and equiprobable.

After a nonterminal completed pair, any two prefixes disagreeing on a
recorded triple or $|u|$ require different terminal vectors for **every**
common continuation. The same future pilots and receipt signs can be
coupled under the null. Opposite old signs with identical magnitudes still
require different future orientations. Merging either kind of prefix is
impossible; the next actions and outputs of a merged state would agree on
a common continuation. This yields $M8^i$ states. After an early slot the
possibilities are “waiting for late”, “early sign negative”, “early sign
positive”. Waiting and done require different next actions, and opposite
early signs require different terminal vectors. The old sign is still
needed except when the final measurement has already happened. This gives
the two intermediate counts. The argument uses the average over queries;
the worst fixed query achieving its optimum also attains this average.

**Sufficiency and precision.** Retain exactly the descriptors in this
count and drop the old sign as soon as no orientation is needed. A
transition can be implemented by a finite table. The old encoder needs only
rational threshold comparisons; all terminal forecasts have common
denominator $512rM\,8^{r-1}$, so the signed integer numerators and
denominator use $O(r+\log M+\log r)$ bits each. There is no hidden
real-valued belief register, uncharged sign, random seed or action log.
Claims concern state cardinality, not gate count, code size or minimum
scratch-space complexity.

**Not just a formal equality point.** For a fixed finite instance, reducing
any required capacity produces a strictly positive loss gap. To see
attainment of the constrained infimum, remove randomization for average
risk by fixing a tape; bounded capacities give finitely many deterministic
transition tables, and even an unbounded cut can be restricted to its
finite set of input histories. Terminal forecasts form a compact cube.
For a fixed downstream table and forecasts, choose the best initial label
separately at each $x$ (taking the first minimizer). The pointwise minimum
of finitely many continuous losses varies continuously in forecasts after
integration by bounded convergence. A minimum exists and cannot attain
the just-proved optimum with a missing label. This does not assert a
uniform gap as $r$ grows; see Section 7.

## 6. Observation exchange, with a different budget comparator

Here the target is the full-$X$ risk **at $r$ paid reads**, while the
compressed controller may spend $r+u$ reads on the same clock. This is not
a same-budget excess. Define

$$
S=256\sum_{i=1}^r E h_i^2,\qquad
T(u)=256\sum_{i=r-u+1}^r E(1-h_i)^2.
$$

The smallest extra count is the first integer $u\in[0,r]$ with
$T(u)\ge\theta S$, or infeasible, where
$\theta=13/48$ for $M=1$ and $1/(61M^2-1)$ for even $M$.
This follows by rearranging $v_M(S+T(u))\ge v_\infty S$.

Each first-pair contribution is 173 to $S$ and 13 to $T(r)$.
For $i\ge2$ and $z=8^{1-i}$ the two contributions are
$100+30z+5z^2/2$ and $36-18z+5z^2/2$, respectively.
Thus $48T(r)-13S$ increases strictly with $r$, is negative at 5 and
positive at 6. With zero old bits, matching or exceeding the reference
using all reads is feasible exactly for $r\ge6$; for $1\le r\le5$ even all reads are insufficient.
For even $M\ge2$, one extra read suffices iff
$M^2\ge(1+S/T(1))/61$. Geometric sums give
$100r+73\le S<100r+78$ and $36u-26<T(u)\le36u$, whence when feasible,

$$
u_{\min}=\frac{25}{9}\theta r+O(1).
$$

The leading coefficient is $325/432$ with no old bit and $25/2187$
with one old bit. With ordinary $B$-bit old memory, about
$\tfrac12\log_2 r+O(1)$ bits suffice to need just one extra read.
The extra reads are not unpriced improvements: all timing, slot and
noise rules are unchanged and downstream labels must still suffice.

| $r$ | Extra reads, $B=0$ | $B=1$ | $B=2$ | $B=3$ |
|---:|---:|---:|---:|---:|
|5|infeasible|1|1|1|
|6|6|1|1|1|
|100|76|2|1|1|
|1,000|753|12|3|1|

## 7. Robust lower bound against changes in the strategy

Fix $k=r$ and even $M\ge2$. Let $\delta$ be the average squared loss
above $R^*_{M,r}$. Compare an arbitrary policy to the ideal signed sum
$z_*$ at **that policy's own old centroid**, on its completed fair tape,
not to a pointwise full-$X$ oracle. Condition on independent coins.
Let $z$ be the enlarged-transcript posterior of the actual policy and
$f$ its four forecasts. Average over all tapes, old labels and pilots.

The excess decomposes into a nonnegative old-encoder gap, the acquisition
gap $D=E(\|z_*\|_Q^2-\|z\|_Q^2)$ and the decoder gap
$E\|f-z\|_Q^2$. On a shared nominated read, the two signed coefficients
agree in direction, with actual amplitude between zero and the optimal
one. Its squared difference is bounded by the difference of squares.
For missed nominees and off-nominee substitutions the number of the latter
cannot exceed the former. The squared weights, in the same units, are at
least 25 for each miss and at most 9 for each substitution. The ratio of
their summed squared differences to the loss is at most
$(25+9)/(25-9)=17/8$. The same fair-tape isometry as in Section 3 applied
to the **difference** of predictable sums gives

$$
E\|z_*-z\|_Q^2 \le (17/8)D,\qquad
E\|f-z_*\|_Q^2\le(25/8)\delta.
$$

For the latter inequality use
$(a+b)^2\le(25/8)a^2+(25/17)b^2$ componentwise.
This comparison is what permits a packing argument without assuming the
policy followed the proposed schedule.

After pair $i\ge2$, condition on the old message, coins, and the entire
**future** pilot and sign tape. It is independent of the past under the
fair null. The ideal triples of pairs $2,\ldots,L+1$, $1\le L\le i-1$,
give $8^L$ equiprobable classes. Distinct classes imply separation in at
least one of the $w_2,w_3$ projection coefficients by

$$
d_L=\frac{3}{896r}8^{-L},
$$

using $A(u)\ge1/2$ and the digit argument in Section 5, even if all
unconditioned other triples vary. The future actions and forecasts of a
deterministic controller on this fixed future tape are functions only of
its current label. A ball of radius $d_L/2$ about one forecast can cover
at most one class, since each projection is 1-Lipschitz in the chosen
norm. If the label capacity is at most $8^L/2$, at least half the mass
has squared error $\ge d_L^2/4$. The comparison proves

$$
N_{2i}\le8^L/2\quad\Longrightarrow\quad \delta\ge d_L^2/25.
$$

Here $N_{2i}$ now denotes the available capacity. Equivalently
$N_{2i}=\Omega(\min\{8^{i-1},1/(r\sqrt\delta)\})$ for positive excess,
with an absolute constant. The same proof works at the intermediate
cut after the next early slot by conditioning on its remaining future.
Nothing requires the controller to retain any particular old code or
measurement sequence.

Conversely, keep the optimal old code, all nominated reads, and the first
$L$ full triples, $1\le L\le r$. For subsequent pairs, keep the two
integer signed slot counts (each in $[-r,r]$) and last nominated sign to
continue, replacing each late reliability by $10/16$ **only in the final
forecast**. A bounded pending flag/sign handles a half-complete pair. This
uses at most $6M8^L(2r+1)^2$ live labels and has exact extra loss

$$
\delta_L=\frac{v_M(5/2)}{4096r^2}
            \sum_{j=L}^{r-1}64^{-j}.
$$

This follows by orthogonality of the omitted signed terms, with
$E(1+C)^2=5/2$. In particular $\delta_r=0$. Choosing $L$ to meet a
positive tolerance proves the leading live-bit claim above, with additive
logarithmic terms, not a constant-factor claim for state counts. The
shrinking excess scale is essential: even the total attainable improvement
above guessing zero is $O(1/r)$ here.

## 8. A joint handoff theorem, not an independence assumption on memory

Take several independent packets with budgets $k_j=r_j$, even nominal
old capacities $M_j$, and exact target $R^*_{M_j,r_j}$ for each packet
(average over its four queries, or worst fixed component). Only at the
very end is the packet and query revealed. The measurement caps are
per-packet. On each ingress the controller may jointly re-encode its
previous state and the new independent calibration; there is **one**
storage budget, not two protected registers. Set $P_0=1$ and

$$
P_j=P_{j-1}(M_j/2)8^{r_j}.
$$

Impose the global ingress cap $P_{j-1}M_j$ for packet $j$. Then every
cut in its optimal local profile in Section 5 requires exactly
$P_{j-1}$ times the listed labels, simultaneously achievable.

Induct on packets. Earlier posterior-vector tuples must be recoverable at
the end, since earlier packets are at the exact Bayes boundary. Independent
future data can at most randomize their decoder, not improve it; equivalently
condition on the complete future tape to see that exact posterior outputs
are still required. Two distinct earlier tuples cannot share a reachable
current state: give them the same future calibrations, pilots and signs.
Consequently, at the new ingress, the sets of labels available to different
earlier tuples are disjoint up to null sets. By the first-packet proof the
earlier tuples are equiprobable, initially just one. Let $m_z\ge1$ be the
actual number allotted to earlier tuple $z$; the total is at most
$P_{j-1}M_j$. Conditioned on $z$, past aliases merely randomize the new
encoding, by independence from the new packet. The universal soft-cell
lower bound (valid for **any** integer number of cells) gives new excess
above its full-$X$ reference at least

$$
\frac{C_{r_j,r_j}}{192 P_{j-1}}\sum_z m_z^{-2}
\ \ge\ \frac{C_{r_j,r_j}}{192M_j^2}.
$$

Strict convexity forces every $m_z=M_j$ for equality; then each conditional
packet is itself at its exact optimum. Hence its full cutwise converse
applies separately. Its terminal vectors are uniform, independently of the
previous tuple, completing the induction. Conditioning at the outset on
fixed independent random tapes is harmless: each stage attains its lower
bound for almost every tape by the previous stage's equality. Conversely
the product controller retaining the previous posterior vectors and the
current optimal descriptors meets every bound. This is **not** proved for
correlated packets, a shared reassignable read cap, or arbitrary slack
tradeoffs between packets.

## 9. What the result does and does not establish

The theorem derives an optimal causal strategy, a converse and a
simultaneous finite implementation from one strictly noisy model class.
The special one-event geometry is doing work. The distribution and digit
tags are designed, not a natural law extracted from devices. The four
queries are fixed in advance as a family, not arbitrary adaptive
multi-round dialogue. Errors are expected squared forecasts. The
precision law bounds post-read memory at positive slack; it does not
exactly classify every undersized profile. The primitive unit is a paid
read, not joules. Independent replication has hypotheses. No claimed new
RF result, general physical theorem, priority determination or prospective
test has been supplied.
