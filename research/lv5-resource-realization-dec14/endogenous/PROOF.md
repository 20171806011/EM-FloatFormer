# Controlled receipt availability: a sharp label–reachability law

## 1. Observation and physical contracts

A payload bank contains $Y=(Y_1,\ldots,Y_n)$, independent uniform
$q$-digit receipts, $q\ge2$. They are immutable: repeated readings
never refresh the payload noise. The bank is initially readable.
Before it becomes locked, the agent may read the whole bank and
one old pilot $P$. During navigation it can retain only one of
$K=q^k$ labels from this first seal. In Sections 2–4, $P=J$, where
$J$ is an observed finite physical mode with prior $\pi$,
independent of $Y$. In Section 5 the initial pilot is a noisy
finite observation of $J$, still independent of $Y$.

At each navigation step the agent gets only authorized bounded
**mode** observations, such as a comparator bit or a lock response.
Their deterministic value, and the next observable instrument state,
may depend on $J$ and previous controls. No new payload observation
is available until the bank opens. There is a hard meter on actions
and mode observations. On opening, the payload read window is large
enough to acquire all $n$ receipts before the final seal. If the
bank never opens, no reacquisition is allowed. The bank latch is
observable; it is a specified one-bit instrument state, not an
unlimited actuator tape. No output, previous action log, or
writeable environment outside the declared mode observations may
be read later. The method is valid against any implementation of
a controller that fits these budgets. A public independent seed
and stage clock are allowed as in the fixed-calendar theorem.

All synthesis below keeps the first label in $k$ persistent
$q$-slots. If comparisons are used, allow a stated scratch buffer
for their finite replies (e.g. $\lceil h\log_q2\rceil$ slots for
$h$ binary replies), or equivalently charge the same information
in the stage control state. A prescribed navigation policy must
fit the declared scratch cap. The latch flag is paid independently
of these payload/label slots (one binary flag, or one $q$-slot).
At the final seal reserve $n$ payload slots plus this flag; on
failure use at most $\min(n,k)$ old slots, or allocate
$\max(n,k)$ for the general weighted-bin variant. Section 5
additionally pays $\lceil\log_q M\rceil$ final pilot digits.
The initial pilot itself is a finite read, not a free public
real-valued condition. Computation inside a transition is not
charged; no assertion here about its implementation cost.

A test is revealed **after** the last seal and does not modify the
stored state. All test targets are conditionally independent of
mode/navigation given the relevant payload receipts. Expected
risk is unconditional over modes, receipts, independent coins,
and target noise; this is not a worst-branch risk requirement.
The benchmark is the **same full history**, which already contains
the old payload from initial acquisition. It sees neither the
unrealized latent target nor a new sensor unavailable to the
agent. We subtract this benchmark action's Bayes risk.

For Sections 2–4, use a suite of joint tests satisfying the previous
**modular raw gains and weighted entropy condition**. For a test
$j$ on a subset $B_j$, weights $c_{ji}\ge0$ are its explained excess
risk from a stored raw receipt, averaged over receipt values. If
all but a set $D\subseteq B_j$ are retained, excess risk is exactly
$\sum_{i\in D}c_{ji}$. And under any joint posterior $\mu$, the
Bayes excess is at least
$$
\sum_{i\in B_j} c_{ji}H_q^\mu(Y_i\mid
          \text{preceding receipts in decreasing }c_{ji}\text{ order}).
$$
Here $H_q=H/\log q$. This includes arbitrary overlaps of independent
product targets, scored by full joint log loss, from the earlier
noise-certified receipt channels. For instance with $q=3$, a
strictly noisy hidden target is a random two-element set containing
a uniform old receipt. The joint test of $n$ independent
such targets has full-history risk $n$ bits and
$c_{ji}=\log_2(3/2)$ for each scored coordinate. This is not a
noiseless decoder with a nuisance variable: every target still
has two possible latent sets after its receipt is known.

## 2. Modal coverage determines the exact common risk region

Fix a set $\mathcal U$ of success sets: for each feasible navigation
program run with **one** fixed initial label and seed, put in
$\mathcal U$ the modes on which it opens. Its program can branch
on all the paid mode observations before unlock. These sets are a
property of physical reachability and the hard action/scratch
meters, not of the payload codec. Define
$$
C_K=\max_{U_1,\ldots,U_K\in\mathcal U}\pi(U_1\cup\cdots\cup U_K).
$$
Repetitions are allowed. A no-action program may be included.
This representation can be used with a physical planner to
derive the success sets; it is not claiming a fast method for
arbitrary controlled systems. Sections 3 and 5 give explicit
non-enumerative descriptions in different structural classes.

**Theorem.** The target excess ceilings $(e_j)$ are feasible if and
only if there is a **single** vector $f$ with
$$
0\le f_i\le1,\qquad \sum_i f_i\le k,\qquad
e_j\ \ge\ (1-C_K)\sum_{i\in B_j}c_{ji}(1-f_i)
\quad\text{for every }j.                 \tag{1}
$$
We may replace $k$ by $\min(k,n)$. The action and writing policies
are chosen by this result, not assumed fixed. In particular, for
one homogeneously weighted joint or summed test with price $c$,
the optimum is $(1-C_K)c(n-k)_+$. This is a sharp positive-error
region, even when the physical target channels are noisy and
non-erasure. The formula assumes expected, not pathwise, test
regret.

**Single-cut resource fact.** For any coded $k$-digit label about
a uniform independent bank, all certified late tests simultaneously
have Bayes excess at least the weighted misses of one vector of
total occupancy at most $k$. To see this, given the label expose
all receipts in one fixed order, and charge each coordinate its
conditional entropy at exposure. The sum of charges equals the
full posterior entropy, at least $n-k$. For any subset, the sum
of charges belonging to it is at most its conditional entropy:
each newly exposed coordinate in that subset contributes exactly
its entropy to the drop, while all other drops are nonnegative.
Summing this bound over the high-price prefixes for each test,
with nonnegative price increments, proves the claim with $f_i$
equal to one minus the charge on $i$. This is the one-seal
special case of the common suffix-tape proof. Conversely every
such $f$ is realizable as marginals of a distribution of subsets
of size at most $k$, because the cube with the integer sum cap is
the convex hull of its zero-one points. An elementary proof
pairs two fractional coordinates and rounds in opposing
directions while preserving their sum; for one fractional
coordinate, round it alone, since the other coordinates and
capacity are integral. Test risks for this mixture are the
weighted misses by modularity.

**Lower bound for one causal agent.** Fix all of its independent
coins. For each possible initial label the subsequent navigation
up to unlock is a *mode-only* process. The policy can overwrite
state, but every decision until unlock is still dictated by the
initial label, legal mode observations and program. Hence this
seed specifies at most $K$ success sets; their union has
mass at most $C_K$. For every **uncovered** mode, the bank stays
unreadable for all possible labels. Even giving the decoder the
mode and entire paid navigation history, that history is
determined by the initial label, mode and seed. Conditioning on
a fixed uncovered mode and seed does not change the uniform
payload prior. Apply the single-cut fact separately to each
such event. The same vector there works for all the tests.
Average these vectors over uncovered modes and coins,
conditioned on being uncovered. Budget and the linear miss
constraints are preserved. If the total unserved mass is
$\vartheta$, we have lower bounds $\vartheta$ times each weighted
miss, and $\vartheta\ge1-C_K$. Covered paths contribute
nonnegative excess because the reference already knows the
whole bank. If $\vartheta=0$ then $C_K=1$ and there is no
lower restriction. Crucially, do not condition on **actual**
failure in a partly covered mode: it can select a nonuniform
payload through the chosen label. Dropping that contribution
is valid here because it is nonnegative and our construction
makes every covered mode succeed.

**Upper bound and routing.** Freeze a maximizing suite of
$K$ programs. On a covered mode the old pilot allows the encoder
to write any one label whose program will open the bank. Use the
resulting full reread and Bayes decision. On an uncovered mode
none of the labels can open the bank; write a raw subset encoding
drawn from the independent seed using the $f$ above. There are
at most $q^k$ payload words per seeded subset, fitting the very
same $K$ labels already used as route IDs. On terminal failure
interpret the retained label as this payload encoding. The
latch differentiates success and failure; no latent mode or
extra routing register is required on failure. Success does
not expose the target itself and incurs exactly the benchmark
risk. This attains the whole profile (1).

**Direct sector attempts.** With at most $h$ attempts per label and
no mode data other than hit/miss, each label has a fixed all-miss
list of at most $h$ unlock actions. If any action set can be tried
at any step, $C_K$ is exactly the largest union mass of at most
$Kh$ admissible action sets: concatenate the lists for the upper
bound and split a maximizing collection into $K$ blocks to attain
it. For one attempt targeting one specific mode, this is simply
the sum of the largest $\min(M,Kh)$ mode probabilities among $M$
modes. Geometry that restricts routes changes the admissible
success sets and may no longer allow arbitrary factoring of
the budget into $Kh$ free actions.

## 3. Exact feedback advantage for one ordered physical mode

This time the allowed navigation consists of $h$ measurements
of a binary threshold $1_{\{J\ge a\}}$ on an ordered mode axis
and **one** subsequent unlock command that names a single mode.
Each comparison is paid. The terminal latch tests the command
against $J$; it is not another free comparison. No direct
latch attempts precede the comparisons. Compare two admission
rules: thresholds can be chosen from previous replies, or all
thresholds must be precommitted. In the latter case the final
unlock command can still depend arbitrarily on the complete
reply vector. Both use the same pilot and final tests.

Under feedback each retained label defines a binary tree of
height at most $h$. At most one distinct mode can accept the
final command at each leaf; hence each label covers at most
$2^h$ modes. Conversely, for any ordered block of up to $2^h$
specified modes, repeated median thresholds isolate its true
member if it lies in the block, irrespective of gaps between
selected modes. Guess that member at the leaf. This uses at
most $h$ comparisons and succeeds precisely on the selected
modes (even if outside modes share a path). With fixed
thresholds a mode axis is partitioned into at most $h+1$
intervals of identical replies. At most one mode can be
successfully guessed per interval. Place a threshold at each
chosen mode except the first within the label's sorted block
to achieve the bound $h+1$.

Partition the most likely $K\,2^h$ or $K(h+1)$ modes, clipped
at $M$, into such label blocks (ties arbitrary). Write
$S(s)$ for the sum of the largest $\min(s,M)$ probabilities.
Then **exactly**
$$
C_K^{\rm adaptive}=S(K2^h),\qquad
C_K^{\rm static}=S(K(h+1)).
$$
Combined with (1), this yields both the optimal use of old
memory and the new measurements. It is not just a comparison
of branch strategies chosen in advance by the analyst.
For uniform $M=2^{11}$ modes with $K=1$, eleven adaptive
comparisons permit the full noisy-score benchmark; eleven
static thresholds unlock at most 12 modes and leave at least
$(1-12/2048)$ times the whole prior payload excess. This
uses the same noisy test law, prior, comparison costs, pilot
and reference in both systems.

## 4. Why fixed-depth branch summaries do not glue

For arbitrary $d\ge2$ let $J$ be a hidden binary mode vector
with a uniform even-parity law in one system and a uniform
odd-parity law in another. Its original calibrated pilot
gives the mode (charge $d$ bits initially). The admissible
attempt $i$ unlocks iff $J_i=1$. Same payload, same certified
noisy test, same resource contract.

The projections of the two mode laws onto **any fewer than
$d$ distinct action outcomes are identical**, uniformly
distributed. A flip at one unobserved coordinate is a
measure-preserving bijection between the two fibers. This
also gives identical transcripts of adaptive gate probing
up to that length when there is no extra conditioning on
the old pilot. Thus all unconditional one-step and
bounded-depth fixed-outcome summaries coincide, with the
same gate marginals.

With a union of $s<d$ different commands, each coverage is
$1-2^{-s}$. At $s=d$ the odd system has no all-closed mode and
coverage is 1. The even system has the all-closed mode with
mass $2^{-(d-1)}$. When $Kh\ge d$ and $k<n$, (1) therefore gives
a strictly positive floor in the even system and zero excess
in the odd. This is a missing high-order structure in **reachability**,
not an altered loss, noisy transmission parameter or inference
model. Condition on the actual saved pilot and admissible shared
label strategies to distinguish them. An independent mixture of
“optimal actions for each branch” need not be a valid implementation.

**A boundary beyond this theorem.** Independence of mode and
payload cannot be dropped. With one fair bit $Y$ and one latch
that opens iff $J=0$, choose that attempt with zero retained
bits. If $J=Y$ then the paid latch reply itself identifies $Y$,
even when the bank stays closed. If $J$ is an independent
fair bit, the closed branch leaves $Y$ uninformed, despite the
same latch marginal. The availability channel in the former
case is also a sensing channel for the payload; merely measuring
its reach probability misses what was learned.

## 5. A genuinely noisy pilot: exact occupancy optimization

This section drops the perfect-old-pilot premise but keeps the
same paid terminal latch and all payload information rules.
It uses an entropy-exact **joint** payload test: report the
distribution of the whole bank under log loss, so Bayes excess
is $H_q(Y\mid\text{final state})$. The formula also applies to
a separately announced erasure of the entire target, independent
with probability $1-\gamma$, and revealing $Y$ otherwise: the
excess is then $\gamma$ times this entropy and the oracle risk is
the tag entropy. This section does **not** assert that the formula
with arbitrary bin sizes remains exact for every certified
non-erasure test of Section 2.

Let the true mode $J$ be uniform among $M\ge2$ sectors and let
the old immutable pilot $P$ satisfy
$$
\Pr(P=J\mid J)=1-\eta,\qquad
\Pr(P=p\mid J)=\eta/(M-1)\quad(p\ne J)
$$
for $0\le\eta\le(M-1)/M$. The agent initially sees $P$, not $J$.
Only at the final seal is it permitted to **reread this same
pilot** (one mode receipt in $\lceil\log_q M\rceil$ digits).
This reread is paid and arrives too late to steer navigation.
Before it there are $h\le M$ direct sector attempts and only
unlock/failure replies. We may take all-miss lists of $h$
distinct attempts: add any unused sector if the list was
shorter, and ignore the added possible success if desired.
All miss routes are predetermined by the **retained label**,
not by a free second copy of the old pilot.

There are $N=q^n$ equiprobable payload words. For each label $m$
its frozen menu is a set $L_m$ of $h$ sectors. Given pilot $p$,
conditional failure has weight
$$
w_{pm}=\Pr(J\notin L_m\mid P=p)=
\begin{cases}
\alpha=\eta(M-h)/(M-1),&p\in L_m,\\
\beta=1-\eta h/(M-1),&p\notin L_m .
\end{cases}                                  \tag{2}
$$
On failure, the decision maker sees the retained label and, by
reacquisition, $p$. Fix all independent coins. Given $P=p$
and label $m$, the failed route contains no further information
about $Y$: its world dependence is only through $J$, independent
of $Y$ given $p,m$ (the initial label used only $p,Y$). Any
available paid transcript under this condition has the same
independence. Randomized label updates cannot improve on giving
the decoder the original label and the coins. Denote by $x_m$
the number of distinct payload words assigned to $m$ for that
specific pilot. The Bayes posterior on a failed bin is uniform
on those $x_m$ words. On success the full payload is available.
Thus for fixed menus the exact conditional excess at pilot $p$
is the optimum
$$
F(d_p)=\frac1N\min_{\substack{x_m\in\mathbb Z_{\ge0}\\\sum_m x_m=N}}
   \sum_m w_{pm}\,x_m\log_q x_m,\qquad
d_p=|\{m:p\in L_m\}|,                          \tag{3}
$$
where $0\log 0=0$. Every integer partition is implementable:
choose any fixed enumeration of the words, assign consecutive
blocks of the declared sizes for this pilot, and on failure
recover the correct bin by the paid final pilot and label.
One controller uses all these pilot-indexed codebooks and the
single suite of $K$ menus. No public or private randomization
can improve optimal expected scalar loss; condition on the
coins first and average the deterministic lower bound. No
unpriced label, route log, or initially unknown posterior is
assumed available then.

**Exact optimization over words without enumerating encoders.**
For a bin with weight $w$, place increments
$$
w\big[(x+1)\log_q(x+1)-x\log_q x\big],\qquad 0\le x<N .
$$
They are nondecreasing. Take the $N$ smallest increments over all
bins, with earlier increments in a bin preceding later ties; every
chosen subset is an initial segment of that bin. This realizes
(3). Equivalently, a finite threshold between the last admitted
and first rejected increment yields zero dual gap. If all $KN$
increments have been used there is no upper constraint on the
threshold. Writing
$$
D_a(\lambda)=\max_{x=0,\ldots,N}\left[\lambda x-a x\log_q x\right],
$$
we have exactly
$$
N F(d)=\max_\lambda\{\lambda N-dD_\alpha(\lambda)-(K-d)D_\beta(\lambda)\}.
$$
The lower bound follows by summing the $K$ one-bin dual
inequalities, and the threshold attains it. As a supremum of
affine functions of $d$, it is discretely convex.

There is also a short numerical route independent of scanning
the word space. For $\ell$ bins with identical weights and
total occupancy $x$, balanced counts minimize the convex
cost, giving
$$
T_\ell(x)=(\ell-r)s\log_q s+r(s+1)\log_q(s+1),
\quad s=\lfloor x/\ell\rfloor,\quad r=x-\ell s .
$$
Let $T_0(0)=0$ and all other arguments infeasible. To evaluate
(3) minimize $\alpha T_d(x)+\beta T_{K-d}(N-x)$
over integer $x$; the forward differences are nondecreasing,
so binary search for their sign suffices. This is an exact
characterization with exact comparisons, not a bit-complexity
guarantee for arbitrary real input probabilities.

**Exact optimization over shared routing.** Since every menu has
$h$ sectors, $\sum_p d_p=Kh$. Discrete convexity implies the
minimum average loss is attained when these degrees differ by
at most one: if $d_i+1<d_j$ then moving one from $j$ to $i$
does not increase total loss. The balanced degrees are feasible
jointly, with explicit menus
$$
L_m=\{(mh+s)\bmod M: s=0,\ldots,h-1\},\qquad 0\le m<K.
$$
Each menu has distinct sectors, and the first $Kh$ nonnegative
integers give precisely these cyclic visit counts. If
$a=\lfloor Kh/M\rfloor$ and $r=Kh-aM$, the optimum is therefore
$$
\boxed{\frac{M-r}{M}F(a)+\frac rM F(a+1)}
$$
with the second term omitted if $r=0$. Randomizing menu
assignments, using all actions with the same unconditional
prior success, or optimizing each pilot separately cannot
beat this shared incidence bound. The optimal bins in
(3) need not be raw packets, and the same memory symbol
does not have to represent the same range of payload words
for two different old pilots. The decoder's paid pilot
reread is precisely what allows that contextual interpretation.

### Exact small instance with no noise-free steering

Use $M=3$, $h=1$, $\eta=1/4$, a binary two-bit payload so $N=4$,
and one retained bit so $K=2$. Then $\alpha=1/4,\beta=7/8$.
Two distinct menus give degrees $1,1,0$. For $d=1$ the
cheap bin has three words and the expensive bin one, which
one verifies by the integer occupancy choices $0,\ldots,4$.
For $d=0$ the bins have two each. The optimum is therefore
$7/24+\log_2(3)/8$, about $0.489787$ bits. In a narrower
model retaining one raw payload bit (possibly chosen from
the old pilot) or no payload bit, a given pilot can only
allocate counts $(2,2),(4,0),(0,4)$. It may still choose the
label using the pilot when no payload bit is retained. Best
conditional raw losses for degrees $0,1,2$ are respectively
$7/8,1/2,1/4$. Distinct menus give the best average $5/8$;
duplicating a menu gives $2/3$. This compares under the
same route, memory, mode-reply and pilot-reread resources.
Finite code, not an asymptotic or a heuristic.

At chance pilot $\eta=(M-1)/M$ the two prices coincide and
the only useful route coverage is $h/M$; cost is
$(1-h/M)(n-k)_+$ in $q$-digits. At $\eta=0$ this model
recovers the direct-sector specialization of the perfect-mode
result (which did not require the paid terminal pilot).
In all cases every fixed attempt has the same unconditional
prior success $1/M$. That marginal is insufficient; what
matters is **conditional failure on the old pilot and
how many shared labels can implement those kernels**.

## 6. What these results do and do not establish

This is a causal access theorem, not full optimal control under
partial observation. It joins policy and storage where navigation
controls an **all-or-nothing separated payload bank**. It also
exhibits a sharp gap to fixed actions under read feedback.
Arbitrary paid payload reads during navigation, independent
fresh observations each time, correlation between payload and
mode, non-modular tests, a hidden transcript constraint, an
unrevealed query used as a control input, or arbitrary
worst-mode loss need a different argument. In particular the
imperfect-pilot formula requires the explicitly metered terminal
reread, not a freely inferred copy of $P$. The finite results
are analytic and synthetic, not evidence of a physical host
or energy savings. No priority claim.


For orientation, [Hansen's finite-state POMDP controllers](https://arxiv.org/abs/1301.7380)
address policy search with bounded state; our reachability decomposition
is for the specified locked-bank interface. [Dasgupta's decision-tree
view of active learning](https://cseweb.ucsd.edu/~dasgupta/papers/greedy.pdf)
provides general context for the comparator example. The logarithmic-loss
identity is standard in [Courtade and Weissman](https://arxiv.org/abs/1110.3069).
The outer union-mass operation is the usual submodular coverage geometry
([Nemhauser, Wolsey, and Fisher](https://doi.org/10.1007/BF01588971));
the result here is the exact connection to the *same bounded payload
label* and the resulting joint risk, rather than a new set-cover
algorithm or novel binary search.
