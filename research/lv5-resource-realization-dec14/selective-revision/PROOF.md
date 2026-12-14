# Coherent selective revision: support, writes, and late-evidence memory

## 1. Contract: correctness is not noninterference

Let $\Omega$ be a declared finite world support. A probability vector
$p$ on $\Omega$ is an old posterior. A finite set of labeled live
views $\mathcal V$ stores $Qp$, where $Q$ is a known linear map
with one vector block $Q_vp$ per table $v$. Examples are complete
marginal distributions on overlapping subsets, or selected event
probabilities. Multiple copies with different query addresses
count as different tables. A query decoder **returns its own table**:
it does not read a hidden version flag, shared correction, raw
history, or another table. In particular table representations
cannot carry covert auxiliary bits outside their prescribed values.
An atomic batch physically replaces a subset of whole tables;
no user-visible query can observe a partial commit within that batch.
Count one write per overwritten table, not one byte or one bit
per probability value. A fixed positive table weight can instead
be charged against each batch and total.

A late evidence receipt has a known positive likelihood function on
$\Omega$. The endpoint $q$ is the posterior the full-history observer
would form using the **same** receipt. Both endpoints have full
support on $\Omega$; $\Omega$ may itself enforce hard structural
relations. Positivity is a relative-interior premise, not a
requirement that excluded worlds acquire artificial probability.
Every intermediate live vector must be $Q\tilde p$ for **one**
probability distribution on $\Omega$. This is stronger than
per-table normalization or pairwise agreements on a cyclic family.
A specified set of protected views must equal $Q_vp$ at every
commit, not merely at completion. If their true endpoints differ,
endpoint correctness and that requested protection conflict,
irrespective of the budget. Assume hereafter that they agree.
For full marginals we normally protect all unchanged view values.

Intermediate values need not be exact Bayes answers for the
completed receipt. They are coherent partial deployments; the
controller can identify that a revision is in progress separately.
Demanding the *full* new posterior as soon as the receipt arrives,
or forbidding any intermediate except actual Bayesian fractional
strengths on one specific likelihood path, is a stronger problem.
A last-assignment-only scorer is also a different problem: it can
tolerate all of the inconsistent partial writes we exclude.
The old safe-revision row-scheduling question was about anticipation
of which correction is true; here the report determining both
endpoints has already arrived. The obstruction is what **can be
committed coherently**.

Reads and memory are separate resources. During a live query one
local table is read. To construct an update from a finite old-state
code as in §6, the updater may read each old table once, its
auxiliary label once, and the one new report. It may use explicitly
allocated finite scratch to form the new values and execute a
deterministic plan. No further physical probes or old receipts are
assumed. Multiple reports are processed serially, with a settled
revision and auxiliary code before the next report. Claims under
strictly fewer updater reads, overlapping concurrent revisions,
or a bit-flip rather than table-commit meter need additional models.
The numerical results below use rational parameters and finite
buffers; continuous probabilities in the theorem do not imply a
finite-bit exact representation of an arbitrary real prior.

## 2. Exact minimal peak for arbitrary linear views

Let $V_0=\{u\in\mathbb R^\Omega:\sum_xu(x)=0\}$.
For a write set $J\subseteq\mathcal V$ define the linear space
$$
E_J=\{u\in V_0:\ Q_vu=0\text{ for each }v\notin J
                \text{ and each protected }v\}.
$$
Its output image $Q E_J$ is the coherent protected direction
space supported on $J$. At peak budget $b$ let
$$
E(b)=\sum_{J:\,|J|\le b}E_J,\qquad
\Delta=Q(q-p).
$$
For a weighted meter replace the condition by the corresponding
weight bound. Then a finite coherent protected deployment
at peak $b$ exists **if and only if**
$$
\boxed{\Delta\in Q E(b).}                          \tag{1}
$$
This is a linear-space certificate, not a search over update policies.
For general view matrices finding the small-support directions may
itself be combinatorial; §3 gives an explicit formula with no support
enumeration for marginal tables. The theorem concerns some finite
number of commits, with an explicit upper bound below, not an
unclaimed solution at every fixed deadline.

**Necessity.** For each intermediate live table vector choose an
extending law on $\Omega$. The difference of any two successive
extending laws lies in $E_J$ for the actual written $J$, irrespective
of whether the extending laws are unique or whether the controller
really represents one. These directions telescope in live output
space to $\Delta$. If the actual table-write path uses redundant
metadata writes, removing them cannot invalidate this lower bound.

**Sufficiency.** Use ordinary linear algebra to select a decomposition
$$
q-p=u_1+\cdots+u_L,
$$
with each $u_j$ in an $E_{J_j}$ of admissible batch size. This is
possible under (1): first lift a decomposition of $\Delta$, then
append its difference from $q-p$ in $\ker Q\cap V_0=E_\varnothing$.
Invisible directions are not physical table writes. Let
$$
a=\min_x\min(p(x),q(x))>0,\qquad
B=\max_{x,s}\left|\sum_{j\le s}u_j(x)\right|.
$$
Choose an integer $N>B/a$. In each of $N$ macrosteps, in a fixed
order apply every $u_j/N$. The endpoints of macrostep $t$ lie on
$p+(t/N)(q-p)$; within a macrostep every entry is at least
$a-B/N>0$. Normalization and protected values are preserved.
Writing only $J_j$ changes the visible state to the next coherent
table vector. Thus at most $N L$ commits and
$N\sum_j|J_j|$ physical table writes suffice (empty batches omitted).
Each frame and each draft table is rational for rational inputs.
For a realized report, the state computes this decomposition and
executes one schedule; the root does not choose a different schedule
for each unobserved latent world. For arbitrary correctly guarded
priors and endpoints with finite rational descriptions, the plan
can be obtained by deterministic elimination and fixed tie breaks.

This criterion uses the actual allowed support. For distinct priors
both positive on the same support, the linear directions are the
same, but the required $\Delta$ may change. If support zeros are
introduced or removed between endpoints and the permitted
intermediate supports are different, the relative-interior
synthesis proof does not apply as stated.

## 3. All overlapping marginal tables: explicit interaction footprints

Now assume a full Cartesian product support. For clarity let binary
worlds be $x\in\{-,+\}^n$ with Walsh contrast
$\chi_S(x)=\prod_{i\in S}x_i$. Set $m_S(p)=\mathbb E_p\chi_S$.
The inverse is
$$
p(x)=2^{-n}\sum_{S\subseteq[n]}m_S(p)\chi_S(x),\qquad m_\varnothing=1.
$$
Thus a table for $C$ is exactly its list of moments $m_S$ for
$S\subseteq C$, in an invertible change of coordinates. For
nonbinary variables use any rational coordinate basis consisting
of a constant and zero-mean contrasts relative to the uniform
measure, its dual under the product measure, and tensor products.
The same support law applies to each basis interaction. Duplicated
tables use the same moment values but have distinct addresses.

For a changed interaction $S\ne\varnothing$ define its write
footprint
$$
F_S=\{v:\ S\subseteq C_v\}.
$$
Only changed moments visible in some table are counted. Then the exact
minimum peak number of table writes is
$$
\boxed{\max_{m_S(p)\ne m_S(q)}|F_S|},                 \tag{2}
$$
with zero for an empty maximum. This is not the degree of a variable
merely overlapping $S$; all variables in the interaction must be
present. Weighted writes use the weight of $F_S$.

Any coherent path changing $m_S$ once must write every table in its
footprint at that commit. Conversely move one changed moment by
$\Delta m_S/N$ at a time and apply the probability path from §2.
Its only changed views are $F_S$. A protected unchanged marginal
contains none of the changed moments, so this procedure **never**
alters it, even if the variables overlap. Unobserved interactions
can be adjusted invisibly or ignored in the output. This result
does not assume acyclic overlap. For a junction tree the stronger
demand that intermediates remain Markov on the same tree is
also attainable when these are its clique views: stretch the
path only until all clique tables are still positive, and glue
each positive frame using the unchanged equalities of separators.
Explicitly take one root marginal and attach each child with
its clique conditional given its separator. It has every listed
marginal by induction. A partial coherence test only checking
separator equalities is *not* sufficient on arbitrary cyclic
covers; the full-support proof above constructs a full global law.

### Sharp deadline and total writes in a nonempty open regime

Suppose the **box condition** holds: independently set each changed
moment to its old or new value, with all others fixed (including
an arbitrary choice of unseen changed coordinates); every such
state still yields valid, positive full probabilities. It
suffices in the binary case that
$$
\sum_{S\ne\varnothing}|m_S(q)-m_S(p)|
      <2^n\min_x p(x).
$$
This gives a genuine open neighborhood of each positive old
law; nonzero, strictly noisy evidence perturbations are included.

Suppose batch $t$ has a hard capacity $b_t$, and perhaps total
write cap $W$. These are feasible if and only if the changed
**visible** interactions can be partitioned among the available
batches, with $U_t$ the union of their footprints assigned to
batch $t$, such that
$$
|U_t|\le b_t \quad(\text{each }t),\qquad
\sum_t |U_t|\le W .
$$
Allow the all-unseen adjustments for free. Necessity: for each
interaction choose any one commit at which its value changed.
Every table in that footprint was actually written then; assigning
each interaction to just one such commit gives the stated
bounds even if a rival uses detours or reverts some changes.
Sufficiency: given the partition, make all assigned changes
directly to their final values in that batch. The box condition
makes each completed batch globally coherent. Thus peak, total
count and deadline are all matched by the same controller, not
separately minimized. Without box positivity a one-shot packing
can fail; fine increments restore (2) but may cost more time.

### Which decoder creates the charge?

A shared parameter store with recomputing decoders is a
different interface. A common interaction coefficient can be
stored once, at the cost of allowing the queries to read it
and reconstruct their own local distributions. Or one could
allocate a shadow bank and let every query read a global version
flag. Both can change the peak of *visible* commits (the extra
storage, physical writes and read of the flag must still be
counted). Proposition (2) is **not** a universal lower bound
on neural weight changes, cell probes, or update cost with those
extra access rights. It describes direct fixed-decoder live views.

## 4. Same standalone decisions, arbitrary gap in simultaneous writes

Let $Z$ be a fair hidden sign. The late report $R$ is its
binary noisy view with $\Pr(R=Z)=3/4$. There are $r$ variables
$X_i$ with $\Pr(X_i=Z\mid Z)=3/4$, and independent fair extra
bits $U_i$. In law A all $X_i$ are the *same draw* (declared
diagonal support); in law B they are conditionally independent
given $Z$ (full support). Caches are $C_i=(X_i,U_i)$ with the same
names in both systems. Any additional tables of only $U$-bits
are protected. The physical likelihood kernel $R\mid Z$ has
strictly positive probabilities and is the same in both.

The old table vector is uniform in both. The report is fair in
both. For each report, each $X_i$ has posterior mean $R/4$,
and $U_i$ remains independently fair. Hence the **entire old
vector and entire target vector as a function of the receipt**
coincide. No old or fresh independent quality score on these
views, even one comparing every final table, distinguishes the
cases. In A an admissible intermediate law must give all $X_i$
the same mean. Any change in it requires $r$ physical table
writes at one commit. In B each visible changed moment
$\mathbb E X_i$ has footprint only its own table; feasible
pointwise intermediate laws can even be taken as products
of the displayed marginals. Peak is exactly one. Total
changed tables is $r$ in both, achieved by one batch in A
and by $r$ single commits in B. This uses declared world
support and direct materialized decoders; if the updater is
allowed to fabricate latent worlds outside the diagonal, it is
not the same coherent-state requirement.

The example does not require different per-coordinate evidence
noise, asymptotically large prior variance, or a choice of
unobservable “protected facts” after inspecting outcomes.
It exhibits the missing invariant: **the coherent-direction
geometry of the overlapping live interface**.

## 5. Soft coherence gives an exact time law

A simpler interface isolates how much deadline slack exact coherence
can consume. There are $r$ live copies of one scalar answer,
initially all $v_0$, finally all $v_1$. After each commit allow
pairwise differences at most $\varepsilon\ge0$, equivalently
there is a common scalar within $\varepsilon/2$ of all copies.
This is a specifically declared soft model, not a substitute
for exact Bayes coherence across arbitrary multi-variable tables.
Assume $D=|v_1-v_0|>0$. With $1\le b<r$ writes per tick and
$\varepsilon>0$, the exact minimum ticks are
$$
\boxed{1+\left\lfloor\frac{r-1}{b}\right\rfloor
                     \left\lceil\frac D\varepsilon\right\rceil.}
$$
If $b\ge r$ one tick suffices, and if $\varepsilon=0$ and $b<r$
no finite time suffices. A zero-size revision needs zero ticks.

**Proof.** Translate and orient the scalar so start is 0 and finish is
$D$. A trajectory can be clipped to $[0,D]$ without adding writes
or increasing pairwise distances. Let $x=(x_1\le\cdots\le x_r)$
be sorted copies before a tick. Among the $b+1$ smallest at least
one survives any legal batch. Any new output is therefore at
most $x_{b+1}+\varepsilon$. This also bounds all unchanged values
by old coherence. Put $u=\min(D,x_{b+1}+\varepsilon)$. For any
threshold below $u$, the number of values above it after an
arbitrary batch is at most the smaller of $r$ and the previous
number plus $b$. For thresholds at or above $u$ the count is zero.
Both bounds are attained simultaneously by keeping the largest
$r-b$ old values and changing the other $b$ to $u$. Hence this
greedy next vector dominates every contender coordinatewise in
sorted order. The map is monotone in that order, so induction
also dominates complete trajectories.

Ignore the cap at $D$ momentarily (clipping commutes with this
greedy process). At each tick remove the lowest $b$ and append
$b$ equal values, $\varepsilon$ above the new surviving minimum.
Index the conceptual infinite queue with its $r$ initial
zeros. Immediately after tick $t$, that minimum has index
$tb+1$. It is an original zero while $t\le s$, where
$s=\lfloor(r-1)/b\rfloor$. Subsequently the copy at that index
was appended at tick $t-s$. Thus it is $\varepsilon$ above
the minimum at tick $t-s$. The minimum after any $t\ge1$ is
$\varepsilon\lfloor(t-1)/s\rfloor$. The first tick to reach $D$
gives the claimed formula.

This law can arise even with **exact** probabilistic noninterference.
For two binary variables $A,B$, guard the probability of their
mismatch at $\kappa$ while allowing their two marginal probabilities
$a,b$ to change. The exact permitted region is
$|a-b|\le\kappa$ and $\kappa\le a+b\le2-\kappa$,
since $\Pr(A=B=1)=(a+b-\kappa)/2$. Start both at $1/4$,
end both at $3/4$, and guard $\kappa=3/20$. A one-table writer
now needs exactly five ticks, with all maintained probabilities
strictly positive available along the path. The sum constraints
do not bind the monotone staircase inside $[1/4,3/4]^2$.
These endpoints come from a positive binary report:
take $p=(27,3,3,7)/40$ on $00,01,10,11$, $q$ the reverse,
and $\Pr(e=+\mid x)=q(x)/(8p(x))\in(0,1)$.
The report has probability $1/8$, posterior $q$, and leaves
the mismatch answer exactly unchanged. Directly trying to
write both marginal values individually just once is
infeasible, despite feasible peak one.

## 6. What the pre-report state must actually keep

The deployment theorem assumes the new view vector can be computed.
Here is an independent, exact answer to that information question.

On a finite fixed world support let $\ell_a(x)>0$ be the conditional
likelihood of a possible sensor report $a$, including its selected
known operation if there are choices. Likelihoods sum to one
over the possible outcomes of an operation. A succession of
these conditional experiments on the same latent $x$ has
likelihood product $L_w=\prod_{a\in w}\ell_a$. We permit any
declared legal word of at most $h$ reports, including the empty
word, with prefix closure. If available experiments depend on the
received prefix, use the permitted subtree at that prefix. No
unknown intervening state evolution is assumed. Let $g_j$ be
all view readout functions (indicators for probabilities).
Under exact Bayes scoring the posterior answer at word $w$ is
$$
\frac{\mathbb E_p[g_j L_w]}{\mathbb E_p L_w}.
$$
Also require correct report forecasts before each receipt, or
assume they are determined by the view readouts, e.g. each
next likelihood is a linear combination of available readouts.
This matters for necessity; posterior queries alone can miss
normalizers where no such forecast is derivable.

**Sufficient and necessary key.** The entire behavioral quotient,
on the specified finite horizon, is exactly the linear moment key
$$
K_h(p)=p\big|_{\mathcal U_h},\qquad
\mathcal U_h=\operatorname{span}\{\, L_w,\ g_jL_w :
              w \text{ legal continuation, } |w|\le h\,\}.
$$
This writes $p$ as the expectation functional evaluated on a
basis of the known subspace, not as a hidden old transcript.
Sufficiency follows from the displayed ratio and correct
forecast probabilities $p(L_{wa})/p(L_w)$. Necessity:
equal live forward predictions under all continuations imply
equal prefix probabilities (multiply the successive conditional
forecasts, starting at one), and equal Bayes readout values
then give equal unnormalized numerators. Every admissible
word has positive mass, so there is no off-support
ambiguity. This holds against any finite nonlinear encoder:
if two initial histories have the same retained state, evolving
from that same state under the same receipt words cannot
produce distinct required forecasts. Conversely a common key
determines the revised key for the next horizon by
$$
K_{\rm after}(f)=\frac{K_{\rm before}(\ell_a f)}
                              {K_{\rm before}(\ell_a)},\qquad
             f\in\mathcal U_{\rm after},
$$
where $\ell_a\mathcal U_{\rm after}\subseteq\mathcal U_{\rm before}$
under word concatenation. No posterior recompression from
complete old history is needed. If only terminal queries count
and forecasters are not accessible, the comparable quotient
may be projective or smaller; do not charge those unasked
normalizers.

**Exact finite auxiliary bit count.** At any settled seal
with finite reachable priors $\mathcal P$, write $y=Qp$ for the
already materialized view vector. The least number of extra
binary bits supporting the entire future contract is
$$
\left\lceil\log_2\max_y
   \big|\{K_h(p):p\in\mathcal P,\ Qp=y\}\big|\right\rceil .    \tag{3}
$$
The lower bound is a within-view pigeonhole fact, not an
assumption about linear encoders. Upper bound: reuse the same
fixed binary labels across different visible-vector fibers,
read the visible tables and that label once, and decode the
key using the public finite model and clock. After receipt,
compute the revised key by the formula, plan the table
successor using §§2–3, and recode the new key relative to the
new views at the settled commit. This is one online
controller for all legal reports. The computed new view does not
depend on a guess of the latent world. Provision finite scratch
for the moment basis evaluations, a new auxiliary label, and
the rational table-work vectors; release it between reports.
This dictionary proof does not assert efficient lookup in an
arbitrary gigantic prior family, or free writes to the auxiliary
store. Our visible peak meter prices old query tables; if
a separate auxiliary register write shares that meter, giving it
its own buffered step suffices (and no receipt is accepted
before settling). A custom per-bit store must count its
actual auxiliary bit flips.

## 7. Noisy product experiments: explicit memory and robust separation

Let $x\in\{-1,+1\}^n$, allowed queries include full marginal views
on the possibly overlapping $C_v$, and the permitted sensor can
choose any coordinate and receive an independent binary noisy
sign, conditional on $x$, with
$$
\ell_{i,e}(x)=\tfrac12(1+\eta_i e x_i),\qquad
    e\in\{-1,+1\},\quad 0<|\eta_i|<1.
$$
Every measurable coordinate is contained in at least one queried
marginal, so its one-bit forecasts are not an extra assumption:
the current marginal determines them exactly. The model
counts distinct report events; repeated measurements do not add
basis support. For all report words of length at most $h$,
the subspace above has exactly the Walsh basis supports
$$
\mathcal I_h=\{S\subseteq[n]:\exists v,\ |S\setminus C_v|\le h\}.
$$
Indeed a query table spans all $\chi_B$ with $B\subseteq C_v$.
Expanding a product of $h$ likelihoods adds at most $h$
distinct coordinates to its support. Conversely for each
$S$, choose $B=S\cap C_v$ and $A=S\setminus C_v$; multiply
$\chi_B$ by $\prod_{i\in A}(\ell_{i,+}-\ell_{i,-})/\eta_i$.
This is $\chi_S$ and belongs to the claimed span. Orthogonality
makes these moments independent linear coordinates. A causal
update after reading coordinate $i$ with sign $e$ is explicitly
$$
m_S^{\rm new}=
 \frac{m_S+\eta_i e\,m_{S\triangle\{i\}}}
      {1+\eta_i e\,m_{\{i\}}},
$$
with old indexes available at one extra unit of horizon.
For all subsets of size at most $r$, closure includes every
subset of size at most $\min(n,r+h)$; if only some size-$r$
views are permitted, use the exact overlap family above.

**Actual finite bits, not dimensional analogy.** Let
$d=|\mathcal I_h|-1$ and let $d_0$ count its nonempty
currently visible $\mathcal I_0$ supports. For $d>0$ pick
rational $0<\alpha<1/d$. The $2^d$ laws
$$
p_b(x)=2^{-n}\left[1+\alpha\sum_{S\in\mathcal I_h\setminus\{\varnothing\}}
                         b_S\chi_S(x)\right],
\quad b_S\in\{-1,+1\},
$$
are all strictly positive. Their current materialized view vectors
distinguish exactly the $d_0$ visible signs, and each fiber
contains $2^{d-d_0}$ distinct predictive keys. Thus the exact
auxiliary cost is $d-d_0$ bits, and the total key alphabet
requires $d$ bits in a separate store. Independent uniform input
bits alone or matching old one-view accuracy do not carry the
interaction state. For three singleton views, one noisy report
permitted needs three hidden pair signs; two reports add the
triple. The horizon growth is structural, not an adjustment
to a learning rate. For arbitrary strictly positive continuous
priors there can instead be infinitely many exact moment keys.

**A nonzero uniform accuracy radius.** This lower bound persists
if every displayed parity mean and every next-report probability
must be accurate within $\delta$, provided
$$
\delta < \frac{\alpha\,\eta_{\min}^h}{2h+1},\qquad
          \eta_{\min}=\min_i|\eta_i|>0 .
$$
Here the guarantee is uniform over allowed report histories,
not only a mean log-loss goal. Same old code gives the same
online outputs on the same histories; if randomization is
allowed the assertion concerns deterministic or pointwise
worst-case guarantees. To prove it choose a distinct moment
$S=A\mathbin{\dot\cup} B$ with $B$ contained in a queried
$C_v$ and $k=|A|\le h$. Read exactly the coordinates of $A$.
Under each true law,
$$
\mathbb E\big[\chi_B(X)\prod_{i\in A}R_i\big]
  = m_S\,\prod_{i\in A}\eta_i .
$$
The common approximate code forces the true conditional parity
means to differ by at most $2\delta$ on each receipt word.
Conditional next-report probabilities differ by at most
$2\delta$; coupling successively bounds the total variation
between the two word laws by $2k\delta$. Thus the difference
of the displayed expectation, bounded-in-sign test times
its posterior parity mean, is at most $(4k+2)\delta$.
But it is at least $2\alpha\,\eta_{\min}^{h}$.
This contradiction distinguishes the two key members at a
strictly positive but horizon-dependent tolerance. It is not
a claim that a noisy experiment with typical rather than
worst-case guarantees achieves that cost.

## 8. Context and limits

The linear expectation key is related to
[predictive state representations](https://proceedings.neurips.cc/paper_files/paper/2001/file/1e4d36177d71bbb3558e43af9577d70e-Paper.pdf),
where dynamical state is described through predictions, not
a saved history. The overlap extension in §3 is aligned with
[classical consistency of marginal families](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=4710&wshow=paper)
and [local computations on graphical structures](https://doi.org/10.1111/j.2517-6161.1988.tb01721.x).
For the database interpretation compare [incrementally maintaining
materialized views](https://www.cs.umd.edu/projects/hermes/publications/abstracts/mvi.html).
The contribution here is the sharp coherent **commit** cost under
a fixed direct decoder, coupled to a separate exact information
cost of making the correct update. No priority claim. There is no
empirical physical result and no claim to solve arbitrary model
editing, changing latent dynamics, delayed credit under hidden
query traffic, or sparse GPU kernels.
