# Observable forecasts, positive memory, and adjustable sensing

## 1. What gets counted

A finite hidden input–output model has permitted actions and finite
physical responses, with known conditional laws. A controller
interacts with this **given** world, not an internal stochastic
generator that it can sample in place of the world. At a decision
seal the controller can retain one of $K_t$ labels, with a
declared public clock $t$. A public late question or external input
is supplied to the operation that needs it; no remembered private
query index is assumed. If it has to be remembered for later
steps, it occupies a label. Past readings, the controller's own
address log, operator/work registers and physical actuator positions
cannot carry source-dependent information between seals unless
counted. No free conditional probability vector. The fresh
physical response is present as an input to its transition only;
by the next seal the responder and any forecast decoder just
see the new label and lawful public input. In particular a
terminal forecast revealed after that seal cannot read the last
response even if its value is readily inferable externally.

We count the number of possible **settled live labels** at
each phase, reusing the same physical memory across phases.
Actions and response-transition tables are public immutable
code: if a chosen action is a function of the old label,
the operation does not require a separate persistent action
flag. An atomic update may read the old label and current response
to compute the new label; its time, gate count and transient
scratch (which are erased before the seal) are not the memory
being optimized. A model charging a latched response word or
requiring simultaneous old and new state beyond that update
is different. Paid observations and intervention costs are
budgeted explicitly. The target comparison uses the full
*actual* history and exactly the same chosen physical actions
and realized replies, not a counterfactual unclipped sensor.
If an application must maintain prediction of a fixed
pre-intervention quantity, that quantity must be in the declared
task; §4 instead scores the final physical state after a
permitted pulse. One cannot change those semantics silently.

Hard guarantees are per reachable history and reply (or
zero-failure conditional output). If the controller randomizes,
an independent seed with no physical-world information can be
fixed for finite hard-guarantee problems. This is not an
optimization theorem for average error over nonzero-probability
wrong answers, nor a statement about distributional simulation
by random latent generators.

## 2. A sharp controlled cell certificate

Take the observable interventional Hankel rows of the model, with
the empty continuation included. At a given phase, a residual
$u$ is the normalized vector of all relevant future test
probabilities given the full past, including the initial law.
One can use a finite linear basis of tests for the finite
horizon. In a latent finite model, extending a test by
action $a$ and reply $e$ applies a linear map $A_{a,e}$, with
likelihood $m(A_{a,e}u)$ and normalizer $m(u)=1$ on normalized
residuals. Physically realized shifts have nonnegative test
probabilities. If a reply has zero probability its
unnormalized predictive row is zero. Test coordinates in a
linear basis need not themselves be nonnegative as numbers.

If costs accumulate, enrich a history's vector by
$$
z=(u,\ s_1u,\ldots,s_\ell u),
$$
where $s_j$ is its actual spent amount of resource $j$ so far.
For a public integer or rational charged cost $c_j(a,e)$
(appending a read, moving a sensor, etc.), use the **linear**
lift
$$
(u,w_j)_j\longmapsto (A_{a,e}u,\ A_{a,e}w_j+c_j(a,e)A_{a,e}u)_j.
$$
Divide all coordinates by the same positive reply probability.
On a single history this gives the next residual $u'$ and
$(s_j+c_j)u'$ exactly. At a cell mixing multiple histories,
conditioning on the reply reweights their different spent
moments correctly. Hard budget $B_j$ is the linear check
$m(w_j)\le B_j$ throughout every reachable normalized cell.
This is not an instruction to tolerate overspending in some histories
if offset by low spending in others: the cell includes each
individual actual history. It is a certificate for an agent
which does not store a separate spent counter unless its
decision policy needs to distinguish different spending
histories. In such a case the requisite extra label is
priced. Known deterministic costs conditioned on the
labeled operation and its reply are in scope; hidden cumulative
physical costs are not discovered by this algebra.

For a given announced query and chosen answer, let the set of
residuals meeting its error specification be convex. This
includes exact test-value constraints, absolute error in
reported probabilities, fixed-answer proper expected
loss upper bounds, and uniform log-score regret when defined
(on the support where the report gives finite loss,
$D(p\Vert q)$ is convex in the true vector $p$). One can
add a required certified absolute predictive quality bound
if a task must not reward a deliberately impoverished
sensing plan.

**Certificate.** At each public phase supply at most $K_t$
cells of normalized lifted residuals, indexed by paid labels.
Supply the following finite tables:

1. A legal initial label whose cell contains the actual starting
   lifted residual. If initializing from a charged old stage, that
   stage must supply the initial codes legally; a certificate is
   not authorization to reread inaccessible old transcripts.
2. For each cell and each announced control/late test, one legal
   control decision (or stop and answer where allowed). The same
   decision must be used throughout that cell. Any accepted query
   a label answers must meet its convex criterion over the
   entire cell. A public late-query choice may select different
   legal action maps, not distinguish histories giving the
   same paid label.
3. For each legal action and possible response dispatched by that
   cell, **one** successor label (per public phase/input and
   received response). All normalized images of that cell
   permitting the response go into the chosen cell; every
   cell obeys its budget constraints. There is no release of
   a floating index saying which point of the cell is current.

A hard finite-horizon controller exists iff such an atlas
exists. The cells may be chosen as finitely generated convex
hulls for finite report alphabets, finite control/task menus
and finite input histories. Public side-context variations
must be modeled as actual contexts available, not inferred from
latent support.

**Necessity, not just a planning relaxation.** For each
state/phase place in its cell the convex hull of the lifted
residuals of all actual histories reaching that state. Current
hard budgets and fixed-answer correctness hold throughout
the hull by linearity or convexity. For a chosen action and
reply, the normalized image of a convex combination is a
new convex combination of each contributing normalized
image, weighted by its coefficient times its reply
likelihood. Zero-likelihood points contribute nothing.
Apply the same argument to the lifted cost, since its
unnormalized shift is linear. The real controller chooses
the same action and the same labeled next state on every
actual history sharing its label and response; hence the
whole corresponding image goes into the one next cell.
A finite-state device's mixture weights are not available
to it as physical memory in this argument.

**Sufficiency.** Keep just the chosen label. Use the supplied
lookup for action and output; on a response set the next label
from its table. Induction shows the actual residual remains
in the chosen cell, including if the model has positive
but very unlikely responses. No update needs to evaluate
the true residual or its barycentric coordinates.
For cells given by explicit generators and linear facets,
closure can be verified at finitely many positive-mass
generators using homogeneous images (multiply each target
facet's right-hand side by the output mass). Convex output
constraints can also be checked at the generators.
The theorem is an equivalence and useful geometric certificate,
not a general promise of a polynomial search for atlases.
Allowing labels to choose controls, subject to all transitions
and shared cuts, is what turns it from verification of a
prescribed policy into a realization/optimization criterion.

**Why the resource lift cannot be replaced by an average
separate counter.** Two equally weighted histories may
associate spent $1$ with latent class 0 and spent $0$ with
class 1, or the other way round. Both summarize to mixture
$(1/2,1/2)$ and average spend $1/2$. A physically possible
probe charges one extra unit exactly on response class 1.
At budget one the first pair is feasible and the second is
not. The unnormalized likelihood times prior budget
has to follow the class, not treat residual and spent
as independently mixed. A zero-probability outcome here is
deliberate to illustrate a hard constraint; all operational
separation examples below can have strictly positive
diagnostic probabilities.

## 3. Two positive hidden states, but exponentially many exact live labels

Set $L=1/4,U=3/4,\lambda=1/8$, initial hidden Bernoulli
probability $p_0=1/2$. A physically available pulse emits a
fair random flag $e\in\{0,1\}$ independently of the old
hidden bit, then changes the hidden bit by a positive
transition depending on $e$. Choose the probabilities so
the Bayesian state for an arbitrary old probability $p$
becomes
$$
F_e(p)=\lambda p+(1-\lambda)L_e,\quad L_0=L,\quad L_1=U.
$$
For example, given the old hidden bit $X=x$ and received
pulse flag $e$, the new bit has success probability
$\lambda x+(1-\lambda)L_e$; every such number is strictly
inside $(0,1)$. This is a genuine positive controlled
latent dynamics, not a noiseless disclosure of old
memory. One can skip the pulse, which leaves the state
unchanged. A diagnostic operation would give Bernoulli
prediction $d(p)=1/4+p/2$; it is strictly noisy and, when
actually read in variants requiring more later operations,
can be a non-destructive binary observation of the current
bit with both likelihoods positive. The final task is
to **forecast** that diagnostic bit, not to see its
realization. The interventional Hankel rank is exactly
two: the binary latent model bounds it, and the empty
test and diagnostic distinguish the two latent possibilities
on two different reachable beliefs.

Every old pulse history of length $t$ is possible. The
two projective maps are injective and have disjoint
images inside $[L,U]$. Histories of equal length with
different last flags yield distinct beliefs; peel equal
last flags using injectivity to get $2^t$ distinct
beliefs at the **same clock**. The final diagnostic
probability is injective too. If two old histories shared
a paid label, every future chosen action would agree
until an outcome differs. Any sequence of allowed
strictly overlapping replies can be supplied to both
(histories with identical replies need not have
identical Bayesian beliefs). If all intervening operators
are injective on the belief interval, their beliefs
remain different throughout that common reachable path.
Their forecast label at that time is the same and
cannot report both exact probabilities. Thus at least
$2^t$ old labels are necessary for exact forecasting
even when up to any fixed number of such additional
noisy intervening probes is available. Stopping without
an extra probe and storing the old word attains this
old and final count. No positive noise outcome exposes
the world state in this argument.

This is not a claim that the positive *generative*
HMM needs exponentially many states. It has two.
A sampled generative label can simulate an unconditional
model, but it cannot stand in for the unknown conditional
probability of the actual history under a pathwise
forecasting contract.

## 4. One optional pulse: exact finite-label optimum by a directed cut

Keep the same binary model. After the old history there is
**one** declared optional pulse opportunity (or skip), then one
last seal, then the diagnostic forecast test. Both paths reach
that seal at the same public phase. Neither the raw pulse flag
nor a private record of whether the pulse ran is leaked to
the terminal decoder. The forecast is scored under the final
latent physical state, relative to the same intervention
and receipt seen by the full-history comparator. The controller
may choose to use its one paid operation on some old labels
rather than others. This is not “always read” fine-tuning.

Take an integer $m\ge1$, at least $m$ old pulses and a diagnostic
absolute-error tolerance
$$
\epsilon=\tfrac12\,\beta(U-L)\lambda^m,\qquad \beta=\tfrac12,
$$
where $\beta$ is the gain of $d(p)$. Two facts follow from
the affine maps. First, all memories with the same most recent
$m$ flags have diagnostic predictions in an interval of width
at most $\beta(U-L)\lambda^m$. One forecast value (midpoint)
serves the whole cylinder. Second, any two distinct
$m$-suffix cylinders are separated by at least
$\beta(U-L)(1-2\lambda)\lambda^{m-1}$, which is strictly larger
than $2\epsilon$ for $\lambda=1/8$. To see the separation,
expose the common later suffix, find the first different flag
when reading backwards, use the gap between the two first-level
images, then multiply by $\lambda$ for every common later map.
Consequently **no paid final label serves two different
suffixes**. This holds both before and after the possible
extra pulse even when the full old histories have unequal
unpriced lengths outside the retained suffix.

Use the binary de Bruijn graph of order $m-1$. Its vertices
are $(m-1)$-bit words. Each $m$-bit suffix is an edge from its
prefix to its tail, with the two same-vertex arcs kept separately
in the order-zero graph. A skip-action label can hold just one
old suffix. A pulse-action label can hold the two old suffixes
sharing a tail $v$, because its two possible responses append a
bit to $v$. It cannot hold two different tails: for the same
paid response those different tails yield two separated final
suffixes. The physical flag $e$ chooses an outgoing edge of $v$
through the **one actual label transition**.

Let $P$ be all tails for which a controller pulses at some old
suffix. One can normalize it to pulse all old suffixes with
those tails: no more pre-labels or terminal suffixes are
needed. Before normalization, each tail of $P$ already
uses at least one pulse label (distinct from another tail’s
pulse label), each tail outside $P$ needs both skip labels,
and skip and pulse use different labels at that phase.
After normalization all these requirements suffice. A
terminal suffix edge is reachable if it enters a tail
outside $P$ (someone skipped) or leaves a vertex in $P$
(a pulse produced it). With $C=V\setminus P$, the exact
criterion for pre and final budgets $K_0,K_1$ is therefore
that some vertex set $C$ satisfy
$$
\boxed{\qquad K_0\ \ge\ 2^{m-1}+|C|,\qquad
      K_1\ \ge\ 2^m-|\partial^+(C,V\setminus C)|.\qquad}      \tag{1}
$$
This is a structural directed cut, not enumeration of all
memory encoders or stochastic read policies. It characterizes
the full two-phase trade-off; arbitrary bitwise hiding in a
skip label or label-dependent control cannot evade it. A
deterministic terminal lookup uses the midpoint of each
suffix's interval, not a running Bayesian variable. During
old acquisition one may keep the last $m-1$ bits (no more
than the smallest feasible $K_0$) until the last old
reply supplies the one missing bit as ephemeral input to
the compressor.

### Closed form for one common live cap

Let $n=m-1$, $M=2^n$. Since at most $2|C|$ arcs leave $C$,
a shared cap $K$ must satisfy
$$
K\ge M+|C|,\qquad K\ge2M-2|C|,
\qquad\text{hence}\qquad K\ge\lceil4M/3\rceil .
$$
For $n\ge1$, let $C_0$ contain words with an odd initial run
of zeros before their first 1. It is directed-independent:
after deleting the first bit and appending either response,
the initial run becomes even and still ends in that existing
1. Counting by initial run length,
$$
|C_0|=\sum_{1\le k<n,\ k\ {\rm odd}}2^{n-k-1}
=\begin{cases}
(M-1)/3&n\text{ even},\\
(M-2)/3&n\text{ odd}.
\end{cases}
$$
If $n$ is even take $C=C_0$, giving $2|C|$ crossing arcs.
If $n$ is odd add the all-zero word: it had no adjacency
with the old $C_0$, since its nonzero successor has even
initial run, and its nonzero predecessor starts with 1.
The only internal arc now is its own loop. Thus
$|C|=(M+1)/3$ and $2|C|-1$ arcs cross. In both cases (1)
attains $\lceil4M/3\rceil$. At $m=1$ the one tail vertex
has two loops and the same formula gives 2. In short,
$$
\boxed{K_{\rm common}^{\rm adaptive}=\lceil2^{m+1}/3\rceil.}
$$
For either permanently skipping or permanently pulsing, all
$2^m$ terminal suffixes occur, so the minimum common cap
for either prescribed plan is $2^m$. At $m=4$ the exact
comparison is **11 vs 16** labels. This difference is
about genuinely live states, not a misleading rounding
of integer bits: on $r$ independent copies, processing
their optional pulse decisions in public order gives
a controller with at most $11^r$ simultaneous labels
(one product of the local pre or post alphabets).
For the prescribed alternatives, all $16^r$ suffix
tuples occur and late separate coordinate forecasts
force them apart. The upper bound yields packed bit
savings $\lceil r\log_2(16)\rceil-\lceil r\log_2(11)\rceil$
for that comparison. No claim that product codes are
globally optimal over all cross-copy controllers.

The cut theorem counts labels at every declared settled
phase. A public phase tells the device whether its current
code is an old-acquisition suffix, a pre-pulse action code,
or a terminal forecast code. The current action is selected
from that pre-label; no extra persistent choice flag,
response tape or work register is silently available.
The hardware simply accepts the response in its
transition and leaves one final label. A decoder allowed to
answer inside that transition by looking directly at the
raw flag is a different contract. Likewise a controller
required to *remember the stage* rather than receive a public
clock needs extra phase distinctions and is not credited
with the same common cap.

## 5. A different rank obstruction: homogeneous positive generation

For comparison with the usual positive realization question,
take a hidden mode $j\in\mathbb Z/n$, $n\ge3$, initial mode
zero. A physical spin sends $j$ to $j+1$ and can emit an
independent fair flag. A diagnostic emits a noisy bit with
probability
$$
f(j)=\tfrac12+\tfrac18\cos(2\pi j/n)
$$
of 1, then resets to 0. Every emitted diagnostic bit has
positive probability; spin flags can be recorded or summed
over. This model is distinct from the rank-two operational
pulse model. The test rows depend on the initial phase
only through the first diagnostic before a reset, hence
have ordinary rank three (the constant, cosine and sine
features are separated by shifted diagnostics).

**Even static nonnegative rank three does not suffice.**
View each predictive row as a point with plane coordinates
$(\cos\theta,\sin\theta)$. An equilateral triangle
containing the unit disk has circumradius two. Evaluate each
test probability affinely at its three vertices, keeping the
reset law for later terms. Every diagnostic probability at
these vertices lies in $[1/4,3/4]$; all valid response word
probabilities are nonnegative and have the right masses.
Every physical row is a convex mixture of these three
test rows. Thus every finite nonnegative test matrix
factors through three nonnegative intermediate coordinates,
and the full static row family has nonnegative rank exactly
three. This does not make the triangle a stable causal
cone under the spin transition.

**Positive homogeneous lower bound.** Suppose some
time-homogeneous stochastic generator with $k<n$ labels
matched the scalar tests “after $t$ spins, diagnostic 1”
for $t=0,\ldots,n+1$. This is only $n+2$ forecasts, at most
one diagnostic per experiment and at most $n+1$ spins.
For a finite positive generator the sequence is
$\alpha T^t g$ with a nonnegative row-stochastic matrix
$T$ for spin (sum over any recorded spin outcomes), initial
row $\alpha$, output column $g$. Cayley–Hamilton gives
a scalar recurrence of degree $k$ with characteristic
polynomial $Q$. Let $\xi=\exp(2\pi i/n)$. The observed
values are $1/2+(\xi^t+\bar\xi^t)/16$. Using the recurrence
at origins $0,1,2$ is legitimate since $k+2\le n+1$.
The exponentials at $1,\xi,\bar\xi$ form a nonsingular
three-by-three Vandermonde, so the nonzero coefficients
imply $Q(\xi)=0$. Thus $T$ has eigenvalue $\xi$.

Take a complex right eigenvector and choose an index
of maximum modulus with nonzero value. Equality in the
triangle inequality for its stochastic average implies
that each positive-weight successor has the same maximal
modulus and eigenvector value exactly $\xi$ times the
predecessor. Following any positive transitions stays
in this maximal set; within $k+1$ visited vertices one
repeats. The resulting positive cycle has length
$1\le\ell\le k$ and satisfies $\xi^\ell=1$. This requires
$n\mid\ell$, contradiction. The original $n$-state
scheme attains the positive homogeneous order. This proof
does not assume that a rival's hidden states are jointly
linearly reachable and observable. A public elapsed-spin
index with a separate time-specific output table would
make the scalar tests easy; it is **not** a
time-homogeneous positive generator of this kind.
Nor is this a lower bound on arbitrary time-inhomogeneous
experimental schedules. The same-clock paid-label
obstruction is instead the rank-two result of §3.

## 6. Provenance and limitations

[Predictive state representations](https://proceedings.neurips.cc/paper_files/paper/2001/file/1e4d36177d71bbb3558e43af9577d70e-Paper.pdf)
supply the linear tests viewpoint. The finite ε-machine/
[ε-transducer](https://arxiv.org/abs/1412.2690) literature already
distinguishes causal conditioning and equivalent future laws,
and the [positive realization literature](https://www.kybernetika.cz/content/2003/2/217)
already has larger positive than linear state orders; see
also [Vidyasagar's HMM realization account](https://academic.oup.com/princeton-scholarship-online/book/43492/chapter-abstract/363914272)
for stable-cone conditions. We do not claim priority for
these facts. What the theorem singles out is a *controlled
label realization with actual paid post-response states and
correlated hard resources*, and an exact instance whose
optimal sensing choice follows a directed cut and its
closed-form phase cap. The positive homogeneous example
makes the gap testable at a finite specified intervention
horizon and compares with static nonnegative rank, not
just ordinary linear rank. No general tractability,
physical savings, continuous-data fit, or automatic kernel
validation of a hardware system is claimed.
