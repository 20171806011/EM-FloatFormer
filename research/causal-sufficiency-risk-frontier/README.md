# From a zero-loss cover to whole-policy risk vectors

**Finite theorem.** A single common suffix must carry two things at once:
its safe domain and its risk at every scored state on that domain. With
this certificate fixed, fresh randomization is a convex choice *within
each visible row*. The union over different suffixes is not generally a
convex hull. We give a backward construction, a certified additive grid
approximation and two sharp examples.

* An unlabelled probe receipt gives worst error **1/3** using fresh
  coins and **1/4** with a persistent independent binary seed at both
  ends. Combining optimal entries from incompatible suffixes would
  falsely give **zero**.
* In a noisy constrained-write model with m slots and equal signal
  weight a, the best possible worst-model excess is exactly
  **a/(1+min(L,m))** when at most L seed values can be read at both ends.
  Fresh private randomness alone is L=1. The arbitrary unequal-weight
  formula and a sharp seed-entropy criterion are below.

This is an approximate-risk lift of the
[common-suffix support theorem](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md),
not a further instance of the all-correct address audit. The observations
here can branch stochastically and the costs are additive in expectation.
No formula for all continuous worlds or arbitrary circuit costs is asserted.

## 1. A finite arena and the correct comparator

Use a finite horizon T with externally provided, data-independent stage
signals. A scorer state s contains whatever is needed to make conditional
evolution explicit: for example a hidden model e, the entire legitimately
observable controlled history h including the current query, the candidate's
mode m, and any required hard-resource bookkeeping. Unrolling histories
permits nonstationarity and future queries depending on earlier replies.
The controller sees only a specified row $y_n(s)$, normally the current
mode and query; it does **not** see e, the scorer log or hidden budgets.
A counter, mode tag, seed, prior action, or scratch result retained across
rounds must be accounted for if visible. A hard memory width is the size
of the permitted mode alphabet at each cut; it is not a restriction on
how many hidden scorer states the analyst represents.

At each layer fix one deterministic setting g common to all rows. For
each visible row the controller uses a fresh lottery over finite
commands a. A command may prescribe a response, a measurement and a
deterministic contingent map from its possible receipts to the next
mode. Independent update randomization can be represented by a lottery
on contingent maps when this lottery is an admitted primitive. Conditional
on s,g,a, the scorer has a transition probability $K_n(s,g,a;z)$, which
includes changes in mode. Every positive-probability command must be
legal, and **all** its positive-probability successors must remain
feasible. Invalid branches are not deleted and renormalized. Local
legality, state augmentation, constrained terminal checks and fixed
commands can encode pathwise read counts, storage, writes, peak scratch
space, compute, latency and energy under a supplied model of the physical
costs. No unit of energy is inferred from arithmetic. Reading a hidden
ledger for free would change the problem. A common setting required to
be identical across stages must be fixed outside the recursion, not
chosen anew at each layer.

The reference is provided by the problem. Suppose the full-history
reference for each e obeys the Bellman principle for the same physical
observation laws. At controlled history h define the nonnegative gap

$$
 d_e(h,a)=c_e(h,a)+\mathbb E_e[V^*_e(h')\mid h,a]-V^*_e(h).
$$

Use legitimate controlled conditional laws, with unobserved physical
states integrated out. Do not give the reference hidden state realizations.
The finite arena requires nonnegative local and terminal gaps whose
expected sum equals reference-relative excess for each model. For a
Bellman reference this follows by telescoping with an appropriate
terminal gap; the gap is zero at a fixed terminal loss already included
in the reference. If an extra hidden variable is put in the scorer, this
conditional accounting and nonnegativity must still hold. In particular a
jointly memory-constrained comparator need not admit such local gaps.

The candidate, including any loading operation, is one policy shared
across **all** environments. One may represent an admissible old encoder
by adding a first phase with the old observation as its only row key.
Nature fixes the model before the controller's random draws. With
initial distributions $\rho_e$ and a legal policy P, define

$$
 r_e(P)=\mathbb E_{\rho_e} v_P(s),\qquad
 \Delta=\inf_{P\ \mathrm{legal}}\max_e r_e(P).
$$

Here $v_P$ is expected total gap from a scored state. If each full-history
optimum knows e, the regret may mix model uncertainty with compression;
these are not automatically the same. The two examples below can use an
old history revealing the input to the reference, so a *single* reference
rule attains all the reference values. Infeasibility of any common policy
has value $+\infty$, not a finite expected penalty for violating a hard
resource.

## 2. Exact backward propagation

Let $\mathcal V_n$ contain pairs $(D,v)$ where D is a set of scored
states, and v is a real vector indexed by scored states. Entries outside
D do not matter. At zero stages demand the terminal test and the terminal
gap at every state in D. For n+1 stages, the correct order is

$$
 \exists (U,w)\in\mathcal V_n,\quad \exists g,\quad
 \forall y,\quad \exists p_y\in\Delta(A),\quad
 \forall s\in D\ \text{with}\ y_n(s)=y .
$$

For every such s and every a with positive $p_y(a)$ require legality
and $\operatorname{supp}K_n(s,g,a;\cdot)\subseteq U$. Require also

$$
 v(s)=\sum_a p_y(a)\left[d_n(s,g,a)+
             \sum_z K_n(s,g,a;z)w(z)\right].
$$

**Theorem (checked).** $(D,v)\in\mathcal V_n$ iff there exists a
single legal n-stage program on D having exactly that v on D.
Consequently the entire achievable model-risk set is

$$
 \left\{(\rho_e\cdot v)_e:(D_0,v)\in\mathcal V_T\right\},
 \qquad D_0=\bigcup_e \operatorname{supp}\rho_e .
$$

*Proof.* Every program has one tail. Take its safe domain U and its
actual loss vector w, then its common setting and actual row laws.
Conversely, choose one realizing program for $(U,w)$ inductively. Attach
the row laws to it using the same setting. Positive branches never leave
U, so any values of w outside U disappear from the finite sums. This
recovers the claimed vector even on hidden states sharing a row.
Aggregation over the initial distributions uses only D₀. See
**exact_profile**, **step_congr** and **aggregate_profile**.

**Recovery at zero (checked).** All terms are nonnegative. Zero total
requires both a zero immediate gap and zero future risk on every
positive branch. At a common row with a zero-risk lottery, any one
positive-weight command has these properties *simultaneously* at every
obligated state of that row. Take such a command and apply the same
argument recursively to the one common suffix. Conversely the joint
zero-gap support certificate implements a deterministic zero-risk
controller. This recovers the closed-cover recursion, with q included
in the current scorer history and positive request branches retained.
**zero_viable**, **zero_slice** and **aggregate_zero** prove the
viability equivalence. For fixed finite horizon, modes and menus, the
minimum is attained whenever the feasible set is nonempty: policy
simplexes are compact, forbidden finite paths must have probability
zero (closed constraints), and loss is continuous. This compactness
note is a written argument.

**How to compute it.** For fixed $(U,w)$ and g discard commands unsafe
at *any* obligated state in the row. A column of the remaining matrix
contains all corresponding state costs for that command. The visible
row can attain its column convex hull. Take the product across distinct
visible rows, then the union over the common suffix and setting. For
deterministic commands use the columns, not their hull. For upper-risk
tests a certificate with a superset domain and no larger risks on the
old domain dominates the old one, by nonnegative transition weights.
This pruning need not preserve the set of dominated *equalities*.
The unrestricted recursion need not be polyhedral: row mixtures multiply
variable suffix costs. It gives a finite semialgebraic description for
rational inputs via local polynomial constraints. One can retain an
entire chain of certificates as the implementation witness.

An unpriced, independently selected plan shared across time is different.
If arbitrary finite independent common randomness is allowed, all
seed-conditional policies obey the hard constraints and the objective is
unconditional on the seed, the root model-risk set becomes its convex
hull. For at most L accessible seed values one may mix at most L complete
feasible policies (each already allowed fresh private coins). The seed is
visible to the encoder and decoder, not to a model-selecting adversary
before nature commits. If nature may select e *after* seeing it, or
bounds must hold separately conditional on each seed, the seed cannot
improve worst-case regret: each conditional program faces the same
minimax requirement. A physical law that itself depends on the seed
requires the actual conditional transitions, not this convexification.

## 3. Additive approximation without searching programs

Round the terminal gap and the expected gap **at each state after each
backup** up to the next multiple of $\delta>0$ (leaving grid values
unchanged). The exact-profile theorem also holds for the resulting
recursion with rounded entries. For any given P the safe domain is
unchanged and

$$
 v_P(s)\le\widehat v_P(s)\le v_P(s)+(T+1)\delta .
$$

Indeed a stochastic expectation cannot amplify a uniform additive
error, and one new rounding contributes at most $\delta$. This is
**grid_error**, for any rounding operation between x and $x+\delta$.
It gives $\Delta\le\widehat\Delta\le\Delta+(T+1)\delta$, with an
actual implementer for the upper bound. In particular use
$\delta=\eta/(T+1)$ for additive tolerance $\eta$.

For rational inputs, local and terminal gaps in $[0,G]$, and at most N
scorer states per layer, a coordinate has an unsafe marker or a grid
value up to $(T+1)(G+\delta)$. Thus at most

$$
 H=\left(2+\left\lceil(T+1)(G+\delta)/\delta\right\rceil\right)^N
$$

profiles per layer suffice. For each proposed predecessor/suffix pair
and setting, solve an independent feasibility LP for each visible row.
A grid value b means the actual backup lies in $(b-\delta,b]$.
Use a single positive slack for all strict lower inequalities of this
finite row and maximize it; accept iff a strictly positive slack is
possible. Empty rows need only a dummy command. This gives at most
$O(T H^2 |\mathcal G| |Y|)$ local LPs, not a search over all complete
programs. Backpointers reconstruct one policy. This is a polynomial
additive scheme at **fixed scored dimension N**, bounded G and explicit
horizon, not merely at fixed number of agent memory bits: an unrolled
scorer can itself be huge. The LP algorithm and count are written
consequences, not formalized complexity bounds. They assume arbitrary
row lotteries; finite permitted menus can instead be tested directly.

## 4. A two-model anonymous probe

A model bit e is fixed before the controller's random choices. One may
take $H=e$ and a blank compressed input. Choose test 0 or 1; only test e
can return positive, with probability p. The subsequent report sees only
the binary receipt, **not** which test was run. The loss is a wrong
report of e. The common full-history benchmark is zero. Write z for the
probability of choosing test 1, x and y for probabilities of reporting
1 on a negative and positive receipt. With independent fresh coins these
three parameters describe all legal strategies. Their risks are

$$
 R_0=x+p(1-z)(y-x),\quad R_1=1-x-pz(y-x).
$$

For $y\ge x$, increasing z weakly reduces both risks. The best choice
has $z=y=1$ and balances $x=(1-p)(1-x)$. For $y<x$ exchange labels.
Hence the private optimum is $(1-p)/(2-p)$. With a common random bit,
mix equally the two tests, reporting the tested model on a positive and
the other on a negative. The mixed optimum is $(1-p)/2$ since every
strategy has $R_0+R_1\ge1-p$. At $p=1/2$ this is **1/3 versus 1/4**.
Choosing a different final report for each hidden e would erroneously
give zero. The algebraic optima, including arbitrary finite common
mixtures, are checked by **assay_private**, **assay_mixed** and
**assay_half**. With a common seed, the test identity is reconstructed
from that counted signal; it is not obtained from the receipt.

## 5. A sharp price for a finite common seed

Consider m named slots. There are m satellite inputs and one hub input.
The encoder sees the true input. Satellite j must write slot j, whereas
the hub can write any slot. This is a constraint on the **write**,
not just a count of possible outputs. A late decoder receives the
slot and, in the shared variant, the same independent seed as the
encoder. There is no copy of the input or of any private coin. The seed
is a separately counted interface with support at most L ($L\ge1$); if
stored internally, its joint state with the slot must be charged rather
than called free memory. Conditional on the seed, arbitrary private
randomized encoders and decoders are allowed.

### Individual guarantees and minimum seed entropy

Let c be the requested hub hit probability and $d_j$ the satellite hit
probabilities, all between zero and one. Put $q_j=1-d_j$, ordered
$ q_1\ge\cdots\ge q_m $, and $\ell=\min(L,m)$. For $c>0$ the exact
test is

$$
 c\le\sum_{j=1}^{\ell} q_j .
$$

For $c=0$ the decoder can always return the slot's satellite. For
positive c this is **seed_exact**. For each seed choose a slot of
maximum decoder probability of reporting the hub. The randomized hub
encoder cannot beat that maximum. At that winning slot, hub probability
is at most one minus the correct satellite probability. Summing over
the seed law, the hub can consume only deficits at the at most L distinct
winning slots. Conversely take a feasible set U of such slots, draw j
with probability $q_j/\sum_{u\in U}q_u$, and route the hub to j. At
slot j report the hub with probability c, otherwise its satellite; at
other slots always report their own satellite. This obeys every budget.
Private randomization does not require the seed and is not part of L.

There is also an exact answer for the minimum **Shannon entropy** of an
allowed common seed, not a claim about the cost of generating it. For
any subset B of seed atoms, restricting the preceding winning-slot
argument to B bounds its probability:

$$
 \Pr(B)\le 1-c+\sum_{j=1}^{\min(|B|,m)} q_j .
$$

Indeed all hub contributions outside B are bounded by their total mass,
and those inside B use only winning slots for B. The unsorted subset
bound is checked as **seed_subset**. Greedily fill amounts $z_j$ in
descending deficit order, $0\le z_j\le q_j$, until their sum is c.
Discard zeros. The law

$$
 \lambda^*=(1-c+z_1,z_2,\ldots)
$$

is attainable: if seed j is drawn, write j for the hub and return the
hub on j with probability $z_j/\lambda^*_j$. Each satellite loses
exactly $z_j$ on average. The largest r atoms of this law have total
$\min(1,1-c+\sum_{j\le r}q_j)$, padding by zero. The subset bound
shows it majorizes every feasible seed law. Concavity of Shannon entropy
then gives the exact minimum $H_2(\lambda^*)$. This last argument and
construction are written; they do not imply a given fixed seed law can
be freely split into smaller atoms.

### Unequal noise and nonzero reference risk

Let the physical answer, conditional on old input i, equal i with
probability $a_i\in(0,1]$ and otherwise be redrawn uniformly from all
$m+1$ labels. Decoding happens without seeing that random draw. Full
history predicts i, with nonzero risk $(1-a_i)m/(m+1)$ when $a_i<1$.
A policy which reports i with probability $r_i$ therefore has excess
$a_i(1-r_i)$, not its raw error. Call the hub weight $a_0$ and sort
satellites by $a_1\le\cdots\le a_m$. The checked optimum is

$$
 \boxed{\Delta_L=
 \left(a_0^{-1}+\sum_{j=1}^{\ell}a_j^{-1}\right)^{-1}.}
$$

To attain excess at most e the hub needs $c=1-e/a_0$, while satellite j
can spend $e/a_j$. The displayed value solves the guarantee test at
equality and is below every relevant weight, so no clipping is needed
at the optimum. Thus a **noisier satellite can be cheaper to displace**,
even though its irreducible error is higher. See **noisy_excess** and
**noisy_minimax**. For equal weights a this becomes $a/(1+\ell)$.
At this optimum the minimum-entropy seed has probabilities
$(2,1,\ldots,1)/(1+\ell)$, hence entropy
$\log_2(1+\ell)-2/(1+\ell)$ bits. Fixed support costs and entropy
are different resources.

For example $a_0=4/5$, satellites $(1/3,1/2,1)$ give excesses
$4/17,4/25,4/29$ for one, two and three possible seed values. Reporting
the minimum risk for each input independently would hide the entire
tradeoff. Conversely, a random plan known to both sides but not charged
would silently give the best endpoint at any nominal budget.

## 6. Prior work, verification and scope

The structured controller and its product terms are related to
[Amato, Bernstein and Zilberstein on optimizing stochastic controllers](https://people.csail.mit.edu/camato/publications/Optimization-POMDP-AAAI08-final.pdf)
and [Junges et al. on synthesizing finite-state controllers](https://proceedings.mlr.press/r16/junges18a.html).
For multiple objectives and memory restrictions see
[Delgrange et al. (2020)](https://link.springer.com/chapter/10.1007/978-3-030-45190-5_19);
for nonconvexity and strategic measures see
[Yüksel and Saldi](https://arxiv.org/abs/1609.07685).
For majorization in entropy-efficient coupling see
[Li](https://arxiv.org/abs/2006.07955). The slot example is not
the unrestricted coupling problem. We make no priority claim.

The scripts use Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
[Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and Python 3.12 standard-library fractions. With matching Lean and
leanchecker binaries on PATH and built Mathlib and dependencies on
LEAN_PATH, in a disposable copy run:

~~~sh
bash verify.sh > LEAN.replay.txt
diff -u LEAN.txt LEAN.replay.txt
python3 replay.py > EXACT.replay.json
diff -u EXACT.json EXACT.replay.json
sha256sum -c SHA256SUMS
~~~

The three Lean modules contain **30 declarations**, checked with
--trust=0 and leanchecker. The axiom transcript lists only propext,
Classical.choice and Quot.sound or subsets. The generic profile,
zero-risk and error-bound results are checked separately from the two
specialized games. The interpretation of their physical stories as the
stated algebraic risks, Bellman telescoping, LP runtime, conditioning
conventions and the Shannon-entropy corollary are written arguments.

The exact CPU replay cross-checks two three-layer score tables using
**5,832 full programs each** with a finite row menu. An independent
top-down tree agrees with the pruned shared-suffix recursion, with and
without rounding. Hard constraints reject 161 distinct unsafe profiles
in the constrained fixture (a profile unsafe in one state can still be
valid on another domain). The width of the last exact Pareto set there
is 68, or 25 at mesh 1/7. In both fixtures the initial optimum is
13/24 and its grid upper bound 5/7. The unrounded four-state fixtures
use supplied gaps; they do not purport to recover these gaps from
measurements. The separate continuous assay calculations use the
parallel slopes of the two first-row risk functions. The slot checks
include 3,282 weighted cases and 46,656 mixtures of two direct seed
profiles, including wrong-satellite answers. These finite checks do not
replace the general proofs.
