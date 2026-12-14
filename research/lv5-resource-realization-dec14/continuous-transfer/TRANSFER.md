# Scalar noisy gates without a hidden real register

## 1. Contract and operational quantifiers

A controller has a finite interface graph. At a gate its available information is its
charged discrete registers and the explicitly supplied finite public context. A
scalar receipt y in [0,1] is consumed in this gate and disappears. The gate emits
one of p legal ports: a port records *all* externally used effects including the
answer, action, next state, debit and observable write. The same table must be
used whenever the same gate is visited, even at different stages if the clock
is not supplied. Legal menus are structural, not unannounced tests of the raw y.
A new private coin may implement arbitrary measurable probabilities a_j(y)
summing to one. Any correlation needed later travels through the charged
registers or an explicitly supplied signal. A coin used before a read is not
supplied by the read.

For each latent condition h (including world, earlier path, adversary, chosen
sensor), write the joint law of receipt and latent continuation variable as
dy K_h(y,dz); the total mass is one. The variable z includes all consequences
of the read relevant after emitting the port. Later dynamics and payoffs may
depend on z and j. Equivalently, z may couple the potential successors of all
ports given y. All spaces and kernels are measurable; standard Borel spaces
suffice. If the world keeps a raw copy of y, **include it in z**; hypotheses
below then need rechecking. Port- and context-dependent actions, adaptive
queries, correlated latent states, adaptive stopping by a finite horizon H and
phase handoffs are allowed. The adversary sees no omitted side information.

A successful realization is **one controller for all scenarios**. Hard
register, port, query-count and write caps are enforced in the legal graph
(include and price a counter if needed). Bounded ex ante payoffs, e.g. [0,1]
error, normalized expected cost and a joint failure indicator, are compared
componentwise in every scenario. Approximation does not preserve exact hard
support restrictions on unobservable variables, or loss conditional on
arbitrarily rare realized histories, without additional hypotheses.

There are three front ends: arbitrary ephemeral gates, deterministic interval
comparators, and deterministic uniform M-cell ADC lookup. Their costs are NOT
identified. A p-port state uses at most ceil(log2 p) bits if stored alone;
simultaneous old and live labels use the product alphabet. An M-bin read needs
ceil(log2 M) transient ADC bits and the direct lookup needs M ceil(log2 p) ROM
bits per table, before indexing/control overhead. An interval gate has a priced
number of thresholds and a precision requirement. Exact real comparators are
not a digital implementation. No statement here prices arbitrary continuous
computation as zero.

## 2. A uniform iff, with no common latent dimension

Write F for the family of scalar response profiles

    f(y) = ∫ v(z) K_h(y,dz),      0 ≤ v ≤ 1, all h and measurable v,

and E_M for bin averaging on the nested dyadic M-grid. Profiles have L1 norm
at most 1. The following are equivalent:

1. F is relatively compact in L1.
2. η_M = sup_F ||f−E_M f||₁ tends to zero.
3. The worst excess Bayes error over all binary weighted tests of two profiles
   vanishes under binning. A fair hidden bit selects one of two h's; a wrong
   guess costs the corresponding v(z).
4. For each fixed p, every stochastic p-port gate admits a **deterministic**
   M-grid compilation, with uniform vanishing error on all h and all
   port-specific [0,1] continuation values. The rate is uniform in the gate.

Proof. Bin averaging is contractive and converges on each L1 function by
density of continuous functions; a finite net gives 1→2. Conversely the
projected sets are bounded and finite dimensional; 2→1. For profiles f,g
the two Bayes values are half the integrals of min(f,g) and of the projected
minimum respectively, i.e. min(E_M f,E_M g) for the latter. Their difference is

    (||f−g||₁ − ||E_M(f−g)||₁)/4.

Thus 3 lifts arbitrarily fine nets of projected profiles to nets of the
originals by choosing representatives; 4→3 by compiling a binary minimizer.

For 2→4 use a coarser dyadic N dividing M. Inside each coarse bin, allocate
the M/N fine cells in proportion to the average probabilities there, rounding
counts to floor or ceiling and maintaining their sum. For each port the error
against f−E_N f is at most η_N, since the signed gate difference lies in
[−1,1]. Against E_N f it is at most the sum of the N bin heights divided by M,
hence ≤N/M. One valid one-step distortion is

    δ(p,M) = min(1, p min_{N|M, dyadic} (η_N + N/M)).

No knowledge of the actual h or future value functions enters this lookup.
The necessity is for the indicated *rich class of tests*, not for a single
restricted payment problem.

### Faster rate under bounded variation

If all scalar profiles have variation at most V, replace the bound by
min(1,p(1+2V)/M). In each fine cell i let x_ij be the average gate probability
for j. There is a one-color-per-row assignment with every prefix count for
every color equal to the floor or ceiling of its cumulative x. To see this,
split each color's cumulative mass into unit slots, allowing the last to be
partial. Connect a row to slots covered by its mass increment, weighting the
edges by overlap length. Each row sends one. Fill all missing fractional
slot capacities using equally split unit dummy rows (their number is the
integer total deficit). Fractional perfect matching implies Hall's condition;
take an integral matching on this support. A full prefix slot can only be
served by a prefix row, which proves the claim. The integrated gate difference
is bounded by 1/M even *inside* a row by monotonicity there. Integration by
parts against f, whose endpoint trace is ≤1+V, proves the bound. For fixed
degree polynomial densities V is finite by equivalence of norms on the
finite-dimensional polynomial space. The rounding proof is included for
clarity; simultaneous rounding is a classical idea, cf. [Knuth](https://arxiv.org/abs/math/9504228).

### Whole-controller statement

Use the same compilation for each occurrence of the same table. Replacing
read kernels one step at a time with other steps fixed yields a bound
D = sum_t max_{gates at t} δ(p_gate,M) on the difference of each expected
[0,1] path payoff, clipped at 1. The values following a port are just tests
v, including the accumulated path if needed. Structural caps remain exact.
Thus for common logical resource vectors, with the ADC/ROM column separate,

    R_grid(ε) ⊆ R_raw(ε) ⊆ R_grid(ε+D).

The first inclusion uses the *true bin law*, not conditioning on the bin
midpoint. This works for fixed benchmark regret as well. If the comparator
is independently discretized with 0 ≤ V_grid*−V_raw* ≤ E, then

    R_grid^reg(ε−E) ⊆ R_raw^reg(ε) ⊆ R_grid^reg(ε+D).

The second inclusion has no extra E because the grid benchmark is weaker.
Where a comparator is granted unlimited recall it is not a fixed-size actor.
For finite horizon, finite public and action alphabets, structural legality
and bounded objective, one may first compile its last action at each history.
With later alphabets finite, the preceding raw gate selects an action **and
a contingent plan** for the entire finite suffix. Compile that larger finite
alphabet, repeat backwards and refine all grids to their maximum. Fix a
canonical cell allocation/tie break to make the history-dependent compiler
measurable. Randomized plans with full recall can be treated as mixtures of
deterministic plans with external random tape. This proves convergence for
that comparator: choose successively larger earlier grids for the growing
plan counts so the sum of step errors is arbitrarily small. It does not
supply the actor a free plan register. If separate comparator expected
budgets must hold without slack, instead fix the original comparator or
supply a separate budget stability proof.

### Two obstructions

* Strict positivity and smoothness of each density alone do not suffice.
  Fair pairs 1±ρ sin(2πDy) with 0<ρ<1, D a multiple of M, have grid excess
  ρ/π for every M. For alternating signs on D dyadic cells with D>M it is
  ρ/2. Even one fixed smooth pair 1±ρ(3y²−1), 0<ρ<1/2, loses strictly at
  every finite uniform M: its likelihood crossing 1/√3 is never a boundary.
  Randomized lookup cannot repair the Bayes gap.
* Joint kernel-TV regularity is **not necessary**. Let i index D equal cells
  of uniform y, D dyadic. The conditional law of Z∈{−1,1}^D has density
  1+ρ Z_i relative to fair product signs. For a continuation v the profile
  is E v + ρ E[v Z_i] in cell i. Bessel on v−E v gives sum_i E[v Z_i]²≤1/4;
  the L1 distance to the constant is ≤ρ/(2√D). For bounded D the profile
  sets are finite dimensional, so the union is precompact. Yet for M|D the
  joint TV loss from replacing the conditional law by its M-bin mean is
  ρ(1−M/D)/2, by averaging |Z_i−block_mean|. With **D** outputs, choosing
  j for reward 1{Z_j=+1} loses exactly this amount on binning. Bounded port
  count, or a quantitative growth allowance, is substantive.

Compare [Saldi, Yüksel and Linder](https://arxiv.org/abs/1511.04657)
on approximations of decentralized control. Here the converse is a specific
uniform weighted-test criterion; we make no priority claim.

## 3. Exact finite compiler and resource test

Suppose K_h(y,dz) = sum_{k=0}^d y^k ν_{hk}(dz) for finite signed measures
with a common finite degree bound, the resulting joint law positive and
normalized. Each port requires just its moments m_jk=∫ y^k a_j(y)dy:
the law of successor z and port j is sum_k m_jk ν_hk. Equality holds for
every h, so the **same** replacement preserves all future path laws by
induction, including at stage boundaries.

Every feasible moment table has a deterministic realization with at most
1+(d+1)binom(p,2) consecutive pieces. Here is a proof including boundary
tables. Add a tie coordinate u=sum_j c_j ∫ y^(d+1) a_j(y)dy with distinct
c_j. The attainable (m,u) set is compact convex by weak-star compactness
of the simplex-valued L∞ ball (closed componentwise positivity and sum).
For target t maximize u−n||m−t||². At the optimum the gradient exposes a
linear objective u−2n(m_n−t)·m. Its pointwise maximizers are the upper
envelope of p degree-(d+1) polynomials with distinct leading coefficients.
Ties occur only at finitely many crossings. Therefore the optimizer is
deterministic a.e. with the claimed number of pieces. Comparison with the
target gives ||m_n−t||²≤(max c−min c)/(n(d+2)); take a subsequence with the
same color word and convergent ordered endpoints, permitting zero lengths.
Moments are continuous in those endpoints. This proves exact attainment,
not only a dense image.

For a finite set of exogenous cases, finite control graph and finite
horizon, compute the open-loop cylinder coefficients by integrating the
known signed successor measures for each path. Substitute the shared gate
moments into the path probabilities. This gives a polynomial system, joined
to ordered cut variables and finite color indicators realizing the moments;
retain ordinary stochastic variables, or their discrete restrictions, for
decisions not downstream of a raw receipt. The system is necessary and
sufficient by the preceding construction. Repeated visits reuse the same
variables; a gate-wise convex body is **not** a claim of global convexity.
For algebraic coefficients this is a finite real-algebraic feasibility test,
not an efficiency assertion. Infinite cases impose simultaneous constraints
but need not have decidable descriptions. Known continuous open-loop
coefficients must actually be available; this does not compute arbitrary
latent integrals. Unknown policy functions have been eliminated.

### Affine gates: exact body and sharp interval count

Use z∈[−1,1], uniform base dz/2, masses u_j=∫a_j and first moments v_j=∫z a_j.
The full body is

    u≥0,  Σu=1,  Σv=0,  |v(S)|≤u(S)(1−u(S))   for every subset S.

For a fixed total mass the extremal moment is a rightmost or leftmost
interval (exchange mass along the ordered line). For fixed u and any linear
objective in v, sort the coefficients; the contiguous permutation assignment
in that order saturates every needed nested upper tail bound. Summation by
parts, then separation, proves the body equals the convex hull of these
assignments. At most p of them suffice by affine dimension. A direct
deterministic compiler subdivides each cell of the common refinement into
symmetric shells around its midpoint proportional in length to the mixture
weights, assigning each shell its permutation's color there. Each shell
keeps the same mean, proving moment equality without a shared coin.

The preceding polynomial-envelope proof actually gives at most **2p−1**
pieces for d=1. Its winner word, collapsing repeats, has no subsequence
abab (three crossings of two quadratics). Split it at all occurrences of
the first letter; the remaining nonempty blocks use disjoint alphabets,
else abab, and there are at least multiplicity−1 blocks. Induction gives
length ≤2p−1.

The bound is sharp: nature chooses a hidden sign x and an unannounced
label j, the read has density 1+xρz, and loss is 1{output=j}. Optimum
worst loss 1/p forces each u_j=1/p and v_j=0 under the two signs. At most
one color can be a singleton interval (it must be centered), so 2p−1
pieces are necessary; mirror equal outer cells with a single center piece.
For p=2^k≥2 a deterministic uniform ADC needs k+1 bits: p bins give
one uncentered bin per color; 2p mirrored bins suffice. Odd p>1 never
divides a dyadic bin count. This particular lower bound is for deterministic
front ends only; a fresh uniform output coin would circumvent it.
