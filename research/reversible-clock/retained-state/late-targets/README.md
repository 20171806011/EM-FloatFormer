# How many states must an energy-preserving abstraction remember?

**Equal-size checkpoint sets can encode k independently testable bits of
future energy even when every future task remains feasible.** Moreover, with
homogeneous symmetric reversible moves and zero erasures, a fixed 15%
multiplicative approximation to energy can still require exponentially many
state types. Both conclusions refer to numeric optimum, not the legal action
language. The exact number depends on the late query family: individual
coordinate queries have an exact separation that shrinks relatively, while
joint queries give constant separation.

## Contract

There are k≥1 pairs of independent source pebbles (u_i,v_i), togglable
without prerequisites. The preparer receives a word x∈{0,1}^k and leaves
exactly one named pebble per pair. All 2^k such states are reachable from
empty in k moves with identical counts and occupancy histories under
homogeneous costs. All compared query tasks start from one of those states
with no output yet. Query is disclosed **after** the summarizer produces a
single state label. The endpoint leaves precisely the requested output(s);
all source and unrequested output checkpoints are cleared. Peak memory is
k+1, including outputs. The cost of reaching the intermediate state is
not part of the late-query energy being estimated. It is common across the
states in the displayed models and can be reported separately; adding an
arbitrarily large sunk cost would dilute relative late-stage gaps.

In the homogeneous model, a reversible source or output move of duration
t>0 and midpoint occupancy m costs alpha/t+gamma m t with alpha>0 and
gamma≥0 fixed and symmetric between all placements/removals. Time sums to
at most D>0. There is no erasure, no new observation, and no side channel
that reveals which markers were left. The abstraction is deterministic:
for each state label and query it reports one number. It is not required
to produce a realizing action sequence; requiring that could need more
information. We compare actual optima allowing clocks to depend on the
full underlying state. The [previous quotient study](https://github.com/20171806011/EM-FloatFormer/blob/793bd20eb3702989bd7a93e3646a65399da549f9/research/reversible-clock/info-geometry/quotient/README.md)
exhibited false feasibility after forgetting checkpoints; here **every**
task/state pair remains feasible.

For any such finite task family with positive costs E(s,q), there is an
exact abstract answer: make a graph on starting states and join s,t if
some q has larger-to-smaller cost ratio >rho². Then **the minimum number
of deterministic numerical state types accurate to symmetric factor rho
is the chromatic number of this graph.** Each state allows the reported
number in [E/rho,rho E]. Two intervals at the same query are disjoint
precisely above that ratio; for finite classes pairwise overlap of
intervals is enough for common overlap (choose the maximal lower bound).
Apply separately to each query, even if the announced deadline is included
with q. Thus the graph test characterizes this *numerical* service, not
constructibility or efficient graph coloring. Exact energy corresponds
to rho=1.

## A. Coordinate tasks: exactly k bits, but no fixed relative gap with
homogeneous clocks

Query i requests a unique sink z_i whose sole predecessor is u_i. A
sink having no descendants can be toggled only once on optimal routes:
remove every earlier on-off pair and keep all intervening lower moves at
their original times; this never raises peak or energy. Unrequested sinks
can likewise be dropped. For the requested sink:

- When u_i is present, the exact optimal midpoint-multiset is one edge at
  j+1/2 for j=1,…,k−1 and two additional edges at 3/2. Clear all other
  markers, add z_i, and clear u_i.
- When u_i is absent, add **two** midpoint-1/2 edges to that profile.
  Clear all k old markers, add u_i, add z_i, then clear u_i.

For the lower bound reserve the mandatory net downward crossing for each
level j=1,…,k−1 between endpoint occupancies k and 1. Further up/down
counts balance at every level. Match the final +z_i with one extra
downward crossing at the same level (its lower occupancy is ≥1,
because u_i must be live); and in the absent case match a separate
+u_i with another extra down crossing at its level, possibly the same
level but a different move. These are all distinct even if the order of
the matched moves differs. The exhibited profiles are coordinatewise
no higher than the matched midpoints, so copy the matched positive clocks,
and drop all others. The comparison holds for every D. Neither proof
requires actually undoing the target or placing a forbidden state.

The absent clock curve is strictly higher: its two extra edges alone
cost at least max(4alpha/D,2 sqrt(2alpha gamma)). Comparing at a coordinate
where x and y differ forces 2^k distinct state labels for exact energy,
and the k-bit word attains this. But relative difference in this query
family tends uniformly to zero. For L=k+1, let the present optimum use
total time T≤D; scale its durations by L/(L+2) and use the freed time
to assign each extra low edge T/(L+2). The reciprocal part grows by at
most ((L+2)/L)^2, since original reciprocal cost is ≥alpha L²/T. Hold
energy does not grow, since the extra slopes are gamma/2, below all
original slopes. Consequently E_abs/E_present≤((k+3)/(k+1))² uniformly
in D, and the bound is sharp as D→0 by move counts and uniform timings.
For large k, even one numerical message suffices for all states at any
fixed factor rho>1 in this particular family (report the present value
for sufficiently large k).

A separate **direction-dependent** valid variant gives constant relative
gap on these same coordinate tasks, with only O(k) vertices. Give each
source placement alpha=k², each source removal and each sink move alpha=1,
each midpoint coefficient gamma=1, and the common D=1. This is not the
symmetric homogeneous model. With u_i present, the legal L=k+1 ordinary
moves at equal times cost ≤(k+1)²+(k+1). If absent, every route clears all
k old pebbles, clears the newly placed u_i, places the sink, and must pay
for one u_i creation with coefficient k². Thus the sum of square roots
of move coefficients is ≥2k+2 and reciprocal energy alone is at least
4(k+1)² (Cauchy–Schwarz; no assumption on optimized timings). The ratio
is ≥8/3 for every k≥1. Prep uses k identical costly creations for every
word, so it reveals no marker identity through its occupancy or cost,
but the ratio is on the late stage only. This proves 2^k types even at
factor √(8/3) minus any fixed positive margin.

## B. Dense queries in the symmetric model: exact profiles and a constant
relative separation for *every* D

Now use a fixed bank of possible sinks: query b requests z_b whose
prerequisites are **all k markers specified by b**. If the bank lists
every possible b it has 2^k sinks; for the lower bound it suffices to
instantiate the codeword subset below. This bank's explicit description
size is exponential in k; a linear-size alternative is in the next
section. Independent source pebbles have no children other than sinks.
Write h=d_H(x,b). The exact optimal midpoint multiset is

    H(h) = {3/2, 5/2, …, k+1/2} multiset-union {k+1/2}
           multiset-union two copies of {k−h+1/2, …, k−1/2}.

This is a complete fixed-route energy specification for any positive
deadline, not merely an energy lower bound. It is attained by removing
all h wrong markers, adding all h missing ones, adding z_b, and clearing
all k sources. To prove optimality:

1. Drop every unrequested sink and all early on-off intervals of z_b;
   no other action uses sink outputs as predecessors. This only improves
   any legal timed path, as above.
2. Immediately before the sole +z_b all required k sources and nothing
   else must be live, by the cap k+1. In the prefix, occupancy starts and
   ends at k. At least h placements and h removals occur. If minimum
   occupancy is q, this prefix traverses every level q,…,k−1 twice.
   For each threshold t≤q, all its moves meet t and their number is
   ≥2h. For t>q, the reserved crossings give ≥2 max(0,k−t) moves at or
   above t. Both dominate the canonical prefix tail-count
   2 max(0,k−max(t,k−h)).
3. With z_b held, the final suffix descends from k+1 to 1 and has at
   least one crossing of each level 1,…,k. The output creation adds one
   more at midpoint k+1/2. Combining the tail-count inequalities shows
   every sorted canonical edge, from high midpoint to low, can be
   assigned a distinct actual edge of no smaller midpoint. Copy their
   labelled durations and omit unmatched ones. All clocks on the
   canonical route are independently feasible, and no greater energy
   or time results. This matching argument avoids exchanging global
   min/max over routes and deadline prices.

For all D, comparing h≥l against 0 gives

    E(h,D) ≥ E(0,D) [1 + (2l/(k+1)) sqrt((k−l+1/2)/(k+1/2))].

Indeed for a fixed midpoint list, optimize durations by supporting
deadline price λ≥0: 2 sqrt(alpha(gamma m+λ)) is the infimum of the move
cost plus λt. For baseline choose λ0=0 if the individual unconstrained
minimizers meet D; otherwise choose the unique λ0>0 whose square-root
durations sum to D. This works also when gamma=0 (the latter case) and
gives equality E(0,D)=G_0(λ0)−λ0D. For the larger profile, at this exact
baseline price E(h,D)≥E(0,D)+G_extra(λ0). The baseline is at most
2(k+1)sqrt(alpha(gamma(k+1/2)+λ0)); the top 2l additional moves all
cost at least 2 sqrt(alpha(gamma(k−l+1/2)+λ0)) each. Adding λ0≥0 can
only increase the ratio of the two radicands. This yields the formula.

Let k be a positive multiple of 4 and l=k/4. The last square root is
≥sqrt(3/4)>5/6, so the energy ratio is ≥4/3, uniformly over all D>0
(including slack deadlines). Choose a binary code C with minimum Hamming
distance ≥k/4 and size ≥2^{(1−H₂(1/4))k}. For completeness, greedy
*exclusion* means pick a word and exclude words of distance below k/4;
at exhaustion the union of the excluded balls covers the full cube.
The ball size is ≤2^{H₂(1/4)k}, as follows by multiplying its summands
by the smallest Bernoulli(1/4) word probability for weights ≤k/4;
their weighted sum is ≤1. This is the classical
[Gilbert packing argument](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x),
not a claim to invent it. For x≠y in C, query b=x gives a ≥4/3 energy
ratio. Since (23/20)²<4/3, exact or symmetric factor-23/20 numerical
service needs at least |C| types, i.e. about 0.1887 k bits. This is a
worst-case result, not dependent on a prior, and it does not assert an
optimal constant at fixed approximation.

## C. No exponential sink bank required at tight deadlines

Construct **one** fixed 4k-vertex DAG: two source pebbles and two output
pebbles per index, with each output requiring just its corresponding
source. A query chooses a vector of k outputs, one per index, and the
clean endpoint leaves precisely that vector. The deadline and cap k+1
are unchanged and clocks again homogeneous symmetric. Exactly 2k+2h
moves are necessary/sufficient: all k outputs must be added, k initial
sources cleared, and h missing sources added then cleared. Achieve this
one pair at a time; when wrong, first clear that index's old source.
Each local finish replaces the original source with one requested
output and never goes above k+1.

For h≥k/4, reciprocal cost is ≥(25/16)A, where A=alpha(2k)²/D.
For h=0 uniform timing of a legal path gives E0≤A+gamma(k+1)D.
If gamma(k+1)D²≤alpha(2k)²/8, then E_h/E0≥25/18>(23/20)². The same
code lower bound holds in this linear-size graph; for fixed coefficients
and D=o(sqrt(k)) the hypothesis holds eventually. This avoids the
exponential singleton bank by changing the declared output type (vector,
not single output). It does not infer the same all-deadline gap for this
variant. No algorithm can bypass the bound by changing the output,
discarding cleanup requirements, using future state reads, or conditioning
on a hidden prior: those would be different contracts.

## Verification

Run `bash reproduce.sh` with Python 3 standard library, Lean 4.36.0,
leanchecker, and the LEAN_PATH for built mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and dependencies.
232 exact finite-state shortest-path instances price each occupancy-tail
threshold separately, covering 292,506 popped configurations; exact
matched path/wrong-vector cases are checked alongside greedy code fixtures.
These are normalized model checks, not device measurements or tests of an
AI system.

Fifteen named Lean declarations capture shared-answer interval validity,
the histogram and move-count inequalities, exact-distinguishability
injectivity, energy-ratio separation and numerical constants, and the
coordinate-clock rescaling estimates. See AXIOMS.txt. Full multiset
extraction from legal paths, continuous clock optimization, finite
chromatic-number reduction, and coding lower-bound assembly are
written proofs, not a single end-to-end formal theorem. No priority or
hardware energy claim is made.
