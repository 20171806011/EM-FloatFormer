# Which compressed states preserve the whole clock–memory–erasure frontier?

**Equal occupancy is not enough, even with the clean target visibly marked.**
On a clean 3-node reversible line with a 2-slot cap, compressing states to
(occupancy, target-present) reports a computation with no erasures where no
legal one exists. Allow even one erasure and the quotient still reports
3 moves instead of 5. In the unit dynamic-clock model this certifies a false
energy advantage of at least 4/D for *every* positive deadline D.
What the compression lost is not route cost in each block; it lost the
ability to concatenate individually legal transitions at the **same checkpoint**.

## Finite model and the question being preserved

Let G be a finite directed legal-state graph, with registered start set S and
(clean) answer set F. A state includes its prerequisites and retained
checkpoints, even if some of them are latent to a proposed compressor q.
Each edge e has an optional primitive/action identity, exact peak usage k,
dissipation coefficient alpha > 0, hold-power coefficient b >= 0, local
nonnegative fee f, and nonnegative integer erasure count z. With duration
t > 0 its energy is alpha/t + b t + f. Occupancy without a transition
(e.g. a zero-move accepted path) must still be checked at endpoints.
The capacity applies to maximum peak, erasure and time constraints are upper
budgets, and energy is minimized jointly over route and clocks. These
hypotheses exclude order-sensitive clock transition costs, deadline equality,
negative fees, opaque links between the per-edge durations, and extra
per-history effects unless promoted to explicit state/constraint information.

The naive quotient has an edge (q(u),e.label,q(v)) whenever there is such
a concrete edge u→v; it does not secretly add a consistency check. Public
labels retain all the above primitive parameters and optionally the identity.
Both original and quotient use the registered start/accepting sets (image
in the quotient). In examples endpoints are singleton blocks. For the
finite tests below compare capacity by filtering both graphs, including
endpoints, **before** taking images. In general retaining a mixed
start/accepting block is allowed; it is a potential source of false
certificates, not an exemption from the tests. Projection never worsens
the quotient optimum, because every concrete path projects with the same
cost; the issue is whether it improves falsely.

## Three exactness tests, from local to genuinely frontier-level

### 1. Local lifting: sufficient for every interface word

For every abstract transition B --a--> C and every concrete state u in B,
require a concrete a-edge from u to *some* state in C. With saturated
accepting blocks (all their concrete states are accepting), induction
lifts every abstract path from any authorized concrete start above its
initial block, matching every label and its arrival block. Starting
blocks need not be saturated if one chooses a witness authorized start.
This weighted version of the usual local bisimulation/lifting check is
easy to audit, but it is stronger than necessary: how a word is realized
matters less than whether it has some authorized end-to-end realization.

### 2. Endpoint language observer: iff for exact resource/action words

For a prefix already emitted, keep P, the set of *concrete* states reachable
from S with that same word. Set P=S initially. Upon label a apply
P←{v : u—a→v for some u∈P}. Run this in parallel with a particular
nondeterministic quotient path. A product state (B,P) is **rejecting** if
B∈q(F) but P∩F is empty. Then:

    Every accepted abstract word is accepted in concrete
    iff no rejecting product state is reachable from an abstract start.

Proof: the set update is exactly existential path concatenation, by induction
on prefix length. A reachable rejecting state therefore supplies a word
with no concrete realization. Conversely any false accepted word leads to
a rejecting product state by following its abstract witness. There are
at most |q(V)|·2^|V| product states; finite BFS rejects with a shortest
counterexample. For budget-specific words, remove cap-ineligible edges
and optionally carry a bounded erasure counter with the observer; if all
labels carry exact k,z then equality of all labelled words already
preserves the corresponding filters. When an exact action identity is not
needed, a label carrying resource templates alone is sufficient for the
clock frontier, and may allow more merging.

This notion does **not** require the constructed concrete witness to visit
the exact same intermediate quotient blocks; it matches its labels and
authorized endpoints. If those blocks are part of the promised observable
history, emit each arrival block as part of the label, and test that richer
alphabet. The product distinction is essential for that specification.

Strictness: in a four-vertex fork, both s--A→a and s--A→b are possible,
but only a--B→t exists. Merging a,b preserves the sole accepted word AB,
without satisfying local lifting from b. Verification of false abstract
traces by tracking concrete survivors is the classical
[CEGAR mechanism](https://www.cs.cmu.edu/~emc/papers/Papers%20In%20Refereed%20Journals/Counterexample-guided%20abstraction%20refinement.pdf);
the novelty here is not claimed to be that mechanism.

### 3. Profile and numerical frontier: a weaker exact algebraic test

This energy law is additive in time and energy and symmetric under
permuting edge clocks with their cost templates. There is no penalty
depending on transition order. For each **simple** endpoint path record
its template-count vector n and total erasures z and peak k. Template j is
(alpha_j,b_j,f_j), without action identities; count z and peak k separately.
Repeated full states (or repeated quotient blocks in the abstract graph)
can be removed by deleting the positive-cost closed subwalk and retaining
all other clocks. It suffices to list simple paths on **each** graph to
obtain the two frontiers; it would be wrong to require the projection of
every simple concrete path to remain simple. Keep empty paths separately.
The serial operator behind this reduction is consistent with the previous
[exact checkpoint-portal decomposition](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/layer/README.md);
the challenge is to compose **at the same portal**, not just the same cost.

For a deadline upper budget, equalize durations among occurrences of each
template: replacing a list by its positive arithmetic mean preserves total
time and weakly lowers the convex reciprocal sum, and preserves hold energy
and fixed fees. Thus a profile (n,z,k) supplies exactly the following upward
set of attainable *bounds* on (time,energy), with M>=k and K>=z:

    There exist positive t_j for all occupied templates j, with
      sum_j n_j t_j ≤ D, and
      sum_j n_j (alpha_j/t_j + b_j t_j + f_j) ≤ E.

The **whole frontier** is preserved if and only if the union of these sets
over abstract simple profiles is contained in the corresponding concrete
union. Equivalently for each abstract simple profile, at its own peak/erase
bounds k,z and for every positive vector t_j, some concrete simple profile
k'≤k,z'≤z and positive clocks has no greater clock time and energy.
Proof: the displayed clock expression is both realizable and a lower bound
for each route at its own total time. Every abstract t yields a budget point
at which the concrete union must succeed. Conversely any looser budgets
keep the concrete witness feasible. Complementing containment detects a
false benefit, whether false feasibility or a spuriously cheaper optimum.
For finite D feasible positive-cost routes attain their infimum: finitely
many simple profiles, total time upper bound, and in any nonempty
sublevel set with finite energy <=U every duration is ≥alpha/U. Empty path
has zero cost. Thus comparison of the attainable sets is exactly comparison
of real-valued optimal energies and infeasibility, not just of their closures.

There is a finite **decision procedure**, independent of enumerating all
real deadlines. Enumerate the two finite profile families. For each
abstract profile build the displayed universal/existential finite
formula over positive clocks, with a finite disjunction over the
eligible concrete profiles; clear denominators by multiplying positive
durations. For rational template coefficients this is first-order real
algebra and decidable by [Tarski's real quantifier elimination](https://www.jstor.org/stable/jj.8501420).
No polynomial complexity or executed quantifier-elimination benchmark is
claimed. Do not replace this test by matching optimal values for time
prices: a lower envelope over discrete routes can be nonconvex. See the
previous [hard-deadline duality gap](https://github.com/20171806011/EM-FloatFormer/tree/ac5089a7454dcaae6f1193e8de29909a3387aa9d/research/reversible-clock).

Two practical sufficient checks are cheaper: (1) matching profiles of all
abstract simple routes, with k',z' no larger; (2) matching each concrete
move to a distinct abstract move on such a route, with all three primitive
costs alpha,b,f no larger on the paired concrete move, and no larger
total peak/erase. Copy paired clocks and omit unpaired clocks. Exact
word lifting implies these but is not necessary. Examples:
- Use an undirected actual two-edge path s–A–x–B–t and disjoint dead
  branches s–B–a and b–A–t. Merge a,b. The false simple word BA and
  the real simple word AB have the same cost profile; all accepted simple
  profiles match despite the false word. Positive-cost cycles are irrelevant.
- Replace the dead-branch B by strictly more expensive C, with identical
  other resources and componentwise higher costs than B. The false CA
  profile is genuinely new but dominated for *all* deadlines by AB
  with permuted copied clocks. Mere profile equality is not a necessary
  condition for preserving numerical optimal costs.

This separates sufficient statistics for a *particular declared task/clock
family* from universal action trace abstraction. Neither the exact cost
envelope nor local snapshots prove that nontrivial lossy state abstraction
exists efficiently for every circuit.

## Small sharp counterexample in an actual dependency computation

Use the clean line S=empty, F={3}, with permanent free predecessor 0.
Legal reversible toggle of i requires i−1 live; an elective erase may
remove one live node without that prerequisite and consumes one erase.
All moves here use alpha=1, b=midpoint occupancy, f=0 (the strict energy
gap below also holds if the erasure fee is positive). With M=2:
- At K=0 only empty, {1}, {1,2}, {2}, {2,3} are concretely reachable.
  They form an explicitly closed set. In particular clean {3} is not
  reachable even though the output was computed in {2,3}.
- Merge equal (number live, bit 3 live). The abstract three-edge route
  +1,+3,−1 exists: the +3 witness begins at {2}, not at {1} reached
  by +1; the −1 witness starts at {1,3}, not the {2,3} reached by +3.
  The two inconsistent splice points ignore indispensable provenance.
  Capacity is genuinely 2 on each declared witness edge, and neither
  an endpoint alias nor missing peak metadata caused the false result.
- With one erase there is now a true clean path +1,+2,−1,+3,erase(2).
  Any true path uses ≥5 moves because it must place 1,2,3 and clear 1,2,
  regardless of the erasure cap. The quotient has a 3-edge minimum:
  reaching target requires incoming count-2 predecessor block with
  target present, and leaving empty needs a target-absent count-1 block.
  For N≤2 the analogous occupancy+target-mark partition is injective.
- For any positive D and any real cap-2 clean path, its first 0→1 crossing
  and two distinct 1↔2 crossings supply the three midpoint occupancies
  1/2,3/2,3/2 of the fictitious route. The latter crossings are forced
  by first placement of 2 and the final count 1. Copy those three
  durations to the fictitious route and omit at least two others.
  The omitted reciprocal energy alone is ≥4/D by the two-number
  arithmetic-harmonic bound. Hence E_concrete−E_quotient≥4/D whenever
  the concrete path is feasible. For K=1, as D→0 the leading profiles
  are exactly 25/D and 9/D, respectively, by reciprocal convexity and
  uniform timing on the shortest paths. This is an energy-model gap,
  not a physical erasure cost or device performance measurement.

For a physical or computational application, a justified threshold must
therefore retain an admissible interface (or the set of viable interfaces
consistent with the released history), rather than only quantities such as
memory size, confidence or minimum estimated energy at each intermediate step.
This is a test of full dynamic sufficiency, not a definition of belief or proof
that continual live state must be retained if cheap reconstruction is legal.

## Reproduction and coverage

Run `bash reproduce.sh` with Python 3 and Lean/leanchecker 4.36.0 on PATH
and LEAN_PATH pointing to the built mathlib and library dependencies (the
replay mathlib commit is fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
No external data, paid computation or hardware is used. Exact rational
finite-grid clock DP exercises all integer deadlines 0–8, M up to N≤6,
and erasure caps 0,1,2; it is **not** a numerical approximation to the
whole continuous-domain result. The subset observer uses independent
two-subset language-product cross-checks on a fixed-seed suite. Examples
explicitly test both strictness witnesses, including the undirected case.

The Lean kernel and separate leanchecker replay cover 15 declarations:
validity of the word observer, path projection and lifting, exact
language criterion, closed-set obstruction on the 3-node line, false
abstract and real single-erase witness paths, marginal edge-energy
monotonicity, convex supporting inequality for equal clocks, and the
quantitative reciprocal lower bound. Full finite product implementation,
continuous profile enumeration/semialgebraic reduction, minimizer
attainment, and route-to-energy comparisons are written proofs plus
finite checks where appropriate, not end-to-end formalized.
