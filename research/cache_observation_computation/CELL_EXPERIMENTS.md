# Stage 2A: distinguish whole cache cells, not just pairs

## Three answers

**New:** an exact cell-experiment characterization keeps the common-action
quantifier; a connected compact smooth circle model has optimal cache cost
exactly one bit for any MSE below 1/2, despite every pair being separable.
**Excluded:** replacing the cell problem by a graph that calls a pair
compatible whenever *some pair-specific action* separates it.
**Rethink:** what class of experiment families has a Helly-type property
that makes pairwise compatibility sufficient for whole-cell compatibility?
We do not have that property for general smooth sensors or A2.

## 1. A risk quantity with the right order of quantifiers

Specify a source law mu on X, target T_t, admissible action space A, and
observation Markov kernels P_{x,a}. For a positive-mass cache cell C, let
mu_C be its conditional law. A deterministic cell policy consists of a
jointly measurable a_C(t) and g_C(t,y), chosen without the particular
unknown x in C. Its conditional risk profile is

    R_C(t)=integral_C integral (g_C(t,y)-T_t(x))^2
                              P_{x,a_C(t)}(dy) mu_C(dx).

For vector targets use squared Euclidean norm. Let E(C) be the set of
profiles achievable by such policies, including allowed independent
randomness if desired. The minimum number of cache messages is exactly
the smallest N for which a measurable partition C_1,...,C_N and actual
profiles R_m in E(C_m) satisfy

    sup_t sum_m mu(C_m) R_m(t) <= epsilon.                 (C1)

Zero-mass cells can be omitted. This is a characterization, not an explicit
formula for N, but it is operationally exact: encode the cell and run its
policy; conversely every deterministic encoder induces this partition.
A randomized encoder requires a stochastic partition (a kernel M|x) and
its corresponding conditional laws, or conditioning on its independent
seed; it is not silently equated with a deterministic partition.

For a single question the infimum over (a,g) gives a scalar Bayes cell
cost. Do not claim an attained optimum without a compactness/selection
argument, or choose a separately nonmeasurable minimizing policy for each
t. Do not replace (C1) by "every cell has risk <=epsilon": A2 averages
over cells before taking sup_t. The minimax alternative replaces mu_C
by sup_{x in C}; it is a different risk definition.

For two states at scalar target distance Delta and common action a, the
usual testing reduction gives

    max(R_x,R_x') >= Delta^2/8 * (1-TV(P_{x,a},P_{x',a})).   (C2)

Indeed, deciding which target is nearer turns a wrong decision into
squared error >=Delta^2/4; the minimum sum of two testing errors is 1-TV.
The quantity inf_a sup_{x,x' in C} of the right side is a necessary
minimax cell constraint. The reversed sup_pair inf_a discards the common
action and can be zero when the former is positive. Neither is generally
a sufficient characterization of multi-state noisy Bayes risk; (C1)
retains the whole statistical experiment instead.

## 2. Minimal finite seed (scalar target)

X={0,1,2}, A={0,1,2}, sensor O_a(i)=1_{i=a}, target T(i)=i, no noise.
Each distinct pair is separated by choosing one of its states as a.
For each fixed a, the other two states both return zero, with different
targets. No action permits exact reconstruction of the whole group.
Cache M=1_{i=2}, always read a=0, and decode: if M=1 return 2; otherwise
return 0 when the observation is 1 and 1 when it is 0. Exactly one bit
suffices, and zero bits cannot give zero error. Under the uniform source,
the best zero-bit average squared risk is 1/6 (actions 0 or 2).
The finite separation, common collision, and one-bit decoder are checked
by Lean's kernel evaluation over Fin 3, without `native_decide`.
This is a finite seed, not an A2 continuous lower bound.

## 3. Connected compact smooth model with matching cost

Let X=(cos(theta),sin(theta)) be uniform on the unit circle S^1. Let
A=S^1, observation O_a(X)=a dot X, no noise, and target T(X)=X in R^2.
There is one question. Both source manifold and action manifold are
compact and connected; the density is smooth and positive, and the
sensor and target maps are C-infinity. The vector target is intentional:
this example is not substituted for A2's scalar continuous-query family.

* Every pair x!=y is separated by a=x, since x dot x=1>x dot y.
* For every a=(a1,a2), the two unit states (-a2,a1) and (a2,-a1)
  both return zero. No common action can recover the whole circle.
* Under the uniform source, conditionally on y=a dot X the two reflected
  states are equally likely (away from the measure-zero poles). Thus
  E[X|y]=y a, and the minimum zero-bit squared risk is
  E[1-y^2]=1/2. Rotation invariance makes this identical for all a;
  independent randomization of a cannot improve it.
* One bit M=1_{X2<0}, action a=(1,0), reader
  (y,(-1)^M sqrt(1-y^2)) recovers every state exactly. At X2=0 either
  sign convention gives the same state.

Therefore b(epsilon)=1 for 0<=epsilon<1/2, and b(epsilon)=0 for
epsilon>=1/2. This is an exact matching cost in a smooth low-dimensional
class, not just a finite enumeration. Lean checks the polynomial pair
separation, common antipodal collision, two-point risk obstruction, and
both square-root recovery branches. The uniform-circle conditional-law
and integration argument giving average risk 1/2 is written, not yet
formalized. In particular, the measure-zero antipodal pair alone would
not establish the average-risk floor; the reflection calculation does.

## 4. Why A1 graphs work and where the simplification breaks

For fixed deterministic side information per question, a cell is exactly
zero-error decodable iff no two of its states share that side information
and differ in the target. The confusion graph thus captures the entire
cell, because the observation partition is fixed. A1's coordinate graph
specifies those fixed partitions, and its separate continuous/noisy proof
relates their index rate to precision; it does not assert a universal
pairwise rule for selectable experiments.

With cell-dependent actions, let G_{a,t} be each action's confusion graph.
For a given cell and question, there must exist **one** a for which the
whole cell is independent in G_{a,t}. Intersecting the edge sets first
incorrectly allows a different a for each pair. In the three-state seed
that intersection is empty, while a three-state obstruction remains.
One can represent these forbidden whole cells by a hypergraph, or retain
the richer experiment/risk object (C1), which also handles noise.

A2's tangent calculation is weaker still: it checks first-order local
cancellation at each base point. It misses variation of the tangent
coefficient across a cell and quadratic remainder. The inherited
noiseless curvature theorem and Stage 1's joint noise band demonstrate
that these missing quantities change logarithmic costs. Local rank alone
neither constructs a global cell nor verifies its common action.
