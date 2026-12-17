# Adaptive hard-budget observers: whole-tree quotient and settlement boundary

Follow-up to 8edf5eadcc8f7c5a502278f62ee21872d531a2f2,
which gives the mode-conditioned max-plus port, the forward implication
from per-word equivalence to whole-tree safety, and an unrestricted
mode isolator. Here the queried objects are actual adaptive trees, not
arbitrary words or a general controller-synthesis problem.

## Setting and exact interface

Finite horizon, static finite hidden mode I, positive prior on each
reachable mode. At each chosen action a, every reply y has positive
probability in each mode; any per-edge charge is hidden, nonnegative
and additive. Conditional on the mode and chosen action the edge law
does not depend on prior realized charge. There is no runtime denial,
meter reading, forced terminal settlement, or budget-dependent change in
likelihood. Fix cap B and a finite menu M of allowed deterministic
whole trees; each leaf may have a decision. At an entry label v_i is
the attained maximum spent in mode i across the histories it merges.

Write c_i(a,y) for the maximum compatible charge and g_i(T) for the
maximum over root-to-leaf paths of summed c_i. Equivalently,

    g(stop)=0;
    g_i(a; (T_y)_y) = max_y [c_i(a,y)+g_i(T_y)].

Finite attainment and the stated Markov condition allow concatenating
a worst entry history in mode i with a maximizing future in that
mode. Full support ensures the marked path actually occurs. As costs
are nonnegative, checking all leaves checks all prefixes. So the allowed
tree T is universally safe from the label iff v <= B-g(T) componentwise.
Each tree corresponds to a downward box (empty if some corner negative).
An equal corner gives the same test; include only distinct nonempty
boxes restricted to the reachable profile domain. The vector of
memberships is an exact coarsest summary for *which named trees* are
safe: it answers each test, and any finer distinction between equal
answers cannot be identified by such a query. This is behavioral
minimality, not a claim of efficient synthesis, minimum memory over
time, or applicability after adding previously disallowed trees.
For only the best attainable risk, further coincidences are possible;
the claim concerns every named tree.

Exact incremental construction: recursively generate child corners
by the grammar/rules of the menu, and take coordinatewise min over
child corner minus c(a,y) at the parent. This compresses any number of
leaves to one corner per experiment. A coordinate i can be discarded
for a single feasibility test if another coordinate always yields a
tighter slack over the reachable entry domain. Equality of per-tree
signatures need not give transition congruence for arbitrary unrelated
menus. For compatible phase menus allowing plug-in of any chosen
child continuation into a safe all-stop shell, yes: compare the shell
and every such graft to recover all corresponding child signatures
after a safe action. With nonnegative charges, unsafe shell excludes
the root action from every legal continuation.

## Conversely: when do words add no expressive power?

Suppose the menu is stop-off-word closed for each queried word: the
marked action is executed while the observed reply prefix matches and
the tree stops immediately on the first deviation. For reply-independent
charges, the spend of any deviation in any mode is the charge of an
action prefix of the marked word. Thus each queried single-word budget
test is identical to the corresponding implementable tree test. Forward
implication (all branch tests imply all tree tests) then gives equality
of the quotients. Full support and nonnegative charges are essential
to this argument as stated. The same conclusion holds for a specific
word when all off-word sibling maxima at each visited node, plus
prefix spend, are bounded coordinatewise by its complete marked spend.

### Strict example with one unavoidable sibling

B=2, fair modes. An uninformative fair-coin entry can have hidden
deterministic modal charges (1,0) or (0,1), giving entries v=(1,0),
w=(0,1) at the same posterior; both are safe and same worst spend.
A full-support coin action a has reply-specific charges c(a,0)=(2,0),
c(a,1)=(2,2). Word (a,0) passes only from w; every tree rooted at a is
unsafe from both, as sibling 1 is possible and already over budget.

Also include common safe b (free read correct with probability 3/5)
and c (unit charge in both modes, read correct with probability 4/5).
Actual allowed menu: STOP, a with both replies stopping, b alone,
c alone, and b followed by c after reply 0 only. The two profiles
have identical entire menu signatures, not just equal feasibility for
one test. The last tree genuinely adapts; Bayes errors stop=1/2,
b=2/5, c=1/5, adaptive b-then-c=3/10. These are stochastic
full-support observations, not perfect labels or a singleton menu.
Merging the entry histories into one label leaves every allowed
safety and risk test unchanged even though the modal profiles differ.
The rejected singleton word can be distinguished only by conditioning
on its favorable reply, not by safely executing its off-word shell.

## Ordinary risk no-go and minimal added semantics

For any common fixed tree T and fixed entry posterior pi, the mass in
mode i at a visible leaf is pi_i times the product of reply likelihoods
along that leaf. Neither entry charge nor its correlation with mode
appears. For 0–1 prediction ordinary Bayes error is 1 minus the sum
over leaves of the largest mode mass; any common terminal loss or
fixed decoder gives the same corresponding expected risk under both
entries. No requirement to use Bayes decoding in the safety argument.
Equal universal branch budget tests imply identical safe subsets of
any common restricted tree menu. Thus equal posterior and these tests
also imply identical optimized ordinary Bayes risk, even if the
underlying cost laws differ. A matched counterexample in those
semantics is impossible. A restriction using an inaccessible prior
case/state flag instead of a common menu would change the premise.

Contrast only if settled cost becomes an observed terminal input or
the evaluator expressly conditions its stratum-specific Bayes
problem on it. B=2, fair mode; hidden entry spend S is in {0,1}.
Law A: P(S=I|I)=3/4; law B: S independent fair. Two fair visible
entry replies can be run and merged under each law, and an early
kernel choice can prepare either A or B. Entry S and I marginals
are both fair in both laws, and both spend maxima are (1,1). All
original branch/tree cap tests therefore agree, even as numerical
worst spends. One additional unit-cost probe returns a noisy binary
read R of I correct with probability 2/3, independent of S conditional
on I; full support, pathwise safe. With no settlement channel, Bayes
risk is 1/3 for both. For each terminal total spend d in {1,2}, if
settlement is revealed before answering, law A has conditional prior
3/4 in favor of I=d-1; probe likelihood ratio is only 2 and cannot
overturn prior odds 3, yielding conditional risk 1/4. Under law B
the prior conditional on d is fair and risk is 1/3. Averaging over
the two settlements gives the same distinct risks. Probe branch
likelihoods and costs were not made budget-dependent. This is a
genuine semantic extension (or a conditional evaluator), not a
counterexample to the ordinary hard-budget theorem. A sufficient
interface under this extension is the joint law of (mode, entry
spend), plus the common edge kernel; for a finite menu equality of
mode×visible-leaf×settlement masses suffices. No general minimality
claimed for that richer law.

This result is distinct from a closed cover or unrestricted exact
dynamic programming claim: it identifies observations determining
equivalence and an impossibility boundary before changing risk
semantics. The exact arithmetic fixture and the Lean arithmetic
spine are separate from the written kernel/experiment argument.
