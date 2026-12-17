# Which losses survive a handoff?

## Free suffix capacity is not a refund

At a cut after three reads, let \(M\) be the only retained state.
Attach any finite number \(s\) of further independent binary symmetric
reads of the **same** latent with known error rates in \((0,1/2)\).
No command or answer is relayed except through the allowed state. For
known channels, the chain rule and conditional channel bound give
\[
 I(X;M_{\rm end})\le I(X;M)+\sum_{i=4}^{3+s}C_i.
\]
Thus an arbitrarily wide later controller cannot restore missing earlier
gain relative to the common full-history capacity sum. For \(k=7,8\)
one attains equality with the local optimizer: ask a posterior median at
each available label, keep that label and the new answer, and repeat.
Widths \(k\,2^u\) after \(u\) further reads suffice. The entire finite
tree can be tabulated *in advance*; the interval pullback is taken in the
posterior conditional on the **label**, not a selected path within it.

For the unknown-channel game in [CALIBRATION.md](CALIBRATION.md), the
same minimax gap persists under this width allowance. For any fixed
policy the entire expected gain stays affine in the one uncertain use;
at every design \(s_0\) its value is at most the known-channel optimum
plus suffix capacity. Apply the endpoint lower bound of (6). Conversely,
take the optimal design in (6) and use **design** posterior medians for
the suffix, with the **design** Bayes updates. At every label of the
design, a suffix read with known channel likelihood \(W(y\mid X)\)
multiplies that model's density by \(2W(y\mid X)\). Under the actual
law its expected log increment is still exactly
\(\ln2-h(p_i)\), since the actual suffix noise is known. This argument
does not suppose that the suffix replies are balanced under the actual
unknown law. It explains why a mismatch need not accumulate here.

## A global-cut composition theorem

Take any finite \(m\ge1\), with \(T=3m,\ N=8^m\). Each of the \(m\)
blocks comprises three known crossovers. Block \(j\)'s nominal crossover
is
\[
 \bar p_j=\frac{2^{e_j}}{q_j+2^{e_j}}\in[.249,.251]
\]
where \(e_j\) are nonnegative integers and the odd integers \(q_j>1\)
are pairwise coprime. Such sequences exist for arbitrary finite \(m\):
after \(q_1=3,e_1=0\), take arbitrarily large \(e\) with \(2^e\equiv1\)
modulo the product of previous odd factors (powers of an invertible
residue have finite order), and set \(q=3\cdot2^e+1\). It is 4 modulo
each old odd factor, so is coprime to them. Define
\[
 D=\prod_{j=1}^m(q_j+2^{e_j})^3,\qquad
 \eta=\frac1{8192NTDm^2},\qquad
 \theta=\frac1{(2048NDm)^2}.
\]
The three actual probabilities in each block stay in the local cube and
within \(\eta\) of the nominal one. Their differences may be nonzero
and may differ in direction across blocks. There is still **one**
continuous scalar, with the same prior, through all \(3m\) reads.

**Theorem.** If the only binding memory constraints are the global
bounds of \(7^j\) names at times \(3j\), the optimal terminal deficit
is **exactly**
\[
 \boxed{\sum_{j=1}^m L_7(p_{3j-2},p_{3j-1},p_{3j})}. \tag{7}
\]
Widths \(2\cdot7^{j-1}\) and \(4\cdot7^{j-1}\) are necessary and
sufficient inside each block for this value, and allowing larger
between-cut widths does not improve it. No per-parent fanout or parent recoverability condition is
imposed. In fact every deterministic controller of deficit at most
\(\theta\) uses all \(7^j\) labels at each cut, with exactly seven
disjoint children per parent. The same **value** bound holds for
randomized controllers by conditioning, not necessarily the structural
statement on every tape of a small-average-deficit random controller.

**Upper bound.** Keep the parent label and append each locally optimal
seven-label child, performing all CDF transformations in the posterior
of that parent. Every inherited posterior is atomless and all label
trees are finite. Conditional gains add by the chain rule. Since
\(|p_i-p_{i'}|\le2\eta\) within each block, \(j,h_3\) in the LOCAL
notation are at most \((2\eta/.373)^2<32\eta^2\) by (3).
The balanced feasible solution therefore gives total deficit at most
\(8m\eta^2<\theta\).

**Why approximate mergers still have a common signature.** It is enough
to consider deterministic controllers of deficit at most \(\theta\).
The prefix capacity deficit at **any** cut is no larger than the
terminal one by the suffix inequality. Hence, by (1) at that prefix
(with \(2^{\rm length}\) in place of eight), every full-prefix receipt
probability is within \(\sqrt\theta\) of uniform. If an earliest skip
occurs, its prefix has probability at least \(1/(2N)\), while its
charge per use exceeds \(1/36\), impossible. Fix the original policy
and take all its predicates on all receipt histories; there are finitely
many. We can either work almost everywhere or use the finite positive-mass
atoms determined by that family of predicates.

For any prefix \(a\), the **nominal signature** at a point
\(x\) is the vector of its blockwise agreement counts there, computed
using these same predicates, including any last partial block. With nominal channels its likelihood is
a rational with denominator dividing \(D\). Its numerator before reduction,
over the natural partial denominator, has factors
\(\prod_{i\le j}q_i^{K_i}2^{e_i(r_i-K_i)}\), where \(r_i\) counts reads so far
in block \(i\).
Distinct signatures give distinct products by the pairwise coprime odd
factors, hence nominal pointwise separation at least \(1/D\).
The actual path likelihood differs from the nominal one by at most
\(T\eta\), telescoping the products. Thus if two histories mapped to
the same actual label have different nominal signatures at a point,
their actual likelihoods differ by at least \(1/(2D)\). The pointwise
internal term in (1) dominates their pair cost, at least
\((A-B)^2/[4(A+B)]\ge1/(16D^2)\), since \(A+B\le1\).
This is a pointwise bound even if the offending pair varies with the
point. The set where **any** such merger occurs at a given cut has
prior mass at most \(16D^2\theta\). Intersecting over all \(T=3m\) read times gives a
single set \(E\), depending on the latent only, with
\[
 \Pr(E^c)\le48mD^2\theta.
\]
On \(E\), histories sharing a label at any read time have
the same whole signature function. No exponential union over pairs is
needed. This is a proof device; the controller never observes \(E\).

**Recovering a seven-way branch on the common set.** Condition the
prior on \(E\) and use the nominal channel probabilities, keeping the
unchanged response tree. Each prefix probability is within
\[
 \sqrt\theta+48mD^2\theta+T\eta < 1/(1024N)
\]
of uniform: the three errors are respectively the actual TV bound,
conditioning the latent, and changing the likelihood factors.
Every full prefix therefore has relative error below \(1/1024\).
Given any prefix, each particular next two responses has probability
above \(.24\) and each particular next three above \(.12\) whenever
they fit in the horizon.

Fix one full parent history and consider its eight next paths. Two
paths with a common first digit cannot share a last-block agreement
count function on \(E\). A last-bit-only difference changes count.
For a second-digit divergence equality would force opposite third
agreements, so conditional on the first digit those two particular
two-response continuations would have total probability
\(2\bar p_j(1-\bar p_j)<.48\), contradicting the two lower bounds
above. If two paths have a common count function but different first
digits, their shared count must be 1 or 2 at every point of \(E\),
since the agreement-word bijection supplies only one count-0 and one
count-3 path. Under the nominal posterior given the parent on \(E\),
their marginal leaf probability thus has form
\[
 (1-u)\bar p_j^2(1-\bar p_j)+u\bar p_j(1-\bar p_j)^2>.12 .
\]
At \(u=1/2\) the left side is \(\bar p_j(1-\bar p_j)/2<.12\);
therefore the count-2 set has probability \(u>1/2\).
Two disjoint merged pairs would then share a positive-mass count-2
set, requiring four count-2 paths instead of three. So every single
parent history has at least **seven distinct extensions in signature**.
At one read the two extension counts are distinct. At two reads there
are four distinct extensions: siblings differ in the last count, and a
cross-first merger would again force two two-response continuations
of total probability \(2\bar p_j(1-\bar p_j)<.48\). Thus the same
argument also bounds the earlier widths from below.

**Global pigeonhole and lower bound.** Distinct parent signatures stay
distinct in any child because earlier components remain part of the
signature. Choosing one representative per distinct parent signature
therefore proves at least \(7^j\) signatures inductively, and at least
\(2\cdot 7^{j-1},4\cdot 7^{j-1}\) after the first and second read
inside that block. The equality
of signatures within labels on \(E\) and the global label cap imply
exactly one actual label per signature, at every complete-block cut.
Consequently children of distinct labels are disjoint. Each label has
at least seven children from any representative, hence exactly seven.
These are the original controller's actual children: all branches have
strictly positive conditional probability, and a finite-state policy
cannot depend again on the hidden path within a parent label.

Return now to the **actual**, unconditioned experiment. Given parent
\(M_{j-1}\), the row has at most seven child labels. The prior-free
LOCAL converse bounds that row. In particular
\[
 I(X;M_j)\le I(X;M_{j-1})+I(X;M_j\mid M_{j-1})
 \le I(X;M_{j-1})+\sum_{i=3j-2}^{3j}C_i-L_{7,j}.
\]
Sum over the cuts. Controllers outside the small-deficit regime are
already beaten by the feasible upper bound. This proves (7).

## Scope and exact replay

The global radius is intentionally conservative and extremely small.
It depends on all nominal denominators **and** on the horizon. The
argument neither covers repeated identical nominal odds in different
blocks nor promises a fixed perturbation radius as \(m\) grows. It
does not classify a terminal-only cap without the intervening cuts.

The two-block rational example uses nominal odds \(3,1537/512\),
\(\delta=2^{-68}<\eta\), actual triples
\((1/4,1/4+\delta,1/4)\) and
\((512/2049,512/2049,512/2049-\delta)\).
The exact CPU replay builds the second-block command tree separately
from each of the seven **merged-state** posterior measures on the
same original coordinate. The final 49 joint densities sum to 1
pointwise on all 56 induced atoms; the total deficit is positive and
within \(2^{-180}\) nats of the formula. This is a small algebraic
stress test, not a claim that such tiny noise differences are measurable.
