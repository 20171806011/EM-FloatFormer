# A restricted probe dictionary separates preselection from adaptation

This follow-up starts after the coefficient/word-interface milestone was
published at 9def08f2d98f300b03bb2409f65a792165cfd12e. It investigates the
THIRD row of the inherited PROBLEM_MAP: the operation is expressible,
but feedback has not identified its correct setting. It is a new explicit
mechanism-calibration model, not a claim about all neural hosts or the
original unrestricted A2 sensor-action dictionary.

## 1. Exact model, continuous task law, and storage

Let N=2^m, m>=1. A global mechanism theta is uniform on the N leaves of a
complete binary tree. Unseen task directions x are in the compact cube
[-sqrt(3),sqrt(3)]^N, with independent uniform coordinates. Mechanism
response is f_theta(x)=x_theta, a smooth linear function. The allowed
local weight block is h_w(x)=w dot x. The correct patch is e_theta.
The reader CLASS is identical for all probing strategies; no new
multiplication or expressive capacity is granted to the adaptive method.

For a continuous uniform task X, E X_i=0, E X_i X_j=1_(i=j), so

    E_X[(h_w(X)-f_theta(X))^2]=||w-e_theta||_2^2.       (Q1)

This is full positive-volume continuous task risk, not loss on selected
basis vectors. The dimension N grows with the mechanism class; no fixed-
dimensional exponential separation is asserted.

It can be attached to the original per-sample experiment without changing
that cache or its read count: retain the SAME state message M, original
single Y and baseline p_(M,0)(Y), and extend the target to z+x_theta and
the readout to p_(M,0)(Y)+w dot x. X is a revealed task direction, independent
of the source and calibration. Averaging over X kills the cross term,
so full source/query risk is the unchanged baseline risk R0 plus (Q1).
For pointwise-in-x risk one may publicly center the baseline mean bias,
or discuss the mechanism component separately; this normalization is
not secretly supplied as a source-dependent weight.

Calibration is a SEPARATE specified feedback oracle for the global
mechanism. It is not an extra deployment Y read. Every legal probe is an
internal tree node v, represented by a vector q_v: -1 on v's left subtree,
+1 on its right subtree, 0 outside v. A call returns

    q_v(theta)+tau Z, Z fresh independent standard Gaussian.

Calibration finishes BEFORE the unseen direction x is revealed; the same
resulting patch is reused for the whole task family. The exact-state
encoder knows (s,v,z), not the unknown global mechanism theta except
through the permitted calibration history.

The dictionary, noise and maximum number of calls are the same on both
sides. Preselected nodes may be randomized independently of theta but
cannot depend on their outcomes. An adaptive policy may choose the next
legal node after feedback. Arithmetic and transient calibration workspace
are explicitly separate from persistent information. The deployed correct
patch stores the leaf index using m GLOBAL mechanism bits, then expands
e_theta by a fixed public rule. The per-sample state cache stays unchanged.
Both strategies are allowed that same m-bit global patch budget. The
lower below even RELAXES it to arbitrary real w, strengthening the converse.
An all-real Gaussian calibration interface is assumed; its finite-width
hardware realization was not tested by the source-reader machine interface.

## 2. Transcript bound for EVERY preselected node set

For k selected nodes and one leaf theta, either every response is zero,
or let v be the deepest selected node containing theta. Record v and
its response sign. This has at most 2k+1 possible keys.

The key determines the entire noiseless transcript. A selected node
strictly deeper than v cannot contain theta, by the choice of v, so its
response is zero. For a selected node u at v's depth or shallower, v and
theta share the same prefix, and theta also shares the recorded child of
v. That prefix and child determine u's response. Equivalently evaluate
q_u at the leftmost leaf in the recorded child of v; this agrees for all
nodes no deeper than v. Tree subtrees are nested or disjoint, so there
is no fourth case. Equal-depth distinct nodes cannot both contain theta.
Repeated selected nodes only waste budget and do not increase this bound.

Thus the number C of nonempty transcript classes obeys

    C<=min(N,2k+1).                                   (Q2)

This proof is uniform over all preselected sets, not an inference from
enumeration. The executable implements the actual deepest-key decoding
and checks it for every subset of the internal nodes through N=16, plus
seeded N=32 designs. Those checks are finite regressions. Lean checks the
finite key-capacity implication; the specialized tree-prefix factorization
above is still written, explicitly supplied rather than hidden as an axiom.

For a transcript class A of size n_A, the posterior is uniform. For ANY w,

    E[||w-e_theta||^2 | A]
      =||w-E[e_theta|A]||^2 +1-1/n_A >=1-1/n_A.

Weighting by n_A/N yields

    Bayes patch risk >=1-C/N >=1-(2k+1)/N.             (Q3)

The finite posterior identity and weighted summation are new Lean claims.
This is a uniform-prior average lower bound and therefore also a worst-
mechanism lower bound. The adaptive upper below holds for every leaf.
The result allows arbitrary reader computations and real weights; it is
therefore also valid with the actual m-bit persistent patch restriction.
A preselected noisy oracle cannot improve this bound: an observer given
the noiseless transcript can add the same independent Gaussian noise
and simulate the proposed noisy algorithm. Condition on a randomized
preselected design and its independent seeds before applying (Q2)-(Q3).

The bound is genuinely about this DICTIONARY. Arbitrary binary-coded
probes can identify the leaf with m noiseless preselected probes, so
(Q3) must not be applied to unrestricted query vectors.

## 3. An adaptive policy under the SAME dictionary

Without noise, start at the root, follow the response sign, and repeat
until a leaf is reached. This uses exactly m probes and stores m bits.

For tau>0 and failure budget delta in (0,1), repeat each chosen node

    ell=max(1,ceil(2 tau^2 log(m/delta)))

times and follow the sign of the sample mean. Conditional on all preceding
choices being correct, the current mean is +/-1 plus N(0,tau^2/ell).
Its sign error is at most exp(-ell/(2tau^2)). The FIRST-error union bound
is therefore <=m exp(-ell/(2tau^2))<=delta. No claim about a wrong branch
having nonzero signal is made: once wrong, later probes can give mean zero.
The proof only bounds the first wrong choice. Fresh noise is essential.

Output the one-hot patch at the selected leaf. Its squared patch loss is
0 if correct and exactly 2 otherwise, hence

    adaptive risk <=2delta,
    calls = m ell = O(log N log(log N/delta))           (Q4)

for fixed positive tau. Noiseless risk is zero after m calls. By (Q3),
preselected risk <=2delta requires k>=((1-2delta)N-1)/2 for delta<1/2.
Thus this specified smooth mechanism class and restricted probe dictionary
have a strict adaptive/preselected sample separation with equal deployed
cache, patch storage and reader capacity. Gaussian sign/tail testing and
sequential probability assembly are written, not end-to-end Lean.

Concrete same-budget instance: N=1024, m=10, tau=1, delta=0.1. The adaptive
policy uses ell=10, hence 100 calls, and has proved patch risk <=0.2
(the direct exponential bound gives <=0.134759). EVERY preselected
100-call policy has patch risk >=823/1024=0.8037109375, even with relaxed
weight storage. Choosing 100 disjoint bottom-level nodes attains exactly
201 noiseless classes, showing the capacity bound is sharp in this case.

## 4. Smallest useful ambiguity and one separating probe

Take N=4 and mechanisms theta=0 or 1. Any number of root probes has the
same law in both worlds: the root returns -1 (plus identical noise).
Their deployed responses x_0 and x_1 disagree on positive-volume subsets
of the continuous cube. Retaining the complete root transcript and adding
arbitrary computation cannot identify which coordinate is correct.

The LEFT-child node is one legal probe with responses -1 versus +1.
One noiseless call resolves this pair. With tau=1, a sign decision has
error Phi(-1), so the one-hot patch's conditional expected squared loss
is 2Phi(-1), about 0.31731, strictly below the indistinguishable pair's
posterior-optimal loss 1/2. Strictness follows, for example, from Mills'
bound Phi(-1)<phi(1)<1/4 (2 pi e>16). The two likelihoods differ, but
one noisy probe does NOT provide certainty or a per-realization guarantee.
This is an actual additional probe with a different likelihood, not a
re-reading of cached noise or a more elaborate computation on old feedback.

## 5. Average transfer is different from safe improvement in every direction

Relative to the zero patch, suppose a deterministic patch w must:
(a) strictly improve every direction with x_theta!=0, and
(b) not harm any direction with x_theta=0.
Condition (b), applied to coordinate directions, forces w_j=0 for every
j!=theta. Then (a) forces 0<w_theta<2. Conversely w=c e_theta, 0<c<2,
satisfies both requirements for all directions. Lean checks the support
necessity, scalar interval and sufficiency. The coordinate argument is
used to test an ALL-directions condition, not as a proxy for average risk;
(Q1)-(Q4) already use the full continuous task law. Wrong support also
causes harm on an open positive-volume neighborhood by continuity.

Consequently average benefit is possible without exact identification,
but this stringent safe-all-directions criterion identifies theta. With
any bounded finite number of tau>0 Gaussian probes, even adaptive ones,
transcript laws for different leaves are mutually absolutely continuous:
every conditional Gaussian likelihood is positive, and finite products
remain positive. Independent policy randomization preserves this fact.
If no-harm is required in EXPECTATION at every zero-target direction,
E_theta[w_j^2]=0 for each off-target j. Absolute continuity transfers that
zero event to another mechanism for which j is the target, preventing
strict expected improvement there. Thus finite Gaussian feedback cannot
give this certainty-level all-directions guarantee for all leaves. This
is a written consequence of the specified finite mechanism/probe model,
not a theorem about every learning model. The confidence/average guarantee
in (Q4) is compatible with it and must not be advertised as that stronger
promise.

## 6. Executed diagnostics and exact boundary

check_tree_probes.py checks 33,006 finite probe designs and the exact
noiseless rational risk 823/1024. With seed 2026112909, 4,000 Gaussian
trials and 100 probes on EACH side, observed patch losses were:

- adaptive one-hot: 0.018, standard error about 0.002987;
- preselected MAP with the same m-bit patch: 1.98, SE about 0.003147;
- preselected relaxed posterior oracle: 0.998706, SE about 0.0000545.

The latter is a more powerful control with uncounted dense real posterior
weights; it is explicitly NOT claimed to be a feasible m-bit stored patch.
All-design bounds and full continuous risk are proved above, not fitted
from these trials. A particular preselected policy performing poorly is
not itself the converse. The exact call counter reports 800,000 calls.
No source cache or extra deployed observation was added to improve the
adaptive side. No arbitrary-probe lower or fixed-dimensional universal
separation is claimed.
