# Beyond a fixed sensor grid: exact risk and its three causes

Follow-up AFTER publishing the C0-diffuse checkpoint
`861ec701a144cb52a91d59fa042bddb443239bbc`.

## What this adds and what it does not

**New for this track:** a positive-volume original-source counterexample
shows that vanishing fixed-bin concentration deficit is NOT sufficient
for low risk. We then give an explicit non-grid Gaussian posterior-replica
coupling with EXACT marginals and EXACT optimal-reader risk, and kernel
check the underlying identities for actual probability measures. This
provides a precise interface between the new lower certificates and the
already authorized information/computation/probe-identification problem.

**Excluded:** a decoder may not be given the true sensor bin just because
an analyst used it to build a converse. Failing to find good pairs in one
binning is not evidence that an actual one-read decoder works.

**Rethink:** inspect both the posterior spread and the cost of computing
the correct posterior mean. A reusable computation patch can reduce a
readout gap; it cannot reduce a posterior uncertainty term with the same
available data and correctly specified mechanism. Unknown mechanisms
add a separate identification term, under an explicit mechanism model.

The squared-loss/conditional-variance identities are standard probability
identities, NOT claimed as newly discovered mathematics. The original
whole-cell operational characterization was already in
`cache_observation_computation/CELL_EXPERIMENTS.md`. What is added here is
the explicit Gaussian pair kernel, its connection to the failed-bin
example, and actual-measure Lean verification of the risk decompositions.
No unrestricted continuum rate improvement is claimed.

## 1. A zero certificate with positive actual risk

Use the ORIGINAL source and the admissible query t=0, action a=0. Put
sigma=2^-10, r=sigma^2, eta=sigma/32, rho=r/64, and d=sigma/128. Fix
s in [.2,.3], and let one actual message contain the union of TWO boxes:

    B-: |v-(1/4-sigma/4)|<=eta, |z-2/5|<=rho;
    B+: |v-(1/4+sigma/4)|<=eta, |z-3/5|<=rho.

Both are contained strictly inside the original compact source and have
strictly positive source mass. The assignment can be completed to a
finite measurable encoder by giving the rest of the source another
message; we claim only the conditional risk of this one cell/policy.
Density remains exp(s+v), not a replacement two-atom or uniform prior.

Since (1/4)/sigma is an integer, every B- state belongs to one true sensor
bin and every B+ state to its adjacent bin. Each bin's z support has
width 2rho<d and is contained in at most two consecutive target bins.
Consequently q_j=B_j for both bins in (G3), and its deficit is EXACTLY
zero. This is true of the full continuous boxes, not just their centers.

But every cross-box mean difference is <=sigma/2+2eta<sigma, and every
cross-box target gap is >=1/5-2rho>=3/20. Let p-,p+ be the ACTUAL box
masses. Pair their normalized restrictions with weight min(p-,p+).
Both marginals are dominated by the actual cell law. Gaussian overlap
therefore gives, for every decoder using this action,

    Risk(C) >= kappa*(3/20)^2*min(p-,p+)/4 > 0.         (B1)

After dividing by p-+p+, this is a positive conditional lower bound;
its value at the displayed parameters is >7.52e-7. The zero bin deficit
therefore has no sufficiency interpretation. This is not a new all-source
rate lower bound, and it does not say all action policies for this code
were compared. The example targets the claimed sufficiency of that
particular certificate for the actual chosen action.

`bin_boundary_geometry` and `boundary_target_gap` check the inequalities
for positive-width boxes; `close_means_ambiguous` and the inherited
Gaussian integration check the actual Gaussian mechanism. The continuous
restriction/normalization assembly is written as in PROOF.md.

`check_boundary.py` evaluates the actual masses analytically and uses
64- and 96-node Gaussian quadrature in the within-box v coordinate,
followed by adaptive observation integration. The diagnostic conditional
Bayes risk is approximately 0.0094107209705652, plus the within-box
z-variance rho^2/3. Independent evaluations agree at about 1e-17; this is
numerical evidence, not an interval-certified risk proof. The strictly
positive analytic bound (B1) is the proof. True-bin indices are never
provided to the numerical posterior reader.

## 2. Exact Gaussian pair kernel for an arbitrary measurable cell

Fix one nonzero actual finite cell measure nu, one query t, and ONE action
a for the entire cell. All three remain fixed inside the following
integrals. Let phi_sigma be the actual N(0,sigma^2) density, and define

    f_x(y)=phi_sigma(y-mu_a(x)),
    q(y)=integral f_x(y) nu(dx),
    b(y)=integral T_t(x) f_x(y) nu(dx),
    m(y)=b(y)/q(y).

For sigma>0 and ||nu||>0, q(y)>0 for every y. Targets and sensor means
are bounded; all kernels are measurable and their required integrals
exist. The true posterior is nu_y(dx)=f_x(y)nu(dx)/q(y). Form the
posterior-replica coupling

    Pi(dx,dx') = K(x,x') nu(dx)nu(dx'),
    K(x,x') = integral f_x(y) f_x'(y)/q(y) dy.           (E1)

Tonelli applies to nonnegative kernels, even before proving pointwise
finiteness of K. Each row integrates to

    integral K(x,x')nu(dx')
      = integral [f_x(y)/q(y)] q(y) dy = 1.

Thus BOTH marginals of Pi are EXACTLY nu, and Pi has mass ||nu||. In
particular K is finite for nu-product-nu-almost every pair. The coupling
uses every pair with its correct posterior co-occurrence weight, instead
of summing testing bounds without a marginal budget or binning means.

For every square-integrable decoder g,

    R(g;nu,t,a)
      = (1/2) integral (T_t(x)-T_t(x'))^2 Pi(dx,dx')
        + integral q(y) [g(y)-m(y)]^2 dy.              (E2)

To prove it, condition on y. For two independent replicas of nu_y,
E[(T-T')^2]/2=Var(T|y). Expanding the square gives
E[(g-T)^2|y]=Var(T|y)+(g-m(y))^2. Integrate against q(y)dy.
All terms are nonnegative and finite for the clipped optimal reader;
for an infinite-risk reader the lower claim is automatic.

`PosteriorRisk.lean` checks the expansions and replica identity for ANY
actual probability measure with integrable T and T^2. It does not assume
a finite source. The construction of the parameterized Gaussian posterior
nu_y and the complete Tonelli assembly of (E1)-(E2) are written, not yet
an end-to-end Lean theorem.

For fixed (nu,t,a), the first term of (E2) is exactly the Bayes risk,
attained by g=m. For a finite deterministic encoder partition, the optimal
risk at each fixed query is therefore

    sum_M min_a (1/2) integral (T_t-T_t')^2 Pi_{M,a}.   (E3)

The minimization is OUTSIDE the whole-cell pair integral. Moving it inside
to choose a different action for each pair would change the model.
No bit count or new optimal slope follows merely from writing (E3).

For completeness in this specified compact Gaussian model, the cell Bayes
risk is continuous in (t,a). On bounded y intervals q is strictly positive
and the defining integrals are continuous by bounded convergence. Uniform
tails are dominated by a constant times an integrable Gaussian envelope,
since all mu_a lie in [-L,L] and T_t is uniformly bounded. Hence a minimum
exists on compact [0,1]. To avoid assuming a measurable exact selector,
use a finite rational action net. Uniform continuity on the compact
(t,a) square makes its minimum uniformly eta-optimal; finite first-minimum
tie breaking is measurable in t. The associated b/q reader is measurable.
Let eta decrease to zero after summing the finite message family. This
also justifies the infimum of the original sup_t risk for a fixed finite
partition without making a hidden point-dependent action choice. This
compactness/approximation argument is written only. Randomized encoders
remain conditioned stochastic partitions, not equated to deterministic
ones. Random action choice cannot improve a fixed cell's minimum.

## 3. Information, computation, and unidentified mechanisms

In the original model the source and sensor mechanism are known; only
old state X is hidden at readout. The first term of (E2) is irreducible
state uncertainty GIVEN the available cache and observation. It may
reflect finite cache, observation noise, or a source quantity absent from
the encoder's original noisy data. It is not automatically a pure cache
penalty. A new independent observation or different encoding changes the
posterior experiment. A different reader on exactly the same information
only changes the second term.

To discuss feedback-written weights, explicitly extend the model by an
unknown mechanism Theta in {0,1}, with a specified prior and likelihood.
Let I denote ALL data actually available at readout: message, selected
question/action, the actual fresh observations, probes and allowed seeds.
At each I, let w=P(Theta=0|I), let P_i be the conditional state law given
(I,Theta=i), and let m_i=E[T|I,Theta=i], V_i=Var(T|I,Theta=i). Then

    E[(g(I)-T)^2|I]
      = w V_0+(1-w)V_1
        + w(1-w)(m_0-m_1)^2
        + [g(I)-(w m_0+(1-w)m_1)]^2.                  (T1)

The three nonnegative terms are, in this conditioning convention:

1. State uncertainty even with the mechanism specified.
2. Mechanism uncertainty that matters to this target.
3. Failure of the implemented reader to output the correct mixture mean.

`two_posterior_decomposition` checks (T1) for actual probability measures,
using replica integrals for V_i. `mechanism_term_nonneg` checks its
probability-weight condition. Forming the posterior family from a concrete
feedback experiment and averaging (T1) over I remain written steps. This
is a Bayesian statement under the explicit prior; a two-world minimax
obstruction follows by lower-bounding its equal-prior average, not by
assuming nature draws a prior in the original A2 problem.

This separates useful interventions without promising that every one has
a unique causal attribution. If two mechanisms give identical laws for
ALL existing probes, then those probes cannot change their posterior
odds; extra arithmetic or re-storing the same feedback cannot remove a
positive mechanism term. A probe whose likelihoods differ can reduce it.
A new state observation might ALSO identify the mechanism in a coupled
model; no unconditional non-substitution claim is made. If m_0=m_1 for
the intended task, the mechanism term is zero despite unidentified Theta.
One need not identify irrelevant mechanism directions.

All sample-dependent weights are part of M and consume the same storage
budget as other labels. A fixed global arithmetic program is a reader,
not another state channel. Learned mechanism weights encode probe-derived
information and require their stated storage budget. The already located
Antigravity multiplication/filtering circuits show expressibility under
their operand/model assumptions; they do not supply a missing posterior
or identify a correct weight setting from indistinguishable probes.
Those inherited examples and missing raw receipts are not re-claimed here.

## 4. Stop this local route at its actual boundary

The C0 extension is solved, the non-grid certificate is valid, and its
zero-deficit converse has been disproved by an actual positive-volume
example. The exact posterior functional preserves the required quantifiers
but has not yielded a new all-source rate inequality. We therefore do NOT
add more grid masks or assert a general exponent. The next falsifiable
problem in NEXT_TASK.md concerns the complexity of the permitted reader,
where a strictly stronger obstruction than the inherited affine one would
advance the cache/computation exchange without assuming a grid.
