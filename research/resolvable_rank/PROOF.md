# Resolvable observation directions: a full-experiment comparison

Fixed baseline: `70eac1cf6e7fd0f55c09561b0a6e4a275080b6a8`.
A later true-node strengthening for full cubes is in CHEBYSHEV.md; the general
compact-domain result below remains valid. We inherit its exact finite-rank Gaussian replacement. We do not redo the tree
noise law or its fixed smooth localized counterexample.

## 1. Quantifiers, information and the object compared

A is a nonempty compact action domain, X a standard Borel state space (compact
low-dimensional X is allowed), and f:A x X -> R is a FIXED known jointly
measurable sensor. A call at a returns f(a,x)+nu Z, with nu>0 known and fresh
independent standard Gaussian Z. The state stays fixed. All a in A are legal.

An arbitrary policy pi has a deterministic maximum K raw calls. Its next action
is a measurable function of the original random seed R, the same prior message
M, the revealed query, and earlier observations. M may depend arbitrarily on x
and may be randomized. The joint law of the original seed, source, message and
query is identical in both experiments; fresh observation noise is independent
of this initial information. A seed initially independent of the source need
not remain independent after conditioning on a randomized message. The proof
works pointwise in x,m,R and then mixes their common law, so it does not assume
that false conditional independence. Stopping before K is padded
with ignored legal reads. Policies may depend on the target accuracy and noise.
We do not restrict them to linear estimators or a grid of query actions.

Let P_f^pi(x,m) be the law of the ORIGINAL seed R, K observed reals, chosen
actions and final output. Bounded losses below are measurable functions of
x,m,query and this simulated original transcript/output. They do not include
the physical call count as a loss: that resource changes explicitly. Total
variation is sup_E |P(E)-Q(E)|, equal to half the L1 density distance.

Preselected means all physical actions are fixed before feedback; subsequent
computation can be sequential, randomized and nonlinear. No extra persistent
sample-dependent message is added. Public approximation/basis coefficients
are functions of the known sensor, action domain and target accuracy, not of
x. Temporary measurement storage and arbitrary real computation remain allowed.

## 2. Uniform sensor error controls the complete adaptive transcript

Suppose |f(a,x)-g(a,x)|<=e for ALL legal a and ALL x, with e>=0. Run the SAME
policy in the two experiments. At a common seed and observed history h, its
next action a(h) is the same in both likelihoods. The Gaussian KL at that
history is exactly

    D(N(f(a(h),x),nu^2) || N(g(a(h),x),nu^2))
      = [f(a(h),x)-g(a(h),x)]^2/(2nu^2) <= e^2/(2nu^2).

The pointwise log density ratio is affine in the next observation y, so it is
integrable. More explicitly, under f it equals
Delta(h)^2/(2nu^2)+Delta(h)Z/nu with |Delta(h)|<=e, making absolute
integrability uniform over every history. The joint log likelihood ratio is
the sum of these terms. Conditional expectation (or the KL chain rule) gives

    D(P_f^pi || P_g^pi) <= K e^2/(2nu^2).              (2.1)

This is NOT an independence claim about the adaptive observations. The
likelihood uses g at the SAME observed f-history, not at a separate g-policy
trajectory. Standard Borel spaces and measurable mean kernels give joint
Gaussian densities relative to the seed law times Lebesgue measure on R^K.
The seed laws coincide and contribute zero KL. Actions and output are common
measurable functions or common randomized kernels, so data processing applies.
Pinsker, in natural-log convention, gives

    TV(P_f^pi,P_g^pi) <= sqrt(K)e/(2nu).              (2.2)

The bound is uniform in x,m and the revealed query. Integrating the same source,
encoder-seed and query law retains it, so both Bayes and worst-state risks
transfer. For any loss in [0,1], expectation difference is at most TV; the
constant is ONE, not two. For [-1,1] the corresponding bound is twice TV.
No Gaussian observation cutoff, clipped noise or favorable-history assumption
is used.

Independent cross-check: each one-step Hellinger affinity is
exp(-Delta(h)^2/(8nu^2)). Integrating the last observation first, Tonelli and
induction give complete transcript affinity A>=exp(-K e^2/(8nu^2)). Then
TV<=sqrt(1-A^2)<=sqrt(K)e/(2nu), the same constant. `Comparison.lean` proves
the ACTUAL equal-variance Gaussian log-ratio integral and an actual recursive
nonnegative integral over real-valued histories for this affinity lower.
Identification of that recursion with the joint-density affinity and the
general density Cauchy--Schwarz/Pinsker connections are written, not claimed
as end-to-end Lean formalization.

Primary background: [Polyanskiy--Wu, MIT 6.441, conditional divergence and chain rules](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/184197ca5d5418da2415d37e929860b9_MIT6_441S16_chapter_2.pdf)
and [binary testing inequalities](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/26fd180f40b6773bf19b659a4c5e8656_MIT6_441S16_chapter_10.pdf).
The specialized continuous Gaussian calculation is provided above; no finite
alphabet surrogate or unpinned information-theory library is substituted.

## 3. Approximate rank: pay for BOTH comparisons

Suppose g(a,x)=c(a) dot phi(x), with c continuous on compact A. Let r>=1 be
the dimension of span c(A); reduce to that span. All coordinates/basis choices
are public. The baseline maximal-volume construction provides legal actions
a_1,...,a_r and continuous coefficients alpha_j(a) satisfying

    g(a,x)=sum_j alpha_j(a)g(a_j,x),   |alpha_j(a)|<=1.

In each of K fresh blocks, preselect r repetitions at each a_j. Thus
L=r^2 K physical calls. Under the virtual sensor g, weighted averages plus
independent Gaussian variance completion replay the original g-policy exactly.
Let S denote this stochastic replay/output kernel, which also retains R.

It is important that only the ORIGINAL policy/output seed R is retained as
part of the original transcript. The simulator's NEW Gaussian completion
variables are private and marginalized inside S; they are not extra observations
given to pi. Exposing them could reveal a noise component and break the stated
experiment equivalence. The physical noisy blocks are likewise not exposed to
pi beyond their constructed simulated observations.

Let Q_f,Q_g be the laws of these L PRESELECTED physical observations together
with R, under f and g. Equation (2.2), now at length L, gives

    TV(Q_f,Q_g) <= sqrt(L)e/(2nu) = r sqrt(K)e/(2nu).

Hence, by triangle inequality and contraction through the SAME stochastic S,

    TV(P_f^pi, S Q_f)
      <= TV(P_f^pi,P_g^pi) + TV(S Q_g,S Q_f)
      <= (1+r)sqrt(K)e/(2nu).                        (3.1)

S Q_f is an actual nonadaptive protocol using the TRUE sensor. No observation
of g or of unknown state derivatives has been granted for free. A uniform
approximation error e of order nu*eta/sqrt(K) alone is insufficient for this
argument; the r factor must also be paid. The final risk difference for every
[0,1]-valued task is bounded by the right side of (3.1).

**Direct cross-check.** Under f, at simulated action a the replayed conditional
mean is sum_j alpha_j(a) f(a_j,x), and its conditional variance is exactly
nu^2. Therefore its mean differs from f(a,x) by at most

    |f(a,x)-g(a,x)| + sum_j |alpha_j(a)| |f(a_j,x)-g(a_j,x)|
      <=(1+r)e.

Fresh blocks ensure this is the conditional law at EVERY simulated history.
Applying (2.2) directly at K gives the same (3.1). This confirms the factor r
without pretending the long physical transcript has length K. It also shows
that runtime only uses true basis readings, public alpha and private noise.

K=0 uses no calls and is exact. A zero-dimensional known signal can be treated
separately; in the explicit construction below the public coefficient span
has r>=1. nu=0 is excluded: arbitrarily close distinct Dirac observation laws
can have TV=1.

## 4. An explicit continuous finite-rank approximation, including boundaries

First take A=[0,1]^p with fixed integer p>=1. Assume f has an action-variable
C^infinity extension to a fixed neighborhood of this cube, with jointly
measurable derivatives and bounds M_s, uniform in x, on every partial derivative
of total order s. No derivative in x is needed. A jointly smooth sensor on a
compact source and fixed compact neighborhood satisfies these assumptions.
Bounds may grow arbitrarily with s. We use ONE finite s, chosen below, not a
uniform-in-s analyticity assumption.

For integer n>=1 and grid vertices v=j/n, j in {0,...,n}^p, set

    w_j(a)=product_i max(1-n|a_i-j_i/n|,0).

The weights are continuous, nonnegative, and sum to one INCLUDING the boundary.
In 1D, for a<1 use the two adjacent vertices with weights 1-t,t; at a=1 use
j=n-1,t=1. At a=0 use j=0,t=0. This is exactly the same hat formula, not a
periodic wrap. Tensorization gives the p-dimensional partition. Whenever
w_j(a)>0, |a_i-v_i|<1/n; allowing equality for zero-weight endpoints is harmless.

Use the Taylor polynomial of total degree <s at each v and patch with hats:

    T_(j,s)(a,x)=sum_(|alpha|<s) [partial^alpha f(v,x)/alpha!] (a-v)^alpha,
    g_n(a,x)=sum_j w_j(a) T_(j,s)(a,x).               (4.1)

Along the segment v+t(a-v), the s-th directional derivative is bounded by
M_s ||a-v||_1^s <= M_s(p/n)^s. One-dimensional Taylor remainder, followed by
the positive partition, gives the convenient (slightly loose) bound

    |f-g_n| <= B_s n^(-s),   B_s=max(1,M_s p^s).      (4.2)

We discard the beneficial factorial to avoid hiding a convention in B_s.
The segment lies in the cube, so endpoint derivatives use the extension;
there is no boundary smoothness gap. `Approximation.lean` checks an actual
Taylor remainder bound on a real segment and the positive-partition error
step. The ray derivative/multi-index identification remains written.

Every monomial index of total degree <s lies in {0,...,s-1}^p. Therefore (4.1)
has an EXPLICIT separable representation with at most

    d_n = s^p(n+1)^p <= D_s n^p,   D_s=(2s)^p.        (4.3)

Its action coordinates w_j(a)(a-v)^alpha are continuous. Remove linear
dependencies in their public span to get r_n<=d_n; no numerical rank threshold
is used. The unknown state features are Taylor derivatives at the vertices,
but the protocol NEVER reads those features. It replays g_n by legal true
f-values at its maximal-volume action tuple, as in Section 3.

For an arbitrary nonempty compact A contained in a fixed cube, make the
regularity assumption explicit: f has the same bounded-derivative extension
on a fixed open neighborhood U of A. Choose n>=n0 so every grid vertex with
nonzero weight somewhere on A, and its segment to that action, lie in U.
Such n0 exists because A has positive distance from U's complement. Keep only
these vertices; omitted weights vanish identically on A. Partition and rank
bounds still hold, and the maximal-volume physical actions are chosen in A,
NOT at possibly illegal extension vertices. A fixed affine rescaling changes
constants only. Without such an extension/regularity hypothesis, we do not
assert a theorem for an arbitrary compact fractal and undefined derivatives.

## 5. Solve the rank/error loop uniformly, with integer choices

Fix ANY C,c,rho>0. For 0<eta<=1/4, suppose 1<=K<=eta^(-C) and nu>=eta^c.
Set gamma=C/2+c, theta=rho/(2p), and choose the SINGLE integer

    q=1+ceil((gamma+1)/theta),   s=p+q.

Thus q>=1 and theta q>=gamma+1. Define D=D_s, B=B_s and a fixed scale

    H=max(1,n0,2 D B),
    n=ceil(H eta^(-theta)).                           (5.1)

All these constants depend only on the sensor/domain and C,c,rho, never eta,
the policy, state, seed, message or query. The large H is deliberately crude;
we optimize the exponent, not practical constants. Integer ceilings give
H eta^(-theta)<=n<=2H eta^(-theta), and H^q>=H>=2DB.

Using r>=1, (3.1)--(4.3) imply

    TV <= r sqrt(K) e/nu
       <= D B n^(-q) eta^(-gamma)
       <= (DB/H^q) eta^(theta q-gamma)
       <= eta/2.                                     (5.2)

The ACTUAL number of true-sensor preselected calls is

    L=r^2 K <= D^2 (2H)^(2p) K eta^(-rho).            (5.3)

This closes the loop: r entered the required precision before n and s were
chosen. No uncertain approximate rank or post-hoc rank threshold enters the
argument. Approximation.lean checks the integer mesh and exponent/cost budget
using t=-ln eta, with n=ceil(H exp(theta t)); its logarithmic parameterization
is equivalent for every eta in (0,1], not only a dyadic subsequence.

**Theorem.** Under the above fixed finite-dimensional compact action and
uniform action-smoothness assumptions, for every C,c,rho>0 there is a finite
constant A_(f,A,p,C,c,rho) such that every stated K-call adaptive policy has
an actual preselected policy with at most A K eta^(-rho) calls and complete
simulated-transcript TV<=eta/2, uniformly over x,m and queries. Both use the
same source cache and persistent output representation. Therefore every
[0,1]-valued task risk increases by at most eta/2.

In particular, a policy with risk <=eta/2 is replaced by one with risk <=eta.
We do NOT silently promise risk eta from an adaptive risk eta plus additive
eta. With a different tolerance split, change H by a fixed factor.

## 6. Exactly what exponent gaps are excluded

For a noise family nu(eta)>=eta^c, an adaptive upper at risk eta/2 with
K<=const eta^(-a) rules out a preselected lower at risk eta of
const eta^(-(a+epsilon)) for any fixed epsilon>0: take rho<epsilon (absorbing
the adaptive constant into H, or into an arbitrarily small exponent slack).
This statement preserves the factor-two risk comparison. If nu changes
irregularly with eta, we do not replace nu(eta) by nu(eta/2) without a separate
regularity argument.

At fixed positive nu, define minimal budgets by EXISTENCE of policies meeting
the requested risk, and assume their adaptive upper logarithmic exponent is
finite. Then the comparison with eta/2 and the trivial K_ad<=K_pre imply equal
upper and lower logarithmic sample exponents for adaptive and preselected
protocols. Constant rescaling of eta leaves limsup/liminf unchanged. Equality
of these two exponents with each other, i.e. existence of a limit, is NOT
asserted. Exact same-budget risks, constants and logarithmic factors may differ.

Only finite smoothness s selected for rho is used. Thus full C-infinity is
sufficient to obtain EVERY positive rho, not necessary for one chosen overhead.
The explicit finite-order upper has extra exponent arbitrarily close to
2p(C/2+c+1)/(s-p) when s>p. This is an upper, not an optimality claim.

The baseline's fixed C-infinity locality example violates the polynomial
noise floor, so it is consistent with this theorem. Fixed finite smoothness
and unbounded-loss issues are treated separately in BOUNDARIES.md; none is
smuggled into the main bounded-loss result. A smaller rank overhead via optimal
design/matrix concentration is optional and not required for (5.3).
