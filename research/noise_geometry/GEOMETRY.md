# What continuous geometry alone cannot buy: exact finite-rank replacement

This is a global counterweight to the tree example, not a positive separation.
It applies to ALL actions in the compact action domain, including intermediate
interpolation actions. No finite tree or finite-action restriction is inserted.

## Experiment, information and cost

Let X be a fixed state space (a compact low-dimensional space is allowed),
A a compact action space, and a fixed sensor

    F(a,x)=b(a)+c(a) dot phi(x),   c:A -> R^d continuous,

where b is known and continuous, phi is a known measurable feature map, and
span c(A)=R^d. Features may be highly nonlinear in x. All physical actions
a in A are legal. Each call returns F(a,x)+tau Z with fresh independent
standard Gaussian Z; known tau>=0. The source stays fixed during the experiment.
A randomized adaptive policy selects its next action from its seed, public
query, an allowed prior message M, and earlier observations. K is a deterministic
maximum physical-call budget. The competing policy keeps EXACTLY the same M,
query timing and persistent sample information. It preselects physical actions
before any of their noisy outcomes, and may process them by arbitrary measurable
computation. Transient measurement storage and independent randomization are
allowed for both policies. No pre-query sample cache is introduced.

**Theorem.** Every such K-call adaptive experiment has a preselected experiment
using d^2 K legal physical calls whose simulated complete transcript, and hence
EVERY downstream decision/loss, has exactly the same law for every x, M and
query. The replacement factor is independent of precision, noise and K.
For d=0 the known signal can be simulated without physical calls.

Consequently, for a fixed finite-rank sensor and any risk target,

    K_ad <= K_pre <= d^2 K_ad.

The right side uses more calls. This does NOT assert equality at the same
number of calls, a constant TOTAL number of calls, or an equal-read cache-bit
lower bound. It rules out an asymptotic sample-order advantage at fixed rank.

## A uniformly bounded basis from the entire action domain

Choose d actions a_1,...,a_d maximizing the absolute determinant of the matrix
whose rows are c(a_j). A maximum exists by compactness/continuity on A^d and
is nonzero because c(A) spans. Every c(a) has unique row coordinates alpha(a).
Replace row j by c(a). Multilinearity gives determinant alpha_j(a) det M;
maximality over ALL A gives |alpha_j(a)|<=1. Thus

    sum_j alpha_j(a)^2 <= d, for every a in A.         (G1)

The coefficients are continuous (a fixed inverse matrix times c(a)), so the
replacement is measurable. This is the elementary maximal-volume/bounded-
coordinate argument, not a claim of a new general theory of linear experiments.
Lean checks the determinant implication and variance inequality. Compact
maximizer existence and global coordinate construction remain written.

## Fresh Gaussian blocks give exact simulation

Preselect K independent blocks. Each block has d repetitions at every a_j,
thus d^2 raw calls. Subtract b(a_j) from the average to obtain V_j with mean
c(a_j) dot phi(x), variance tau^2/d, mutually independent. At simulated round i,
run the original policy on the PREVIOUS simulated history to obtain a. Use the
unused block i and an independent standard Gaussian G_i to return

    b(a)+sum_j alpha_j(a)V_j
        +tau sqrt(1-sum_j alpha_j(a)^2/d) G_i.         (G2)

(G1) makes the last variance nonnegative, including the zero-variance case.
Conditional on x and the prior history, the unused block and G_i are independent
of the chosen a. The conditional law in (G2) is EXACTLY N(F(a,x),tau^2).
Induct over the observation kernels on real histories; all complete transcript
laws agree. Random seeds, M and the revealed query can be fixed first and
integrated afterwards. A bounded stopping rule is padded to K, preserving the
original decision. tau=0 also works without extra noise.

Do not reuse one noisy block for multiple simulated rounds. For example, two
repeated original reads at the same action have difference variance 2tau^2;
reusing the same physical average gives difference identically zero. Our d^2 K
accounting deliberately pays for fresh randomness in the physical signal.

## A fixed smooth one-dimensional example with all actions

Let x,a in [0,2pi], F(a,x)=cos(a-x). This is a single fixed C-infinity sensor:
amplitude <=1, every mixed derivative has magnitude <=1, and action-domain
squared energy is pi. No parameter is rewritten as accuracy changes.
The actual actions 0 and pi/2 give cos x and sin x. Since

    F(a,x)=cos a cos x+sin a sin x,  cos^2 a+sin^2 a=1,

TWO fresh basis calls per simulated call suffice, without repetition or
additional noise. `circle_one_step` proves the FULL Gaussian distribution
identity in Lean, allowing degenerate coefficients and zero noise. Every
adaptive K-call policy is therefore matched by a 2K-call preselected policy.
The proof covers the entire continuous circle, not an enumerated query grid.

## What this says about waveform windows

A fixed PERIODIC finite Fourier sensor, with frequencies -B,...,B, has real
rank at most 2B+1 in its action variable, whatever its state-feature nonlinearity.
The theorem applies to every continuous shift/window center in that model.
Thus a fixed finite Fourier truncation cannot by itself reproduce the tree's
sample-order separation. Ordinary bandlimitation on the real line is NOT
asserted to be finite rank; a continuum of frequencies is a different class.

State nonlinearity alone is insufficient. Infinite action rank, a growing
rank, state-dependent noise or a different resource restriction can invalidate
the replacement; none is by itself a sufficient condition for advantage.
Fixed smoothness/absolute derivative bounds alone do not force finite rank.
The localized point-sampling model in LOCALITY.md tests that remaining gap.

## Evidence boundary

The complete replacement theorem above has a written proof. Lean verifies
max-volume determinant algebra, energy/variance completion, exact Gaussian
convolution, all-real circle single-step law, reconstruction, and equality of
measure-valued finite-history recursions GIVEN equal kernels. Construction of
the maximal tuple and the conditional-product experiment for an arbitrary
adaptive policy are not yet assembled into one Lean theorem. The simulation
script is a regression and does not establish these equalities statistically.


## Same-budget contrast: linear Gaussian prior and quadratic Bayes loss

A separate exact no-gain theorem is useful, but its prior is not compact.
Let theta have a FIXED nondegenerate Gaussian prior N(mu0,Sigma0) in R^d;
Y=c(a)^T theta+tau Z; tau>0; continuous compact A and fixed continuous c.
The task matrix L is revealed before the K reads and loss is
||hat z-L theta||^2. Estimates are unrestricted real vectors; this same-budget
claim is not asserted for quantized finite-patch output classes. No state-
dependent non-Gaussian cache message is inserted.

Conditioning on the full observed history fixes the adaptive actions, and
Gaussian completion gives posterior covariance

    Sigma_K=(Sigma0^(-1)+tau^(-2)sum_i c(a_i)c(a_i)^T)^(-1).

The Gaussian posterior remains valid under adaptation: the policy's action
selection is a function of already observed values and independent seeds,
not an additional theta-dependent likelihood factor. The conditional Bayes
loss is trace(L Sigma_K L^T), which depends on the action sequence only.
For EVERY realized sequence it is at least the minimum over fixed sequences.
Averaging cannot beat that minimum; compactness gives an attaining fixed
design. Thus the optimal adaptive and preselected Bayes risks are EQUAL at
the SAME K in this particular prior/loss class. This is the usual Gaussian
covariance argument, not a general prior-free no-adaptivity theorem.

Concrete continuous-action check: theta in R^2 with prior covariance diag(4,1),
unit Gaussian noise, unit-vector actions (cos a,sin a), K=2, L=identity. Every
path's precision has trace 13/4; its inverse trace is >=16/13. Two fixed
angles +/-acos(sqrt(11/16)) give precision (13/8)I and attain 16/13 exactly.
Lean verifies this pathwise 2x2 lower and exact value, plus integration of a
pointwise design lower. Gaussian posterior matrix assembly remains written.
The positive-volume compact localized source in LOCALITY.md has no such
Gaussian linear posterior structure, so the conclusions are consistent.
