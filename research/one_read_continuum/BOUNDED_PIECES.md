# Stage 2A: a broader nonlinear readout obstruction

## What is new, what is excluded, what to rethink

New: a reader that chooses among at most K affine formulas, with arbitrary
measurable switching, obeys the uniform written lower bound

    b >= 2 log2(1/r)-4 log2 K-C,
    whenever sigma>=512 K r, 0<=delta<=1.                  (P1)

For every fixed K this gives coefficient 1 on the critical path. This
strictly extends the affine obstruction to clipped affine readers and
all fixed finite feedforward ReLU readers, including arbitrary
cache/question-dependent coefficients.
Excluded: a constant number of linear pieces, even selected nonlinearly
from the observation, closes the continuous-query gap.
Rethink: how must decoding complexity grow to use fewer bits? This result
still does not restrict arbitrary nonlinear measurable readers or smooth
SiLU networks by their parameter count alone.

## 1. Reader class and unchanged experiment

Keep the original A2 compact source, exact-state encoder, message before
query, one fresh Gaussian observation Y=v-a s+sigma Z, a in [0,1], and
sup_t E error_t^2<=r^2. Let K>=1 be an integer known before observations.
After fixing the message, question and independent seeds, the reader has
K real affine formulas l_j(y)=alpha_j+beta_j y and a measurable selector
J(y) in {1,...,K}; output l_{J(y)}(y). Switching sets may be disconnected
or highly irregular. K counts distinct allowed formulas, not necessarily
intervals. The coefficients and selector may depend on r,sigma,M,t,seeds.
No bound on coefficient magnitudes or number of switching boundaries is
assumed. In particular clipping one affine reader uses at most three
formulas. For a fixed ReLU network, fixing all activation signs fixes an
affine formula in Y, so at most 2^P formulas suffice with P ReLU units.

## 2. Find a small-slope formula near each successful source

Let R_t(x,seed) be the conditional squared risk over the fresh Gaussian
noise. Since E R_t<=r^2, the source/seed event

    R_0<=8r^2 and R_1<=8r^2

has probability at least 3/4. Fix such a source and one endpoint, and put
mu=v-a s, T=T_t, B=128 K r/sigma. The observation density is bounded by
1/(sqrt(2 pi) sigma)<=1/sigma. For a formula with |beta_j|>=B>0, its
successful-observation set |alpha_j+beta_j y-T|<=16r is an interval of
length 32r/|beta_j|. Even after discarding its actual switching set,

    P(|l_j(Y)-T|<=16r) <=32r/(|beta_j| sigma)<=1/(4K).

The union over all high-slope formulas has probability <=1/4.
Conditional Markov gives P(|output-T|>16r)<=1/32. Also
P(|Z|>4)<=1/16 by the unit Gaussian second moment. Thus probability at
least 21/32 remains with all three properties: accurate output, bounded
noise, and an active formula with |beta_j|<=B. (Strict versus weak threshold
only improves the union estimate.) Some such formula and observation exist.
For it,

    |alpha_j+beta_j mu-T|
      <=16r+4sigma B<=528 K r=:E.                         (P2)

If sigma>=512Kr then B<=1/4. Thus every successful source belongs to
at least one of the K endpoint mean-error bands with a globally small
coefficient. No measurable choice of the winning formula is needed: use
the finite union of all eligible bands. Nor does this existential noise
argument grant the receiver a second reading.

## 3. Apply the affine geometry to K^2 pairs

For fixed message, seeds and eligible formula pair j_0,j_1, (P2) at the
two endpoints gives the same tilted-demand strip as AFFINE_OBSTRUCTION.md,
now with error E. For each v, its s diameter is <=8E and its z sections
have length <=2E. The (s,z) area is <=16E^2, and integration of v and the
source density gives <=64 L E^2. Union over at most K^2 formula pairs:

    one-message good-source mass <=64 L 528^2 K^4 r^2.

The good-source mass is >=3/4 globally. Summing messages and then averaging
independent seeds proves (P1), with an absolute C. Equal or close sensing
actions require no special exception. Uniformity in delta follows from
F'_delta>=1 and the bounded source density. Direct two-target coding has
one constant-output formula per question and supplies the matching
coefficient 1 for every fixed K.

Lean checks actual line-band diameter and Lebesgue volume, a general
bounded-density integral inequality, its actual Gaussian-measure
specialization, the high-slope mass arithmetic, threshold and
transfer-to-mean estimates, positive remaining probability, and K^4 area
algebra. Substitution of variance sigma^2 and the looser density bound
1/sigma, conditional Markov, finite union and complete source/seed
assembly are written. No
custom axiom encodes this operational theorem.

## 4. Necessary complexity at the critical rate

At sigma=sqrt(r), suppose such a reader family achieved
b<=(7/8+o(1))log2(1/epsilon). If K<=sigma/(512r), (P1) implies

    log2 K >= (1/16-o(1))log2(1/r).

If K exceeds that threshold, it already grows faster than this requirement.
Hence any such family needs K>=r^(-1/16+o(1)) in the logarithmic sense
(the precise statement is liminf log K/log(1/r)>=1/16). For finite
feedforward ReLU networks the crude bound K<=2^P therefore requires
liminf P/log2(1/r)>=1/16. This is a necessary lower bound, not a tight
neuron count. The rational-grid nearest-lattice reader has on the order
of 1/H distinct constant outputs after clipping, which grows with precision
and is not a counterexample to the fixed-K theorem.

Do not equate a fixed number of stored global program parameters with
fixed K: recurrence, loops or arithmetic primitives can generate many
pieces while reusing parameters. SiLU is smooth and not exactly a finite
piecewise-affine function. Extending (P1) to a specified approximation or
regularity class needs its own proof. The unrestricted continuum interval
remains [7/8,1]; this stage eliminates a broad natural route inside it.
