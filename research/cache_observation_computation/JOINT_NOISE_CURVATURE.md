# Stage 1: a joint curvature/noise lower bound

Fixed parent: `351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4`.
This note inherits, rather than repeats, the A2 audit in
`../a2_curvature_gaussian/{CURVATURE_PROOF,GAUSSIAN_STAGE,VERIFICATION}.md`.
It is a research record, not a paper. Written theorems and kernel-checked
lemmas are distinguished below.

## What changed

* **New:** for delta=1 and 0<r<=sigma<=1, a single reading requires
  `b >= 2 log2(1/r) - (1/2) log2(1/sigma) - C`, with one absolute C.
  At sigma=sqrt(r), this gives **liminf >= 7/8**, versus the inherited
  direct-cache **limsup <= 1**, normalized by log2(1/epsilon).
* **Excluded:** the proposed 3/4 slope, and the explanation that taking
  the maximum of the two previous separate lower bounds is sharp here.
  Curvature and noise constrain the *same* successful observation region.
* **Rethink next:** whether a cache can achieve 7/8 while resolving the
  within-anchor aliases left by tangent coding, or a stronger converse
  excludes 7/8. Neither existence nor value of the single-read slope is
  claimed. In particular 7/8 is now a proved written lower bound, not an
  interpolation or an achievable rate.

## Exact inherited experiment

Let L=log(2), (s,v,z)=(log(1+x),log(1+y),z), where x,y,z are independent
uniform [0,1]. The compact domain is [0,L]^2 x [0,1], with density
exp(s+v) in [1,4]. F(s)=s+exp(s). An encoder knowing the exact state sends
one fixed-length message M with at most 2^b values, before t in [0,1] is
revealed. The receiver selects a(M,t) in the full interval [0,1], sees
Y=v-a s+sigma Z with one independent standard Gaussian Z, and estimates
z-t F(s). Risk is sup_t E[error_t^2]<=r^2=epsilon. The cache cannot see
future noise. There is no accumulation of earlier question observations.
All encoders, selectors and readers may be measurable, and independent
random seeds are allowed. Cells need not be connected. No action-gap
lower bound, discrete source or action grid is imposed.

## 1. Preserve a constraint discarded by the previous noisy converse

Couple the two endpoint tests with independent Z0,Z1. Put q=4r and let G
be the event that both absolute endpoint errors are <=q and |Zi|<=4.
Markov and union bounds give P(G)>=3/4. For sigma<=1, both observations
lie in J=[-R,R], R=L+4. Fix a message and all independent seeds. Its two
actions are a,b; write d=b-a, D=|d| and readers f(y0),g(y1). A successful
state necessarily satisfies

    |z-f(y0)|<=q,  |z-F(s)-g(y1)|<=q,
    |f(y0)-g(y1)-F(s)|<=2q,                         (1)
    |y0-y1-d s|<=8 sigma.                           (2)

The last condition follows by subtracting the two sensor equations. It
was dropped in the old G3 proof; retaining it is the new ingredient.
For fixed y0,y1, the two target bands in (s,z) have area <=8q^2 because
F is expanding. Integrating the two Gaussian likelihoods over v gives
at most 1/(sqrt(2 pi) sigma), as already checked in Gaussian.lean.
The source density is <=4. Therefore, if the y-pairs that can occur on
G are contained in a measurable E subset J^2,

    P(G and M=m) <= C q^2 area(E)/sigma.             (3)

We construct an explicit measurable superset E below; no measurability
of an arbitrary existential projection is being assumed.

## 2. Bound its area uniformly over all action pairs

We use the inherited Fourier incidence estimate in the following form.
For any measurable f,g on J, d!=0, tau>0, the set

    y0,y1 in J; u=(y0-y1)/d in [0,L];
    |f(y0)-g(y1)-F(u)|<=tau

has ordinary, unnormalized dy0 dy1 area at most

    C_R D sqrt(tau).                               (4)

This is exactly the normalized convolution proof in CURVATURE_PROOF.md
Section 4, with the decoder support [-L,L] enlarged to [-R,R] and the
Jacobian D restored. The oscillatory integral still ranges over
s in [0,L], with F''(s)=exp(s)>=1; changing the decoder support changes
only its two L2 norms to sqrt(2R). The estimate holds for every tau>0
and every D>0. It does not require differentiability of f or g.
The Fourier/Plancherel step remains a written analytic proof, not a Lean
formalization inherited by magic from the algebraic lemmas.

If d=0, (2) puts E in |y0-y1|<=8 sigma, area <=32R sigma.
Now suppose d!=0. For pairs with u=(y0-y1)/d in [0,L], (2) implies
|s-u|<=8 sigma/D. On [0,L], F is 5-Lipschitz (a conservative constant;
3 also works). Hence (1) implies

    |f(y0)-g(y1)-F(u)| <= 2q+40 sigma/D = tau.

Use (4), and use D<=1, r<=sigma:

    D^2 tau = 8 D^2 r+40 D sigma <=48 sigma.

Thus the interior part has area <=C_R sqrt(48 sigma), with **no blowup
as the actions approach one another**. The actual exponential
Lipschitz estimate, residual transfer and this gap-uniform inequality
are checked in JointNoiseCurvature.lean.

For the exterior part u outside [0,L], (2) implies that y0-y1 is outside
the interval d[0,L], but within 8 sigma of one of its endpoints. These
two exterior difference bands have total width at most 16 sigma, hence
area <=32R sigma. This description uses only linear inequalities, so
is measurable. The interior set in (4) together with these two bands
is the promised explicit E. Since sigma<=sqrt(sigma) for sigma<=1,

    area(E) <= C sqrt(sigma)                        (5)

uniformly for equal, unequal and arbitrarily close actions.

Substitute (5) into (3), sum over at most 2^b messages, and use
P(G)>=3/4. With absolute constants,

    2^b >= c sqrt(sigma)/r^2,
    b >= 2 log2(1/r)+(1/2)log2(sigma)-C.             (6)

For randomized protocols, the same bound on each message is uniform
in the conditioned source-independent seeds; average and sum afterwards.
No deterministic seed with the original risk is needed.

At sigma=sqrt(r), epsilon=r^2, (6) is

    b >= (7/8) log2(1/epsilon)-C.                    (7)

The exact log identity is checked in Lean. Together with direct coding,
7/8<=liminf<=limsup<=1. More generally at sigma=epsilon^(eta/2),
0<=eta<=1, (6) gives lower coefficient 1-eta/4. This is a lower bound,
not a three-parameter rate formula and not a claim for vanishing delta.

## 3. Two failed routes and a concrete alias

**Unshrunk tangent reader.** Its previously checked risk is
E[e_t^2]+sigma^2 E[c^2], c=1+exp(s0)>=2 here. At sigma=sqrt(r), the
noise term is >=4r, too large for r^2. This failure concerns that reader,
not an irreducible error floor for an exact-state encoder.

**Coarse tangent cache plus fine residues.** A tempting count takes
anchors H=sqrt(sigma), W=z-cv quantized at sigma, and stores fine
s,z indices modulo sigma. The count is of order sqrt(sigma)/r^2,
exactly the desired 7/8. It does not furnish a valid decoder.
Here is a collision for its prescribed tangent action a=t. Take
sigma=1/n^2, r=1/n^4, H=1/n, n>=5; anchor s0=0, c=2, t=a=1/2.
Choose

    s1=H/2,  s2=s1+sigma,
    z1=1/2,  z2=z1+sigma,
    v1=L/2, v2=v1+sigma/2.

Both states are in the compact domain and the same anchor; W is exactly
equal. Their s and z residues modulo sigma are equal (also for r-grid
indices, since sigma/r=n^2 is an integer). Their observations have
identical means and therefore identical Gaussian distributions. But

    T2-T1 = sigma/2 - exp(s1)(exp(sigma)-1)/2
           <= -sigma*s1/2 = -sigma H/4,

using exp(sigma)-1>=sigma and exp(s1)>=1+s1. Thus their target separation
is at least sigma H/4, larger than r by the factor n/4. The exact sensor
and target identities are checked in Lean. The exponential lower inequality is also kernel-checked as
`alias_curvature_gap`, using the actual exp(u)>=1+u theorem.

This point-pair collision disproves a uniform pointwise reconstruction
argument for that particular cache/action proposal. By itself it is not
an average-risk converse: these two states have zero source mass, and a
different action or code might resolve them. It is recorded as a failed
construction, not as a second proof of (7).

## Verification boundary

Kernel-checked: bounded-noise difference; endpoint residual; actual
exponential Lipschitz bound; residual transfer; action-gap square and
square-root bounds; covering algebra; 7/8 identity; alias identities and the actual exponential alias gap.
Written but not fully formalized: measurable protocol and seed handling,
Markov coupling, boundary-band area, Fourier incidence estimate,
Tonelli assembly, and the operational bit lower bound. No custom axiom
or `sorry` stands in for those steps. No numerical optimum is asserted.


## 4. Independent audit of the supplementary Gaussian-Fourier candidate

The parent supplied this candidate after the area route above was found.
It is compatible with the inherited quantifiers and gives the same strict
critical lower bound. We record its checked written steps, rather than
claim a second Lean proof or duplicate the implementation.

After integrating z over its intersection (length <=2q), retain the
indicator |f(y0)-g(y1)-F(s)|<=2q, and y0,y1 in J. Replace that indicator
by exp(1/2) exp(-u^2/(8q^2)). Discard the encoder cell and extend the v
integral to R **at this nonnegative stage**. Only then expand the Gaussian
majorant in frequency. For P_lambda=1_J exp(i lambda f) and
Q_lambda=1_J exp(i lambda g), the two independent noise convolutions
have Fourier product multiplier exp(-sigma^2 xi^2). Integration in s
adds the multiplier

    K(lambda,xi)=integral_0^L exp(i[xi d s-lambda F(s)]) ds.

Plancherel and Cauchy--Schwarz bound the absolute bilinear form by
|J| sup_xi exp(-sigma^2 xi^2)|K(lambda,xi)|. The exact signs depend on
Fourier convention and have no effect on the estimates. Interchanging
lambda and s,v is justified by the integrable outer frequency Gaussian
and the bound L|J| on the integral of the product of the two smoothed
indicators (L2 contraction and Cauchy--Schwarz). This avoids extending
a conditionally convergent signed integral.

For |lambda|>=1, when |xi d|<=|lambda|/2, F'>=1 and monotonicity of F'
give the first-derivative bound C/|lambda|. Otherwise |d|<=1 implies
|xi|>|lambda|/2; the second-derivative bound C/sqrt(|lambda|) therefore
carries the damping exp(-sigma^2 lambda^2/4). The case d=0 always uses
the first region; no division by d occurs. For |lambda|<1 use |K|<=L.
Consequently each message contributes at most

    C q^2 [1+log(1/q)+sigma^(-1/2)]

for sufficiently small q and 0<sigma<=1. The log comes from the integral
of exp(-2q^2 lambda^2)/|lambda| over |lambda|>=1; the other integral is
O(sigma^(-1/2)) by rescaling lambda. At sigma=sqrt(r), q=4r, the power
r^(-1/4) absorbs the logarithm with an absolute constant, recovering (7).
The constants are uniform in measurable f,g, cells, actions and seeds;
condition, sum and average as above. This route does not establish a
matching upper bound. Its Fourier and operational parts are also outside
the present Lean coverage. The area proof gives the stronger uniform
bound (6) without this logarithm throughout r<=sigma<=1.

The joint lower bound does not require an encoder to allocate separate
curvature and noise bit fields. It rules out the old maximum-of-two-bounds
rate at the critical path, while leaving joint coding and the exact amount
of possible bit sharing unresolved.
