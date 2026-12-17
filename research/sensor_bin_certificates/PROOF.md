# Sensor-bin certificates for actual measurable message cells

Starting commit: `e25b65b0d7ef6ad8fb277a0178f993a153f079dd`.
Independent branch: `research/phase2-sensor-bin-certificates`.
This is a research checkpoint, not a paper or a general continuum converse.

## What changed, what is excluded, what to rethink

**New:** the precise C0-diffuse proposition in the inherited NEXT_TASK is
true. Neither a lower mass bound on nonempty boxes nor a bound on the
number of holes is necessary. We give explicit constants and one common
query for all messages. The underlying risk certificate extends to
arbitrary measurable, non-grid source cells: what matters is the actual
target concentration inside a noise-sized sensor bin.

**Excluded:** a comb of holes or arbitrarily tiny positive component masses
is not, by itself, a way around this obstruction. A chosen translation
can miss every occupied box while a dominated fractional coupling still
uses most of the actual cell mass. This does not exclude sparse addresses,
non-grid encoders, or finite-query 7/8 constructions.

**Rethink:** avoiding positive-mass noisy ambiguity is a concentration
condition, not a property of a dictionary of points. The missing step for
a full coding rate is to relate the SAME partition's concentrations across
queries. Discarding that relation yields only the elementary single-query
coefficient 1/2, weaker than the inherited 7/8 bound. The unrestricted
continuum interval remains [7/8,1]; no limit is asserted.

## 1. Unchanged experiment and quantifiers

Let L=ln(2), X=(s,v,z) in [0,L]^2 times [0,1], with probability density
exp(s+v) in [1,4]. Write F(s)=s+exp(s), T_t=z-tF(s), t in [0,1]. The encoder
knows X exactly and sends a finite message M BEFORE t is revealed. Given
M,t and independent pre-read randomness, the receiver chooses ONE action
in [0,1] for the whole message and then sees

    Y=mu_a(X)+sigma Z,  mu_a(X)=v-a s,  Z~N(0,1).

Z is fresh and independent. The decoder is any measurable function of
M,t,Y and its allowed independent seeds. Risk is E[(answer-T_t)^2], with
a separate bound for every t, equivalently sup_t risk <= r^2=epsilon.
The critical path is sigma=sqrt(r). We neither choose a per-state action
nor exchange sup and expectation. Clipping to [-F(L),1] cannot increase
risk and ensures all squared losses are bounded by 16.

For randomized protocols, first condition on all independent pre-noise
seeds, construct the measurable certificates for that deterministic
protocol, and then average. We do not assert that a fixed seed inherits
the original risk bound. The cell decompositions/specifications used below
are measurable in messages and seeds. Complete cells are disjoint. If a
certificate is applied only to disjoint measurable fragments of cells,
its p is their actual captured mass, not the mass of the complete cells.
The action remains the action of the COMPLETE message even for a fragment.
No analysis bin or component index is passed to the reader for free.

The inherited endpoint 7/8 lower bound, Gaussian lemma, actual exponential
remainder bound, finite-query codes and sparse successful readers are not
re-proved as new results. Source locations and precise reuse are in
SOURCES.md. We make no new claim about real recordings or model training.

## 2. Normalized product pairing; zero and arbitrary densities

Let nu be any actual restricted finite source measure of mass B>0.
For a measurable symmetric good-pair set G define

    pi = (nu product nu)|G / B.                        (P1)

Each marginal of pi is at most nu: even the UNRESTRICTED normalized
product has exactly that marginal. Restrictions only decrease it. This
fact is proved for actual measures in `normalized_product_marginals`.
It needs neither a positive density lower bound nor uniformity inside
any cell. For B=0, define pi=0; never divide a zero bin. Null components
simply contribute zero. Disconnected, irregular and nonuniform actual
assignments are allowed.

For a finite measurable component partition nu_i with masses w_i, and a
good relation G(i,j), the constructed pair mass is

    gamma_ij = w_i w_j / B if G(i,j), otherwise 0.

At positive endpoints the corresponding continuous measure is gamma_ij
times the product of the TWO normalized ACTUAL restrictions. Equivalently
it is (nu_i product nu_j)/B on the allowed component pairs. Its row sums
and column sums are separately <= w_i. If for every i the mass of bad
neighbours is <=q, then

    ||pi|| = B - (1/B) sum_i w_i (bad-neighbour mass_i)
           >= B-q.                                    (P2)

`weight_nonneg`, `weight_row`, `weight_col`, `weight_mass` and
`finite_risk_certificate` check these algebraic statements, including all
zero w_i. No lower mass ratio or hole count occurs. Symmetry is convenient
but is not needed for the row/column budget lemmas themselves.

For different-component pairing, bad mass_i=w_i<=wmax. Thus a bin offers
at least (B-wmax)_+ pair mass. Summing K bins offers at least

    [p-K wmax]_+.                                     (P3)

This proves the parent's first candidate, with constant one rather than
an unspecified matching factor. It is a fractional coupling, not a
one-to-one matching. A state may have many partners but their TOTAL
marginal weight is bounded; counting unweighted pairs would be invalid.

## 3. Transfer to actual Gaussian risk, without a grid

Use kappa=2 exp(-8)/sqrt(2pi)>0. The inherited, actually kernel-checked
Gaussian density/integral theorem says that for two means separated by
at most 3 sigma and target values separated by at least d>=0, every
common decoder has sum of conditional squared risks at least

    kappa d^2 / 2.                                    (G1)

This integrates a common subdensity on an observation interval; it is not
a discrete observation replacement. Pair marginals bounded by one copy
of the actual source each imply, for a coupling of mass E,

    Risk(t) >= kappa d^2 E/4.                          (G2)

The factor two for two marginals is retained. Summing disjoint message
restrictions and averaging seeds preserves (G2). Pair points need not
lie in disjoint sets and may belong to both marginal roles.

Here is a universal, non-grid consequence. Fix ONE t and its actual
complete-message action policy. Partition each actual message by
floor(mu_a/sigma). Inside each sensor bin partition the actual target by
floor(T_t/d), d>0. Both are finite partitions in this compact model. Let
B_Mj be its source mass and let q_Mj be the maximum source mass of THREE
consecutive target bins inside it (zero for an empty sensor bin). Pair
only target-bin indices differing by at least two. Their actual target
distance is >=d and their actual mean distance is <=sigma. Each bad
neighbourhood is contained in three consecutive target bins. Therefore

    Risk(t) >= (kappa d^2/4) sum_M,j (B_Mj-q_Mj)
            = (kappa d^2/4) [1-sum_M,j q_Mj].          (G3)

For fragments replace 1 by their total actual mass. All maxima here are
finite maxima over a fixed integer range, avoiding any nonmeasurable
choice of an interval center. As functions of a measurable action and
seeds, the bin restrictions and masses are measurable by parameterized
integration. This is a necessary risk certificate for ANY encoder in the
original model, not a grid hypothesis. It is not a sufficient condition
for a successful decoder: the receiver sees noisy Y, not the true bin.

An alternative useful implementation uses approximate component centers.
Suppose |mu_a-b_i(a)|<=sigma and |T_t-tau_i|<=e on each actual component.
Put b_i in width-sigma bins. Good pairs have
|tau_i-tau_j|>=d+2e, so (G1) applies, including complete within-component
uncertainty. If the centers b_i span width A and every target interval
of length 2d+4e contains at most J component centers, counted WITH
multiplicity, then K<=2+A/sigma and q_j<=J wmax. Hence

    Risk(t) >= (kappa d^2/4) [p-(2+A/sigma)J wmax]_+.   (G4)

This is a non-grid bandwidth/concentration theorem. J must be established
for the actual centers or replaced by an actual mass-concentration bound;
no irrational-norm estimate is silently imposed on general cells.

## 4. Full proof of the C0-diffuse proposition

Consider an actual message cell C (or disjoint captured fragment) of mass
p. It lies in one s-anchor [s0,s0+h] within [0,L], h=sqrt(sigma)/2, and one
W=z-cv band of width sigma, c=F'(s0)=1+exp(s0) in [2,3]. Let W0 be the
band midpoint. The REAL remainder R(s)=F(s)-F(s0)-c(s-s0) satisfies
|R(s)|<=2h^2=sigma/2. The inherited identity is

    c mu_a = z-W-aF(s)+a(F(s0)-c s0)+aR(s).            (D1)

Partition actual C among disjoint components indexed 0<=i,j<m, with

    |z-(z0+iD)|<=rho, |F(s)-(u0+jD)|<=rho,
    D>=sigma>0, 0<rho<=r/64, r<=sigma<=1,
    w_ij=P(C intersect B_ij) <= C0*p/m^2,  C0>=1.      (D2)

There is no assumption on the number of holes or the minimum positive
w_ij. The entire p must be accounted for. Impose

    Q=ceil(D/sigma),  m>=8 C0 Q,
    rho<=sigma/(256 C0).                              (D3)

The last condition follows from rho<=r/64 and r<=sigma/(4C0); for fixed
C0 it eventually holds on the critical path. Constants below expose the
C0 dependence even if someone later lets C0 depend on precision.

Use the SAME global query tau=sqrt(2)-1 for every message and seed. Its
true target centers are tau_ij=z0+iD-tau(u0+jD). For any two distinct
indices put k=i'-i, N=j'-j. Both signs are allowed and |k|,|N|<m. The
integer (k+N)^2-2N^2 is nonzero, since sqrt(2) is irrational (also when
N=0). Factoring it over the reals and bounding the other factor by 4m
proves

    |k-tau N| >= 1/(4m),
    |tau_i'j'-tau_ij| >= delta0=D/(4m).                (D4)

`rectangular_irrational_gap` proves this actual signed-integer statement;
it does not reuse the old, more restrictive 0<=k<=N norm lemma without
checking the changed range. Sorting centers and telescoping gaps shows
that an interval of length ell contains at most 1+ell/delta0 centers.
The telescoping/counting kernel is formal; the finite-sort application is
written assembly. This is precisely where the D-grid assumption is used.

For whatever a in [0,1] this COMPLETE message actually chooses, define
linear tangent sensor centers

    b_ij(a) = [z0+iD-W0-a(u0+jD)+a(F(s0)-c s0)]/c.

By (D1), on the actual component

    |mu_a-b_ij| <= (2rho+sigma/2+sigma/2)/c <= sigma.   (D5)

The centers span at most mD; hence there are at most K=2+mD/sigma
width-sigma sensor bins. Paired components in the same bin have ALL
actual mean differences <=3sigma. This works for a=0,1, tau, coincident
actions and actions arbitrarily close to one another. No action-spacing
assumption or division by an action gap is present.

Set d=sigma/(128C0). Actual target uncertainty per component is at most
2rho. The bad-center neighborhood for a fixed component is an interval
of length 2d+8rho. By (D4) it contains at most

    J = 1+8m d/D+32m rho/D                             (D6)

centers, and therefore at most J wmax actual source mass. Product pairing
in every sensor bin has total mass at least p-KJwmax. To bound this cost,
put x=D/sigma>=1 and eta=(8d+32rho)/sigma. Then m>=8C0 x,
C0 eta<=3/16, and

    KJwmax/p <= C0(2+mx)(1+m eta/x)/m^2
              = 2C0/m^2+C0 x/m+C0 eta(1+2/(mx))
              <= 1/32+1/8+(3/16)(5/4)=25/64 < 1/2.   (D7)

`concentration_fraction` and `target_width_budget` check these constants.
Thus at least p/2 of DOMINATED pair mass has actual mean separation <=
3sigma and actual target separation >=d. Applying (G2) gives

    Risk_tau(C) >= kappa*p*sigma^2/(131072 C0^2).       (D8)

Risk_tau(C) is the unnormalized contribution of these actual source
states to the decoder's original risk. Sum over disjoint qualifying cells
or fragments, retaining the SAME tau and their original message actions.
If p_diffuse is the total source/seed mass satisfying (D2)-(D3), then

    Risk(tau) >= kappa*p_diffuse*sigma^2/(131072 C0^2).

At sigma^2=r, risk<=r^2 forces

    p_diffuse <= (131072 C0^2/kappa) r.                (D9)

This solves the specified diffuse-mass extension, with K(C0)=8C0 and
c(C0)=kappa/(131072C0^2), including the extra explicit rho smallness.
It does not assert all low-bit encoders possess such diffuse fragments.
In particular finite-query 7/8 codes including tau must avoid positive
limiting mass in this family too; (D8) alone cannot distinguish their
query sets from the continuum.

## 5. Simpler single-box gap and scale interpretation

If only different boxes are paired, (D4) and fine-box uncertainty give
actual target gap d0=D/(4m)-4rho when this is positive. Then (P3) yields

    Risk(tau) >= kappa*d0^2/4 [p-(2+mD/sigma)wmax]_+.

If D>=sigma, mD<=B h, h=sqrt(sigma)/2, rho=O(r), sigma=sqrt(r), then
D/m>=sigma^2/(Bh) is of order at least r^(3/4). Consequently d0/r tends
to infinity for fixed B. This fact alone does not guarantee positive
paired mass; the positive-part term is essential. Target coarse grouping
above strengthens the gap to order sigma under the stated diffuse
condition, and gives (D8).

## 6. Why this does not yet prove an all-source bit rate

(G3) applies to arbitrary cells but to ONE fixed query at a time. Using
only the ambient source density loses the key cache structure. At fixed
s, a true sensor bin has v-width at most sigma and three target bins have
z-width 3d. Density<=4 gives q_Mj<=12L sigma d. The mean lies in [-L,L],
so at most 2+2L/sigma sensor bins occur. For N messages and sigma<=1,

    sum_M,j q_Mj <= 24L(1+L) N d.                     (R1)

This deliberately crude universal estimate gives only N=Omega(1/r)
by taking d a sufficiently large constant times r in (G3). Equivalently
b >= (1/2)log2(1/epsilon)-O(1), already the elementary one-query cost.
That coefficient is sharp for one query: directly quantize that target.
We do not claim it improves the inherited 7/8 endpoint bound. To improve
the continuum bound one must use simultaneous constraints on the SAME
partition under different targets and its permitted action policies.

The non-grid certificate is a genuine upgrade in scope, not an assumption
that every cell secretly has a grid. But its present counting corollary
does not settle the missing rate implication. The next task must address
this exact multi-query loss or move to the separately authorized
computation/probe problem; it should not enumerate more hole masks.
