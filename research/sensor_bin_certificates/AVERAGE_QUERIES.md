# An action-net certificate for non-grid actual source mass

This follows the parent's additional near-neighbour concentration proposal.
It is independent of the rectangular irrational-norm assumption. The
alternative Dirichlet-chain proposal is unnecessary for the already solved
C0-diffuse proposition: PROOF.md gives m>=8C0 Q and a polynomial C0^-2
risk constant without O(C0 sigma) mean gaps. We do not re-prove the weaker
chain route as a new result.

## Exact structural hypothesis

Retain the original compact source, F(s)=s+exp(s), sigma>0 and the one-read
experiment. Let h=sqrt(sigma)/2 and V=ceil(h/sigma)>=1. Take an actual
finite cell measure nu of mass P>0, contained in an s-anchor of width h,
a z interval of width at most h, and a W=z-cv band of width at most sigma,
where c=F'(s0) in [2,3]. Null modifications are harmless. The measure may
be ANY measurable actual restriction: no grid, holes condition, minimum
component mass or uniform conditional density is assumed.

Here rho denotes a projected-neighbourhood radius, not the much smaller
fine-box half-width called rho in PROOF.md. The measure nu is independent
of the future query because the encoder caches before it is revealed.
For some rho>0, assume the ACTUAL projected near-neighbour concentration

    nu{ x': max(|z'-z|,|F(s')-F(s)|)<=rho }
        <= P/(16V)                                    (A1)

for nu-almost every x. This is an infinity-norm radius in (z,u=F(s));
Euclidean-radius versions require the stated fixed radius conversion.
There are no fine boxes here. The proof does not require rho>=sigma;
that extra restriction is useful for some scale interpretations only.
The same rho,h,V are used when summing a family below. Measurable
message/seed-dependent variants must retain their varying constants.

The chosen action of the COMPLETE message may depend arbitrarily and
measurably on the revealed query. It is NOT restricted to the analysis
net, and no net index, true sensor bin or state coordinate is revealed.

## Finite net and actual dominated pairs

Use the V+1 actions b_j=j/V, 0<=j<=V. Every a in [0,1] lies within 1/V
of one net action, including endpoints. For two states in the same anchor,

    |(mu_a'-mu_a)-(mu_b'-mu_b)|
        = |a-b| |s'-s| <= h/V <= sigma.                (A2)

The anchor's absolute s0 cancels. This is important: bounding each mean's
change by |a-b|L would give the wrong net size.

For each net action b, bin the TRUE means mu_b in intervals of width
sigma. On the local support, their range has width at most
(h+sigma)/c+h <=(3h+sigma)/2. Thus the number of nonzero bins is at most

    2+(3h+sigma)/(2sigma) <=4V.                        (A3)

Inside every bin of mass B>0, use nu_bin product nu_bin / B. Sum the
bins. The resulting pi_b has BOTH marginals exactly nu and total mass P.
There is no lower component-mass restriction; zero bins contribute zero.
By (A1), each bin's near-pair mass is at most P/(16V): integrate the
per-state bound and divide by B. With at most 4V bins, the restriction
pi_b^far to projected distance >rho has mass at least 3P/4. Both
marginals remain <=nu. This is an ACTUAL-state coupling, not a coupling
of unassigned dictionary centers.

## One positive-measure set of queries controls every action

For a far pair write dz=z'-z, du=F(s')-F(s), so max(|dz|,|du|)>rho.
The set of times t in [0,1] with

    |dz-t du|<=2d

has length at most 8d/rho when 0<d<rho/4. If |du|>=rho/2, its diameter
is at most 4d/|du|<=8d/rho; if |du|<rho/2, then |dz|>rho and the set is
empty. These are actual target differences, with no rational query
replacement or point-center error. The affine inverse-image interval
and its Lebesgue length justify the diameter-to-measure step.

For each fixed net action let B_b(t) be the mass of such bad-time pairs
under pi_b^far. Tonelli gives

    integral_0^1 B_b(t) dt <= 8d P/rho.

Markov bounds the measure of {t:B_b(t)>P/4} by 32d/rho. There are V+1<=2V
net actions. Choose

    d=rho/(128V).

The union of all their bad query sets has measure at most 1/2. Thus a
single measurable E_C subset [0,1] of length at least 1/2 works for ALL
net actions. At t in E_C each pi_b^far retains at least P/2 good pair
mass after deleting the bad-time pairs.

Now use the ACTUAL message action a(C,t), and pick its nearest net action
b by finite deterministic tie breaking. All pairs just selected had
mean difference <=sigma at b, so (A2) gives <=2sigma at a. Their actual
target difference is >2d, hence also >=d. Apply the actual Gaussian
lemma with its conservative gap d and dominated marginals:

    Risk_C(t) >= kappa P d^2/8, t in E_C.

Integrating in t yields the explicit structural theorem

    integral_0^1 Risk_C(t) dt
       >= kappa P rho^2/(262144 V^2).                 (A4)

No query or action is selected separately for a hidden state or a pair.
Different cells can have different good sets E_C. This is why we INTEGRATE
FIRST and then sum the nonnegative cell risk contributions. For disjoint
qualifying fragments of total source/seed mass p, with common rho,V,

    integral_0^1 Risk(t)dt >= kappa p rho^2/(262144V^2).

The original sup_t risk budget r^2 therefore implies

    p <= 262144 V^2 r^2/(kappa rho^2).                 (A5)

If the integrated lower bound exceeds the budget, there is one common
query violating the budget. We never sum cellwise maxima attained at
different queries, or assume a measurable exact maximizing query exists.
Condition on independent pre-read seeds and then average exactly as in
PROOF.md. All finite-net bins and pair restrictions are measurable;
Tonelli/Markov are applied to their actual nonnegative measures.

## Nonvacuity and a reproducible continuous example

For a full local (u,z,W) box with s-anchor width h, z-width h and W-width
sigma, strictly inside the original source, the density in these
coordinates is exp(s+v)/(cF'(s)) in [1/9,1]. Its mass is at least
2h^2 sigma/9. Any infinity-radius-rho projected ball has mass at most
4rho^2 sigma. Thus its relative near mass is at most 18rho^2/h^2.
Choosing rho=h/(32 sqrt(V)) satisfies (A1). At small enough sigma this
rho also exceeds sigma; neither a grid nor a finite set of atoms is used.
This is a structural example, not a low-bit all-source encoding.

`check_average.py` integrates such original-source boxes exactly via
exponentials at Decimal 110, checks the conservative density/concentration
bounds at sigma=2^-32 and 2^-40, and checks the action-net and bad-time
geometry on reproducible continuous points. Its finite checks are
implementation diagnostics. The all-action and all-query claims come from
the written proof and checked kernels, not from enumerating queries.

## Attempted full-source conversion and its loss

The theorem is broader than a grid-cell result but (A1) still has to be
forced by a bit budget. A direct density conversion does NOT improve the
inherited 7/8 lower bound. Split each arbitrary message by the public
analysis s-anchor, z block, and W band. There are O(1/(h^2 sigma)) such
regions per message. The original-coordinate Jacobian bound gives every
near ball mass <=4sigma rho^2. Consequently a fragment of mass at least
64V sigma rho^2 satisfies (A1). For N messages the total mass of smaller
fragments is bounded only by

    O(N V rho^2/h^2).

Choosing rho^2 a small constant times h^2/(NV) forces at least half the
source mass into qualifying fragments. But (A4) then gives only
Omega(h^2/(N V^3)) integrated risk. At sigma=sqrt(r), h^2 proportional
to sigma and V proportional to sigma^-1/2, this is Omega(sigma^(5/2)/N).
Comparing with r^2=sigma^4 yields the WEAK bound

    N=Omega(sigma^(-3/2)),
    b >= (3/8)log2(1/epsilon)-O(1).

This is below even the elementary one-target 1/2 coefficient; it is
reported only to locate the quantitative loss in this conversion. It
is not promoted as a new optimal rate. Enforcing an additional rho>=sigma
would restrict this crude parameter choice further, not improve it.
A stronger conversion would require new joint structure of the same
messages across queries, not more grid examples or an unjustified
entropy/occupancy substitution. The general continuum interval stays
[7/8,1]. The next polynomial-reader problem isolates computation as an
alternative, explicitly restricted route.

## Formal coverage

`AverageQueries.lean` checks actual pair-mean action-net error, the bin
count constant, the retained far mass, target crossing-time diameter and
empty-window case, finite-action union-budget arithmetic, good pair mass,
the final averaged constant and source-mass consequence. It builds on the
already checked actual-measure marginal and Gaussian integral kernels.
The finite net covering/ceil construction, measurable parameterized
couplings, converting an affine window diameter to its Lebesgue measure,
Tonelli/Markov finite-union application, source Jacobian calculation and
full-message/seed assembly are written, not claimed end-to-end formal.
