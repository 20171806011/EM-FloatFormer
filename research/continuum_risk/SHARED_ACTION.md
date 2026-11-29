# Small endpoint action spread requires coefficient one

## Inherited special case, independently checked here

In the same original source/noise/cache/read model, restrict ONLY the
sensing policy: after fixing the complete message and independent seeds,
a(M,t) is independent of t. Readers g(M,t,y) remain arbitrary measurable,
nonlinear, precision-dependent and computationally unbounded. For any
0<sigma<=1, requiring the endpoint risks to be<=r^2 forces

    b >= 2 log2(1/r)-O(1).

Direct quantization of z and F(s) attains this for ALL real t, ignoring Y.
Thus this restricted coefficient is exactly1 on sigma=sqrt(r). There is
no fixed number of affine pieces, bounded parameter count or smooth-reader
hypothesis. The result does not require a=t, and the action can depend
arbitrarily on M. The exact equal-action conclusion is ALREADY inherited from
`a2_curvature_gaussian/CURVATURE_PROOF.md` section4 (and noise monotonicity).
It is NOT counted as a new mathematical result here. We give an explicit
Gaussian coupling and additional kernel coverage as preparation for the
unequal-action stability result below. This restriction differs from
Affine/Piecewise readers and from the new crossing theorem.

## One common observation in a proof coupling

At t=0 and1 use the SAME Gaussian Z to couple the two experiments. Since
the action is the same for their complete message, both readers receive
exactly Y=v-a(M)s+sigma Z. The individual endpoint distributions are
unchanged. This is a mathematical coupling, not permission to measure twice
or to reveal one answer to another reader.

By Markov, the two events |g_t(M,Y)-T_t|>4r each have probability<=1/16;
by E Z^2=1 the event |Z|>4 also has probability<=1/16. The joint good
mass is therefore>=13/16, including the source and all seeds. On that
set Y belongs to J=[-L-4sigma,L+4sigma], because s,v in[0,L] and a in[0,1].

Fix seeds, a message m and y inJ. Its two good answer bands imply

    |g0(y)-z|<=4r,
    |F(s)-(g0(y)-g1(y))|<=8r.

Since F expands distances by at least1, the possible s set has diameter
at most16r, and each z slice has length at most8r. Its area is<=128r^2.
Discard the encoder cell only to enlarge this event. The actual joint
source/observation density is

    1_source exp(s+v) phi_sigma(y-v+a(m)s).

Bound the source density by4, enlarge only the nuisance v-domain toR, and
use the exact Gaussian reflection identity

    integral_R phi_sigma(y-v+a s) dv=1.

It follows that one message contributes at most
512 |J| r^2 to the good mass. Summing N messages and averaging fixed seeds,

    13/16 <= N*512*(2L+8sigma)*r^2.

For sigma<=1 this is the claimed uniform constant. There is no derivative
or boundedness assumption on the two reader functions. All bands are
measurable; empty bands cause no problem. The original source stays compact;
only a nonnegative nuisance integral is enlarged, after the target bands
have removed its dependence.

SharedAction.lean checks the true nonlinear endpoint strips and slice
diameters, actual Gaussian nuisance integral, bounded-observation range,
and message-count algebra. Markov, the full area/Fubini and seed assembly
remain written; the operational coding theorem is not wholly formalized.

## New stability result: endpoint action difference O(sigma)

The same coefficient1 lower bound also holds if

    |a(M,1)-a(M,0)| <= C sigma

for a fixed finite C>=0, uniformly over messages/seeds, even if the actions
at other queries are unrestricted. Here the constant inO(1) depends onC.
This statement also keeps arbitrary nonlinear readers.

Put B=1+LC and k=exp(-B^2/2)/sqrt(2pi), kappa_C=2k. For each state use
the common-observation SUBMEASURE

    q_x(dy)=(k/sigma) 1_{|y-(v-a0 s)|<=sigma} dy.

Its mass is kappa_C, and its density is below BOTH actual endpoint
Gaussian densities. The latter follows from their mean distance<=LCsigma
and distances at mostsigma and Bsigma on the indicated interval. All y
belong to J_C=[-L-sigma,L+sigma]. Each endpoint squared loss integrated
under q is at most its original risk r^2. Choose E=4r/sqrt(kappa_C).
Their combined bad q-mass is at most2r^2/E^2=kappa_C/8, so good q-mass
is at least7kappa_C/8.

For fixed m,y the endpoint bands with toleranceE have area<=8E^2.
Because q<=the a0 Gaussian density, the same nuisance integration gives
one-message good mass <=32 |J_C| E^2. Consequently

    N >= 7*kappa_C^2 / (4096*(2L+2sigma)*r^2).

The generalized actual Gaussian bound and simultaneous domination of both
laws are checked in `gaussian_lower_radius` and `common_subdensity`.
`action_mean_distance` checks the connection to the actual A2 sensor.
The source/submeasure assembly and volume integration remain written.

This explains why a fixed or noise-scale-small set of sensing directions
cannot reproduce the finite-query7/8 encoders: their query-dependent
actions range across a macroscopic interval. It does not prove that such
a range suffices or is economical for a continuum of queries.

## Growing spread and a positive-mass version

The displayed finite bound is valid for EVERY finite C>=0; its constant
has not been hidden before taking a precision limit. Writing
D_a=sup_{m,seeds}|a(m,1)-a(m,0)| and C=D_a/sigma gives

    b >= 2 log2(1/r) - (1+L D_a/sigma)^2/ln2 - O(1),

where the finalO(1) is uniform for0<sigma<=1 and C>=0. Consequently if
D_a=o(sigma sqrt(ln(1/r))), the coefficient is1. We do not claim that this
scale suffices to reach any smaller coefficient. A fixed C is a special
case; allowing C to grow without retaining the exponential constant would
have been invalid.

A stronger way to avoid a worst-message loophole is to restrict to the
source/seed event A_C where the COMPLETE message has endpoint action gap
<=C sigma. Put p=P(A_C). The same submeasure now has mass kappa_C p;
choose E=4r/sqrt(kappa_C p) whenp>0. The good submeasure mass is at least
7kappa_C p/8, and the same N-message upper estimate yields

    7 kappa_C^2 p^2 <=4096 N (2L+2sigma) r^2.               (S)

The final algebra is checked in `small_spread_mass_budget`; restriction,
Markov and source integration remain written. For a fixed C and a code
with b<=(1-eta)log2(1/epsilon)+O(1), eta>0, (S) forces p=O(r^eta).
Thus almost every source message of a genuinely sub-coefficient-one code
must permit endpoint actions separated by more than EACH fixed multiple
of sigma. This statement holds for arbitrary encoders/readers, unlike
the geometric crossing-mass hypothesis. It does not raise the general
7/8 lower bound or prove the continuum conjecture.
