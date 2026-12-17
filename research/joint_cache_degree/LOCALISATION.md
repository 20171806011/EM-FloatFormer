# A necessary delocalization condition for joint designs

This follow-up begins AFTER the first milestone was published at
 d990eb376e45fe096c40c8fbcaa8180dea787523. It investigates a genuinely
nonperiodic alternative: form arbitrary small local message pieces and
choose a separate polynomial/action pair for each complete message.
The certificate below does not assume a lattice, periodic residues,
balanced boxes, few holes or the previous encoder. It restricts the
bandwidth of actual source subsets, so it remains a STRUCTURAL converse,
not a new unconditional degree exponent.

## 1. Whole-cell quantifiers and the good event

Use the original source, density exp(s+v)<=4 on [0,L]^2 x [0,1], the same
one-read Gaussian experiment and three-query budget. Only endpoints 0,1
are needed in this converse. Each message M and endpoint i choose one
action a_i in [0,1] and polynomial p_i of degree <=d, BEFORE the read.
Define q_i(mu)=E p_i(mu+sigma Z). The inherited Gaussian projection gives

    Risk_i(state) >= (q_i(mu_i)-T_i)^2+sigma^2 q_i'(mu_i)^2.

For A>0 call a state good when BOTH biases have absolute value <=Ar and
BOTH |q_i'|<=1/4. If each endpoint source risk is <=r^2, at the critical
sigma^2=r the bad source mass is <=2/A^2+32r. Independent pre-read seeds
can be coupled across the two potential endpoint protocols in this proof,
fixed during slicing and averaged afterwards. This proof coupling does
not give either deployed protocol two reads. No seed is assumed to meet
the global risk promise on its own. Any stochastic encoder can likewise
be conditioned on its allowed source-independent seed, with the same
uniform message/degree bounds.

Fix one ACTUAL message and ANY measurable subset S of its good states.
Choose b in [0,1], allowed to depend on that message, subset and fixed seed.
Suppose S lies in a measurable carrier

    { (s,v,z): u=v-bs belongs to U }, volume(U)<=ell.    (C1)

Using a measurable carrier avoids silently assuming that projections of
all completed measurable sets are measurable. An outer-measure projection
bound can be handled by measurable supersets and a decreasing error.

## 2. Tilted slicing does not amplify the slope

The shear v=u+bs has unit absolute Jacobian. At fixed u, the endpoint
sensor means are

    mu_i=u+(b-a_i)s,  |b-a_i|<=1.                      (C2)

Partition the s line by the roots of
q_i'(u+(b-a_i)s) +/-1/4. Each nonzero level polynomial has degree <=d-1;
identically zero ones are handled as in the inherited root partition,
not falsely declared to have finitely many roots. There are at most
J=4d-3 components, including degeneracies a_i=b and a_0=a_1.
On a slope-valid component the maps f_i(s)=q_i(u+(b-a_i)s) are 1/4-
Lipschitz. The old exponential expanding geometry then gives actual
(s,z)-slice area <=32(Ar)^2 for the good subset in that component,
even with arbitrary holes. Thus the slice area is <=128d A^2 r^2.

Integrating only u in U and multiplying by the original density bound 4
proves the whole-cell source-mass certificate

    P_source(S) <=512 d A^2 epsilon ell.               (C3)

This is for actual assigned source mass, not representative points or
an analyst-provided true bin. The action pair is held fixed throughout
a message; b is only a coordinate choice for the converse. There is NO
division by a positive action gap. Narrow neighborhoods in ANY permitted
sensor direction can be tested.

TiltedCapacity.lean checks the shear determinant, actual derivative chain
and Lipschitz bound, actual two-dimensional component area by invoking
the inherited geometry, polynomial level degree, and a genuine product-
measure/Fubini carrier inequality. Root-complement assembly for each
parameter u, the shear change of variables with density, and the final
seed/encoder probability assembly remain written. This is stronger formal
coverage than assuming an operational mass estimate as a Lean hypothesis,
but is still not one end-to-end operational theorem.

## 3. Consequences under the FIXED 7/8 budget

Take A=log(1/r); its factors are subpolynomial and the bad mass tends to
zero. Let N<=epsilon^(-7/8+o(1)), d<=epsilon^(-gamma+o(1)). Summing (C3)
over at most N actual messages gives the following statements.

If each selected message subset lies in one carrier of width
ell<=epsilon^eta, its total good mass is

    O(A^2 N d epsilon ell)
      <=epsilon^(1/8-gamma+eta+o(1)).                 (C4)

In particular at gamma=1/8, any fixed eta>0 forces the TOTAL source mass
of all such selected subsets to tend to zero (including bad mass cannot
restore positive limiting mass). The near-minimal-degree conjecture
cannot be realized by localizing almost every message to polynomially
shrinking sensor-width cells. A small exceptional source set is different
from a valid all-source code and is not used to infer a rate.

More generally, suppose each actual message is covered, up to vanishing
source mass, by at most epsilon^(-kappa+o(1)) measurable patches. Each patch
may have its own b in [0,1] and carrier U, of width O(sigma)=O(epsilon^1/4).
Union bounds apply even with overlapping patches. Since a positive good
mass must be covered, (C3) implies

    gamma+kappa >=3/8.                               (C5)

Examples: O(1) local patches per message require gamma>=3/8;
kappa=1/8 requires gamma>=1/4; attaining gamma=1/8 requires kappa>=1/4.
These are bounds under the displayed patch-cover condition, not a reason
to assume every measurable encoder has such a small cover. The old code
is spread over long sensor ranges and does not satisfy the small-cover
premise. A successful new code may also be nonlocal.

For arbitrary positive-mass selected families rather than a full cover,
subtract the global bad mass before using the same sum. Random seeds are
averaged after the uniform bound; one does not choose an easy seed or a
different deployed action for each patch.

## 4. What this attempt rejects and what it leaves open

The proposed nonperiodic LOCAL box-merging route at degree exponent 1/8
is rejected if complete message cells, or a positive-mass part assigned
to each, remain within one shrinking sensor band. More generally (C5)
gives an explicit fragmentation cost. This is a new test for new encoders,
not a repeated fixed-residue orbit argument. It does not reject globally
interleaved cells with sufficiently many separated pieces.

No universal lower >1/8 follows from (C3)-(C5) ALONE: those bounds require
an actual narrow carrier or a bounded patch cover. The independent
UNIVERSAL_DEGREE.md argument subsequently closes the arbitrary-encoder
leading exponent at 1/4. This localization certificate remains useful
for architecture diagnosis: at that optimal exponent a full cover by
width-O(sigma) patches requires at least epsilon^(-1/8+o(1)) patches
per message in the stated uniform-count sense. It does not turn the
patch premise into a universal property of message cells.
