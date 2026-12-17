# Dense actual cells fail every action; sparse cells can serve every query

Follow-up to the remotely verified da89a37c checkpoint, incorporating the
parent's candidate and independently checking its constants/quantifiers.
This is a new FAMILY-SPECIFIC actual-risk result, not a general coding-rate
converse. It closes the action choice issue for the following cell family.

## 1. Exact family and unchanged experiment

Keep the original source, exact-state encoder, late query, one Gaussian
read and arbitrary measurable readout inPROOF. Let0<r<=sigma, sigma<=1,
h=sqrt(sigma)/2<=1. Fix a COMPLETE positive-mass message cell C. It is
contained, up to a null set, in one s-anchor[s0,s0+h] within[0,L] and one
W=z-cv interval of width at mostsigma, c=1+exp(s0) in[2,3].
For integer m>=1 and public/complete-message-determined centers, partition
its actual mass among disjoint regions B_ij,0<=i,j<m, where

    |z-(z0+iD)|<=rho, |F(s)-(u0+jD)|<=rho,
    D>=sigma, 0<rho<=r/64.

B_ij is the intersection with the REAL encoder cell, not the whole candidate
box. It may be any measurable subset, with no uniform conditional density
inside it. Every nonempty region has mass between w and Cbal*w for some
w>0, and at mostm^2/8 regions have zero mass. Cbal>=1 is fixed uniformly
in precision/messages. Empty means zero measure, not no sampled points.
All grid specifications are measurable functions of the complete message
and pre-read seeds; first prove the deterministic statement and then average
these specified decompositions. No nonmeasurable choice of a favorable
cell geometry is assumed. The cell must have no unaccounted mass outside these regions. If the grid
captures only part of a cell, all conclusions concern that captured mass;
it cannot be renamed the complete message probability.

Set Q=ceil(D/sigma), soQ>=1 and sigma/2<=D/Q<=sigma, includingD=sigma.
The dense conclusion assumes m>=8Q. Feasible grids in this anchor have
vertical extent(m-1)D<=3h+2rho; for the scale comparison below impose the
explicit comparable-width assumption mD asymptotic to h. It is NOT needed
for the dense sensor bound. Constants in a more generalO(sigma) W-band
orO(sqrt(sigma)) anchor change the Gaussian overlap constant, not exponents.

## 2. Dense theorem, with one globally fixed query

Use t*=sqrt(2)-1 in[0,1], for ALL messages and seeds. For the actual action
a(C,t*) in[0,1], Dirichlet supplies integers

    1<=N<=Q, 0<=k<=N, |k-aN|<=1/Q.

Choose the first pair in a fixed finite order, so its dependence on the
action is measurable. No action is selected for an individual hidden state.
The two Dirichlet/quadratic facts are reused from AliasPair.lean, with their
actual number-theory proofs rerun; they are not claimed as new discoveries.

For start indices i,j<m-Q, join(i,j) to(i+k,j+N). Both endpoints lie in
this grid. This translation is injective at EACH endpoint. Removing zero-mass
boxes destroys at most twice their count, leaving at least

    (m-Q)^2-m^2/4 >= m^2/2                             (D1)

actual positive-mass directed edges. The finite-set theorem, injectivity,
inside-grid check, and count with the boundarym=8Q are kernel checked.
A box may be both a left and a right endpoint; that is allowed. It has at
most one edge of each role, so the two marginal budgets are respected.

For each retained edge use the product of its TWO NORMALIZED ACTUAL
restricted source measures, multiplied by w. Its left marginal is
(w/P(B_ij))*P|B_ij<=P|B_ij, and similarly for the right endpoint. Summing
edges keeps both marginals dominated by P|C. No extra factor depending on
m is lost. The resulting coupling has mass at leastm^2*w/2, hence at
leastP(C)/(2Cbal). This construction works for arbitrary actual assignments
inside the occupied boxes; unused dictionary points are never paired.

For EVERY state pair on such an edge, write du=F(s')-F(s), dz=z'-z.
Then|du-DN|<=2rho and|dz-Dk|<=2rho. For any actiona in[0,1],

    |(dz-a du)-D(k-aN)|<=4rho.                         (D2)

Let R_s be the true exponential tangent remainder. As before,
|R_s'-R_s|<=sigma, and the exact sensor relation is

    c(mu_a'-mu_a)=dz-a du-(W'-W)+a(R_s'-R_s).

Together withD/Q<=sigma and4rho<=sigma/16, this gives
|mu_a'-mu_a|<=3sigma (in fact the displayed constants give a smaller bound).
The proposedO(hDQ) term can be replaced by the already valid uniform
same-anchor remainder boundO(sigma); no action-gap denominator is used.

For the SAME integers k,N, the nonzero integer
k^2+2kN-N^2 gives|k-t*N|>=1/(4N)>=1/(4Q). Thus

    |T_t*(x')-T_t*(x)| >= D/(4Q)-4rho >= sigma/16.       (D3)

The target separation is at the common true irrational query, not at a
rational approximation. Allfine-box uncertainty is included. Lean checks
the projection perturbation, actual ceil-scale bound, irrational gap,
sensor bound and residual target gap.

With kappa=2exp(-8)/sqrt(2pi), the actual integrated Gaussian inequality
fromGaussianPair gives

    R_t*(x)+R_t*(x') >= kappa*sigma^2/512.

Integrate each coupling and sum over eligible COMPLETE messages. Their
source regions are disjoint, so the two global marginals are each<=P.
Conditioning on independent seeds and then averaging is valid with the
same constant. If p_dense is the total source/seed probability carried
by such dense cells, the unconditional theorem is

    Risk(t*) >= kappa*p_dense*sigma^2/(2048*Cbal).       (D4)

This holds for EVERY allowed one-read action policy and measurable reader.
At sigma=sqrt(r), risk<=r^2 forces

    p_dense <= (2048*Cbal/kappa)*r.                     (D5)

This is stronger in scope than the first checkpoint's near-tangent-action
criterion, but ONLY for the specified balanced, nearly filled actual cells.
No claim is made that arbitrary good encoders have positivep_dense. Indeed
successful finite-query7/8 encoders containingt* must avoid such a positive
mass of dense cells too. Therefore(D4) alone does not explain the additional
possible cost of the continuum or improve its unrestricted[7/8,1] interval.

## 3. Sparse comparison with a genuinely successful nonlinear reader

Keep the same local anchor, W-band and fine-box geometry. For this direction
there is no balance or hole restriction. Assume the grid centersu_j lie
insideF([s0,s0+h]), are known from the complete message/codebook, andm>=1.
Let s_j=F^{-1}(u_j), W0 the W-band midpoint, and define

    a=1/(2m), mu_ij=(z_i-W0)/c-a*s_j.

This is ONE action for the WHOLE message, independent even of the query.
For distinct indices, with integer differencesk,N and|N|<m,

    |k-N/(2m)|>=1/(2m).                                (S1)

This is an exact nonzero-integer gap, not an empirical sorted-spacing
claim. The actual center sensor differences obey

    c(delta mu)=D(k-N/(2m))+(R_sj'-R_sj)/(2m).

The curvature term is attenuated by1/(2m). IfD>=2sigma, (S1) gives

    |delta mu| >= D/(12m).                             (S2)

Within a box, |s-s_j|<=rho by expansion ofF. The actual mean differs
frommu_ij by at most(rho+sigma/2)/c+a*rho<=sigma, since
rho<=r/64<=sigma/64. Neither W variation nor the fine-box width is ignored.

Let U=sqrt(2ln(128/r^2)). Under

    D/m >=96*sigma*(1+U),                              (S3)

(S2) is more than twice the combined center error plus sigmaU. After the
single read, choose the closest of the m^2 known centers, with fixed tie
breaking. On|Z|<=U this recovers BOTH grid indices. Answer
clip(z_i-t u_j) for the REAL suppliedt in[0,1]. Its error is<=2rho<=r/32.
The fresh Gaussian tail is<=r^2/64, and clipped squared error is<=16.
Consequently every state in these actual boxes has conditional noise risk
at most257r^2/1024<r^2, uniformly for all real queries.

This is a genuine local nonlinear readout guarantee for arbitrary actual
subsets of these boxes. It is not merely a strong projection guard and does
not require correct classification outside the stated guard. The integers,
curvature-perturbed center gap, guard and final risk arithmetic are kernel
checked. The inverse-map, complete finite nearest-center selection and
Gaussian tail integration are written assembly.

No efficient all-source cache is thereby constructed: every label and
message-dependent grid parameter must be charged in any full encoder, and
one must prove how these cells cover the source. The numerical reproduction
below is explicitly a conditional-cell fixture. The earlier complete
9/8-code reproduction remains the all-source interface control.

## 4. The scale comparison and exact scope

If mD is comparable to h with fixed positive constants, the dense condition
has scaleD^2 less than a constant timesh*sigma, and the sufficient sparse
condition has scaleD^2 greater than a constant timesh*sigma*(1+U).
Sinceh is proportional tosigma^(1/2), the dividing power is

    D about sigma^(3/4),

with a(log(1/r))^(1/4) multiplicative gap between these sufficient regimes.
Boundary constants and the transition region are not settled. If mD is only
bounded above, not also below, one cannot infer that both thresholds are
attained. This is a conditional geometric transition, NOT a bit coefficient
or an optimal threshold for arbitrary cells.

ZGridCells.lean, `check_grid_cells.py`, `evidence/grid-cells.json`, and the
updated verification records contain the formal and numerical evidence.
Finite masks/queried actions validate the implementation only. The proof
uses all actions via actual Dirichlet approximation and positive restricted
source measures; it does not infer universality from the finite tests.
