# Prospective audit using finitely many two-action losses

Let both posterior laws be supported on a common interval of length L,
with equal prior. Choose a deterministic grid including its endpoints,
maximum cell length h, and test the two-action losses at those grid
values. Write d_j for the difference in optimal risk (up to sign), and
assume |d_j|≤eta at every chosen breakpoint. Then

    W1(mu, nu) <= min(L, sqrt(2 L eta) + h).

This genuinely uses a prechosen finite set of tests, rather than
assuming a supremum over future losses is already known.

**Proof.** Mean-preserving stochastic rounding maps a posterior
inside each cell to the two endpoint atoms. Each call at a grid value
is affine on every cell, so it integrates the same after rounding and
both rounded laws keep the original prior. The call difference on the
rounded laws is linear between grid values. Its supremum norm is at
most eta, and their W1 is at most sqrt(2 L eta) by the main inequality.
For any point in a cell of length ell at distance u from its left end,
rounding moves it a mean absolute distance 2u(ell-u)/ell<=ell/2.
Coupling each original law to its rounded law and using the triangle
inequality adds at most h. No data-dependent choice of grid required.

**Unavoidable resolution error.** For n equal cells (h=L/n) on a
centered interior support, form the signed CDF difference with values
+a,-a in the two halves of the first cell, -a,+a in the second, and
so on, with a=1/(n+1). This is the same alternating signed mass law
from the accompanying positive-meter note, now viewed with the
coarser test grid. At each grid node the primitive equals zero:
all prechosen loss gaps vanish exactly. But W1=L/(n+1), so no
certificate from these uniform tests alone can replace h by o(h).
Both laws have the same fair prior and the same strictly positive
noisy hardware realization as in the companion note; the noisy
contraction simply rescales the grid to the new reported support.
Thus to certify W1 small with these tests one needs both enough grid
points and sufficiently tight risk estimates. A simultaneous bound
on the risk estimates is an input, not supplied by this result.
It neither proves sample complexity nor assesses actual RF.
