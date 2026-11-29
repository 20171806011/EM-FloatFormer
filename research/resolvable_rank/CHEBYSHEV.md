# True-node interpolation removes the second comparison on a cube

This appendix answers the subsequent Chebyshev suggestion. It strengthens the
already published result; it does not withdraw its valid general-compact-domain
Taylor/maximal-volume construction or its explicit rank/error accounting.
The Gaussian model, original seed/cache/query, measurable history policy and
bounded-loss convention are exactly those of PROOF.md. Full real Gaussian
observations are used throughout. Here all actions in [0,1] (or the full cube)
are legal. Do not use the tensor nodes on a compact subset where they are illegal.

## 1. The real action grid and its energy are explicit

Fix integer d>=1, theta_j=(j+1/2)pi/d, j=0,...,d-1, and legal TRUE sampling
actions t_j=(1+cos(theta_j))/2. At arbitrary t=(1+cos(theta))/2, 0<=theta<=pi,
set

    ell_j(theta)=[1+2 sum_(k=1)^(d-1) cos(k theta)cos(k theta_j)]/d.

The finite DCT identities are

    sum_j cos(m theta_j)=0,                    1<=m<2d,
    sum_j cos(k theta_j)cos(l theta_j)=d/2 * 1_(k=l),  1<=k,l<d.

For the first, multiply the sum by 2 sin(m pi/(2d)), telescope consecutive
sines, and use sin(m pi)=0; the multiplier is strictly positive. Product-to-sum
gives the second, including its diagonal. Thus there is no assumed approximate
orthogonality or ill-conditioned numerical inverse. In particular,

    sum_j ell_j(theta)^2 = [1+2 sum_(k=1)^(d-1) cos(k theta)^2]/d
                         <=2-1/d.                       (C1)

Chebyshev.lean proves these ACTUAL trigonometric grid identities and (C1), not
only a conditional frame inequality. It also verifies that the actions are
legal, the tensor energy bound, and the variance/tail arithmetic. These are
separate checks from the general-compact main proof.

## 2. The simulator really measures f at these nodes

For EACH of K original steps, reserve a fresh block of two independent true
sensor samples per root. All 2dK actions are fixed BEFORE any feedback. Let
Ybar_(i,j) be the average in block i. When the original policy requests t_i,
output

    Ytilde_i=sum_j ell_j(theta_i)Ybar_(i,j)
        +nu sqrt(1-(1/2)sum_j ell_j(theta_i)^2) Z'_i,

where Z'_i are independent PRIVATE standard Gaussians. The square root is real
by (C1). At every history this has exact conditional variance nu^2 and mean

    I_d f(t_i,x)=sum_j ell_j(theta_i) f(t_j,x).

The means are actual values of f, not noisy estimates of inaccessible Taylor
features or samples of a different sensor. Only previous simulated observations
and the original seed/message/query are exposed to the original policy. It
must not use future blocks or the new private completion variables as extra
feedback. Fresh blocks therefore give the required conditional Gaussian law.

If the interpolation error sup_(t,x)|f-I_d f|<=e_d, ONE comparison of K-step
conditional laws gives

    TV(original f transcript, simulated transcript) <=sqrt(K)e_d/(2nu),
    L=2dK.                                             (C2)

There is no second physical f/g comparison: nodal values are used directly.
This does not invalidate (1+r)sqrt(K)e/(2nu) for an arbitrary approximant whose
own nodal errors must be accounted for. The new interpolation has exactly zero
nodal residual, and its coefficient energy is uniformly bounded. It exploits
additional structure rather than silently omitting the old factor.

## 3. Aliasing controls the approximation uniformly

Write F_x(theta)=f((1+cos(theta))/2,x). Under the fixed-neighborhood smoothness
assumption this is even, 2pi-periodic and uniformly C^s for every fixed s.
Its real cosine series is

    F_x(theta)=a_0(x)+sum_(k>=1) a_k(x) cos(k theta).

At the root grid, increasing k by 2d changes the sampled cosine's sign;
reflection k -> 2d-k changes the sign; and k=d has all sampled values zero.
Reducing any nonnegative integer k by these rules leaves a low mode l<d with
sign +/-1, or zero. The DCT interpolation is exact on all low modes, so the
interpolant of each cosine mode is a signed cosine of order <d or zero.
Its sup norm is <=1, independent of k and d. Hence

    ||F_x-I_d F_x||_infinity <=2 sum_(k>=d)|a_k(x)|.      (C3)

For an absolutely convergent series the interchange is justified: I_d is a
finite sum of evaluations for each fixed d, and absolute convergence controls
the tail uniformly. We do not multiply a uniform approximation error by a
Lebesgue constant or treat only a subsequence of frequencies.

If ||F_x^(s)||_infinity<=M_s uniformly in x and integer s>=2, periodic integration
by parts s times gives |a_k(x)|<=2 M_s k^(-s). No boundary term survives.
Summation/integral comparison therefore gives e_d<=C_s d^(1-s), for example

    C_s=4 M_s [1+1/(s-1)] 2^(s-1),   d>=1.

The constant need not be sharp and may be increased to at least one. All-scale
accuracy is obtained by choosing a single sufficiently high s, then an integer d;
no uniform-in-s derivative bound or analyticity is presumed. The Fourier
representation, integration by parts, and passage from finite tail to the
infinite series are written analytic connections, not fully formalized here.
The finite-mode tail inequality is checked in Lean. The signed-alias reduction
is proved in this text and tested for many frequencies, but its integer
reduction induction is not claimed kernel checked.

For K<=eta^(-C), nu>=eta^c, let gamma=C/2+c. Given rho>0 choose a fixed integer
s>=2 with rho(s-1)>=gamma+1, H=max(1,C_s), and

    d=ceil(H eta^(-rho)).

Then e_d sqrt(K)/(2nu)<=eta/2 and L<=4H K eta^(-rho). Thus the same half-risk
comparison as PROOF.md holds with an explicit true-node construction and a
linear-in-d cost. The general domain proof remains useful when roots are illegal.

## 4. Tensor cube and the analytic contrast

On the full cube [0,1]^p, use d roots per coordinate and product weights.
The sum of squared product weights is the product of the one-dimensional
energies, at most 2^p (the finite identity and bound are checked in Lean).
Use 2^p independent samples at each of d^p grid nodes per step, yielding

    L=2^p d^p K,
    TV<=sqrt(K)e_d/(2nu).                            (C4)

Coordinatewise aliasing keeps each product mode bounded by one. Under uniform
C^s bounds with s>p, integration by parts in a largest-frequency coordinate
bounds cosine coefficients by C_(p,s) |k|_infinity^(-s). There are O_p(n^(p-1))
nonnegative-index modes on shell |k|_infinity=n, so the absolutely convergent
tail yields e_d<=C'_(p,s) d^(p-s). With theta=rho/p, choose a fixed s>p with
theta(s-p)>=gamma+1, H>=max(1,C'_(p,s)), and d=ceil(H eta^(-theta)).
Equations (C4) give TV<=eta/2 and L<=2^p(2H)^p K eta^(-rho). Constants and the
order depend on the fixed sensor/dimension and the requested rho, not eta.
Tensor Fourier/Taylor connections and order selection are written, not an
additional full operational Lean theorem.

For a stronger DIFFERENT hypothesis, assume F has a uniformly bounded analytic
extension to a fixed complex strip (a product strip in p dimensions). Contour
shifting gives exponential Fourier tails: e_d<=C exp(-a d). Then choosing
integer d=O(log(1/eta)) gives L=O(K log^p(1/eta)). The strip width and bound must
be uniform in the source; mere pointwise analyticity does not justify this.
This analytic contrast is a written corollary, with contour shifting explicitly
outside the new Lean coverage. It explains why NEXT_TASK seeks a C-infinity
sensor that is not uniformly strip analytic.

## 5. Exact universal pool candidate: deferred, not used in these conclusions

The later n=dK+d-1 maximal-determinant pool proposal could improve exact rank-d
replacement without K separate blocks. Its determinant exchange formula,
leverage estimate and conditional orthogonal Gaussian construction are
promising. However, its complete history-dependent projection proof and Lean
coverage are not completed in this appendix. None of (C1)--(C4) relies on it.
In particular we do not report its dK universal-pool lower as a lower for every
single policy. A simulator receiving the full pool must still choose each
projection using ONLY previously revealed projections; exploiting hidden raw
values would break the Gaussian argument. This is a concrete later task,
not an accepted theorem or a reason to delay the already checked construction.
