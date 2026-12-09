# Q16: the geometry of three coherent polarization references

**Three directions can be sufficient with exact data and still almost
useless with small errors.** A nearly duplicated direction can cost
one power of its angular separation. If all three directions cluster,
calibration can cost **two** powers; the same analyzer reading can
then differ by 1 between compatible devices, even though both
devices have bounded condition numbers and nonvanishing target
amplitudes. A simple placement removes this defect: use three
equal-power two-port superpositions with relative phases
0°, 120°, and 240°. This placement is *exactly optimal* for the
worst-target geometry factor of the certificate below.

This extends [the pinned exact Jones-ray recombination result](https://github.com/20171806011/EM-FloatFormer/blob/e4f4a86682420e50000dd8ea25cb82e6b2467308/research/dec09_q16_polarization_recombination/README.md),
not the scalar amplitude graph or the DICHASUS support map.
No RF measurements were used or acquired.

## 1. Interface and uncertainty: a ray is not an absolute voltage

Use the fixed invertible two-port relative Jones matrix M of the
pinned protocol. Each calibration ray comes from a matched coherent
two-port excitation and report in the **same physical state, at the
same frequency and reference plane** on both devices. Treat the three
calibration pairs as projective observations: they can come from
three independent captures, and any unknown common complex scale on
a reported two-component vector is discarded. Gain and phase are
not free separately on its two ports. In particular, three coherent
pairs from different distant antennas are not automatically valid
common-ray probes. If a single acquisition gives extra independently
known relations between complex gains at different tones, use those
relations separately; the sharp lower examples below are for three
independently referenced calibration batches, one ray pair in each.

For nonzero u,v define the projective chordal distance
$$
 d(u,v)=\frac{|\det(u,v)|}{\|u\|\,\|v\|}
       =\sqrt{1-|\hat u^\dagger\hat v|^2}
$$
where hats inside this definition mean unit normalization. This is
the operator norm of the difference of the two rank-one projectors;
its triangle inequality follows from the operator-norm triangle
inequality. For any fixed analyzer unit ray q the power fraction
$P_q(u)=|\hat u^\dagger q|^2$ has difference at most $d(u,v)$.
This is a relative two-port power fraction, not total received power
or a forecast of detector SNR.

On calibration pairs let the reported source and output rays
be $a_i,b_i$ ($i=1,2,3$). A candidate M is admissible if there are
true source rays $a_i'$ with
$d(a_i,a_i')\le\epsilon_A$ and $d(b_i,Ma_i')\le\epsilon_B$
for every i. Allow different hidden true rays for alternative M and
N. A reported target source ray x may have its own error bound
$\epsilon_T$; the target on B is not read by the predictor. Denote
by K a validated bound on the relative Jones condition numbers of
**all** admitted matrices in this band, with the usual spectral
condition number $\sigma_{\max}/\sigma_{\min}$. This is a hardware
certificate or an explicit model restriction, not something inferred
solely from exactly fitting three rays. If separate certified
device bounds are available, their product is a safe relative bound.

If raw additive error is specified instead, $\|\widetilde z-z\|\le
\delta$ on a coherent complex two-vector, record the actual signal
level as well. For any measured $\|\widetilde z\|>\delta$,
$d(z,\widetilde z)\le\delta/\|\widetilde z\|$ by projecting
$\widetilde z$ orthogonally to z. A known positive lower bound on the
true vector norm also gives its mirror bound. Without a physical
amplitude/noise certificate, arbitrarily small analog voltage error
need not mean small projective error; an arbitrary near-zero
capture gain is not excluded by a small Jones condition number.
In the following lower examples, true target and calibration
vectors are also physically nonvanishing before any diagnostic
normalization.

## 2. A target-specific deterministic diameter bound

Normalize the reported, pairwise distinct $a_1,a_2,a_3$ and reported
target x to unit Euclidean norm. The audited geometry number is
$$
 \Lambda_a(x)=\sum_{i=1}^3
   \frac{d(a_j,x)\,d(a_k,x)}
        {d(a_j,a_i)\,d(a_k,a_i)},\qquad
 \{j,k\}=\{1,2,3\}\setminus\{i\}.
$$
Any two admissible matrices M,N with condition numbers≤K and any
two respective legitimate true target rays $x_M,x_N$ within
$\epsilon_T$ of x satisfy
$$
 \left|P_q(Mx_M)-P_q(Nx_N)\right|
 \ \le\ \min\!\left(1,\,
   2K\epsilon_T+2K^2(\epsilon_B+K\epsilon_A)\Lambda_a(x)\right)
$$
for every fixed projective power analyzer. The same bound holds for
output-ray chordal distance. With noiseless source calibration
$\epsilon_A=0$ one can directly use measured source rays without
a calibration Lipschitz factor. The $K^2$ can be replaced by
the sharper target-specific reciprocal amplitude product
$$
 \frac{\|M\|\,\|N\|}{\|Mx\|\,\|Nx\|},
$$
if that factor is independently bounded across admissible candidates.
This is an identified-set/compatible-fit upper bound, not an algorithm
that assumes an arbitrary noisy fit is the true one. If no fit obeys
the bounds, reject the model. Duplicate reported rays instead require
a new direction or another proof; do not send an infinite ratio to
the benchmark as a score.

**Proof.** For all unit input rays, a Jones map with condition number K
is K-Lipschitz: its determinant multiplies the numerator of d by
$\sigma_{\max}\sigma_{\min}$ and each output vector length is at
least $\sigma_{\min}$. The triangle inequality around the reported
calibration pair implies
$d(Ma_i,Na_i)\le 2(\epsilon_B+K\epsilon_A)$.
The function $F(x)=\det(Mx,Nx)$ is a homogeneous complex quadratic
in the two coordinates of x. Its three homogeneous Lagrange basis
functions are
$$
 \ell_i(x)=
 \frac{\det(a_j,x)\det(a_k,x)}
      {\det(a_j,a_i)\det(a_k,a_i)} .
$$
They evaluate to the three coordinate indicators on the unit
representatives, hence span the three-dimensional space of such
quadratics; $F(x)=\sum F(a_i)\ell_i(x)$. Taking absolute values,
dividing by $\|Mx\|\|Nx\|$, using unit representatives, and adding
the two possible target-input changes gives the stated inequality.
Independent choice of unit phasors does not change the bound.
This derivation does not require probabilistic independence of
bounded errors.

$\Lambda_a(x)$ is useful even for a nonideal triad. It equals 1
if the target coincides with one calibration ray. For a cluster
containing the targets, the small numerators can compensate the
small denominators. The worst examples below deliberately ask
about a direction away from the cluster. A fixed report on the
calibration inputs alone cannot guarantee all held environments
are that close.

## 3. Exact optimal placement for the certificate

Over all three pairwise distinct projective rays in $\mathbb C^2$,
$$
 \min_{a_1,a_2,a_3}\ \sup_x\Lambda_a(x)=2.
$$
For all triples, including those not on a great circle and arbitrary
nearly coincident distinct triples, use the Bloch representation
$b_i\in S^2$ of each ray, where
$d(a_i,a_j)^2=(1-b_i\cdot b_j)/2$. Write the three pair
distances as positive $u,v,w$. From
$\|\sum_i b_i\|^2\ge0$,
$u^2+v^2+w^2\le9/4$. Choose a unit Bloch vector n orthogonal to
both $b_1-b_2$ and $b_1-b_3$, with sign such that
$n\cdot b_1\le0$. This is a legitimate target ray, not an arbitrary
complex signal outside the model. Its three distances are all
at least $1/\sqrt2$, so
$$
 \sup_x\Lambda_a(x)
 \ge \tfrac12\big[(uv)^{-1}+(vw)^{-1}+(wu)^{-1}\big]
 \ge \frac{9/2}{uv+vw+wu}\ge 2.
$$
The middle inequality is Cauchy–Schwarz and the last uses
$uv+vw+wu\le u^2+v^2+w^2\le9/4$. This argument imposes no
separation threshold other than distinctness.

For the phase trine
$$
 a_i=(1,e^{2\pi\mathrm i i/3})/\sqrt2,\quad i=0,1,2,
$$
the Bloch vectors sum to zero and each pair distance squared
is 3/4. For every x set $v_i=d(a_i,x)$;
$\sum_i v_i^2=3/2$ and
$\sum_{i<j}v_i v_j\le \sum_i v_i^2$. Thus $\Lambda_a(x)\le2$,
with equality at a Bloch pole (one pure port). The optimum is for
this geometrical interpolation constant, not a claim that 2 is the
exact risk constant of every optimal estimator, with every possible
coherent amplitude reference or noise law. If the only available
reference menu is two orthogonal pure ports and their balanced
in-phase sum, that is still a uniformly safe placement:
every denominator is at least 1/2, hence $\Lambda_a(x)\le6$.
The trine guarantee requires controlling the actual source Jones ray
at the calibration plane, not merely transmitting three different
command labels.

## 4. Matching obstruction scales with a fixed analyzer

These are compatible **two physical devices**, not an optimized
classifier that can choose a different analyzer after the data.
Take $0<h\le1/8$, $0\le c\le1$. All source outputs and target-A
inputs can be exact. Give the same reported calibration outputs
in the two worlds; computations below bound the needed B-port
report error per exposure. In either family the particular
held power difference is $2c/(1+c^2)\ge c$ and reaches 1.
A worst-world absolute error is at least half this diameter,
even allowing randomized estimates. For any nonzero tolerance,
shrinking h shows that arbitrarily accurate reports do not of
themselves bound the held error below 1/2.

**One weak superposition: linear loss.**
Take calibration rays $e_1,e_2,(1,h)$. Let the two Jones matrices
be $D_\pm=\operatorname{diag}(1,z^{\pm1})$ with
$z=(1+\mathrm i c)/(1-\mathrm i c)$, $|z|=1$.
Report identity rays. Both pure rays are unchanged; on the weak
superposition the chordal difference from identity is
$h|z-1|/(1+h^2)\le2ch$. With the three references acquired in
separate batches, the batch of $e_2$ may legally use a unit
phase gain to make even raw reports exact there; no gain adjustment
is needed in the weak ray batch. Its additive raw error is at
most $2ch$ in norm. The fixed target is $(1,1)/\sqrt2$ and analyzer
is $(1,\mathrm i)/\sqrt2$, so the two fractions are
$(1\pm\operatorname{Im} z)/2$, of gap $2c/(1+c^2)$.
The matrices are unitary and their true target norms are both 1.
This geometry has $\Lambda_a(x)\asymp 1/h$ on the fixed target
and uniformly $O(1/h)$ over targets: the only short pair has
distance $h/\sqrt{1+h^2}$, and target distances to these three
rays stay bounded below. Thus for fitted ray tolerance ε the
upper/lower diameter order is $\min(1,\epsilon/h)$: choose
$c=\min(1,\epsilon/(2h))$ for the lower bound.

**Three clustered directions: quadratic loss.**
Take calibration rays $(1,t)$ for $t=-h,0,h$. Let
$$
 U_s=\begin{pmatrix}1&s\\0&1\end{pmatrix},\quad
 M_\pm=U_{1\pm c}/3 .
$$
Report the rays of $U_1(1,t)$.
The determinant between any two images of $(1,t)$ under these
shears is $(s-s')t^2$ (up to choice of order), and each length
is at least $1-2h\ge3/4$. Hence both possible true calibrated
rays lie within $2c h^2$ of the common report. More strongly,
for raw reports use one independently referenced batch per
calibration ray and multiply each candidate device by the
legal positive common gain $(1+t)/(1+s t)$ in that batch.
This gain lies in $[2/3,3/2]$. Its first coordinate now agrees
exactly with the common report $U_1(1,t)/3$, and its second
coordinate differs by at most $(4/9)c h^2$.
We do **not** allow this gain to vary between tones of one
coherent batch.

For fixed target $(1,-1)/\sqrt2$ and fixed analyzer
$(1,1)/\sqrt2$, the two fractions are
$(1\pm c)^2/[2(1+c^2)]$, giving the gap above.
The true target norm in each world is
$\sqrt{1+c^2}/(3\sqrt2)\ge1/(3\sqrt2)$ before capture
gain. The device norms are at most 1 and their condition
numbers are at most $(1+\sqrt2)^2<6$:
for $0\le s\le2$, the largest singular value of $U_s$ is
$(\sqrt{s^2+4}+s)/2\le 1+\sqrt2$, and the determinant is one.
At all three calibration rays all gains are bounded, and
their raw true magnitude is at least $(1-h)/3$ on the
shared first coordinate. The pairwise input angles are of
order h; their distances to the target are bounded below.
Thus $\Lambda_a(x)\asymp 1/h^2$ on this target and
uniformly $O(1/h^2)$ over targets. Choosing
$c=\min(1,\epsilon/(2h^2))$ proves the matching
diameter order $\min(1,\epsilon/h^2)$ for this class.

The two obstructions also apply if both A and B report-error
allowances are present, because the construction already works
with exact A reports. They do not establish sharp dependence on
K, nor an impossibility when all three legs share a traceable
coherent amplitude relationship. The latter is a different
and potentially more informative acquisition design.

## 5. Bench gate and reproduction

Freeze the two-port reference plane, serial numbers, band,
admitted K, raw voltage/noise bounds, capture/batch identities,
target analyzer and held targets first. For a global unknown
target prefer a trine, with both ports active and resolved at
all three phases. If using accidental environmental calibrations,
compute $\Lambda_a(x)$ for the visible target source and report
the distance margin to each fitted ray, not just the number of
matched rows. Flag low amplitude, poor condition, or unsupported
coherent alignment instead of extrapolating. A controlled held
bench comparison can hold K and raw power fixed while contrasting
trine, a single weak ray, and an entire ray cluster. Pass the
true chamber/receiver recordings only to adjudication. This is
a validated **design and deterministic theorem**, not an observed
transfer or RF performance claim.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true PolarizationConditioning.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 kernel checked nine declarations: an exact binary
quadratic interpolation identity, scaled three-point Bloch
energy and product/harmonic inequalities, and the symmetric
shear/detector-gap algebra. The written continuous steps
include the full complex projective interpolation, the Bloch
sphere normal construction, matrix/sensor bounds, and the physical
interpretation; those are not claimed formalized. The independent
Python replay uses Gaussian rational arithmetic and exact Bloch
Gram geometry. No measurements, purchased compute, or sealed
data reads were performed.

