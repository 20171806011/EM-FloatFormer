# The right coordinates are not the right operator bank

Two devices may receive exactly the same complete coherent I/Q
coordinates and permit the same number of cross-stream products,
yet differ on whether they can answer two equally elementary
questions. In this finite receiver control, either ordinary
cross-covariance or complementary covariance products can be
computed exactly with \(3m\) real interaction gates across m modes.
To support **either** request from the same frozen gate bank
requires **\(4m\)**. This is a separation **within degree two**,
not missing information, poor quantization, or an affine-versus-
quadratic example. With a shared bank of \(3m\) gates, the
best worst-component normalized MSE is exactly **\(1/4\)**.

## 1. Fair frozen-operator comparison

Both arms receive both **complete**, calibrated m-mode complex
records. In each mode write \(z=a+ib\), \(w=c+id\), with each
real input sign in \(\{-1,+1\}\). This is a fixed-phase,
noise-free QPSK-scale control: calibration and association of
modes are specified outside the decoder. Ordinary and
complementary covariance use the per-sample interaction terms
\(z\overline w\) and \(zw\), respectively. Their expectations
give different parts of second-order complex statistics; see
[Picinbono's relation matrix](https://doi.org/10.1109/78.539051).
We ask for the **actual record-specific product contributions**,
not an estimate of the common mean under an independent prior.
No unknown absolute phase is treated as a valid observable.

The charged resource is one real cross-stream interaction
\(f_j(X)g_j(Y)\), where \(X=(a_1,b_1,\ldots,a_m,b_m)\),
\(Y=(c_1,d_1,\ldots,c_m,d_m)\). The local functions may be
arbitrary nonlinear functions of their own entire record;
there is no assumption of a linear or low-capacity encoder
inside either record. Freeze up to r of these channels
before the type of desired output is given. The late scalar
readers may combine all bank outputs linearly, with coefficients
that depend on the request but **not** the input pair. They may
also add arbitrary separate-record terms \(A(X)+B(Y)\). The full
raw coordinates are available to those local operations;
no feature erasure accounts for the lower bound. This is a
one-layer separable cross-interaction and additive readout
class, not a claim about arbitrary networks with nonlinear
joint postprocessing, routing by both records, or new
cross-products manufactured by the late decoder.

In the comparison arm, the product type is known before
selecting one of two compiled gate banks; after it is known
both operate on the same raw records with the same available r
gate slots. Once configured, a type uses all m outputs in that
family; an individual late request can be any of those real or
imaginary coordinates. A bank claimed to support an arbitrary
future choice must support every such request. Gate count
here is not total FLOPs, memory, bandwidth, chip energy or
a bound on the size of the local functions.

## 2. Single family exactly \(3m\), shared two-family bank exactly \(4m\)

### Nonlinear local features do not evade the rank lower bound

Use the uniform law over all sign pairs only as a finite
coefficient-calculation device (and later for MSE). The
mixed characters \(X_iY_k\) are orthonormal. Orthogonally
project any allowed product onto their span. Its coefficient
at \((i,k)\) is
\[
 \mathrm E[f(X)g(Y)X_iY_k]
       =\mathrm E[f(X)X_i]\,\mathrm E[g(Y)Y_k] ,
\]
so the projected gate is exactly a rank-one product of
two linear forms (or zero). Separate-record terms project
to zero. Every requested output is already bilinear. If an
arbitrarily nonlinear local bank is exact on all input sign
pairs, its projected rank-one bank is an exact coefficient
identity. Importantly for the lower bound below, that
identity then holds as a bilinear map on *arbitrary real*
inputs; it does not assert that the nonlinear original bank
was tested off the sign grid. For this step include **all**
mixed characters between the two full vectors, not only the
ones for matching modes, so spurious off-mode terms are
also required to cancel.

### Exact \(3m\) per family, including the common-kernel witness

For one complex multiplication, the three real products
\(P=ac,\ Q=bd,\ R=(a+b)(c+d)\) give the real and imaginary
parts \(P-Q,\ R-P-Q\). Flipping d gives the other family
with the same three products counted in its own bank.
Thus \(3m\) gates suffice when either family is known.

For necessity apply the projection just justified. For the
nonconjugated family an exact representation has the form
\(\sum_{j=1}^r \lambda_j(X)\mu_j(Y)v_j\) with all forms linear.
The \(\lambda_j\) span the \(2m\)-dimensional X dual:
if they all vanish at a nonzero X, all responses vanish,
yet multiplication by the complex unit vector (one in
each block) returns X. Select \(2m\) of them as a basis.
In this basis, for each of the m real-part coordinate
functionals \(a_i\), mark **one** index where that
functional's coefficient is nonzero. At most m basis indices
are marked. Pick m **unmarked** indices and impose their
basis forms equal to zero. In this common kernel W, each
\(a_i|_W\) is still a nonzero functional, because its
chosen marked basis coefficient has not been set to zero.
There exists a point of W where **all** \(a_i\ne0\):
a finite union of proper hyperplanes cannot cover a real
vector space. Equivalently, assign the free basis values
on a polynomial curve \((1,t,\ldots,t^{m-1})\);
each real coordinate is a nonzero polynomial and a
parameter avoiding all their roots works. The independently
executable audit finds such rational points for 90 actual
dense bases.

At that real X, even every complex block is nonzero,
so multiplication \(Y\mapsto XY\) on the block diagonal has
rank \(2m\). But the selected m gate forms vanished, hence
at most \(r-m\) rank-one maps remain. Thus \(r-m\ge2m\).
For the conjugated family, change the sign of each quadrature
input d, an invertible linear map, preserving the bound.
The \(3m\) multiplicative rank for real products of m copies
of \(\mathbb C\) is classical, consistent with the general
[Alder–Strassen bound](https://www.sciencedirect.com/science/article/pii/0304397581900700);
we give the direct kernel argument here to state exactly
how it applies to arbitrary local finite preprocessing.

### A shared bank must realize all four mixed coordinates per mode

Write the four scalar outputs of one mode as
\[
 P_R=ac-bd,\quad P_I=ad+bc,\quad
 C_R=ac+bd,\quad C_I=bc-ad.
\]
Their sums and differences recover \(ac,ad,bc,bd\).
Across modes these \(4m\) monomials are distinct orthogonal
mixed characters, hence the required function span has
dimension \(4m\). One bank of r real channels cannot span
more; distinct late linear readout vectors cannot increase
the span, and branch-local nonlinear terms add no mixed
character. The \(4m\) ordinary monomial channels attain
the bound. Both tasks individually are second order;
what changes is simultaneous **interaction width** with
the gate bank locked before the late choice.

## 3. Sharp loss under the same \(3m\) hardware-shaped budget

Normalize each true scalar target by \(\sqrt2\), or,
equivalently, divide its raw MSE by 2. Under the uniform
sign ensemble the \(4m\) normalized targets are orthonormal.
Project an allowed bank to the mixed-character subspace as
above; its span \(W\) has dimension at most r. For each
normalized target \(T_i\) the squared approximation error
is at least the squared distance to W, since components
out of the mixed subspace cannot help. Summed over all
\(4m\) components, squared projection lengths are at most
\(\dim W\): for each orthonormal basis vector of W the
sum of its squared coefficients along the orthonormal
targets is at most one. Thus average scalar MSE over the
two families and every mode is at least
\[
                     \max(0,1-r/(4m)).
\]
Select any r of the \(4m\) monomial product channels and
read out the associated orthogonal projections. Summed
loss is exactly \(4m-r\), so this mean bound is sharp
at every r. This is an *average over requested scalar
outputs and the stated finite observation ensemble*, not
a ranking accuracy, a maximum absolute error bound, or an
empirical host error rate.

At \(r=3m\) one can **also** attain the lower bound
\(1/4\) on **each** scalar's MSE, not merely on average.
Within each mode use the orthogonal product-feature basis
\[
       a(c+d),\ a(c-d),\ b(c+d),\ b(c-d).
\]
Each has squared norm 2, and each of the four raw targets
is a signed half-sum of the four features. Drop just
\(b(c-d)\) everywhere. The remaining three truly are
three rank-one interaction gates per mode. For **each**
target the omitted raw component is
\(\pm b(c-d)/2\); normalized, it is
\(\pm b(c-d)/(2\sqrt2)\).
Since \(\mathrm E[b^2(c-d)^2]=2\), the precise
normalized MSE is \(1/4\) for both coordinates of both
families. The mean lower bound is then also a worst-scalar
MSE lower bound, attained with equality. For \(r=km\),
\(0\le k\le4\), choosing k entries of this rotated basis
in every mode equalizes all scalar losses at
\((4-k)/4\); the minimax per-component frontier at
arbitrary intermediate capacities is not claimed.

Thus at the same 3m cross-product operations one system
reports zero error if it can select its bank after learning
the covariance type, whereas the fully frozen bank has a
positive loss floor despite the same exact coordinates and
arbitrary branch-local nonlinear power. Allow the decoder
to perform new cross-products after reveal, or perform
unrestricted nonlinear combinations of both raw records,
and this particular restriction no longer applies.

## 4. Comparison to previous work and reproducibility

The earlier [cache/read/compute separation](https://github.com/20171806011/EM-FloatFormer/blob/06d5a42653d051c723437f8c3cc625035bcbd016/research/dec06_cache_read_compute/README.md)
distinguishes an affine XOR decoder from adding one
multiplication, with memory trading. The
[continuous quadratic/A2 readout work](https://github.com/20171806011/EM-FloatFormer/blob/e835381d3d012ca1179c471c65778d40841b7f26/research/quadratic_readout/README.md)
limits polynomial degree of readers under noisy compressed
observations. Here neither observation nor polynomial degree
changes; the critical invariant is the dimension/rank of
a **shared real cross-interaction bank**. The
[observation-to-operator report](https://github.com/20171806011/EM-FloatFormer/blob/330c452f9d0c7e4f237b981796f853c7df2bf5af/research/observation_to_operator/README.md)
implements a specified Fourier diagonal operator and separate
frozen host readouts. Our benchmark instead chooses between
two physically motivated product families with exactly the
same raw coordinates and no new model/training run. We do not
claim novelty for the separate complex multiplication rank,
covariance/relations, or the orthogonal projection inequality.

A controlled receiver benchmark can therefore freeze both
complete input records, constrain only the inter-stream product
bank, and reveal the type after (or before) committing it.
Score errors for all real and imaginary outputs by type and
mode, not just a single average correlation magnitude.
With the ensemble and interface stated above the two outcomes
\(0\) and \(1/4\) at the same 3m slots have a rigorous explanation.
In hardware or host evaluation, auditing which new nonlinear
interactions actually occur is necessary before transferring
that interpretation.

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true CrossOperator.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Twelve Lean 4.19 declarations pass. They cover separated
character coefficient factorization, both exact Gauss
product formulas (three multiplications), inversion of joint
targets to monomials, determinant nondegeneracy and rank-one
minor cancellation, equal squared errors when rotating and
dropping one feature, and the finite gate count / norm
calculation. The active-form basis selection, hyperplane proof,
linear rank comparison and general projection/MSE argument are
written mathematical proofs, not full matrix/functional Lean
formalizations. Independent exact replay checks 4,368 input
pairs across m=1,2,3, 147 bank/component risk identities, 224
Walsh coefficients on nonlinear local controls, and 90 rational
active-form bases with an explicit simultaneous zeroing/nonzero
block witness. No RF, new acquisition, GPU, host score or spend.

