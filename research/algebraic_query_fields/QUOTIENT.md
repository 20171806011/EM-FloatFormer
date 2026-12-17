# Independent quotient construction and denominator audit

This validates the proposed beta/Minkowski route in the same fixed number
field as PROOF.md. It is an alternative code, not extra fields charged on
top of the offset code. All sample-dependent cosets are counted. The
operational assembly is written; the actual norm, cardinality, covering,
center and error statements checked in Lean are listed in VERIFICATION.md.

## 1. A suitable beta exists, including at complex places

Use the fixed covering radius rho>=1 of PROOF.md. For H>=r, round in the
actual mixed-embedding lattice the vector whose primary real coordinate
is16 rho H/r and whose other coordinates are3rho. A complex coordinate
has real part3rho and imaginary part0; we do not prescribe two incompatible
conjugates independently. This produces beta in O_K with

    15 rho H <= beta_0 r <=17 rho H,
    2rho <= |beta_j| <=4rho    (j!=0),                   (1)

where beta_0 is positive. The reverse triangle inequality is essential:
centering the nonprimary coordinates at0 would allow tiny denominators.
Thus beta is nonzero, and the norm product, with complex multiplicity2,
gives

    c_K H/r <= |Norm(beta)| <= C_K H/r.                  (2)

No unit theorem, Diophantine approximation sequence or unproved density
assumption is needed. The construction permits beta to change with r.

## 2. Quantize using the same lattice

For each x=z,F(s), round the vector (beta_0 x/H,0,...,0) to a(x) in O_K.
Define physical and auxiliary coordinates

    xq=H iota_0(a)/beta_0,
    xq_j=H iota_j(a)/beta_j  (j!=0).

By (1) and covering,

    |xq-x|<=rho H/beta_0<=r/15<=r/8,
    |xq_j|<=H/2.                                        (3)

The auxiliary values are bounded possibilities, not transmitted reals.
They are NOT conjugates of the external real scalar H. Only a/beta is
conjugated. Physical range [-1,4] and the auxiliary bounds define a finite
candidate set of numerators in the actual lattice.

## 3. Put the common denominator on one side only

Choose D>=1 with Dt in O_K for every t in Q. Store

    a_z mod beta O_K,           a_f mod D beta O_K,       (4)

together with the coarse tangent fields. The two quotient cardinalities
are |Norm(beta)| and D^d |Norm(beta)|. Each follows from the determinant
of multiplication on an integral basis; AField.principal_quotient_card
states it for the actual ring of integers and finite quotient. The total
fine alphabet is D^d |Norm(beta)|^2, NOT its square again and NOT
D^(2d)|Norm(beta)|^2. Fixed Smith normal form labels can represent the
cosets; this is global arithmetic, not extra sample storage.

For two candidate pairs consistent with (4), write

    a_z'-a_z=beta c,       a_f'-a_f=D beta e,
    gamma=c-(Dt)e in O_K.

Their projected physical difference is H iota_0(gamma). At every nonprimary
place, (3) applied to the two candidates implies |iota_j(c)|<=1 and
|D iota_j(e)|<=1. Therefore

    |iota_j(gamma)|<=1+|iota_j(t)|.

If the two answers differ, gamma is nonzero and its integer norm gives
separation at least H/P_Q, with P_Q defined in PROOF.md. Equal projected
answers can be merged. The algebra is exact for arbitrary coset pairs;
it does not presume that each pair occurs in one source cell.

## 4. Decode and count

Take H=16P_Q*(sigma+r+3sigma U). For the revealed t, form the finite list
of all quantized target values zq-t fq from bounded candidates satisfying
the two cosets, choose a=t, read once, select the nearest value to B_t,
and clip. The true quantized target differs from T_t by at most r/4.
Separation is greater than2E, so the same statewise guarded estimate and
Gaussian tail argument give MSE<=5r^2/16.

From (2),

    N <= C_K D^d P_Q^2 sigma^(1/2) U^2/r^2,
    b <= (7/8)log2(1/epsilon)+d log2 D+2 log2 P_Q
                                  +O_K(log log(1/epsilon)).           (5)

This gives the same fixed-family theorem and a better parameter cost than
the simple common-address offset construction. At K=Q, d=1, P_Q=1,
it recovers a single log2D denominator term, consistent with the earlier
rational-grid code. Equation (5) is an ACHIEVABLE cost, not a lower bound
on any growing-query problem. Poor constants or a growing denominator
for this representation cannot prove that all encoders require more bits.

No all-fields executable codec is included: this alternative uses the
actual general lattice and quotient theorems with a written protocol
assembly. The implemented end-to-end numerical check is the cubic offset
code in CUBIC.md. The two routes are independent alternatives for the same
leading rate, not two independent full Lean verifications of that rate.
