# First checkpoint: a real cubic field with a complex conjugate pair

Let alpha=cuberoot(2), Q={0,1/2,1,alpha-1}. This is an explicit independent
instance of PROOF.md; the order Z[alpha] suffices. No unit search or claim
about an arbitrary dense infinite module is used.

Set H=65536 sigma U and assume H<=1/3. For x in [0,3], round to nearest
integers (ties upward)

    a ~ x/(3H), b ~ x/(3alpha H), c ~ x/(3alpha^2 H),
    A(x)=H*(a+b alpha+c alpha^2).

All three ideal coordinates contribute x/3 physically. At the complex
embedding alpha -> alpha*(-1+i sqrt(3))/2 they cancel. Each rounding error
is at most1/2; 1<alpha<2 and alpha^2<2 imply

    |x-A(x)|<3H,
    |a+b alpha'+c alpha'^2|<3.                           (1)

The cache transmits only the same coarse fields and two Delta=r/8 signed
floor offsets. The addresses themselves are absent. On H<=1/3, physical
addresses are in [-1,4]. For every query, twice the projected address has
the form a+b alpha+c alpha^2 with integer coefficients and complex modulus
at most24. For alpha-1 the modulus bound uses |alpha'-1|<=alpha+1<3;
for the other three queries it is smaller. All true projections belong to

    P={H*(a+b alpha+c alpha^2)/2 : a,b,c in Z,
           |H*(a+b alpha+c alpha^2)/2|<=8,
           |a+b alpha'+c alpha'^2|^2<=576}.              (2)

The exact norm identity, checked in Lean, is

    (a+b alpha+c alpha^2)
      *[(a-(b alpha+c alpha^2)/2)^2
          +(3/4)*(b alpha-c alpha^2)^2]
       =a^3+2b^3+4c^3-6abc in Z.                        (3)

For nonzero physical value the internal squared modulus is positive, so
the integer on the right is nonzero. For two candidates in (2), their
internal difference has squared modulus<=2304. Consequently their physical
separation is at least H/4608. The chosen H gives H/4608>2E, where
E=sigma+3 sigma U+r/4, r<=sigma and U>=1. The same nearest-answer/clipping
argument proves statewise MSE<=5r^2/16. Two fine alphabets each have at most
2 ceil(3H/Delta)+3 values, giving coefficient7/8.

## Actual finite decoder, not an oracle given the encoded addresses

The executable receives ONLY (anchor,W-bin,offset-z-bin,offset-F-bin), t,Y.
Set y=2(B_t-delta_t)/H. If the true integer triple is (a,b,c), its real
value differs from y by at most 2E/H<1. Write its complex value u+i v,
with modulus<=24. The exact inverse embedding equations are

    a=(value+2u)/3,
    b=(value-u+sqrt(3)*v)/(3alpha),
    c=(value-u-sqrt(3)*v)/(3alpha^2).

Hence |a-y/3|<(1+48)/3<17 and
|b-y/(3alpha)|<(1+48)/(3alpha)<17, by Cauchy-Schwarz on -u+sqrt(3)v.
Searching integers a,b within18 of the corresponding rounded centers
therefore includes the true pair. For each pair set

    c=round((y-a-b alpha)/alpha^2).

Because 2E/H<1/2 and alpha^2>1, the true c is the uniquely nearest integer
for the true pair. Filter by (2), choose the nearest physical projection,
and clip; a fixed clipped fallback handles an empty scan off the good
noise event. The scan tests at most37^2=1369 pairs, independent of r.
The integer bit lengths and required real precision grow; this is not a
constant-bit arithmetic, neural-network, or fixed floating-point claim.

## Observed entry-point test

Run `python3 research/algebraic_query_fields/check_cubic.py`. It encodes
continuous-source states first, supplies each late query, performs exactly
one original sensor read with the selected action t, and calls the decoder
without state or address access. It uses 200-digit Decimal arithmetic,
seed2026112913, r=2^-48,2^-80,2^-120,2^-256. Each precision has24 random
source states,8 support corners and6 anchor-boundary states; each query
is tested with noise -U,0,U and a Gaussian draw:152 states,2432 outputs.
All guarded assertions passed. The largest observed error/r is below0.124.

This is finite numerical evidence, not a proof of universal risk or exact
algebraic comparisons. Boundary covering, norm separation, finite search,
and tail risk are established by the written argument and the explicitly
listed Lean kernels. The conservative fixed-bit counts exceed direct
storage at some tested precisions; no practical finite-precision advantage
is inferred from the asymptotic theorem.
