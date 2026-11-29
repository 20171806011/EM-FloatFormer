# Stage 2B: three real queries share periods; a fourth can break that rule

## New knowledge, excluded explanation, next fork

New: for every fixed tau in (0,1), including irrational tau, the exact
query set {0,tau,1} has optimal critical coefficient 7/8. Two suitably
scaled coordinates suffice, with no rational approximation of tau.
Excluded: adding one irrational question to the endpoints necessarily
raises the rate. Rational versus irrational query labels alone are the
wrong distinction.
Next: {0,1/2,1,sqrt(2)-1} defeats the exact common-period rule below. Does
it force a higher rate for unrestricted encoders? That remains a conjecture,
not a consequence of the lattice obstruction.

## 1. Construct a code for {0,tau,1}

Use the original delta=1 source/protocol, 0<r<=sigma<=1. The inherited
coarse tangent cache supplies B_t=T_t+e_t+c sigma Z, |e_t|<=sigma,c<=3,
for every real t. Instead of quantizing z and F(s), set

    A=(1-tau)z, B=tau(z-F(s)).

Then T_0=A/(1-tau), T_1=B/tau and T_tau=A+B. All three identities are
exact; no approximation of tau or observation change is used.
Let U=sqrt(2 log(128/r^2)) and fix the common real period

    H=4(sigma+r)+12sigma U.

Choose positive integers

    K_A=ceil(4H/((1-tau)r)), K_B=ceil(4H/(tau r)),
    Delta_A=H/K_A, Delta_B=H/K_B.

Quantize A,B by j_A=floor(A/Delta_A), j_B=floor(B/Delta_B), and cache
j_A mod K_A and j_B mod K_B, besides the coarse tangent cache. B can
be negative: Euclidean floor and nonnegative integer residues are used.
The *fine steps differ*, but both alias periods equal H exactly. This
avoids requiring tau to be rational or equal fine steps to be commensurate.
Writing the known residue representatives as Aq0,Bq0, the true quantized
coordinates belong to Aq0+H Z and Bq0+H Z. Thus the target candidates are

    t=0:   Aq0/(1-tau)+(H/(1-tau)) Z,
    t=1:   Bq0/tau+(H/tau) Z,
    t=tau: Aq0+Bq0+H Z.

Both endpoint spacings are at least H. The quantization errors satisfy
|Aq-A|<=(1-tau)r/4 and |Bq-B|<=tau r/4; after the indicated divisions
or sum every target error is <=r/4. Therefore the same bounded-noise guard
and clipping argument as the rational grid recovers the correct lattice
point and has risk <r^2. There is still exactly one observation, action a=t.

The count is bounded by

    C sigma^(-3/2) K_A K_B
      <= C sqrt(sigma) r^(-2) log(128/r^2)/(tau(1-tau)).

Consequently

    b_three <=2log2(1/r)+(1/2)log2(sigma)
               +log2(1/(tau(1-tau)))+log2(log(128/r^2))+C.   (Q1)

The endpoint lower bound is inherited. At sigma=sqrt(r) and **fixed**
0<tau<1, (Q1) gives matching coefficient 7/8. The displayed tau-dependent
bound is explicit; it is not uniform O(1) as tau approaches 0 or 1.
At tau=0 or 1 use the already established two-endpoint code instead.
A fixed triple t0<t1<t2 admits the same upper construction by writing
T_t1 as a convex combination of T_t0,T_t2, with constants depending on
the fixed triple; the matching lower statement here is asserted for the
endpoint-containing triples covered by the inherited converse.

QueryArithmetic.lean checks the exact target identities, common/scaled
period algebra, all three quantization bounds and spacing bounds. Finite
quantizer assembly, counts, clipping and Gaussian tail remain written.
The seeded implementation tests signed quantization and the irrational
example using floating arithmetic; it does not prove irrationality or
optimality. Irrationality of sqrt(2)-1 is separately kernel-checked.

## 2. A precise fourth-query obstruction for this construction

Take the above three-query code with tau=1/2: A=z/2, B=(z-F(s))/2.
Its two coordinate aliases shift by H independently. At a fourth query u,

    T_u=2(1-u)A+2u B,
    alias shifts = 2H[(1-u)n+u m], n,m in Z.              (Q2)

If all such shifts lay in some nonzero-spaced lattice d Z, then taking
(n,m)=(1,0),(0,1) would give integers k,l with
2H(1-u)=dk and 2Hu=dl. Adding yields 2H=d(k+l)!=0, hence

    u=l/(k+l),

a rational number. Therefore for irrational u there is **no** positive
common lattice spacing. This exact algebraic obstruction, including the
explicit u=sqrt(2)-1 in (0,1), is kernel-checked. The infinite additive group
in (Q2) is in fact dense (the elementary irrational-rotation/pigeonhole
argument); density itself is not formalized here or needed for the checked
no-period claim.

This rules out extending this particular code by asserting that every real
linear combination retains a common separated coset. An unrestricted
nearest-point rule on the infinite dense candidate group need not even
have a nearest point. However the original compact source contains only
bounded alias indices; an alternative decoder can use that bounded
geometry and the other cache information. Thus the algebraic obstruction
is **not** a positive-mass error lower bound for the actual cache, and
certainly not a lower bound for all encoders. Do not discard those
qualifications when using this stage.

The stronger obstruction in BOUNDED_PIECES.md does apply to the actual
full-continuum average-risk experiment, but only within its stated reader
class. Together the two results identify different hurdles: the code
arithmetic must survive the question family, and the reader must have
enough observation-dependent complexity.
