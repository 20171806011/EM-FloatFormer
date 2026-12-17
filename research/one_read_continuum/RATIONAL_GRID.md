# Stage 1A: rational late-query grids reach the 7/8 coefficient

Parent: c1cac030e44977b923accfd86cb7fd83c2b573c2. The A2 source, one-read
protocol, exact-state encoder and joint lower bound are inherited without
reproving them. This is a written theorem with the Lean kernels listed in
VERIFICATION.md; it is not a theorem for all real queries.

## New knowledge, excluded explanation, next fork

New: every fixed rational grid containing 0 and 1 has optimal coefficient
7/8 at delta=1, r=sqrt(epsilon), sigma=sqrt(r). The construction also gives
an explicit bound uniform in the positive integer denominator Q.
Excluded: endpoints or a fixed rational grid can establish a stronger
unrestricted lower coefficient than 7/8. Nonlinear reading really improves
on the affine-reader coefficient 1, even with one observation.
Next: find a denominator-independent continuous-query construction, or
an obstruction that genuinely uses a growing or arithmetically different
query family. A rounded continuous query is not covered for free.

## 1. Experiment and finite bound

Let L=log 2, s=log(1+x), v=log(1+y), x,y,z independent U[0,1], density
exp(s+v) in [1,4] on [0,L]^2 x [0,1]. The encoder knows the exact state
and public (r,sigma,Q), not the late question or future independent noise.
One fixed-length message serves every t in G_Q={p/Q:0<=p<=Q}, Q a positive
integer. The receiver selects a in [0,1], reads Y=v-a s+sigma Z once,
and estimates z-t F(s), F(s)=s+exp(s). Risk is max_{t in G_Q} E error^2,
not an expectation of a maximum. All maps may be measurable; independent
coding seeds are allowed. There is no positive action-gap assumption.

For 0<r<=sigma<=1 and sufficiently small r, with an absolute constant C,

    2log2(1/r)+(1/2)log2(sigma)-C <= b_grid
      <= min{2log2(1/r)+C,
             2log2(1/r)+(1/2)log2(sigma)+log2(Q)
                    +log2(log(128/r^2))+C}.                 (G1)

The lower bound uses just the two endpoints and the inherited joint bound.
The upper bound below is uniform in Q, including Q=Q(r). For fixed Q,
or more generally log Q=o(log(1/r)), sigma=sqrt(r) gives a genuine limit
b_grid/log2(1/epsilon)=7/8. If Q=epsilon^(-gamma+o(1)), only
limsup<=min(1,7/8+gamma) is established, with liminf>=7/8. No matching
claim is made for a growing grid when these differ.

## 2. The actual code

Use the inherited tangent code at deterministic accuracy sigma:
anchor h=min(L,sqrt(sigma/4)), s0=h floor(s/h), c=1+exp(s0) in [2,3],
and a sigma-step midpoint quantization Wq of W=z-c v. The pair (s0,Wq)
has at most C sigma^(-3/2) values. On question t choose a=t and form

    B_t=Wq+cY_t+t[c s0-F(s0)]=T_t+e_t+c sigma Z,
    |e_t|<=sigma.

This is an auxiliary coarse estimate inside the receiver, not another
reading or a message sent after t. The exact state encoder need not know Z.

Set Delta=r/4 and integers j_z=floor(z/Delta), j_u=floor(F(s)/Delta).
Let A=sqrt(2 log(128/r^2)) and choose the smallest positive integer K with

    H=K Delta >= 4(sigma+r)+12 sigma A.                      (G2)

In addition to the tangent cache store

    j_z mod K,               j_u mod (Q K).                 (G3)

There are at most Q K^2 pairs, not Q^2 K^2. Residues are the nonnegative
integer residues, with fixed floor and tie conventions. For t=p/Q compute
R=(Q(j_z mod K)-p(j_u mod QK)) mod QK. Integer Euclidean division gives

    Q j_z-p j_u = R+(QK)n, n in Z.

Consequently the quantized target
Tq_t=Delta(j_z-(p/Q)j_u) belongs to the known lattice

    (Delta/Q)R+H Z.                                         (G4)

Its spacing is H, not H/Q. Choose the point of (G4) closest to B_t and
clip it to [-F(L),1]. This is a measurable map; ties can choose the lower
point. Endpoints p=0,Q satisfy the same arithmetic, even though R may then
have extra structure. Nothing divides by p or Q-p.

The integer identity and real lattice identity are checked in Grid.lean.
Using two residues modulo QK would unnecessarily spend another log2 Q.

## 3. Risk and boundaries

Floor errors are in [0,Delta), including negative values if this code is
used on other signed coordinates; no unsigned rounding assumption is
needed. Since 0<=t<=1, |Tq_t-T_t|<=2 Delta=r/2. On |Z|<=A,

    |B_t-Tq_t|<=sigma+3 sigma A+r/2 < H/2

by (G2). Hence the true lattice point is uniquely nearest. Clipping to a
fixed interval containing every target cannot increase its error. The
interval has length L+3<4. On the complement, squared error is at most 16.
The standard Gaussian tail bound gives P(|Z|>A)<=2 exp(-A^2/2)=r^2/64.
Thus each query has risk at most r^2/4+16r^2/64=r^2/2<r^2. This bound
is uniform over the source and all p, so a grid size growing with precision
does **not** require a union bound over questions under the stated risk.

The noiseless tangent error and c bound come from the already checked
parent construction. New Lean kernels check target quantization, the strict
noise guard, nearest-candidate implication and risk-budget algebra. Gaussian
tail application, explicit finite quantizer counts and full operational
assembly remain written steps.

From minimality of K, (G2), r<=sigma and A>=1, K<=C(sigma/r)A.
Multiplying C sigma^(-3/2) by QK^2 gives
C Q sqrt(sigma) r^(-2) log(128/r^2), proving (G1), including integer
bit rounding. Direct two-target coding supplies the other upper bound.

## 4. Why this does not solve the continuum

Simply replace a real t by its closest grid point: the target change can
be as large as F(L)|t-p/Q|, so a uniform O(r) argument needs Q of order
1/r. Inserting that Q into (G1) loses the saving. Even if one subtracts an
anchor-dependent known target first, its remaining variation and extra
anchor information must be counted; a fixed-grid theorem alone does not
bound this overhead. A pointwise reconstruction failure also cannot by
itself prove an A2 average-risk lower bound. Later stages examine actual
encoding structure rather than infer a continuous theorem from the grid.
