# A small-base address code for the fixed Liouville query

## Result, model and status

Let alpha=sum_{k>=1}10^(-k!), and Q={0,1/2,1,alpha}. In the ORIGINAL model,

    lim_{epsilon->0} b_Q(epsilon)/log2(1/epsilon)=7/8.

This is a written operational theorem with actually executed Lean kernels.
It is not an end-to-end formal coding theorem. The lower bound is inherited
from the endpoint Fourier result; it is not re-proved or upgraded here.
The new arithmetic uses actual Mathlib infinite sums, not a new axiom or
an assumed Mahler exponent. No precision subsequence is substituted for
an all-scale statement. No uniform-in-truncation remainder is claimed.

The source is s,v in[0,L],z in[0,1],L=ln2, density exp(s+v),
F(s)=s+exp(s),T_t=z-tF(s). The encoder knows the exact state, caches BEFORE
the query, and receives no later information. The decoder chooses one
common action for the WHOLE message cell and query. Here a=t, and its only
read is Y=v-ts+sigma Z, with a fresh independent standard Gaussian.
Risk is max_{t in Q} E[(answer-T_t)^2]<=r^2=epsilon, sigma=sqrt(r).
All sample-dependent labels are counted; there are no sample-dependent
weights or an extra observation hidden in the construction.

## 1. The near-rational and transition regions really differ

Write alpha=p_j/q_j+beta_j with

    q_j=10^(j!),  p_j/q_j=sum_{k=1}^j 10^(-k!),
    q_j^(-(j+1)) <= beta_j < 2 q_j^(-(j+1)).              (1)

These are bounds for the ACTUAL infinite series. Mathlib's stronger tail
bound has factor10/9 instead of2. Mathlib indexes from0, so our definition
subtracts the extra1/10 and proves equality with the sum starting at1.

If a design treats a rational-projection collision as an answer cluster,
its true-alpha spread can be beta_j times the remaining F-span, which may
be h=sqrt(sigma)/2. Put u=r^(1/4), so h=u/2,r=u^4,sigma=u^2. Then:

- beta_j<=2u^3 implies beta_j*h<=r: this particular spread can be merged;
- 2u^3<beta_j<2u implies r<beta_j*h<sigma: a genuine dangerous annulus;
- beta_j>=2u implies beta_j*h>=sigma: even the noise-scale comparison changes.

Ignoring constants, the middle region is beta_j^4<r<beta_j^(4/3).
The exact diagnostic inequalities above, rather than endpoints guessed from
plots, are checked in Lean and with rational tail intervals. A pair exposing
this annulus is not an arbitrary-encoder risk lower bound. It only shows
why dropping a true tail or merging all rational aliases is insufficient.
The succeeding code does neither: it uses beta_j EXACTLY as an address base.

## 2. Fix a truncation once; let the address length grow with precision

Fix ANY integer j>=2, independently of r, and abbreviate

    q=q_j, p=p_j, beta=beta_j,
    D=2q, N=q^j/100=10^(j*j!-2).                         (2)

N is an integer. From(1),

    0<beta<1/2,       D N beta <1/25,
    C beta/(1-beta)<1/4,     C=3 D(N-1).                (3)

The last inequality follows even with C replaced by3DN: 3DN beta<3/25
and1-beta>1/2, so the ratio is below6/25<1/4. Bounds(1)--(3), including the
integer alphabet identity, are checked for all j in the Lean files.

The true question has the EXACT form alpha=p/q+beta. Clearing D makes
all four query multipliers have the form

    t=c/D+e beta,
    (c,e)=(0,0),(q,0),(2q,0),(2p,1),  |c|<=D, e in{0,1}.

This is an algebraic identity, not a rational approximation of the answer.
No demand such as beta_j*h<=r is needed by this code.

## 3. Bounded integer digits have a uniform gap at every length

For any finite integer coefficient vector (c_0,...,c_m) with |c_i|<=C,
let ell be its first nonzero index. If the polynomial is nonzero, then

    |sum_i c_i beta^i|
      >= beta^ell [1-C beta/(1-beta)]
      >= (1/2) beta^m.                                  (4)

The absolute leading digit is at least1 and dominates the geometric tail.
Our kernel lemma proves the slightly weaker beta^(m+1)/2, which is used
consistently below. It holds for EVERY vector length, and does not assume
transcendence, a fixed degree, or a lower bound for arbitrary-height
polynomials. Future rational approximants can have coefficients far outside
this fixed alphabet; their existence does not invalidate(4).

Set the inherited coarse and noise scales

    h=sqrt(sigma)/2, Delta=r/32,
    U=sqrt(2 ln(128/r^2)), H=16*(sigma+r+3sigma U), B=16h,
    S=h/(4N).

For all sufficiently small r choose

    m=floor(log(S/(64qH))/log(1/beta))-1 >=1.             (5)

Since beta<1, (5) implies S beta^(m+1)/(4q)>=16H. The scalar pattern is

    G={S sum_{i=0}^{m-1} a_i beta^i : 0<=a_i<N}.

It lies in[0,h/2]. Its N^m words are distinct by(4). For two pattern pairs,
D times their true-t projection difference, divided by S, has integer
coefficients of magnitude at most3D(N-1) and degree at most m. The formula
is D(A-A')-c(B-B')-e D X(B-B'). This exact shift and coefficient bound,
and their connection to(4), are checked in ZProjection.lean.

Consequently every projected pair either agrees EXACTLY, or differs by
at least S beta^(m+1)/(2D)>=16H. Round G to the Delta-grid, producing an
integer set A. Rounding is injective. A rounded projected target differs
from its unrounded value by at most Delta. Equal original targets become
clusters of diameter at most2Delta, while different clusters stay separated
by at least16H-2Delta. There is no need to identify the individual source
address within an answer cluster.

## 4. Counted finite translations cover the continuous source

Reuse the coarse anchor s0=h floor(s/h) and sigma-step midpoint code for
W=z-cv,c=1+exp(s0). Their combined count is O(1/(h sigma)). They yield from
one action a=t the coarse estimate

    B_t=Wq+cY+t(c s0-F(s0)),
    |B_t-T_t|<=sigma+3sigma |Z|.

Write u0=F(s0), then0<=F(s)-u0<=3h. Divide z into B=16h blocks, sending
only the block index modulo3. Round LOCAL z and F coordinates to Delta.
The integer source rectangle has side lengths O(h/Delta). With P=A x A,
use all translations x-a of source grid points by pattern points. Every
source point is covered by exactly |P|=N^(2m) eligible translations; the
translation rectangle has O((h/Delta)^2) elements. There is NO wraparound.

The inherited, executed finite greedy-cover theorem therefore supplies
at most

    C (h/r)^2 N^(-2m) log(1/r)                           (6)

translations. Fix a lexicographic tie order globally. The encoder sends
coarse anchor/W label, block colour and the FIRST covering translate's
index. The table is fixed for the protocol and carries no sample data.
All indices in(6) are paid for. Floors and finite first-choice selection
give a Borel encoder on the continuous source, with a statewise rounding
error; no continuous source is replaced by a discrete risk problem.

The received complete message gives the same a=t for every state in its
cell. A decoder can enumerate candidates and pick the nearest true-t
projection to B_t. Same-colour remote blocks differ in target by at least
2B-3h-2Delta=29h-2Delta>16H, so they introduce no hidden aliases. On the
noise guard |Z|<=U, the selected rounded answer is in the true cluster and
has error at most3Delta. Clip to[-F(L),1], whose diameter is below4.

The Gaussian tail bound gives Pr(|Z|>U)<=r^2/64. Hence statewise, for EACH
query separately,

    E[error^2 | source]<=9(r/32)^2+16*r^2/64
                       =265r^2/1024<r^2.                (7)

No query union bound and no second read is used. The complete measurable
probability assembly remains written; the finite covering, rounding,
separation and risk algebra are checked as listed in VERIFICATION.md.

## 5. A compact nonlinear reader, without enumerating the huge pattern

Enumeration is not necessary for the reader. Let v_z,v_u be the received
translate, and first select the nearest allowed block of the known colour
using B_t-Delta(v_z-t v_u)+t u0. The unrounded pattern projection has magnitude
at most h/2, so the3B block spacing identifies the true block on the guard.
Subtract its known offset and multiply by D/S. The result is

    sum_{i=0}^m c_i beta^i + eta_0.

The tail after each current digit has magnitude below1/4 by(3). The guard
and(5) give, for every i<=m,

    |eta_0|/beta^i <= D E/(S beta^m) <= beta E/(32H)<1/4,
    E=sigma+3sigma U+2Delta.

Recover c_0 by rounding to the nearest integer, subtract it, divide by
beta, and repeat m+1 times. Each integer is exact on the guard. Output the
reconstructed UNROUNDED projection plus its offset, then clip. Its error
is at most2Delta; the looser risk bound(7) still applies. This uses only
(message,t,Y). The integer-rounding and residual identities were run in
Lean; the full loop and its noise induction are written and tested.

This is O(m) exact-real digit steps, not a binary runtime/precision theorem.
The optimal global cover table may still be enormous. A cheap reader does
not make a huge encoder table or precision-dependent arithmetic free in a
real implementation. The original model charges sample cache bits only.

## 6. All-scale rate and the order of quantifiers

For fixed j define gamma_j=log N/log(1/beta). From(5),

    |A|=N^m >= c_j (h/H)^gamma_j.

Combining(6) with the coarse count gives

    limsup_{epsilon->0} b_Q(epsilon)/log2(1/epsilon)
      <=9/8-gamma_j/4.                                  (8)

The floor in m costs a FIXED multiplicative factor N^2, not a changing
subsequence. Each fixed j works for EVERY r below its own threshold.
From q>=100, N=q^j/100>=q^(j-1), and beta>=q^(-(j+1)),

    gamma_j >= (j-1)/(j+1),
    limsup b_Q/log2(1/epsilon) <=7/8+1/(2(j+1)).          (9)

The actual series/alphabet dimension inequality is checked in YParameters,
and the rate/squeeze algebra in ZProjection. First take the all-scale
limsup for EACH fixed j. Only then let j tend to infinity in(9). This
proves the upper coefficient7/8; the inherited endpoint converse matches it.
There is no assumed uniform threshold in j, no unverified schedule j(r),
and no O(log log) remainder asserted at the limiting coefficient.

An explicit early witness is j=3:

    p/q=110001/1000000, N=10^16,
    10^-24<=beta<2*10^-24,
    gamma>=16/24=2/3, so the coefficient is at most23/24<1.

These concrete actual-series constants and the dimension/rate inequality
were run in Lean. The numerical fixture does not infer this rate: it uses
the full translation rectangle so that the reader can be exercised without
materializing an astronomical optimal greedy cover.

## 7. What this does and does not explain

The failed requirement was an arbitrary-height, fixed-degree Mahler gap.
The successful alternative fixes a large but finite digit alphabet and
lets the polynomial LENGTH grow. Its elementary dominance bound is uniform
in that length. Extremely close rational relations supply the small base;
they are not automatically fatal to storage savings.

Thus both e-2 and this explicit Liouville query have coefficient7/8, for
different arithmetic reasons. This does not prove the conjecture for every
fixed finite real set, nor for an entire continuous query interval. A fixed
finite-query code can have constants or geometry that are not uniform over
a growing family. NEXT_TASK.md isolates that uniformity issue without
claiming a universal lower bound from a failed guard or a finite pair.
