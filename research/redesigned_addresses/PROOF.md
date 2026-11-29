# Bounded quadratic addresses refute four-query coefficient one

## Status and change in intuition

This is a new encoder, not a refinement of the old anchor/two-residue cache.
It replaces both fine fields by quantized errors to algebraic addresses.
A fixed finite set of address projections can be separated without lying
in any common arithmetic progression. The sensor identifies the projected
address after the question arrives; the cache stores only its small offset.

For the exact original query set Q={0,1/2,1,sqrt(2)-1}, the construction below
has, on sigma=sqrt(r), epsilon=r^2,

    b_Q(epsilon) <= (7/8)log2(1/epsilon)+O(log log(1/epsilon)).  (1)

Together with the inherited unrestricted endpoint lower bound, this gives
matching coefficient 7/8 and REFUTES the four-query coefficient-1 conjecture.
The coefficient limit exists for this fixed four-query problem. No full
continuum rate, uniform growing-query-set bound, or universal lattice lower
bound is claimed. The operational proof is written; the actual checked
kernels and the remaining assembly steps are listed in VERIFICATION.md.

## 1. Unchanged experiment

L=ln 2, s,v in [0,L], z in [0,1], density exp(s+v). F(s)=s+exp(s),
T_t=z-tF(s). The exact-state encoder finishes its finite message before the
question and fresh standard Gaussian Z are revealed. The decoder chooses
one a in [0,1], observes Y=v-a s+sigma Z, then outputs an estimate.
Risk is max over t in Q of E[(estimate-T_t)^2], not E[max_t error^2].
No state-dependent real weight or metadata is free.

We use a=t for every message. There is no observation-dependent action
change, second observation, or state-dependent choice within a message.
All estimates below hold conditionally on every source state on the
bounded-noise event; thus they imply the required continuous-source risk.

Inherit only the coarse tangent fields, NOT the old fine residues:

    h=sqrt(sigma)/2, j=floor(s/h), s0=jh, c=1+exp(s0),
    W=z-cv, Wq=-3L+sigma*(floor((W+3L)/sigma)+1/2).

The inherited tangent remainder gives, with a=t,

    B_t=Wq+cY+t*(c s0-F(s0))=T_t+e_t+c sigma Z,
    |e_t|<=sigma, 2<=c<=3.                               (2)

The two coarse fields have at most C sigma^(-3/2) possibilities.
Set U=sqrt(2 ln(128/r^2)), Delta=r/8. Assume r<=sigma<=1 and the
small-r condition B=1/(8192 sigma U)>=2. The critical path satisfies these
for all sufficiently small r. For larger r one may use direct target
storage; the asymptotic conclusion is unchanged.

## 2. Explicit finite algebraic addresses cover the continuous interval

Use the integer recurrence

    (p,q,eta)=(3,2,1),
    (p,q,eta) <- (p+2q,p+q,-eta).

It preserves p^2-2q^2=eta in {+1,-1}, p,q>0, p<=2q, and q_next<=3q.
Choose the largest q in this sequence with q<=B. The sequence is strictly
increasing and unbounded, so this is a well-defined finite choice, and

    B/3 < q <= B,
    |sqrt(2)-p/q|<=1/q^2.                                (3)

The approximation follows by factoring p^2-2q^2; it is not a numerical
continued-fraction guess. All p,q,eta are global protocol constants.

For ANY x in [0,3], including boundaries, let

    j_x=floor(qx), n_x=(eta*p*j_x) mod q in {0,...,q-1},
    m_x=(j_x-p*n_x)/q in Z,
    A(x)=m_x+n_x sqrt(2).

The division is exact because eta*p^2=1 mod q. Moreover

    x-A(x) = (x-j_x/q)+n_x*(p/q-sqrt(2)),
    |x-A(x)| <= 2/q.                                     (4)

Thus A(x) belongs to the finite state-independent set

    S_q={m+n sqrt(2): m,n in Z, 0<=n<q, -2q<=m<=4,
                          -1<=m+n sqrt(2)<=4}.

Indeed 2/q<=1, so -1<=A(x)<=4; using n<q and sqrt(2)<2 also gives
-2q<=m<=4. This is a CONTINUOUS covering statement, not a replacement
of the source by finitely many states. The finite set has roughly q
well-spaced real addresses, not all points of the infinite dense module.

## 3. Encode just two small offsets

Use (4) at x=z and x=F(s), both in [0,3]. Write their addresses as
alpha=m+n sqrt(2) and beta=a+b sqrt(2). Transmit only

    k_z=floor((z-alpha)/Delta),
    k_f=floor((F(s)-beta)/Delta),

besides the coarse fields in (2). Do NOT transmit m,n,a,b or either
address. Each offset lies in [-2/q,2/q], so each fine field has at most

    2 ceil(2/(q Delta))+3 <= C/(qr)                       (5)

values, where qr<=1 on the stated parameter range. Signed floor is used.
The maps are Borel: floors, integer remainders and finitely many branches.
The decoder knows delta_t=Delta*(k_z-t k_f). The true quantized target is

    Tq_t=delta_t+alpha-t beta,
    |Tq_t-T_t|<=Delta*(1+t)<=r/4.                         (6)

The new cache does not assert recovery of the old two residues. The old
core-retention converse therefore is not applicable. In fact (1) and that
converse preclude such recoverability for all sufficiently small r.

## 4. Four different projections stay separated

Let v(A,B)=A+B sqrt(2), v*(A,B)=A-B sqrt(2). For integer A,B,

    v(A,B)v*(A,B)=A^2-2B^2 in Z.                          (7)

For a nonzero v, the norm is a nonzero integer (irrationality of sqrt(2)),
so |v|>=1/|v*|. This is the source of a separation bound for the FINITE
bounded address set, even though the unrestricted module is dense.

For the four questions, 2(alpha-t beta) has integer coefficients:

| t | A | B |
|---|---|---|
| 0 | 2m | 2n |
| 1/2 | 2m-a | 2n-b |
| 1 | 2(m-a) | 2(n-b) |
| sqrt(2)-1 | 2(m+a-2b) | 2(n-a+b) |

From 0<=n,b<q, -2q<=a<=4, q>=2, every such B satisfies |B|<=8q.
Also |alpha-t beta|<=8 since |alpha|,|beta|<=4 and t in [0,1]. Thus all
true projected addresses lie in the SAME finite decoder superset

    P_q={v(A,B)/2: A,B in Z, |B|<=8q, |v(A,B)|<=16}.      (8)

This is finite: |A|<=16+16q. For each element |v*|<=16+32q<=40q.
For two DIFFERENT elements P,P', their doubled difference is a nonzero
algebraic integer with conjugate magnitude <=80q. Equation (7) proves

    |P-P'| >= 1/(160q).                                  (9)

Equal projections of different state addresses are harmless: they give
the same quantized answer for that query. The question selects a linear
projection of the underlying integer pair, not a second sensor reading.
The proof does not require independence of two address choices or that
all address pairs actually occur in a complete source-message cell.

## 5. One-read decoding, finite search, and risk

Given the complete message and t, choose a=t, read Y once, and compute
B_t and delta_t. In the conceptual decoder choose the nearest element
of delta_t+P_q to B_t, breaking ties by an integer lexicographic order.
Finally clip the estimate to [-F(L),1], an interval of length less than 4.
On |Z|<=U, (2),(6) give

    |B_t-Tq_t| <= E=sigma+3 sigma U+r/4.

Since r<=sigma, U>=1, q<=1/(8192 sigma U), (9) is more than 2E.
The true projected address is therefore the unique nearest answer, giving
absolute error <=r/4. The Gaussian tail bound is

    P(|Z|>U)<=2 exp(-U^2/2)=r^2/64.

Clipping bounds all squared errors by 16, including bad noise. Hence for
EVERY source state and each question,

    E[error^2 | state] <= r^2/16+16*r^2/64=5r^2/16.       (10)

The source remains continuous with its original density and support.

### The executable decoder does not enumerate a giant address table

Put y=B_t-delta_t. If the true projected address is (A+B sqrt(2))/2,
set k=qA+pB. Equations (3),(8) and 2qE<=1 imply

    |2qy-k| <= 2qE+|B|*q*|sqrt(2)-p/q| <=9.

Consequently k lies within 10 of round(2qy). For each of these 21 integers,
compute B0=(eta*p*k) mod q and enumerate B=B0+ell*q, ell=-8,...,8.
All |B|<=8q are covered, and A=(k-pB)/q is an exact integer. Keep candidates
with |(A+B sqrt(2))/2|<=8 and return the nearest, or a clipped fallback if
none remain. At most 357 candidates are examined, independent of q.
On the good event the true candidate is included and uniqueness follows
from (9). Off that event only the clipping bound is needed. Integer word
length and exact arithmetic grow with precision; no constant-bit or neural
readout implementation is claimed. No sample-dependent parameters are
hidden in the global arithmetic operator.

## 6. Count every sample-dependent field

Combining the coarse count, (3), and (5),

    N <= C sigma^(-3/2)/(q^2 r^2)
      <= C sigma^(1/2) U^2/r^2.                          (11)

Taking log2 and rounding once to a fixed-length message adds O(1).
At sigma=sqrt(r), (11) is (1). The inherited 7/8 endpoint converse
applies to all encoders and hence to this four-question problem, giving

    (7/8)log2(1/epsilon)-O(1) <= b_Q(epsilon)
      <= (7/8)log2(1/epsilon)+O(log log(1/epsilon)).       (12)

The additive log-log term is not matched. The numerical fixed-bit counts
use very loose constants; at r=2^-40 the explicit upper count exceeds
direct target storage. This is an asymptotic strict improvement, not a
claim of a practical gain at every tested precision.

## 7. Why the lattice probe did not justify a lower bound

The preceding finite geometry probe tried a sqrt(2)-aligned scaling,
a rotation, and precision-dependent shears/rotations with unequal periods.
At finer tested scales each had small nonzero projections among bounded,
strictly source-feasible aliases. That prevents certifying the simple
coarse-estimate nearest-period guard on those samples. It does not prove
risk failure for all decoders, let alone for the matrix/period family.
No such negative theorem is used in (1). The nonuniform address code above is a
separate positive construction and is the reason to stop that probe.

## 8. Boundaries and next question

The old-cache repair lower bounds remain true. They were deliberately
restricted to retaining information that this new cache does not retain.
The new result changes the unrestricted FOUR-query problem from [7/8,1]
to coefficient 7/8, but leaves the FULL CONTINUUM problem in [7/8,1].
Nothing here proves a uniform bound when query denominators, field degree,
or conjugate coefficients grow with precision. A finite subset of a fixed
quadratic field suggests an extension, but that is not needed for the
four-query theorem and is not advertised as a checked general theorem.
