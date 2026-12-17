# M3 moving triple: robustness has a curvature scale

**Result.** Fix endpoints 0,1 and a known middle query
theta uniformly comparable to sigma. The three-query
11/12 exponent survives a small uniform C² perturbation
of s+exp(s), even with a locally curved patch instead
of global convexity. It is not uniform as curvature
vanishes with precision. For the explicit family
F_r(s)=s+lambda_r exp(s), lambda_r=sigma^alpha, the
optimal leading coefficient is
$$
 \boxed{\max\{7/8,(11-\alpha)/12\}},\qquad \alpha\ge0.
$$
At and below curvature scale sqrt(sigma) the exponent
is the affine plateau 7/8. Both bounds concern this
three-query family only, with one read per revealed
query; no general growing-grid claim.

## Exact scope and finite estimates

Keep the [moving-triple model at 445ce660](https://github.com/20171806011/EM-FloatFormer/tree/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple).
Source (s,v,z) has density bounded by M0 on
[0,log 2]^2 × [0,1]. Let r=sigma², epsilon=r² and
B=sigma sqrt(8 log(1/r)). The encoder knows the candidate
set {0,theta,1} before caching but not the actual late
query. Assume theta/sigma stays between two fixed
positive constants. Each reader observes exactly one
v-a(m,t)s+sigma G with a in [0,1] and fresh standard
normal noise. Every query's expected squared loss for
z-t F_r(s) must be <=r². The converse allows arbitrary
measurable encoders/actions/decoders and independent
protocol seeds, as in the original moving triple.

The varying C² target has derivative between fixed
m>0 and M, and |F_r''|<=C0 lambda_r everywhere on its
source interval, with 0<=lambda_r<=1. A known constant
F_r(0) can be subtracted and reinserted for free; take
normalized F_r(0)=0 to keep target clipping bounds
uniform. For the curvature-dependent converse, when
lambda_r>0 require an interval I_r of source S-mass
at least pi>0 and a choice of sign satisfying either
F_r''>=c0 lambda_r everywhere there or
F_r''<=−c0 lambda_r everywhere there. The interval
and sign may change across r, not inside the chosen
interval at a given r. Its length is at least
pi/(M0 log 2) by the density bound; no independent
short-interval approximation or source lower density
is required. The affine part of the lower bound
requires no curvature patch. In particular λ=0 is
allowed with F_r affine and slope in [m,M]. Constants
below depend on the listed fixed bounds and θ/σ
range, not on r, λ_r, the patch location/sign, seeds,
actions, or the particular legal protocol.

Then for all sufficiently small r,
$$
 c r^{-2}\max\left\{\sigma^{1/2},
     \left(\frac{\lambda_r\sigma}{\log(2/\sigma)}\right)^{1/3}\right\}
 \le N_* \le
 C r^{-2}\max\{B^{1/2},(\lambda_r B)^{1/3}\}.
$$
The second term in the converse is included only
when the patch qualifies. The upper bound uses
only the global derivative and curvature **upper**
bounds and holds pointwise in the source (risk over
the actual independent Gaussian). A point of high
curvature of zero source mass is not a converse
certificate. No logarithmic optimality is asserted.

## Lower bound: patch-aware rectangles and a curvature-free ceiling

The Gaussian same-bin comparison in
[PHYSICAL.md](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/PHYSICAL.md)
applies unchanged: fix a seed/message; two retained
states with sensor means O(sigma) apart at a query
have targets O(r) apart there. In the whole-source
argument retain constant joint mass by excluding
large conditional risks at the three queries. In the
patch argument instead discard at most pi/2 total
mass (take each conditional noise-risk cutoff
6r²/pi) and keep only S in I_r. Neither operation
creates an assumption of small risk on every state.

Bin the near sensor means (t=0,theta) by width sigma.
A retained near-bin pair gives an O(r) span of z and
z-theta F_r(s), hence O(r/theta)=O(sigma) in F_r(s)
and s. Their far means are then O(sigma) apart;
comparing the far targets improves the s span to O(r).
A near pair has mass at most C sigma r² in the
unit-Jacobian (s,v-a_0s,z) coordinates. If the two
near actions have gap d<=sigma, this same reasoning
runs with only the primary bin and costs O(r²)
mass per message.

For d>sigma, bin z in auxiliary bands of height
sigma and form the simple near-bin bipartite graph
in each band. Write n=ceil(1/sigma), E its edge
count and A its incident vertex count. The same
[physical derivation](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/PHYSICAL.md)
uses only fixed slope bounds and theta/sigma
comparability to give sum_bands A<=Cn, every
E<=Cn, and at most Cb/d edges in a square of b
consecutive labels. For clarity, at fixed band and
far sensor bin, the target z-F_r(s) is pinned to
O(r) and z has width sigma, therefore s and both
near means have width O(sigma), giving O(1) edges.
A square of side b forces s and the far mean to
have span O(b sigma/d). The two near labels constrain
z to O(r) or O(r+theta), respectively; each label
can be active in only O(1) auxiliary bands. These
inputs do not use a curvature lower bound.

**Curvature-free density ceiling.** If the graph
has I rows, J columns and E edges, E<=IJ<=(I+J)^2/4.
Consequently E/A<=sqrt(E)/2<=C sqrt(n).
Summed over bands/messages, this already gives
N>=c r^(-2) sigma^(1/2), including affine targets.

**Patch-safe rectangle bound.** Work on I_r for the
curvature-dependent argument. For an edge (i,j),
its nominal s_ij from the two near-bin midpoints is
within sigma/d<1 of an actual witness s in I_r.
It may be **outside** the patch. Extend the target
from I_r to [-1,log 2+1] by a quadratic on each side,
with the value, slope and second derivative at the
patch endpoint. The extension agrees at all retained
witnesses, has bounded derivative on this enlarged
interval, and the chosen sign of its second derivative
is at least c0 lambda_r everywhere there. This
extension is for the converse only; neither encoder
nor phase calibration is changed. In particular the
argument does not tacitly assume the four nominal
corners stayed in the physical patch.

At a near pair, the extended F_r(s_ij) is approximated
by the difference of the two Gaussian-smoothed reader
labels, divided by theta, to error
O(r/theta+sigma/d)=O(sigma/d). These additive labels
cancel around every four-edge rectangle. Order nominal
arguments as s*, s*+X, s*+Y, s*+X+Y with
X=|i-i'|sigma/d and Y=|j-j'|sigma/d. The extended
mixed difference is the double integral of F_r''
over [0,X] × [0,Y] at s*+x+y. Its absolute value is
at least c0 lambda_r XY, for either permitted sign.
Thus the integer rectangle label product is at most
C n d/lambda_r.

**Cubic density with the revised area cap.** In the
[445ce660 cubic iteration](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/LOWER.md),
the rectangle cap R enters the cut-wedge charge as
b+R and the density drop as 2E(1+R/b)/D²,
where D=E/A in the chosen maximum-density subgraph.
Here set R=C n d/lambda_r and retain the same
b=max(1,floor(E d/(2K0))) with fixed geometry
constant K0. The square occupancy cap, independent
of curvature, still halves the edge number in each
continuing step. From b>=E d/(4K0), the drop
numerator is at most C'n/lambda_r. Stop if
D³<=2C'n/lambda_r; otherwise the cube drop per step
is at most 3C'n/lambda_r and the retained graph is
nonempty. At most O(log(2n)) halving steps give
D³<=C(n/lambda_r)log(2n). Since sum_bands A<=Cn,
the retained mass in one message is at most
C r² min(sqrt(n),((n/lambda_r)log(2n))^(1/3)).
Sum the messages and integrate over seeds to cover
the fixed positive retained patch mass. Coupled
with the whole-source curvature-free bound, this
proves the asserted lower estimate.

## Upper bound: separate the anchor-size cap from curvature

Use the explicit [eight-field code](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/UPPER.md)
with the registered moving-query substitution from
[9476fc8c](https://github.com/20171806011/EM-FloatFormer/blob/9476fc8ce58375e8dcc4817a4ee486f984d49a2b/research/m3_moving_query_scale/README.md):
use theta for middle-query digit coefficients and
sigma for the noise. The new choice is
$$
 K=\left\lfloor c_*\min\{B^{-1/2},
       (\lambda_r B)^{-1/3},\theta^{-1}\}\right\rfloor,
 \quad d=1/(100K),\quad \Delta=C_1 B/d,\quad H=4K\Delta.
$$
Omit the curvature ceiling when λ=0. Take C1 fixed
large relative to M, and c_* fixed small relative
to slope/curvature bounds and C1. Then K>=2,
theta<d/2, H<=1 and the Taylor residual of the
anchor in u=F_r(s) is
$$
 |(u-u_A)-D_A(s-s_A)|
 \le (C_0/2m^2)\lambda_r H^2 \le \Delta/128.
$$
The first cap controls H proportional to B K²,
the second controls lambda_r H²/Delta proportional
to lambda_r B K³. The anchors need **not** shrink
to zero when curvature shrinks; they must stay
bounded and satisfy this scaled error check.
The third cap controls the actual middle query
in the decoder; theta≈sigma makes it inactive
asymptotically. The construction never needs the
patch used for the lower bound.

To check transfer precisely, the eight stored
integer fields remain the two anchors, three
quotients and three quantized remainders of the
pinned moving-query code. In the local coordinates
the digit parts are
$$
 U=\Delta[(1-\theta)\ell+\theta p+w],\quad
 V=\Delta(w+dp),\quad Z=\Delta(w+\theta p).
$$
The respective actions 0,d,1 see nominal centers
V, V-d U and V-U modulo 16H. The first recovers
(w,p); the second recovers (w,p−ell); the third
recovers just ell. Near actions have within-row
gaps >=d Delta/2 and cross-row gaps >=Delta/2,
as dK=1/100 and theta<d/2. Circular wrap does not
reduce distances because each book's span <H/2.
The guarded error in each near reading is at most
(M+1)B+d Delta/128, which is less than d Delta/4
by the choice of C1. The far center is
−Delta(1−theta)ell with nuisance
Delta(d−theta)p<=Delta/100; including the same
base noise, quantization and Taylor errors gives
<Delta/4 and separation >=Delta/2. Hence the
exact target digit parts recovered are Z,
Z−theta U and Z−U. With fine remainders of mesh
f=r/64, the target error on |sigma G|<=B is
|(1−t)e_z−t e_x|<=f. The Gaussian guard fails with
probability at most 2r^4; clipping to the fixed
target interval controls that contribution and
gives conditional MSE <=r² for small r.

The anchors have O(H^(-2)) joint values since u,z
ranges are bounded. The remaining quotient counts
are O(1), O(K), O(1), and the remainder counts are
O(Delta/r), O(1), O(Delta/r); the coarse interval
is <=d Delta=C1 B. This gives N<=C r^(-2)/K.
All formulas use the fixed query set, source and
Borel floor/inverse/finite tie-break of the original
code, with continuous inverse F_r on the physical
anchor interval. No unpriced observed state between
query choices is used.

## Perturbation and provenance checklist

Since log(1/epsilon)=4 log(1/sigma), substituting
lambda_r=sigma^alpha makes the two estimates match
at the stated coefficient. For small uniform C²
perturbations of s+exp(s), the slope/curvature
bounds hold with lambda_r=1, yielding 11/12 even
if theta varies by bounded factors. For F_r(s)=
s+lambda_r exp(s), the global and patch curvature
assumptions hold on the entire source interval.
An arbitrary smooth target unsupported on its
curved region is not covered by the curvature
converse; when it agrees with an affine function
on the populated interval the affine code can be
used there.

Public checks include [445ce660](https://github.com/20171806011/EM-FloatFormer/tree/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple),
the fixed-curvature moving-query scale
[9476fc8c](https://github.com/20171806011/EM-FloatFormer/commit/9476fc8ce58375e8dcc4817a4ee486f984d49a2b),
and distinct same-cache query windows
[d709ba8a](https://github.com/20171806011/EM-FloatFormer/commit/d709ba8abcfcd1bc79992ecb5ef4c284a0170088).
The [d6d22b46](https://github.com/20171806011/EM-FloatFormer/commit/d6d22b468a71e7f073c89b832949f823ab40fc05),
[cf5cc238](https://github.com/20171806011/EM-FloatFormer/commit/cf5cc23829f279710d94004e9ec3676197f4dc7b),
[a0bc89a0](https://github.com/20171806011/EM-FloatFormer/commit/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f)
and [7499bad4](https://github.com/20171806011/EM-FloatFormer/commit/7499bad424656c4be960ad1e4d2f8f5c9604b431)
window/grid estimates do not equate a growing collection
of queries with these three known positions. No result here
requires the same cache to work under alternate middle
positions or establishes any new grid exponent.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true CurvatureScale.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. Lean 4.19.0 checks eight finite/algebraic
declarations on signed mixed differences, density ceiling,
integerized sensor/target digit identities and crossover.
The continuous C² patch extension and integral,
Gaussian/volume estimates, graph scaling and asymptotic
minimax proof are written. Exact replay checks signed
quadratic and affine physical anchor fixtures, positive and
negative guarded read perturbations, circular/quotient
geometry and rational exponent arithmetic; it isn't a
Gaussian trial or fitting of the exponent. No actual
captures, model, hardware, native edits or push.
