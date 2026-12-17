# M3 at κ=1/8: phase-slip obstruction for a widened rectangular residue carrier

**A local tangent residue code cannot improve the direct-cache
exponent just by widening its horizontal anchor and assigning an
arbitrary nonlinear offset to each observation row.** In a complete
rectangular quotient carrier, three consecutive horizontal aliases
force a wrong vertical alias at a genuine grid query. Thickened
aliases give an actual average-MSE lower bound, not a selected-point
test. This is a lower bound on a specified construction class, not
an improvement of the unrestricted interval $[15/16,1]$.

## 1. Pinned question

Use the [latest frontier](https://github.com/20171806011/EM-FloatFormer/blob/7499bad424656c4be960ad1e4d2f8f5c9604b431/research/dec09_a2_averaged_reuse/README.md):
$r^2=\varepsilon$, $\sigma=\sqrt r$, $P=\lceil\varepsilon^{-1/8}\rceil$,
$t_j=j/P$ for $j=0,\ldots,P$, $F(s)=s+e^s$. The encoder sees
$(s,v,z)$ on $[0,\ln2]^2\times[0,1]$ and commits a finite
message before query reveal. The only later read is
$Y=v-a(m,t_j)s+\sigma G$ with $G$ standard normal independent,
$a(m,t_j)\in[0,1]$. The requirement is
$\sup_j\mathbf E[(\widehat T_{t_j}-(z-t_j F(s)))^2]\le r^2$;
a fixed query's expectation includes source, independent
protocol seeds and sensor noise. The proof uses just the weaker
**uniform-grid average** budget. In contrast to the unrestricted
converse that requires only an upper bound, this candidate
obstruction uses a fixed density upper and positive lower bound
on the registered boxes (the original positive product prior
qualifies). A sparse source that omits most of the alias boxes
need not qualify.

Put $u=F(s)$, $S=F^{-1}$, and choose a **common**, not
message-dependent guard $B=C_B\sigma\sqrt{\log(e/r)}$ with fixed
$C_B>0$. Set $L=PB$. Thus $P^2B\to\infty$, $PB=o(1)$,
$r=o(\sigma)$, and $B\to0$. An additive $O(r)$ rounding of B is
harmless. The candidate is to widen the anchor in the
[four-index residue code](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md)
and compensate the resulting curvature by independently changing
the sensor offset per horizontal alias. Unlike that prior
narrow-anchor class, these grids may have horizontal width much
greater than $\sqrt B$; unlike a general encoder, our class
requires a filled product grid with the v-coordinate form below.

## 2. Candidate architecture, exactly

After conditioning on a protocol seed, register at most **one**
filled product-carrier grid per complete cache message. It
contains K consecutive horizontal rows and J consecutive
vertical wraps. For every $k=0,\ldots,K-1$, $i=0,\ldots,J-1$,
all points in the following axis-box belong to that *same*
complete message up to null sets:
$$
 (u,v,z)=
 (u_0+kL+\alpha,\ c_k+\lambda B i+\beta,\ z_0+B i+\zeta),
 \quad |\alpha|,|\zeta|\le d,\quad |\beta|\le w .
$$
The boxes lie inside the physical source range; $c_k$ are
arbitrary row shifts, $d,w>0$ are common within the grid,
$d\le C_d r,\ w\le C_w B$ with fixed constants, and the common
gain $\lambda$ is message-dependent in a fixed compact
$[\lambda_-,\lambda_+]\subset(0,\infty)$. The rest of a
message's cell, if any, is not assumed to have this shape.
Messages may have no registered grid at all. The actual
source density is compared in coordinates $(u,v,z)$; the
bounded positive Jacobian factor from $(s,v,z)$ is harmless.

A **wide** registered grid has $K\ge3,\ J\ge4$. For its first
two adjacent-row differences put
$$
 d_k=S(u_0+(k+1)L)-S(u_0+kL)>0,\quad C_k=c_{k+1}-c_k,
 \quad k=0,1 .
$$
Require enough overlap in the shift ranges to realize a near
collision: $|C_k|+d_k\le\lambda B J/4$ for $k=0,1$.
This allows arbitrary nonlinear row corrections within a
small fraction of a long common vertical wrap range; it excludes
intentionally disjoint shifted v ranges. The result allows
any message-dependent action schedule $a_j=a(m,t_j)\in[0,1]$
satisfying
$$
 a_P-a_0\ge a_*>0,\quad
 |(a_{j+1}-a_j)d_k-\lambda B|\le\sigma/2
 \quad(0\le j<P,\ k=0,1)
$$
with fixed constant $a_*$. In particular **a=t** satisfies
this with $\lambda=S'(u_*)$ for a carrier anchor $u_*$
and horizontal width $h=o(\sigma/B)$:
$d_k/P$ equals B times a secant of S, whose discrepancy
from $\lambda B$ is at most $B\sup|S''|h$.
Thus even carriers with $h\gg\sqrt B$ by a fixed power
can meet this calibration condition. Arbitrary query order
does not have to satisfy it. The reader itself is
**arbitrary measurable**, not required to use a modular
decoder or to be smooth.

## 3. Forced wrong wrap on a genuine query

The inverse curve satisfies
$-S''(u)=F''(S(u))/F'(S(u))^3\ge1/27$ over the original support.
Integrating across the first three rows gives
$d_0-d_1\ge L^2/27$. For a fixed adjacent pair, the candidate
phase of the gap between a near-collision and the correct
vertical offset j is
$$
 R_k(j)=\frac{a_j d_k-C_k}{\lambda B}-j .
$$
Indeed, a vertical index difference n gives nominal sensor
difference $C_k+\lambda B n-a_j d_k$ and target difference
$B(n-j)$. Writing $\Delta_k=R_k(P)-R_k(0)$, the endpoint
drifts differ by
$$
 \Delta_0-\Delta_1
 =\frac{(a_P-a_0)(d_0-d_1)}{\lambda B}
 \ \ge\ \frac{a_*P^2B}{27\lambda_+}\longrightarrow\infty .
$$
For small r, one of the two pairs has $|\Delta_k|>4$,
no matter what row offsets $C_k$ were chosen. Each step on
that pair has magnitude at most $\sigma/(2\lambda B)$.

Choose a **nonzero** integer q strictly between the two
endpoint phases. The first crossing, in the appropriate
direction, gives an actual query index j with
$|R_k(j)-q|\le\sigma/(2\lambda B)$. No monotonicity between
the endpoint phases is needed. Set $n=j+q$. Then the nominal
sensor gap is ≤$\sigma/2$ while the target gap is $B|q|\ge B$.
The overlap constraint also gives
$$
 |n|\le (|C_k|+d_k)/(\lambda B)+\sigma/(2\lambda B)
       \le J/4+1/2\le J/2
$$
for small r. Hence at least $J/2$ of the j-independent
vertical indices $i$ have a partner $i+n$ in the next row.
Zero-wrap coincidences would not matter; this ensures a
wrong integer wrap and a full set of valid witnesses.

Pair states in the two boxes using the **same**
$(\alpha,\beta,\zeta)$. Their target gap remains exactly
$Bq$. Their sensor gap changes by at most
$2d\sup |S'|\le d=o(\sigma)$. Thus the conditional Gaussian
mean gap is at most $\sigma$. For normals with densities
$p,p'$ and respective targets differing by $\Delta T$, pointwise
minimization of the weighted squared errors gives the lower
bound on their risk sum
$$
 (\Delta T)^2\int \frac{pp'}{p+p'}
 \ \ge\ (\Delta T)^2\Phi\!\left(-|\Delta\mu|/(2\sigma)\right),
$$
because $pp'/(p+p')\ge\min(p,p')/2$ and the Gaussian
overlap is evaluated at the equal-density midpoint. Each
matched pair pays at least $cB^2$ conditional total risk.
This step needs neither conventional readout circuitry nor
any particular relation on the realized Gaussian errors.

## 4. Average risk is charged to the fixed uniform query law

For a fixed seed and message, let $\mu_m$ be its registered
wide array's source mass. The paired boxes are disjoint,
have equal volume, and can be coupled by translation
in $(u,v,z)$. Integrating the last two-state inequality
using the lower density and comparing to the array's mass
using the upper density gives
$$
 \int_{\text{registered grid of }m} R_{j(m)}(x)\,d\mu(x)
 \ \ge\ c B^2\,\mu_m/K .
$$
The label and seed determine the witness index $j(m)$
before selecting state offsets. **Do not substitute this index
as the operational challenge.** All risk functions are
nonnegative, so
$$
 \frac{1}{P+1}\sum_{j=0}^P
       \int_{\text{registered grid of }m} R_j(x)\,d\mu(x)
 \ \ge\ \frac{c B^2\,\mu_m}{(P+1)K}
 \ \ge\ c' B^3\,\mu_m .
$$
The bounded u range gives $K\le1+C/(PB)$, and $PB=o(1)$.
Sum over disjoint message regions and integrate over independent
seeds **before** selecting any fixed query. The left side of
that summation is bounded by the ordinary independent-uniform
query average risk. Thus that average, and therefore at least
one **single fixed** grid query's averaged risk, is at least
$c' B^3$ times the total registered wide mass. The index realizing
the largest averaged risk need not be a witness for every cell.
A valid MSE-$r^2$ protocol therefore has total registered wide mass
at most $C r^2/B^3=o(1)$ (order $r^{1/2}$ times an inverse
logarithmic factor). No pointwise-in-source risk budget was assumed.

Every other registered array has $K\le2$ or $J\le3$.
The bounded z range gives $J\le1+C/B$, and box volume
is $O(r^2 B)$. For $K\le2$ the whole array has mass
$O(r^2)$, while for $J\le3$ even the full possible K gives that
order. If these registered arrays together cover any fixed
positive mass, there must then be $N\ge c r^{-2}$ complete
messages. This excludes a strict exponent saving for this
construction class, even if the performance check uses only
average MSE. Direct two-coordinate coding gives the unrestricted
upper at that order; the lower does not assert it belongs to
the registered class.

The winding proof differs from imposing an exact common
period or requiring $s$-localization beforehand. Row-specific
nonlinear compensation drops out of the endpoint drift
difference. The existing
[collision-cycle and sparse-set work](https://github.com/20171806011/EM-FloatFormer/blob/a0bc89a0aa88005b08dbe67992fd2c699f0efc3f/research/m3_grid_frontier/THEORY.md)
warns that arbitrary occupied sets need not supply closing
collisions. Here a filled rectangular array physically supplies
the many overlapping pairs; the proof does **not** force that
completeness or the action small-step property in general.
Non-contiguous row sets, incomplete/irregular arrays, different
v layouts per wrap, and abrupt/nonlocal action schedules remain
outside this argument. We obtained no new unrestricted exponent
and did not replace the growing grid by a fixed triple or a
continuum.

## 5. Reproduce and limits of formalization

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true PhaseSlip.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 genuinely checked eight finite integer declarations:
nonmonotone crossing in both directions, endpoint split, row-offset
cancellation, wrong-wrap target and sensor identities, half-height
vertical overlap, and fixed-uniform-query summation. The inverse
calculus, Gaussian risk and continuous mass integration above are
written mathematics, not an end-to-end Lean theorem. The separate
Python checks use exact rational arithmetic with a strictly concave
inverse **surrogate** for the physical algebra and exact adversarial
query aggregation, not an empirical proof for $F(s)=s+e^s$.
The accompanying large pair count is symbolic, not sampled data.
No acquisition, model, paid compute or published edits.

