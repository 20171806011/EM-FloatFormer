# Q16: crossed prediction needs two different evidence graphs

**Boundary:** A missing receiver-view × environment cell can be *identifiable under*
a multiplicative channel model, yet the physical model can fail in a way that no
independently gain-normalized held trace can detect. One independently calibrated
held magnitude is a sharp falsifier for such a hidden gain interaction **if and
only if the fitted data already constrain the corresponding absolute magnitude**
(in this unconstrained product model, a connected calibration path). It is not
a generalization result.

## 1. A product model and which missing cell it determines

At a fixed matched physical state/coordinate, let \(d\) be a scalar receive view
and \(e\) an environment/condition. On a common contiguous, correctly indexed
grid \(k=0,\ldots,K-1\), \(K\ge 2\), test the hypothesis
\[
 H_{de,k}=D_{d,k}E_{e,k},\quad
 Y_{de,k}=g_{de}q_{de}^{k} H_{de,k},\qquad
 D_{d,k},E_{e,k},g_{de}\ne0,\ |q_{de}|=1 .
\]
\(H\) is the physical complex response between fixed declared reference planes;
\(Y\) is the saved measurement with arbitrary nonzero per-record gain \(g\)
and one phase ramp \(q^k\). This is a testable separability assumption, not a
property of multipath: a view can respond differently to the same obstacle,
and placement, polarization, receiver nonlinearities, timing mismatches and
zeros can break the model. This is one scalar per view, not an unqualified MIMO
factorization. An array-wide nuisance and separate antenna nuisances are not
interchangeable. Do not bridge untrusted frequency indices, near nulls, motion or
missing bins; any mask/receiver geometry/coordinate match must be predeclared.

Use the following *exact shape* coordinate (products/quotients componentwise):
\[
 S(h)=\left(\frac{|h_1|^2}{|h_0|^2},
 \left(\frac{h_{k-1}h_{k+1}}{h_k^2}\right)_{1\le k\le K-2}\right).
\]
It is invariant under \(h_k\mapsto gq^k h_k\) and multiplicative, so
\(S(Y_{de})=S(D_d)S(E_e)\). For maximality, if signatures coincide,\(
r_k=h'_k/h_k\) satisfies \(r_{k+1}r_{k-1}=r_k^2\), hence
\(r_k=r_0(r_1/r_0)^k\); its first magnitude ratio forces \(|r_1/r_0|=1\).
The exact phase closure is on complex numbers (no principal-phase unwrapping).

Make a bipartite graph with receiver and environment vertices and one edge per
fitted exact shape. For a consistent product model, the missing signature is
identifiable exactly when its two endpoints are joined by a fitted path.
Assign factors along a spanning tree: all observed cycles must have alternating
product identity, which is also sufficient for all non-tree edges to fit.
A connected endpoint pair has an alternating product along any path, e.g.
\[
 S(H_{BY})=S(Y_{BX})S(Y_{AY})/S(Y_{AX}).
\]
For different components, multiply every device factor in one component by a
shape group element and every environment factor there by its reciprocal.
No fitted cell changes, but the crossing cell changes. This is standard
rank-one completion applied to an explicit gauge quotient, not a new
general matrix-completion theorem. Exact shape alone predicts neither absolute
gain nor delay. Isolated vertices are covered by the same argument.

## 2. An independently calibrated held witness and its sharp tolerance

For a preselected anchor tone \(k_*\), let \(z_{de}=\log_2|H_{de,k_*}|\)
(amplitude, not power). The physical product implies \(z_{de}=p(d)-p(e)\).
Only fitted edges with externally traceable magnitude are edges of this
**second graph**. A known absolute magnitude at another modeled bin can be
transported to \(k_*\) using exact relative magnitude from the signature
(or with a propagated error bound). A calibrated held magnitude by itself
does *not* connect disconnected fitted endpoints; component shifts can
explain any single held value, including a value far from an uncalibrated
normalization convention.

For a fitted constraint \(\ell_{de}\le z_{de}\le u_{de}\), add directed arcs
\(e\to d\) of weight \(u_{de}\), and \(d\to e\) of weight \(-\ell_{de}\). For
finite feasible constraints, the **exact identified interval** for the hidden
absolute magnitude coordinate is
\[
 I=[-\operatorname{dist}(d_*,e_*),\ \operatorname{dist}(e_*,d_*)].
\]
If the endpoints are disconnected in the fitted calibration graph, take
\(I=\mathbb R\). If any negative cycle exists, the fitted bounds already reject
this scalar model; never use it to report a calibrated test interval.
Each path bound telescopes. Each finite endpoint is achieved by setting
\(p(v)=\operatorname{dist}(e_*,v)\) (upper) or
\(p(v)=\operatorname{dist}(d_*,v)\) (lower) on the relevant component;
extend to other components separately. The difference constraints are
convex, so they also achieve every intermediate value. These independent
per-vertex amplitude lifts can be applied to representatives of the exact
shape factors, and thus add no restrictions from the shape model. The
proof applies to deterministic bounds; statistical independence is not
needed. "Independently calibrated" means the scoring reference does not
inherit the model's arbitrary gain/label normalization, not an assertion
of stochastic independence.

For symmetric fit errors \(|\widehat z_i-z_i|\le\epsilon_i\), define
\(D=\min_{\text{path}}\sum_i\epsilon_i\). The midpoint of \(I\) gives
worst-case error at most \(D\). This is uniform minimax sharp: if every fitted
center is 0, the potentials \(p(v)=\pm\operatorname{dist}_{\epsilon}(e_*,v)\)
have opposite hidden values \(\pm D\) yet both satisfy every observation.
For fixed actual centers, using both directed shortest paths can produce a
strictly narrower interval than the best symmetric one-path radius.
Example: three path intervals \([-3/8,3/8]\), \([0,3/10]\) and
\([1/8,7/8]\) give \([1/8,3/10]\). On a single three-edge path all endpoints
at \(\widehat z_{\mathrm{path}}\pm \sum_i\epsilon_i\) are achievable.

**One preregistered held scalar:** if the independent calibrated report is
\(y\) with \(|y-z_*|\le\eta\), reject this fitted scalar product model exactly
when \([y-\eta,y+\eta]\cap I=\varnothing\). Touching endpoints are compatible.
This rejection is guaranteed *before the report* for every possible report
of a true held \(z_*\) exactly when \(\operatorname{dist}(z_*,I)>2\eta\);
if distance is at most \(2\eta\), a report midway toward a closest feasible
value can be consistent with both. Thus a non-rejection is precisely
"compatible with the stipulated bounds," not "factorization proved."

The measurement must certify physical response through the held path at
the same tone/reference plane/epoch, using known transmitted magnitude
and independent calibration of the relevant chain, or another instrument
measuring that transfer. A local bypass pilot alone, or a meter bound to
the same unitless AGC, does not observe the missing path magnitude.
Do not pass the held score, calibration factor or held target trace to the
predictor before lock. A held reference from a different geometry/epoch or
power state with unknown transfer is not independent truth for this cell.

## 3. Minimal crossed falsifier and controls

Fit three three-tone traces with \(D_A=E_X=(1,1,1)\),
\(D_B=(1,2,1)\) and \(E_Y=(1,1,i)\). The sealed cell \(B,Y\) is predicted
to have \(H=(1,2,i)\) under the product; its signature is \((4,i/4)\).
An alternative physical world multiplies *only the held cell* by \(1/2\):
\(H'=(1/2,1,i/2)\). Its exact signature is still \((4,i/4)\), and raw held
bytes can be *exactly* the same after changing the unknown held gain by
a factor of 2. The whole uncalibrated panel therefore passes product closure.

* Fit physical \(k_*=0\) log-amplitudes at \(A,X\), \(A,Y\), \(B,X\) with
  centers 0 and radius \(1/16\) each. The fitted hidden interval is
  \([-3/16,3/16]\). One sealed magnitude read at \(B,Y\), radius \(1/16\),
  always rejects the hidden half-gain world (true log-amplitude \(-1\)).
  The no-interaction control at true 0 is compatible for every legal report.
* Remove the **middle** \(A,X\) physical calibration, keeping all raw
  traces/shapes (and both other magnitudes). The same held half-gain now fits a
  product: replace \(D_B\) by \(D_B/2\) and \(E_X\) by \(2E_X\). The only
  fitted *physical* change is \(A,X\), absorbed by its unknown gain. Even exact
  held magnitude cannot reject this re-factorization.
* Replace the hidden cell instead by \((-1)^kH_k\): it has the same shape
  and even identical **complex** anchor at \(k=0\), but differs at \(k=1\).
  An absolute magnitude cannot see a pure ramp at any bin. A single coherent
  complex anchor still leaves a ramp about that tone. Two absolute complex
  anchors at adjacent nonzero bins remove this residual ramp when the fitted
  complex predictions themselves are calibrated; a nonadjacent pair can
  leave a root-of-unity ambiguity. This is not a claim two references prove
  product structure outside the specified response/model.

Lock the source coordinate, reference masks, selected anchor, graph, fit
interval and sensor uncertainty before scoring. First score held shape
against shape closure; separately test calibrated physical closure. Keep
"shape rejected", "shape compatible / physical rejected", "both
compatible", and "absolute not identified" distinguishable. Use genuinely
unseen crossed cells and parent recording groups, a held repeat control,
and a position-only/metadata baseline on real captures. Compare against
simultaneously or independently calibrated truth; this package neither
acquires data nor measures transfer.

## 4. Reproduction and scope

```sh
python -B verify.py | cmp - exact-check.json
lean --version   # Lean 4.19.0 used
lean CalibratedClosure.lean | cmp - lean-axioms.txt
```

The exact synthetic verifier checks 216 integer rectangle boxes, 1,232
integer anchor rejection cases, 20 different complex nuisance combinations
and the explicit ray/absolute/graph controls. Lean checks eight **integer**
declarations: three-edge telescoping and saturation, route bound,
calibrated rectangle error bounds and attainable endpoints, the exact report
and uniform rejection rules, and arbitrary target compatibility if the
middle calibration is missing. A discretized scaled log domain supports
these checks. The continuous/channel signature, graph connectivity,
global shortest-path feasibility and real minimax results are written
proofs; no claim of full Lean verification, measured antenna transfer or
dataset generalization.

Primary background: [Király, Theran & Tomioka, rank-one through low-rank
matrix completion (JMLR, 2015)](https://jmlr.org/papers/v16/kiraly15a.html);
[NIST, channel sounder back-to-back calibration (TN
1979)](https://doi.org/10.6028/NIST.TN.1979). These background sources do
not validate the crossed physical model on any particular dataset.
