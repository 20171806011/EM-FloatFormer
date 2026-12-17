# Q13: keep the old link to calibration, not only the old facts

**Decision.** A calibration-only receipt can legitimately resolve a
previously uncertain *relative* fact, even though common gain does not
change the physical order of the two signals. It cannot legitimately
reverse a fact already correctly certified on the same unchanged source.
Two lawful old records can have the **same complete feasible joint
physical signal set**, not just the same previous answers, and still
require opposite new certificates at the same reported gain. Keeping old
evidence linked to the calibration removes the ambiguity; replaying
old conclusions cannot.

## 1. Matched old evidence and one new receipt

Two old pilot windows have positive underlying amplitudes, reported in
log units relative to a fixed calibrated scale. Let $x_i$ denote these
true **log** amplitudes. One fixed receiver-calibration group produced
the immutable old reports
$$z_i=x_i-g+e_i,\qquad x_i\in[L_i,U_i],\quad |e_i|\le r_i,\quad i=1,2.$$
Here $g$ is common log attenuation; adding it back increases the
estimated level. The caps and nonnegative residual bounds are
independently certified parts of the declared physical model, not fitted
to the target answer. The residuals may vary arbitrarily in the product
box. This permits simultaneous extremes but makes no statistical
independence or repeated-noise claim. A hidden constraint linking the
cap variables or residuals would change the feasible set.

The keyed statements are $A:x_1>T$ and $B:x_1>x_2$.
The *same* old measured number $z_1$ is used by both. Physical $B$ is
invariant under common positive gain and under merely correcting receiver
calibration. The source and recorded samples stay fixed within a
matched before/after episode. The new information is one independent
reference receipt that measures the **old** nuisance $g$ (e.g. a
separately known-level pilot through the same attenuation, with
continuity or old-epoch binding independently established). It does
not give either $x_i$ or its order. No extra unreported physical read,
unrelated instrument setting, payload label, or rewritten raw value is
allowed. A reading of a different attenuation is not a qualified
receipt of old $g$.

The interface reports each strict sign as **+**, **−**, or **?**;
**?** means no strict sign certified and includes exact zero.
A separate **inconsistent** status means the calibration and old
evidence have no joint feasible world under the model. It identifies
a mismatch of the receipt/model as a whole, not uniquely a source
fault. Old signs are certified conditional on all then-available
information including a declared prior gain interval $G_0$; unchecked
previous guesses are not immutable truth.

## 2. Exact revision guard and when common calibration can matter

A reported exact gain is usable only if it lies in
$$G=G_0\cap\bigcap_{i=1}^2[L_i-z_i-r_i,\ U_i-z_i+r_i].$$
The complete conditional signal set, when nonempty, is the rectangle
$$I_i(g)=[a_i,b_i]=[\max(L_i,z_i+g-r_i),\ \min(U_i,z_i+g+r_i)].$$
Every point is feasible: set $e_i=z_i-x_i+g$. Thus the exact range for
$B$'s signed difference is $[a_1-b_2,b_1-a_2]$ and that for $A$ is
$[a_1-T,b_1-T]$. These are necessary as well as sufficient guards.
Strict classification fails at zero even if a rounded score looks positive.

For example $B$ is positive precisely when its lower endpoint is
positive, equivalently
$$
 L_1>U_2\quad\text{or}\quad
 g<L_1-z_2-r_2\quad\text{or}\quad
 g>U_2-z_1+r_1\quad\text{or}\quad
 z_1-z_2>r_1+r_2 .
$$
The inequalities compare each term in the max to each term in the min.
Swap window indices for a negative certificate. If the fresh receipt
is a certified interval $J$ rather than exact gain, first intersect
with $G$; **inconsistent** means empty, and a strict sign is certified
iff its test succeeds at **every** gain in the intersection. Empty is
not vacuous truth. These are directly checkable inequalities; there is
no endpoint shortcut across a disconnected positive region.

- **No physical caps:** the exact difference interval is
  $z_1-z_2\pm(r_1+r_2)$, irrespective of $g$. The calibration
  adds zero differential information in this model.
- **Identical caps, inconclusive raw difference:** no compatible gain
  can certify a strict sign when $|z_1-z_2|\le r_1+r_2$. Either cap
  crossing would violate one window's feasibility. The **width** of
  the contrast interval can still shrink.
- **Overlapping caps, inconclusive raw difference:** only the gain-
  dependent cap crossings survive. Getting both strict signs at
  different compatible gains requires one cap to contain the other
  **strictly at both endpoints**. On the high-gain side, positive
  needs $U_1>U_2$ and negative needs $U_2>U_1$; on the low-gain side
  they need $L_1>L_2$ and $L_2>L_1$, respectively. Thus if
  $L_1<L_2\le U_2<U_1$, both signs exist iff $G$ intersects **both**
  $g<L_2-z_1-r_1$ (negative) and $g>U_2-z_1+r_1$ (positive).
  Reverse the roles for the other nesting.

An honest previous strict certificate held throughout the old union
of feasible rectangles. Conditioning on a compatible receipt can
only shrink that union. It can resolve a previous **?** or tighten
its evidence range but cannot make a previously certified fact
change sign. A flip of such a fact in a qualification experiment
is a reader failure or a broken contract, not correct adaptation.
Conversely, forbidding *every* epistemic change to $B$ merely because
its physical truth is invariant is not valid with independently
qualified asymmetric caps.

## 3. Same old joint truth set, same feedback, opposite safe releases

Take $G_0=[0,6]$, caps $[0,3],[1,2]$, radii $(1/10,1)$, and $T=3/2$.
Use two old report vectors with both entries equal to $t$: one has
$t=-1$, the other $t=-3$. For either vector put $h=t+g$. The prior
possible $h$ ranges $[-1,5]$ and $[-3,3]$ both contain all feasible
effective levels $[-1/10,3]$ from the caps and residual bands.
Consequently both vectors imply **the same full old joint set**
$$
 \bigl\{(x_1,x_2)\in[0,3]\times[1,2]: |x_1-x_2|\le 11/10\bigr\}.
$$
For any proposed physical pair the constraints on $h$ are
$[x_i-r_i,x_i+r_i]$, which intersect iff that difference bound
holds. The raw differential is also zero in both records.
Thus even storing the entire physical joint set without its
connection to $g$, let alone old decisions/marginal intervals,
cannot distinguish the two episodes for purposes of these updates.

| Old reports | $x_1$ given later $g=3.5$ | $x_2$ given the same receipt | New $(A,B)$ |
|---|---|---|---|
| $(-1,-1)$ | $[2.4,2.6]$ | $[1.5,2]$ | $(+,+)$ |
| $(-3,-3)$ | $[0.4,0.6]$ | $[1,1.5]$ | $(-,-)$ |

These are **two possible stationary episodes**, not a claim that
gain physically moved either pair. Both old certificates were
$(?,?)$. The same later $g=1.5$ is valid for the first packet and
inconsistent with the second. An answers-only reader cannot even
check that receipt compatibility. Instead retain $z_1$ and the
differential $z_2-z_1$ (or the immutable original pair), then replay
the old numbers through the guard. Do not overwrite the original
evidence with clipped post-feedback intervals and mistake those
for new original reports. Only one common-level index is needed
beyond the differential here.

This difference has an exact finite cache consequence for that
common-level family. For $N\ge2$, use $N$ equally spaced offsets
$t\in[-2,-1]$, the same caps/threshold/prior, and $r_1=1/(4N)$,
$r_2=1$. Each old report is $(t,t)$ and gives the same entire old
physical joint set, now using effective-level bound $[-r_1,3]$.
For every distinct pair of offsets $a<b$, feedback
$g=3/2-(a+b)/2$ is legal in both, with effective levels on opposite
sides of the threshold by $(b-a)/2>r_1$. Both levels lie between
1 and 2, so the two cap constraints admit valid worlds.
Thus an exact release of **even $A$ alone**, whenever the full
record certifies it, forces distinct old labels for every offset
pair. Exactly $N$ labels ($\lceil\log_2 N\rceil$ sealed bits) suffice
and are necessary on this family. This is an old calibration-link
cost even if the reader already knows *every* old nuisance-projected
physical claim and the raw differential. The new read reports the
gain, not the old index. It is not a general working-memory bound.

## 4. What to hold fixed in the audit

Use paired gain-only feedback on replayable old inputs and
independent cap, calibration and stationary-lineage receipts.
Include the equal-cap no-certified-order control and the asymmetric
capped pair with identical old decisions. Compare each source to
its own previous answers and independently adjudicated truth, not
to an invented cross-record physical change. Lock complete old
outputs before the new calibration, and distinguish preserving a
valid truth, legitimately resolving **?**, and rejecting an
incompatible receipt. If an equal-cap case still needs its order
decided, request a **signed differential** independent of the old
residue, not a better-specified copy of common gain. A sufficient
physical instrument would need its own accuracy and binding
certificate. Stop without a safety claim if the caps, shared
attenuation or lineage are not qualified.

Compared to [5049743](https://github.com/20171806011/EM-FloatFormer/commit/5049743d)
(old-window witness memory under reference changes),
[852100d](https://github.com/20171806011/EM-FloatFormer/commit/852100d3)
(reference refresh with missed ticks), and
[58fa677](https://github.com/20171806011/EM-FloatFormer/commit/58fa6777)
(safe *write* with a separate noisy guard), the output here is a
revision/certificate, not a physical write, named-window provenance,
or uncertain reference trajectory. The
[joint-error LP](https://github.com/20171806011/EM-FloatFormer/commit/6b45445)
already covers shared linear nuisance with unrestricted physical
values; the gain-dependent sign here comes from independently
constrained physical support and loss of its nuisance linkage
under answers-only retention. No empirical result is attributed
to Stage 10 or a real logger.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true LocalRevision.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks ten statements: integer interval and strict
guard equivalences, equal-cap impossibility, strict nesting necessity
for opposite certificates, joint witness transport, exact cancellation
without caps, concrete opposite certificates, model inconsistency,
and midpoint separation. Real interval interpretation, finite code
lower/upper bound, and physical receipt assumptions are written
proof/design. Exact Python replay checks bounded truth tables, rational
old support, paired certificates and all offset-pair witnesses in the
stated finite cases. No hardware, private data, sealed signal, model
run, or native change.
