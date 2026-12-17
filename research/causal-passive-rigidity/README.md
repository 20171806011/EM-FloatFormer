# How consistent can a four-label forecaster be?

**同一后验，两种代价。** 用四个名字在线预测，在保证最坏预测误差不超过
7/192 时，要让后验正好一半的两段历史尽可能同报，最低仍须容许相差
5/96。要让所有相同后验都尽可能同报，最低须容许相差 17/288。
这两项目标不能同时各自最优。把中点做到最好，会迫使别的边界允许
1/16 的差异。直到允许预测误差达到 1/24，两种同报代价才一起降到零。
这里不是预言不同，而是有限记忆让相同的真实预言产生了不同的报告。

This supplement builds on the [passive parity theorem](../lv5-passive-q-20261213/README.md).
The predecessor's three required source files are pinned by SHA-256;
see [verification](CHECKS.md). There is no active sensor, extra read,
second probe, optimizer, training sample or real recording in this model.

## 1. The forecast and the three budgets

The hidden binary source starts with filtered coordinate x=1/2. On the
alphabet A,B,L,H the conditional probabilities are respectively
(1+2x)/8, (3−2x)/8, 1/4, 1/4. New coordinates are 0, 1, x/2, (1+x)/2.
Thus every finite word is possible. Predict **the probability of the
next A**, with full-history reference p(x)=1/8+x/4. The same recursion
represents a strictly positive binary hidden source P4+ in the affine
coordinate z=1/8+3x/4, with identical observable law and posterior ties;
see the predecessor §6 for the two joint-matrix constructions.

A deterministic online controller holds at most q labels. After seeing
one new symbol it updates using only its label and that symbol. It
reports a number from the updated label. In the weaker model both
operations can additionally depend on the time. No previous output,
unrecorded symbol or posterior register is available. All budgets are
upper bounds, not necessarily attained values:

* **e:** maximum allowed absolute error from p(x), at every finite
  history, including the empty history.
* **M:** maximum allowed absolute difference between any two reports
  with the same x=1/2.
* **D:** the analogous budget over *all* pairs with the same x.

The **weak** requirement applies M and D only to equal-length pairs and
allows a public clock. The **strong** requirement applies them across
lengths as well, with both update and readout time-independent.

## 2. Exact joint region at four labels

**Theorem.** For q=4, the weak and strong feasible regions coincide.
A triple (e,M,D) is feasible exactly when e≥1/32, M,D≥0, and, if
e<1/24, the following three inequalities hold:

    M      ≥ 1/8 − 2e
    3D     ≥ 1/4 − 2e
    M + 2D ≥ 1/4 − 2e.

At e≥1/24 both discrepancy budgets can be zero; a three-label
stationary rule suffices. For e approaching 1/24 from below, the
separate minimum budgets instead approach 1/24 and 1/18, respectively.
For 1/32<e<1/24 their separate minima are incompatible. It is the
third inequality, not either separate lower bound, that detects this.
There is no assumption M≤D on the **budgets**: actual discrepancies
always obey this ordering, but a loose budget need not bind.

| e | achievable M | achievable D | design |
|---|---:|---:|---|
| 1/32 | 1/16 | 1/16 | exact unconstrained accuracy optimum |
| 7/192 | 5/96 | 1/16 | smallest midpoint gap |
| 7/192 | 1/18 | 35/576 | interior tradeoff |
| 7/192 | 17/288 | 17/288 | smallest all-pair gap |
| 1/24 | 0 | 0 | one unused label |

The complete joint inequality was derived **after** the preregistration
of the two separate costs. The kernel proof is in
[Joint.lean](Joint.lean), notably `four_region`, `probability_region`
and `no_common_optimum`. The proof works in posterior units
r=4e, m=4M, d=4D.

## 3. Why the late update table is forced

**Rigidity theorem, all even q≥4.** Suppose accuracy e<1/[8(q−1)]
holds at every sufficiently late history. There is a *single coherent
sequence* of permutations of the q labels, one per time, for which every
sufficiently late update has the following table in adjacent time frames:

    A → 0,   B → q−1,   L(j) = floor(j/2),   H(j) = q/2 + floor(j/2).

Readout values need not be fixed. This is not eventual stationarity of
the actual names: a clocked controller could keep permuting names forever.
No monotonicity of the label sets or equality of midpoint reports is
assumed. See `coherent_tail` in [Tail.lean](Tail.lean).

Here is the finite proof. Use posterior units. Write q=m₀+1, m₀=2h+1
and h≥1. Pick N=2^n, k≥1 with 2rN<k and m₀k<N. This is possible by the
strict threshold; increase n and double k if needed. At time n+1 the
grid 0,…,N in units 1/N is reachable by a reset and n halvings. Let
P(i) be a parent label and L(i),H(i) its two child labels (indices i,N+i,
in units 1/(2N)). Equal parent labels imply equal L and equal H labels.
Parent labels at distance ≥k must differ; child labels at distance ≥2k
must differ. The children L(N) and H(0) are allowed to differ.

**Endpoint orientation.** For y+k≤N, L(y) cannot equal H(0). Otherwise
choose a as the last index at most y with P(a)=P(0). Thus L(y)=H(a),
forcing N+a<y+2k. Parents 0,y,N are distinct in label. The m₀−1 further
parent marks a+1+ik for 0≤i≤m₀−2 are after a, before y and at most
N+a−2k. They are distinct by spacing, avoid P(0) by maximality of a,
avoid P(N) by spacing, and avoid P(y) since their L labels cannot equal
H(a). This requires q+1 labels. Reflection likewise excludes
L(N)=H(y) whenever y≥k. This argument extends the predecessor's
last-hit method without identifying the two midpoint labels.

**Pair forcing.** Choose *any* q parent marks b₀=0<…<bₘ₀=N with gaps
at least k. The following q child marks are ordered, separated by at
least 2k, and hence use all labels:

    L(b₀), L(b₂), …, L(bₘ₀₋₁), H(b₁), H(b₃), …, H(bₘ₀).

The distance between the central two is N+b₁−bₘ₀₋₁≥2k.
By spacing and orientation, L(N) must use the last of the listed L
labels. Work backwards. For L(b₂ᵢ₊₁) only the two neighboring listed
L labels can be candidates. The higher one is already used by
L(b₂ᵢ₊₃) by induction, at distance ≥2k. Thus L merges each consecutive
pair, and H does so by reflection. The q selected child marks themselves
form a valid next chain with parameters 2N,2k. The same selection can be
continued forever because both inequalities scale. Each endpoint is
pinned by separation from all other marks, so A,B reset as claimed for
every history. This avoids ever requiring N divisible by q−1.

**What cannot be strengthened.** At q=4 the abstract finite hypothesis
3k<N cannot in general be weakened to 3k≤N: on N=3, k=1 set P(i)=i,
L(i)=floor(i/2) and H(i)=floor((3+i)/2). All spacing constraints hold
but H(0)≠H(1). This particular counter-grid is not dyadic. Nor does the
theorem apply automatically from the empty history. An optimal q=4
machine can start in label 2 and send A,L to 0 and B,H to 3 **on its
first step only**, followed by the ordinary four-bin rule. These four
first-step coordinates lie in the requisite closed cells. No canonical
input rank has both coalescences at once, even after relabeling. This
machine is eventually stationary but not stationary. These two controls
are formalized in [Tail.lean](Tail.lean).

## 4. From forced updates to the sharp q=4 region

Once the late naming works, take endpoint histories x=0 and 1 at one
time. Continue each by two halvings. Numbering labels in the *same*
resulting time frame gives all eight incidences below, without limits:

| chronological suffix | from x=0: coordinate, label | from x=1: coordinate, label |
|---|---|---|
| LL | 0, 0 | 1/4, 0 |
| HL | 1/4, 1 | 1/2, 1 |
| LH | 1/2, 2 | 3/4, 2 |
| HH | 3/4, 3 | 1, 3 |

Let yⱼ denote the posterior-unit report at that time. Then
y₂−y₁≥1/2−2r, using the outer endpoints 1/4 and 3/4.
Also y₃−y₀≥1−2r. The three adjacent differences all compare equal
posteriors, and the central one compares x=1/2, so telescoping gives
3d≥1−2r and m+2d≥1−2r. This proof allows time-dependent readouts.

For sufficiency below the tied threshold use the stationary four-bin
machine starting at label 2. Put t=min(m,(1−2r)/3), and report, in order,

    r,     (1−t)/2,     (1+t)/2,     1−r.

Each value is within r of the entire corresponding closed quarter-cell.
The central gap is t≤m and each side gap is (1−2r−t)/2≤d. The central
gap is also ≤d. Identical x in distinct cells can occur only on an
adjacent boundary. Thus even the cross-time guarantees hold. The
unrestricted lower bound e≥1/32 and the three-label threshold construction
come from the predecessor.

## 5. Scope

[EXTENSION.md](EXTENSION.md) derives a written generalization of the
joint formula to other even q from the checked rigidity theorem and
explains why powers of two behave differently. That extension is not
presented as a Lean proof. [CHECKS.md](CHECKS.md) separates all kernel,
written and finite-search claims. This is a law of these passive sources
under deterministic worst-case prediction, not a general theorem about
all dynamical systems or an active-control experiment.
