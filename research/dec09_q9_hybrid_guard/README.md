# Q9: a noisy guard can make disconnected old calibration labels optimal

**Result.** On the same common-I/Q-offset fixture, allow both an old calibration
label and one genuinely new noisy guard quadrature. The exact hybrid label
count is determined below throughout the one- and two-color positive regimes,
and in a nontrivial three-color regime. At fixed amplitudes and correlated
precision \(h=2\eta_C=D/4\), **three labels suffice for both signs at every
\(0<D\le1\)**, while every encoder with contiguous label fibers already needs
\(\lceil5/D+1/2-D/64\rceil\) labels on the positive band alone. Neither the
guard alone nor the largest pairwise conflict clique explains three: at
\(D=1\) an induced seven-cycle forces it even though no three states are
pairwise incompatible.

## Information and release rule

Keep the source, write envelope, losses, and two genuine scalar probe types
from [the one-I/Q-register theorem, 5b5fbef](https://github.com/20171806011/EM-FloatFormer/commit/5b5fbef).
In particular \(c\in[-U,-L]\cup[L,U]\), \(0<L<U\), is the real quadrature
shared by two independently validated conjugate held phasors with identical
baseline power \(R^2\). One separate **paid** signed target read resolves
\(a\in\{-A,A\}\) with error bound \(\eta_T<A\); the old encoder must not know
that sign. A physically acquiring guard reports \(y=c+e\), \(|e|\le\eta_C\).
There is no virtual read, and no statistical independence is used in these
closed deterministic error boxes. In addition the old cache retains one
deterministic label of the actual calibrated \(c\), with an authenticated
receipt that it still applies at the write epoch. If that continuity fails,
the old label does not restrict the current \(c\) in this model.

For this calculation require \(0\le D<m(m+2L)\), \(m\le2L\),
\(B=\min(W,2A-m)\ge2U\), and \(W\le2\sqrt{R^2-U^2}\), as before. The policy
must secure intended gain \(G=2Am-m^2>0\) on every aligned world \(ac>0\)
without either old power changing by more than \(D\) on the same transcript.
On an unaligned world abstention (no write) is the valid branch. Write
\(h=2\eta_C\); a report and label together define the actual fiber
\[
\mathcal F(j,y)=\{c:\;j(c)=j,\quad y-\eta_C\le c\le y+\eta_C\}.
\]
By the previous result, a usable nonempty fiber must have one sign and squared
magnitude diameter at most \(D\). This is both necessary and sufficient, not a
ruling based on an observed true \(c\) that the writer does not have. For one
sign opposite to the revealed target, abstain; for an aligned fiber use the
horizontal write whose magnitude is the sum of the smallest and largest
compatible magnitudes (infimum and supremum if endpoints are not attained).
A mixed-sign fiber is fatal: the same label/report with a chosen target sign
has both a required-release world and an oracle-infeasible world.

For two old states their guard-report intervals have a common point exactly
when their real-coordinate distance is at most \(h\). Thus single-label
conflicts join those pairs at distance at most \(h\) that have either opposite
signs or squared magnitudes differing by more than \(D\). Assigning different
labels to every conflict is exact: any two states in the **same actual**
fiber already have a common guard report, and if every such pair has the
same sign and power difference at most \(D\), then the whole fiber satisfies
the stated diameter/sign condition, with no convexity assumption. Conversely
a conflicting pair alone suffices to force failure at a shared report. This
pair criterion for whether a fiber is *valid* does not imply that its clique
number controls the number of labels needed across *all* possible reports.

## Exact low-label frontier on the positive band

First suppose \(D>0\). Let \(\chi_+\) be the minimum labels on \([L,U]\),
allowing arbitrary cells. One label suffices exactly when
\[
D\ge S:=U^2-\max(L,U-h)^2.
\tag{1}
\]
For ordered \(x<y\) with \(y-x\le h\), the largest possible square difference
at fixed \(y\) is \(y^2-\max(L,y-h)^2\), which is nondecreasing in \(y\)
and is attained at \(U\). This includes \(h=0\). If \(D=0<h\), even a short
positive interval of diameter at most \(h\) has a distinct conflict for
every pair; no finite labels suffice. If \(\eta_C=0\), the exact guard needs
no cached label information, even at \(D=0\).

In the nontrivial positive case \(0<D<S\), put
\[
a_0=\max\{L,(D-h^2)/(2h)\},\qquad
X=\sqrt{U^2-D},\qquad F=\sqrt{a_0^2+D}.
\]
Then \(a_0<X<U\) and \(L<F<U\). Here the symbol \(a_0\) is a **calibration-band
boundary**, not the new target residual \(a\). We have
\[
\boxed{\chi_+=2\ \Longleftrightarrow\ X\le F;\qquad
       \chi_+\ge3\ \Longleftrightarrow\ X>F.}
\tag{2}
\]
To see this, split incident points into the sets \(P\) with a higher
conflicting neighbor and \(Q\) with a lower one. In fact
\[
P=[L,X)\cap\big((D-h^2)/(2h),\infty\big),\qquad Q=(F,U].
\tag{3}
\]
For a higher neighbor, the condition is that \(\sqrt{x^2+D}\) be
strictly less than both \(U\) and \(x+h\), which gives \(P\).
The condition remains unchanged if the report distance is required to be
strictly less than \(h\): one can move the higher neighbor toward \(x\)
slightly while preserving the strict power difference. The analogous
inward move works when fixing the upper endpoint.

For \(y\in Q\)'s claimed interval \(y>F\), set \(q=\sqrt{y^2-D}>a_0\).
If \(y\le h\) then \(q>y-h\) directly. If \(y>h\), the same inequality is
equivalent to \(y>(D+h^2)/(2h)\). With \(x_0=(D-h^2)/(2h)\ge0\), this follows
from \(y>F\ge\sqrt{x_0^2+D}=x_0+h\); with \(x_0<0\), it follows from \(y>h\).
Thus a lower neighbor \(x\) can be chosen strictly between
\(\max(a_0,y-h)\) and \(q\). Conversely any lower neighbor must lie in
\(P\) and have \(y>\sqrt{x^2+D}\ge F\). This proves (3), including its
open boundaries.

Each incident point has a strict-distance, strict-power edge to some fixed
neighbor. A relative neighborhood of that point therefore shares the same
neighbor. A **two-label** assignment must be locally constant on the
incident set: every point in that neighborhood has the opposite label
from its common neighbor. If \(P,Q\) overlap, their union is an interval and
hence connected, so that locally constant labeling would give the same
label to the two endpoints of an edge. No measurability assumption on
labels is needed. If they are disjoint, the \(P,Q\) roles themselves give
two labels (isolated points are free). Equality \(X=F\) is thus on the
two-label side.

For an explicit three-label region set \(w=U-X>0\). Any half-open stripe
of width \(w\) contains only square-compatible points: for \(x<y\le U\)
with \(y-x\le w\),
\(y^2-x^2\le2Uw-w^2=D\).
Repeat \(k\) stripe labels periodically along the axis. Distinct stripes
with the same label have distance **strictly** greater than \((k-1)w\)
between any two of their points, thanks to their half-open right ends.
Intersect with the source afterward (a grid-aligned \(U\) keeps its
ordinary floor stripe, even if it gives a singleton). Therefore
\(k=1+\lceil h/w\rceil\) colors work. In particular when \(X>F\) and
\(h\le2w\) the exact \(\chi_+\) is three. Periodic stripe constructions on
lines are classical (see [Eggleton, Erdős and Skilton, *Colouring the real
line*](https://doi.org/10.1016/0095-8956(85)90039-5)). The result specific to
this interface is the **power-varying** role threshold, closed signed
transitions, and comparison to *all* contiguous bins. The theorem does
not assert an exact unrestricted \(\chi_+\ge4\) formula.

## Across signs: exact when the positive band needs at most two

For \(h<2L\) no opposite-sign pair can share a report, so any positive
palette can be reused unchanged on the negative band. If \(\chi_+=1\)
the full count is one for \(h<2L\), two for \(h\ge2L\).
When \(\chi_+=2\), the exact full signed count is
\[
\boxed{
\begin{cases}
2, &h\le F+L,\\
3, &F+L<h\le 2F,\\
4, &h>2F.
\end{cases}}
\tag{4}
\]
Here \(F\) is computed from the actual \(h,D\), so these are conditions in
the parameter plane, not endpoints at a fixed constant independent of \(h\).

- If \(h\le F+L\), every cross-confusable pair has both magnitudes
  \(\le F\). On the positive band mark \(Q\) one color and its complement
  another, and flip these colors on the negative band. Any cross edge
  has different colors. This includes the guard reports that touch at
  \(h=2L\): for example \(-L\) and \(+L\) must receive different labels
  even though the rest of the palette can be shared.
- If \(F+L<h\), choose a right-role \(y\le h-L\) and its lower neighbor
  \(x<y\). The states \(x,y,-L\) form a triangle. If also \(h\le2F\),
  share the upper-role color across signs and keep two distinct remaining
  colors, one per sign. Any two upper-role magnitudes sum to \(>2F\),
  which excludes a cross conflict even at equality \(h=2F\).
- If \(h>2F\), choose a right-role \(y\le h/2\) and lower neighbor \(x\).
  The four states \(x,y,-x,-y\) form a clique. Two disjoint two-color
  palettes attain four.

Thus an overlapping guard need not force a separate sign bit for every
cached message. For \(L=1,U=3,D=4\) and each \(h\in\{3,7/2,9/2\}\),
\(F=X=\sqrt5\) and the exact full counts are respectively \(2,3,4\),
although the positive-only problem is unchanged. These values obey the
physical cap, for example with \(A=5,m=2,W=6,R=5\). On the three-label
branch the shared high label still has nonoverlapping signed reports;
other labels are split.

## Disconnected labels are not merely a nicer binning convention

If \(D<S\) and every positive label fiber must be connected, the exact
positive count is
\[
C_{+,{\rm contig}}=\left\lceil (U^2-a_0^2)/D\right\rceil.
\tag{5}
\]
Indeed, inside the active \((a_0,U]\), any interval cell with infimum
\(\ell\) and supremum \(u\) satisfying \(u^2-\ell^2>D\) has a conflict:
choose a left point \(x\) close to \(\ell\); then
\(\sqrt{x^2+D}<\min(u,x+h)\). A point slightly above that square-root
threshold is still in the same interval and is a conflicting neighbor.
Consequently the squared length of each interval cell restricted to
\((a_0,U]\) is at most \(D\); covering forces (5). For the upper bound,
use adjacent squared bins in that interval, and put the unused low prefix
into the first bin. If \(a_0>L\) the prefix through \(a_0\) is isolated
(all its points have no higher neighbor and all points below them also
have no higher neighbor); if \(a_0=L\) there is no prefix.

**Fixed fixture.** Set \(L=1,U=3,A=4,m=1,W=6,R=5\) and
\(0<D\le1,\,h=D/4\), in the declared calibrated units. Now
\[
a_0=2-D/8,\qquad F=2+D/8<\sqrt{9-D}=X .
\]
Three labels are necessary by (2). They suffice even using rational stripe
width \(D/6\), because two points in any stripe differ in square by at
most \(6(D/6)\), and the gap after repeating three stripes is \(>D/3>h\).
Since \(h<2L\), both signs use these same three labels. Equation (5) gives
\(\lceil 5/D+1/2-D/64\rceil\) contiguous labels on just the positive band.
At \(D=1\): three vs six; at \(D=1/2\): three vs eleven; at \(D=1/4\):
three vs twenty-one. At every \(D\) in this family, guard alone fails
(\(S=3D/2-D^2/16>D\)); without any guard the earlier cache-only theorem
requires \(2\lceil8/D\rceil\) labels. Ambiguous target sign is not being
hidden in the old label: its read is the same paid read in all arms.

The finite, exact lower-bound witness at \(D=1\) is the cycle through
\[
(83,91,85,93,87,95,89)/32
\]
in the displayed order, closing back to \(83/32\). Along each edge
distance is at most \(1/4\) and power differs by strictly more than 1;
these seven vertices induce just the cycle. In the entire fixture every
conflicting positive edge has length \(>D/6\) and \(\le D/4\).
In a closed odd walk of length three or five, one direction comprises
at least two or three such steps, respectively, while the opposite
direction has at most one or two; the two total distances cannot be equal.
Thus there is no triangle or five-cycle, and at \(D=1\) the odd girth is
seven. Three labels are not inferred from three simultaneous incompatible
guard states. Pairwise overlap remains the exact correctness test for a
*given* label; the cycle is a constraint across different reports.

The stripe decoder need not scan a continuous set: intersect the
report's short interval with the predeclared label stripes, work in the
single compatible signed band, and take the extremes of that intersection.
In the fixed 3-label fixture any such interval can meet **at most one**
stripe of the same color, so the decoder uses simply the clipped interval
within that one stripe. Half-open endpoints use suprema as above.
For other label laws finite word selection, receipt integrity, encoded
epoch stability and physical read accuracy remain deployment conditions;
there was no capture, hardware measurement, host run or timing study.

## Replay and formal boundary

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true HybridGuard.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 kernel checks the scaled-integer shared-report equivalence,
support/stripe/cross-sign inequalities, the finite induced C7 and its
two-color impossibility (14 exported statements). The continuous
local-constancy, endpoint geometry and interval-cover argument are
given in the written proof, not formalized over the reals. The rational
oracle constructs guard intervals and powers directly, tests both signed
palettes and independent finite lower witnesses, and independently
optimizes connected cells on sampled grids. Its output is synthetic
verification, not a device score.
