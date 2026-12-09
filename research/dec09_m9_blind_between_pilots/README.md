# M9: a slope receipt moves the safest sole interior pilot off center

**Decision.** Suppose independently qualified calibration on the *new device*
has already fixed the signed residual at both band edges and its derivative
at the left edge. If one additional coherent scalar comes back equal to
both edges, a smooth unseen dip can still rule out *every* nonzero uniform
positive write. For a left slope of zero and a hard curvature bound, the
sharp placement against this flat report is not the midpoint: it is
\((1+2\sqrt2)/7\) of the band from the left. At residual \(c=M/36\),
an ordinary midpoint report of \(c\) cannot certify a write. A preselected
pilot at \(11/20\), with exactly the same flat report and budget, can.

## Receipt, loss, and what this does not say

Normalize the selected physical band to \(x\in[0,1]\). Let \(f(x)\) be a
calibrated **signed** error before writing (e.g. the in-phase residual relative
to an independently fixed coherent gain convention), not a power magnitude.
The new receiver has the same validated operating condition during these
measurements. The already supplied exact receipts are \(f(0)=f(1)=c>0\)
and \(f'(0)=0\), where the derivative is of the new receiver's residual in
the normalized frequency coordinate. That derivative requires independent
qualification; an old receiver having a flat edge, two matching endpoint
values, or a nominal filter model does not supply it. The known shape
restriction is \(f\in C^{1,1}\), \(|f''|\le M\) a.e., with \(M>0\).
If the physical band has width \(B\) Hz and curvature is bounded by \(L\)
in Hz coordinates, then \(M=L B^2\).

One exact pilot \(a\in(0,1)\) is selected after those old receipts, before
its own report. This result conditions on \(f(a)=c\). It minimizes the
conditional worst blind dip over the declared continuum of allowed sites,
not an average over possible nonflat reports and not a policy claiming it
can always find a safe write. No derivatives at the interior pilot or
elsewhere are read. The edge anchors and derivative are a common fixed
cost for both designs, not supplied for free by the single additional
scalar. A physical phase reset, unknown receipt bias, finite pilot error,
or a weaker/nonvalidated curvature constraint requires a different
uncertainty class. Duplicate edge probes are excluded. This is a
calibrated scalar continuum model, not a claim of a measured receiver
response or of exact finite-FIR realizability of its piecewise extremizers.

Consider only an allowed frequency-uniform scalar correction \(p\in[0,P]\),
where \(P>0\) is a prequalified noninterference cap. The new residual is
\(f(x)-p\); the intended guarantee is *strict pointwise* squared-error
gain on this band, not a weighted average or a claim about other tasks.
Since the gain is \(2p f(x)-p^2\), a strictly positive uniform guaranteed
write exists iff
\[
m(a):=c-MR(a)>0,\qquad
R(a)=\sup\{\|g\|_\infty: g(0)=g(a)=g(1)=g'(0)=0,\ |g''|\le1\}.
\]
The compatible class is symmetric and an extremizer below is attained,
so \(m(a)\) is the exact compatible minimum of \(f\) at some frequency.
If \(m(a)>0\), choose \(p=\min(P,m(a))\); the exact guaranteed gain is
\(2p m(a)-p^2\). If \(m(a)\le0\), any \(p>0\) harms a compatible
frequency, including at equality. A negative write fails already at the
endpoints when \(c>0\).

## Exact blind-dip radius and placement

Write \(b=1-a\), \(k=1-1/\sqrt2\), \(h=\sqrt2-1\), and
\(a_*=(1+2h)^{-1}\). Then
\[
R(a)=
\begin{cases}
(s+d)^2-s^2/2,&0<a\le a_*,\quad
s=ha,\ d=b-\sqrt{b^2/2+sb},\\
\big[a/(1+a)-(1+a)/8\big]^2,&a_*\le a<1.
\end{cases}
\]
The branch formulas agree at \(a_*\). The first decreases strictly there
and the second increases strictly away from it. The minimum is
\(R(a_*)=(1-a_*)^2/8=(11-6\sqrt2)/98\).

**Left side.** All left profiles have zero initial value and slope and
zero final value. The two-acceleration profile \(+1,-1\) with switch at
\(ka\) closes at zero, ends with slope \(-ha\), and peaks at
\(2ka\) with height \(k^2a^2\). Its negative gives \(+ha\).
These two slopes are extremal. For example, subtract an arbitrary
profile from the positive extremizer. The difference is convex before
the switch starting with value and slope zero, then concave until its
zero endpoint. It is nonnegative everywhere, hence has final derivative
at most zero. The left profile's final slope is therefore at least
\(-ha\), and reflection gives the other inequality. Every slope in this
interval is attainable by scaling one of the profiles. Closing the
right arc of length \(b\) also forces \(|g'(a)|\le b/2\), by integrating
the acceleration bound twice from \(a\). Conversely a quadratic on the
right closes with any such slope.

If \(a\le a_*\), \(ha\le b/2\), so the left upper envelope just found is
attainable with a closing right quadratic. If \(a\ge a_*\), modify the
left extremizer to end with the most negative permitted slope \(-b/2\).
Set \(\ell=(a+b/2)/2=(1+a)/4\) and
\[
p_L=a-\ell/2-a^2/(4\ell)=a/(1+a)-(1+a)/8,\qquad q_L=p_L+\ell.
\]
Use accelerations \(+1,-1,+1\) with switches \(p_L,q_L\).
Here \(\ell/a\in[1/2,1/\sqrt2]\), so \(p_L>0\), \(2p_L\le q_L\le a\).
Integration gives
\[
g(a)=a^2/2-\ell(2a-2p_L-\ell)=0,\quad g'(a)=a-2\ell=-b/2.
\]
Subtract an arbitrary admissible left profile. The difference is convex
on the first and last parts and concave between them. It starts at
value/slope zero and ends at zero with slope at most zero; each convex
end part is therefore nonnegative (using its outer tangent). Concavity
between the two joins gives nonnegativity there too. Thus the proposed
profile is an upper envelope. Its middle expression equals
\(p_L^2-(x-2p_L)^2/2\). The last convex segment cannot exceed its
endpoint values. The peak is exactly \(p_L^2\). Join to a right
quadratic with acceleration \(+1\) and initial slope \(-b/2\) to close
the entire trace.

**Right side.** With prescribed slope \(s'\in[-b/2,b/2]\), measured from
its left endpoint, the upper envelope uses \(+1,-1\) and switch
\(d(s')=b-\sqrt{b^2/2+s'b}\). It has
\[
G_{s'}(x)=s'x+x^2/2-(x-d(s'))_+^2,\qquad G_{s'}(b)=0.
\]
The same convex-then-concave difference against any feasible trajectory
of that initial slope proves the envelope. At each fixed \(x\in[0,b]\)
it is nondecreasing in \(s'\): if \(x\le d\), the derivative in \(s'\)
is \(x\); otherwise it is \(d(b-x)/(b-d)\ge0\). The endpoint
\(s'=-b/2\) follows by continuity. Thus select \(s=\min(ha,b/2)\),
attainable by a scaled left profile. Its peak occurs at \(2d+s\), with
height \((s+d)^2-s^2/2\): for \(0\le s\le b/2\),
\(2d+s\le b\) follows from
\((b+s)^2\le4(b^2/2+sb)\). At \(a\ge a_*\) this is the ordinary
\(b^2/8\) parabolic radius, with \(d=0\).

Both constructions join with *matching value and first derivative* at
the pilot. Since their derivatives are Lipschitz with constant 1 on
each segment and continuous across every join, the joined function is
globally \(C^{1,1}\) with the same bound. These are signed peak
envelopes: by symmetry the same magnitudes can be dips. One need not
attain the extreme at every frequency simultaneously.

**Placement.** At \(a_*\), \(ha_*=b/2\) and \(k a_*=b/(2\sqrt2)\),
so both sides have height \(b^2/8\). For \(a\ge a_*\),
\(p_L'(a)=1/(1+a)^2-1/8>0\), while the right height \(b^2/8\)
decreases. For \(a\le a_*\) the left height \(k^2a^2\) increases,
whereas the right height decreases. To see the latter, put
\(v=\sqrt{1/2+s/b}\in[1/\sqrt2,1]\). With \(s=ha\) and \(b=1-a\),
\[
\frac{d}{da}(s+d)=-(1-h)+\frac{1-h+s/b}{2v}<0.
\]
Indeed \(F(v)=(1-h)(2v-1)-v^2+1/2\) is concave, with positive values
\((2-\sqrt2)(\sqrt2-1)\) and \(3/2-\sqrt2\) at the two endpoints.
Since \(s+d>0\) and \(s\ge0\) increases, the right peak decreases
strictly. Taking the larger side proves the piecewise formula and
unique optimum.

## Rational same-budget falsifier

Take \(a=1/2\). On the first half use \(g(x)=-x^2(1/2-x)/2\), with
\(g''=-1/2+3x\in[-1/2,1]\) and outgoing slope \(1/8\).
On the right use acceleration \(+1\) for \(1/16\), then \(-47/49\)
for the remaining \(7/16\); with initial slope \(1/8\) this arc closes.
The right peak has height \(169/6016>1/36\). Consequently the flat
receipt is consistent both with the perfectly positive constant and
with \(f=c-Mg\) having a genuinely negative point. Merely adding a
midpoint observation cannot resolve this write at this margin.

At \(a=11/20\), use even the simpler side bounds
\(R\le\max\{k^2a^2,b^2/8\}\), not the coupled exact formula.
Using \(\sqrt2>7/5\) gives \(k<3/10\). Hence both bounds are below
\(1/36\), with certified residual at least \(199M/360000>0\).
The midband design rejects while this rational design can safely
perform a nonzero write; no improvement is ascribed to more pilots,
fresh training, or better numerical precision.

## Relation to existing work and verification

The repo's [original M9](https://github.com/20171806011/EM-FloatFormer/commit/b496c3d8690f0a5983498ed699979d78ea6e1bb6)
already gives an endpoint curvature-chord bound, and the
[discrete energy gate](https://github.com/20171806011/EM-FloatFormer/commit/38526246ce224764be48cb3d7f2afe757fd1dc9d)
and [fixed subset DP](https://github.com/20171806011/EM-FloatFormer/commit/bac4dc44aff45b4eb6faed6b712f3efece2d7614)
solve a different integer spectral threshold. The
[transfer cone](https://github.com/20171806011/EM-FloatFormer/commit/67d3ff766277cc1e664b1a362955fb010e974b7b)
and [pre-write signed crossed probe](https://github.com/20171806011/EM-FloatFormer/commit/de6b3d333ff33cec3188b24b6c0c06b4256a707c)
change the certified update under bounded misspecification or finite
coupled worlds. The [passive FIR blind pilot](https://github.com/20171806011/EM-FloatFormer/commit/b3b08db408906c41da5aa76116d5051b0f5d7be7)
uses separate spectral-factor ambiguity with exact complete power.
Here weighted integration of *bounded curvature with one-sided Hermite data*
changes the placement of a single extra ordinary pilot used to certify
a band-wide write. Piecewise saturation of curvature is classical
optimal recovery, not a new spline method; see
[Micchelli, Rivlin and Winograd, The Optimal Recovery of Smooth Functions](https://research.ibm.com/publications/the-optimal-recovery-of-smooth-functions).

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true PilotClamp.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact standard-library replay integrates the joined controls and
takes all piecewise extrema in \(\mathbb Q(\sqrt2)\), covering 402
parameter checks including the branch join, plus the rational
write/no-write pair. Lean 4.19 checks ten named facts: cleared-integer
switch/closure and peak identities, gain monotonicity and strict gate
sign, exact rational separating inequalities and the second branch's
monotonicity identity. Only the axioms shown in the receipt
(propext, Quot.sound, or none) are used. The convex/concave envelope,
derivative arguments, global minimax, and calibration receipt semantics
are written, not end-to-end Lean. No held recordings, physical
acquisition, host run, or measured receiver improvement.
