# Q2: the best unwrapped phase tap can be a wrapped alias

**Result.** On one calibrated quadratic clock and a controlled signed frequency
step, the best extra tap from the lifted, exact-input experiment becomes
**useless** when phases are available only modulo one turn. A different
position gives a sharp positive phase separation; it requires the same one
extra acquisition, not another clock or more readings. For the declared
continuous placement menu the optimum is \(|x|=1/\sqrt2\); on the physical
hundred-step nominal grid with the specified clock range it is \(|x|=0.71\).
The result below gives an exact combined phase-error threshold when the
baseline errors are small enough not to admit new integer windings.

## Model and allowed reads

Use [eabd65a](https://github.com/20171806011/EM-FloatFormer/commit/eabd65a)
with its exact SI end timestamps at nominal coordinates \(-1,1\),
and clock family
\[
 t_\kappa(x)=H(x+1)+\kappa(1-x^2),\quad |\kappa|\le K<H/2 .
\]
The local sample scale is seconds per nominal unit and remains positive.
The two controlled hypotheses are fixed physical frequency \(F\) (flat)
and an ideal continuous-phase step \(F-k\to F+k\) at the same
receiver-nominal trigger \(x=0\), with \(F>k>0\) in SI Hz.
Use the specific calibrated area \(A=kH=1\) turn initially.
The signal is continuous in phase, with one unknown origin per world
shared across every tap; independent phase resets are not allowed.
The fixed base phase taps are at \((-1,0,1)\).
Both placement designs get exactly one additional target phase at either
side's nominal coordinate \(x\); no extra SI stamp, no lift verification,
and no other physical tap are available in this comparison.

Each report is a wrapped unit phasor, with an adversarial circular phase
error of radius \(\eta_0\) at each base tap and \(\eta_1\) at the extra tap,
in **turns**. Equivalently use an angle in \(\mathbb R/\mathbb Z\) with
circular norm \(\|z\|_\mathbb T=\min_{n\in\mathbb Z}|z-n|\); the
proof uses no particular branch of angle reconstruction. Joint errors
are a product of closed circular bounds; this is not a claim of
statistical independence or of arbitrary additive I/Q errors.
Define \(B=\lfloor FK\rfloor\), and assume \(B\ge2\).

## Exact windings and phase margin

Let \(b,c\) be the flat/step clock coefficients. With phase origin
subtracted at \(x=-1\), step-minus-flat underlying phase differences at
the base taps are
\[
 D_{-1}=0,\quad D_0=F(c-b)-A-kc,\quad D_1=-2kc .
\tag{1}
\]
For exact wrapped base phases, a shared report demands \(D_0,D_1\in\mathbb Z\).
Since \(2kK<1\) (also implied by \(A=kH=1\) and \(K<H/2\)), \(D_1=0\)
and \(c=0\). Write \(n=D_0\) and \(j=n+1\). Then \(b=-j/F\) and the
admitted choices are precisely \(j=-B,\ldots,B\). These are realized
by actual clocks in the declared family, not a loose bound on the
number of possible cycles. In particular the exact lifted result
would keep only \(n=0\), or \(j=1\).

Writing \(s=|x|\), direct integration on each side of the split in these
potentially identical worlds gives an extra-tap difference, modulo 1,
of
\[
 p_j(s)=s-js^2,\qquad
 M_B(s)=\min_{-B\le j\le B}\|p_j(s)\|_\mathbb T .
\tag{2}
\]
The unreduced difference is \(j-1+s-js^2\); \(j-1\) is an integer.
At \(s=1/2\), the lifted branch \(j=1\) gives \(1/4\) turn, its maximum,
but \(j=2\) gives zero and \(j=-2\) an integer. More phase accuracy at
that tap cannot help.

**Sharp continuous placement.** The unique maximum in \(s\in[0,1]\) is
\[
 s_*=\frac1{\sqrt2},\qquad M_B(s_*)=s_*-\frac12
       =\frac{\sqrt2-1}{2}.
\tag{3}
\]
At \(s_*^2=1/2\), even and odd \(j\) give only two residues, \(s_*\) and
\(s_*-1/2\), so the latter is the smaller circular distance. An upper
bound at all other \(s\) already follows using \(j\in\{-1,1,2\}\):
- On \([0,1/2]\), \(j=2\) yields \(s-2s^2\in[0,1/8]\) by completing the
  square.
- On \([1/2,5/8]\), its absolute value \(2s^2-s\) increases to
  \(5/32<s_*-1/2\).
- On \([5/8,s_*]\), \(j=-1\) yields \(s+s^2\) with distance from integer
  \(1\) bounded by \(s+s^2-1\), increasing to \(s_*-1/2\).
- On \([s_*,1]\), \(j=1\) yields \(s-s^2\), strictly decreasing from
  \(s_*-1/2\).

Thus (3) holds for every finite admitted integer range \(B\ge2\).
Each sign of \(x\) attains it. It does not assume equally spaced
physical sample times.

## Exact error gate for the same placement problem

Sufficient to keep the base-report winding candidates within their
noiseless set are the strict guards
\[
     2kK+4\eta_0<1,\qquad
     FK+2\eta_0(F/k+1)<B+1 .
\tag{4}
\]
Under (4) the sharp condition for a robust decision with this one extra
tap is
\[
                   \boxed{M_B(s)>2(\eta_0+\eta_1).}
\tag{5}
\]
Here \(\eta_0\) bounds each base phase *tap*, not independent versions
of differences formed with the same tap. To prove sufficiency, suppose
two worlds share a base report. Choose the difference of origin
\(\beta\) modulo one with \(|\beta|\le2\eta_0\), and choose the boundary
residual lifts
\[
 e_0=\beta,\quad e_1=\beta+D_0-n,\quad e_2=\beta+D_1-m,\qquad
 |e_i|\le2\eta_0 ,
\]
where \(n,m\) are integers. The first inequality of (4) forces \(m=0\)
since \(|m|\le2kK+4\eta_0<1\); it then gives \(k|c|\le2\eta_0\).
Using
\(Fb=(F-k)c-A-n-(e_1-\beta)\) in (1), the second inequality of (4)
forces \(|n+1|\le B\). This argument does not assume exact zero
curvature in the noisy candidate worlds.

For \(s=|x|\), \(w=1-s^2\), the underlying difference including origin
at the extra tap is, modulo one,
\[
 \begin{cases}
  p_j(s)+w\,e_1+s^2e_0,& x\le0,\\
  p_j(s)+w\,e_1+s^2e_2,& x\ge0 .
 \end{cases}
\tag{6}
\]
For example, on the left the curvature term \((F-k)c-Fb\) equals
\(A+n+e_1-\beta\). On the right it is larger by \(2kc\) but the
step phase subtracts \(2kc\) at the right endpoint; this yields the
\(e_2\) term shown. The expressions are convex combinations of the
**actual** base residuals, permitting at most \(2\eta_0\) loss in
circular distance. Using an independent error box on sample differences
would not give this exact compensation.

For necessity choose a noiseless base alias \(j\) attaining \(M_B(s)\).
An origin shift of magnitude at most \(2\eta_0\) can move its extra
difference toward the nearest integer, reducing it by
\(\min(2\eta_0,M_B(s))\). At the base taps this shift is absorbed by the
two worlds' bounded angular errors. When (5) fails, the new residual
has distance at most \(2\eta_1\) and the circular midpoints give a common
report for the extra tap as well. Equality is a failure. Above (5), the
two physically allowed report sets are disjoint, so one may decide by
checking which alternative has a compatible clock and phase origin.
The possible new windings outside (4) are not characterized here.

## Locked finite hardware menu and margin

Let \(H=1\) ms, \(F=100\) kHz, \(k=1\) kHz, \(K=20\,\mu\)s,
so \(FK=2\), \(A=1\), and the local seconds-per-unit scale varies by at
most 4% from nominal. Let the extra tap be on the known
\(s=i/100,\ i=0,\ldots,100\) grid. By (2), the exact best
magnitude is \(s=0.71\), with \(M_2=0.2059\) turns. The finite count
is checked explicitly in Lean and by replay; also analytically,
up to \(s=0.70\) the first three branch bounds used in (3) never exceed
\(0.70+0.70^2-1=0.19\); the fourth bound for \(s\ge0.71\) is maximized
at \(0.71\). At \(s=0.71\) the five distances for \(j=-2,\ldots,2\)
are \(0.2818,0.2141,0.29,0.2059,0.2982\).

With \(\eta_0=0.001,\ \eta_1=0.10\) turns, (4) holds and the threshold
in (5) is \(0.202\). The \(0.71\) tap passes and \(0.50\) aliases;
\(0.25\) only supplies \(1/8\) turn of margin. For the \(0.50\) failure
take \(j=2\): the two exact base phase strings are \((0,98,200)\) and
\((0,99,200)\) turns, while the added positive-side taps are \(148.5\)
and \(149.5\) turns, respectively. Their four unit phasors coincide
without using any noise. If \(\eta_1=0.102\) instead, every tap on
the 100-step grid fails; an ideal \(1/\sqrt2\) tap still passes. Thus
phase precision and available time positions cannot be interchanged
even in this small fixed clock family.

This choice also tolerates a narrow calibration mismatch, without
requiring knowledge of a more precise step area in either arm: fix the
same \(F,H,K,\eta_0,\eta_1\) and allow \(k\in[990,1010]\) Hz for the
step. The flat history is unaffected. One still has
\(2kK+4\eta_0<1\) and
\(|1+n|\le FK+2\eta_0(F/k+1)+|A-1|<3\).
At fixed \(n\), the exact-extra polynomial
\(A s(1-s)+n(1-s^2)\) changes by at most
\(|A-1|/4\le0.0025\) from the nominal one, so the \(0.71\) margin
remains above \(0.202\) even with the same residual budget in (6).
At \(0.50\), one of \(n=1\) (if \(A\le1\)) and \(n=-3\)
(if \(A\ge1\)) remains an exact base alias; its extra difference is
within \(0.0025\) turns of an integer and fails the same error gate.
This is a small robust acceptance region, not a global unknown-step
or clock-drift estimation theorem.

## Reproduction and scope

Compared with [7ee4667](https://github.com/20171806011/EM-FloatFormer/commit/7ee4667),
this concerns a drift-induced competing target history and its sparse
in-epoch coherent tap, not choosing an SI delay between two fixed
frequency bands. Integer-valued polynomial phase aliases are established
in [McKilliam & Clarkson, 2009](https://doi.org/10.1109/TSP.2009.2026511);
the result here is the exact shape-specific placement and phase-error
threshold under the specified piecewise signal/clock hypotheses.
No real instrument is shown to satisfy the clock family, the coherent
origin assumption or the angular-error bounds. A reference phase reset,
unknown LO excursion or extra hidden data channel is a different protocol.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true WrappedGuard.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 12 integer-core facts: the winding polynomial,
conserved residual interpolation, its error bound, integer support,
parity and quadratic comparisons, and the exact finite-grid optimum and
fixture inequalities. The real-valued clock/phase reduction, continuous
placement proof and circular minimax argument are written above, not
formalized end-to-end. Rational replay integrates the two candidate phases
directly, verifies 1,010 shape comparisons, the raw 101-slot optimum,
shared uncertain-base cases and an exact threshold-contact report. No
recording, model output, energy or hardware test was produced.
