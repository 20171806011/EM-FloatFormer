# Q2/Q4: which timestamp distinguishes a frequency step from clock curvature?

**Result.** Two exact SI end timestamps and three exact coherent target phase
taps can leave a genuine frequency step indistinguishable from a constant
frequency on a mildly drifting clock. A third time measurement is useful
according to its temporal load \(1-q^2\), not just its precision or its
existence. We give a sharp joint timing/phase-error criterion, including
contact at equality. In one controlled fixture only a timing observation
in the central half of the nominal epoch suffices, while one closer to
the end still fails. A different physical control, an extra coherent
target phase at a new interior time, can also resolve the ambiguity when
the original three phases are exact.

## Declared experiment, units, and receipts

- The nominal sample coordinate is \(x\in[-1,1]\). Two independently
  paired, exact external timestamps set \(t(-1)=0,t(1)=2H\) in **SI
  seconds**. Within this one epoch assume the after-calibration clock family
  \[
  t_\kappa(x)=H(x+1)+\kappa(1-x^2),\qquad |\kappa|\le K<H/2.
  \]
  Its local clock scale \(t_\kappa'(x)=H-2\kappa x>0\) is affine in
  nominal coordinate and has units seconds per nominal unit. The reciprocal
  sampling rate is not asserted affine in physical time. This is an
  independently certified clock model, not inferred from the two end stamps.
- Observe only the target's unwrapped phases at \(x=-1,0,1\), in turns,
  to per-tap error at most \(\eta_\phi\). They share one unknown phase origin
  within the epoch; there is **no independent reset** across the split.
  The bounded tap errors are an arbitrary product box, not statistical
  independence and not an independent box on the two phase increments
  (which share the \(x=0\) observation). No missing index, wrap/lift ambiguity
  or uncalibrated moving LO is included. The fixture is analytic I/Q with
  an independently known lift or sufficient between-tap guard to reconstruct
  it; adding a common integer to every tap is immaterial.
- The fixed controlled alternatives are a constant calibrated center
  frequency \(F>0\) and a predeclared signed change \(F-k\to F+k\),
  \(0<k<F\), all in SI Hz. The same split is supplied as a known **nominal**
  trigger at \(x=0\), not as an extra independently measured SI time.
  The signal phase is continuous through the trigger. No claim is made
  about estimating arbitrary unknown center frequencies or an unknown
  change epoch. The constant/sham and switching alternatives both use the
  same timestamp budget.
- An optional third absolute timing receipt reads \(t_\kappa(q)\) at one
  predeclared nominal coordinate \(q\), with deterministic error at
  most \(\eta_t\) in seconds. It must independently bind that acquisition
  to the same reset-free clock and sample epoch. Copies of an end stamp,
  nominal time metadata, and reference phase without a time/phase bridge
  do not constitute this receipt.

For the ideal instantaneous-frequency step set \(C=0\) below. The same
three-tap formulas hold with a calibrated, finite continuous transition:
\(f(t)=F+k h((t-t_\kappa(0))/\tau)\), where \(h\) is a prescribed odd
bounded transition equal to \(\pm1\) outside \([-1,1]\), and
\(0<\tau<H-K\). In that case the left integral gains a known
\(C=k\tau\int_0^1(1-h(v))\,dv\) turns relative to the ideal step and the
right loses \(C\). Use \(A=kH-C>0\). One may take a smooth odd
monotone transition; the replay includes a continuous linear ramp.
This is a bounded instantaneous frequency model, not a claim of exact
spectral band-limiting and exact constant plateaux simultaneously.

## Exact common-report geometry

Compare a flat world with clock coefficient \(b\) and a step world with
coefficient \(c\), and put \(d=c-b\). Their left and right true phase
increments are respectively
\[
 (F(H+b),F(H-b)),\qquad
 ((F-k)(H+c)+C,(F+k)(H-c)-C).
\]
With both phases referred to the first tap, the step-minus-flat difference
in the **three underlying phase taps** is
\[
 (0,\ Fd-A-kc,\ -2kc).
\tag{1}
\]
Because the coherent phase origin may vary between the two physical
worlds, the two phase report sets intersect exactly when some constant
shift makes all differences at most \(2\eta_\phi\) in absolute value.
Equivalently the maximum minus minimum of (1) is at most \(4\eta_\phi\).
For necessity, compare two interval extrema; for sufficiency, center the
extreme differences about 0 and choose their pointwise common midpoints
as the reported taps. Adding \(kc\) to (1) gives
\((kc,Fd-A,-kc)\), whose span is
\[
 Z(b,c)=k|c|+\max\{|Fd-A|,k|c|\}.
\tag{2}
\]
This feasible-set computation keeps the same middle tap, rather than
silently letting its two uses have separate errors.

The timing receipt adds the exact overlap cutoff
\[
 |t_c(q)-t_b(q)|=(1-q^2)|d|\le2\eta_t .
\]
Combine with \(|d|\le2K\), and set
\(J=\min\{2K,2\eta_t/(1-q^2)\}\) if \(|q|<1\) and such a receipt exists;
otherwise \(J=2K\). Independently specifiable per-tap and timing errors
are assumed (a deterministic joint product set, not a probabilistic
statement). For fixed \(d\) the smallest feasible \(|c|\) is
\((|d|-K)_+\) by intersecting the two clock bounds and is attained.
Negative \(d\) cannot improve (2) relative to \(b=c=0\), and neither
branch decreases past \(d=A/F\). Thus minimize
\[
  k(d-K)_++\max\{A-Fd,\ k(d-K)_+\},\qquad
 0\le d\le \min(J,A/F).
\]
Below \(K\) this decreases; above \(K\) the first branch decreases at
rate \(F-k>0\) and the second increases. The exact optimizer is
\[
 d_*=\min(J,x_*),\qquad
 x_*=\begin{cases} A/F,& A\le FK,\\
                  (A+kK)/(F+k),& A>FK.
      \end{cases}
\tag{3}
\]
Let \(Z_*=k(d_*-K)_++\max\{A-Fd_*,k(d_*-K)_+\}\). The sharp decision
criterion is **\(Z_*>4\eta_\phi\)**. At or below this threshold take the
attaining two clocks and overlapping timing/phase midpoints to exhibit
an identical report. No decoder then guarantees exact classification
(randomization still has worst error at least one half on the shared
transcript). Above it choose the unique feasible alternative: intersect
the timing/clock interval for that alternative with the affine
inequalities that put the spread of its three phase residuals at most
\(2\eta_\phi\). Inconsistent receipts merit a diagnostic, not a label.

In the natural alias regime \(A/F\le K\), (3) becomes
\(Z_*=(A-FJ)_+\). With no third anchor a true step at \(c=0\) exactly
matches the constant-frequency world \(b=-A/F\), including all three
ideal target phases and both exact end timestamps. If \(\eta_\phi<A/4\),
the exact placement/accuracy condition for an interior timing read is
\[
        1-q^2 > \frac{2F\eta_t}{A-4\eta_\phi}.
\tag{4}
\]
For constant timing error the central read maximizes the load; with
slot-dependent error the relevant comparison is
\(\eta_t(q)/(1-q^2)\), not slot order alone. If \(\eta_\phi\ge A/4\),
even a perfectly timed extra anchor cannot compensate for missing
target phase accuracy in this regime.

## Locked example and an alternative real control

Choose \(H=1\) ms, \(F=100\) Hz, \(k=1\) Hz, \(K=20\ \mu\)s,
\(C=0\), \(\eta_\phi=10^{-4}\) turns per tap, and
\(\eta_t=9/4\ \mu\)s. These clocks change the local sample scale by
at most 4%; useful adjacent phase differences are below a half turn
even with the two-tap error envelope.
Equation (4) says exactly **\(|q|<1/2\)**. The center pilot leaves 550
microturns of phase span versus the 400 microturn threshold,
\(q=1/2\) leaves exactly 400, and \(q=3/4\) leaves zero (the timing
intervals overlap even with *exact* target phases). At the half-offset
contact, \(b=-6\,\mu\)s and \(c=0\) permit the common taps
\((1,993,2001)/10000\) turns, with both worlds using phase errors of
magnitude \(10^{-4}\) and timing errors of magnitude \(9/4\,\mu\)s.
In the step world choose the allowed common phase origin \(2/10000\)
turns. This is a direct exact collision, not a slope-fit residual.

Without a new timing read, if the original three target phase taps are
exact, their only competing clocks in the alias regime are
\(c=0,b=-kH/F\) for the ideal step; (1) forces both values.
A genuinely additional target phase tap at \(-1<x<1\), \(x\ne0\),
would see the nonzero step-minus-flat contrast
\[
 kH\,|x|(1-|x|).
\]
It follows by direct phase integration on each side. The two phase
origins already agree because the first tap was exact. With per-world
error \(\eta_\mathrm{new}\) on this extra tap, these worlds separate
exactly when this contrast exceeds \(2\eta_\mathrm{new}\).
The best positions are \(x=\pm1/2\) with
\(\eta_\mathrm{new}<kH/8\). This alternative comparison applies to
the stipulated **exact** original taps, not a guarantee for four noisy
target observations. Re-reading the two end timestamps or the three original phase taps
at the same coordinates never addresses the exact alias. A densely
sampled coherent waveform or a calibrated continuous reference stream
can contain the missing interior-time evidence already; this is not a
lower bound for those richer acquisitions.

## Prior work and check boundary

- [Cross-clock phase bridge, 7ee4667](https://github.com/20171806011/EM-FloatFormer/commit/7ee4667)
  optimized a wrapped frequency-band bridge for constant clock families.
  Here the competing reports already coincide when **unwrapped**; it
  is quadratic time-map curvature and usable timestamp placement.
- [Two-tone coherent coordinates, 75455d6](https://github.com/20171806011/EM-FloatFormer/commit/75455d6)
  identifies constant rate/LO from tone spacing in a common epoch. A
  continuously retained calibrated reference pair could act as
  interior timing evidence outside the present measurement budget.
  Merely retaining both tones' phases at the two existing endpoints
  would retain the same elapsed duration, independent of \(\kappa\).
- [Clocked truth binding, 3eb3145](https://github.com/20171806011/EM-FloatFormer/commit/3eb3145)
  studies relative rate cones and event-window matching. Here calibrated
  end markers are assumed exact and the observables are a physical
  phase integral and a specified alternative frequency history, not
  a candidate event label.
- The use of coherent, traceable timing for waveform measurement has
  physical precedent in [NIST's SDR oscillator metrology](https://tf.nist.gov/general/pdf/2816.pdf).
  That does not establish the clock family or uncertainty envelope
  on a real fixture.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true DriftingClock.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 12 scaled-integer statements for the phase/clock
identities, common-intercept overlap, phase extrema, exact curvature
minimization ingredients, and fixture contact. The written continuous
proof supplies the clock/ramp and full decision result. The independent
rational replay minimizes a raw three-tap epigraph by generic vertex
enumeration for 108 panels, checks both clocked physical phase integrals,
constructs the exact common receipt at contact and checks 33 interior
target positions. No actual recording, receiver, model result, or
unmeasured claim of energy is implied.
