# Q10: an order test must separate the commutator from a wrong unit or reference

**Result.** A buffered time shift and a complex frequency modulation
do not commute, but their difference is a common phase. If that phase
is not tied between trials, a single composed output, even a whole
waveform, cannot show which order was executed. Two properly chosen
frequency controls give an exact **three-way** test (no order phase,
positive order phase, negative order phase) in the presence of unknown
phase, bounded scale error, and bounded complex read errors. The
optimal geometry for two order classes is not optimal for these three.
A second sample of the same composed waveform independently checks
whether its unit/sign changed **inside** composition.

## 1. Legal same-buffer operations

Use a frozen, calibrated complex-baseband buffer $x[n]$, a positive
known integer shift $d$, and signed frequency $f$ in **cycles per
sample**. Convert a typed label $F$ in Hz using independently bound
$F_s$ samples/s: $f=F/F_s$. The convention is

$$
 (S_d x)[n]=x[n+d],\qquad (M_f x)[n]=e^{2\pi i f n}x[n] .
$$

The index $n+d$ reads a guarded part of the *same old buffer*;
no intersample extrapolation, circular boundary, new acquisition or
future window is implied. If using a right shift $x[n-d]$, every
commutator sign changes. Both operators are valid finite digital
signal transforms; a compatible old sampled waveform can also be
made using two ordinary calibrated pilots. The phase origin is
the same clock and index zero before and after the applied actions:
it is **not** intentionally reset between primitives. Only the
signal is transformed; the trusted coordinate/reference definition
is not shifted or modulated with it.

In chronological notation,

$$
 \begin{aligned}
 (M_f\text{ then }S_d)[n]&=e^{2\pi i f(n+d)}x[n+d],\\
 (S_d\text{ then }M_f)[n]&=e^{2\pi i f n}x[n+d].
 \end{aligned}
$$

This Weyl factor is a standard time-frequency relation
([Feichtinger and Strohmer's time-frequency account](https://nuhag-old.univie.ac.at/FEICOURS/ETH20/feluwe05_FGabsingFinal.pdf#page=23)).
Its **consequence here** is observational: for one fixed word and
one $f$, with a freely unknown output phase, these two entire
waveforms are indistinguishable. Multiplying by the inverse
commutator absorbs it for every sample, not just the terminal.
A magnitude-only score or a per-case arbitrary phase gauge also
erases the difference. A true externally fixed absolute phase
would be a different, stronger interface.

## 2. Two signed controls and the exact uncertainty contract

Reuse the same frozen state, same waveform, same sampled index
and same question (“return the complex sample after doing the two
declared operations in this order”). Cross **both** order words
with both signs of $f=\pm\theta/(4\pi d)$. For one tested order
lane, require a known unit-amplitude pilot at original index $d$;
normalize by its known complex sample and the independently
certified amplitude scale. Report $n=0$ without projecting noisy
values back onto the unit circle.

The admitted faults per lane are:

- **0:** no nontrivial commutator phase, corresponding to the
  shift-then-modulate order at this index.
- **+** or **−:** nontrivial order phase with the respective sign
  of the effective frequency convention. The magnitude of the
  effective frequency factor $\lvert\lambda\rvert$ is between
  $1-\rho$ and $1+\rho$, $0\le\rho<1$. It is a stable parameter
  of the declared pair, not a separately chosen integer phase
  jump for each sign. A reference chart outside this calibrated
  rate interval must be invalidated, not classified as wrong order.

Let the paired reports be ordered from negative to positive
command. Their **unknown common reference phase** in this lane is
arbitrary. Across the two outputs it may additionally drift by at
most $\beta$ in geodesic angle, independently certified before
using the pair. This means a bound on the *difference* of the two
reference phases; if instead there is a bound per phase relative to
an anchor, combine those bounds first. The two distinct order lanes
may have different phase offsets. Within one composed waveform's
two sample locations (Section 4) require a common phase; this is a
separate, within-wave certificate, not inferred from $\beta$.

Each of the **two raw complex normalized terminal values** can
be perturbed inside its own closed Euclidean disk of radius
$\eta$, with no probabilistic or independence assumption.
This is distinct from the angular drift bound. There is no
additional error disk on a derived phase feature, and no resetting
phase individually on the two records. Under these conditions
the exact relative angle support of the noiseless terminal pair is
the three circular arcs

$$
 \mathcal A_0=[-\beta,\beta],\qquad
 \mathcal A_\pm=\pm\theta+[-\rho|\theta|-\beta,\rho|\theta|+\beta]
 \pmod{2\pi}.
$$

These are feasible sets, not distributions. Each relative angle
in a given arc can be realized with any overall first-sample
phase, by a permissible scale and reference phase-difference
choice. If the two sign trials do not share the bounded phase
relationship, this test cannot certify order. One compositional
context per order lane remains ambiguous under a free lane
phase, even when some other unrelated lane passes. Two per lane
are necessary for full lane classification when the two commands
are *not assumed* to be implemented as complementary orders.
If complementarity is known beforehand, that count need not apply.

## 3. Sharp margin and best frequency pair

Let $D$ be the smallest circular distance between any two of the
three relative angle arcs. Uniform discrimination of their labels
from the two complex terminal outputs is possible **iff**

$$
                         \eta < \sin(D/4).
$$

In particular if $D=0$ even zero error cannot guarantee correct
classification. Here the factor of four is essential. For exact
relative phases $\phi,\psi$, the corresponding phase orbits have
representatives $(a,ae^{i\phi})$ and $(b,be^{i\psi})$ with
$|a|=|b|=1$. On aligning the first phases by a free difference $u$,
the two angular discrepancies are $u$ and $u+\psi-\phi$
modulo $2\pi$. Their maximum geodesic distance from zero is at
least $d_{\mathbb S^1}(\phi,\psi)/2$ by the triangle inequality;
choose $u$ to split the shortest signed arc in half. Chord
distance is $2\sin(\text{angle}/2)$, so the two orbits' exact
distance in the maximum-of-two-complex-errors norm is
$2\sin(d_{\mathbb S^1}(\phi,\psi)/4)$. Minimize over phases
in the respective arcs. The error balls intersect precisely at
half this distance or larger: use the ordinary complex **two
coordinate-wise midpoints** as one common admissible report.
Below threshold the compatible-class decoder is unique on
admissible observations. Invalid/no class is reported separately.
This proof counts both read errors, including at equality.

For arbitrary signed nominal $\theta$, let
$m=d_{\mathbb S^1}(\theta,0)\in[0,\pi]$. The exact wrapped gap is

$$
 D(\theta)=\Big[
 \min\{\,m-\rho|\theta|,\ \min(2m,\,2\pi-2m)-2\rho|\theta|\,\}
 -2\beta\Big]_+ .
$$

The center distances are $m$ (zero-to-signed) and
$\min(2m,2\pi-2m)$ (positive-to-negative). Neighborhood
radii subtract additively along a shortest arc, stopping at
zero. An arc wide enough to cover the whole circle only
reduces separation. Notice that the uncertainty width scales
with the **unwrapped** command $\lvert\theta\rvert$, not
with its residue; replacing a larger command by its principal
fold can reproduce the same centers (up to swapping signs)
with no bigger uncertainty. Thus in the ideal continuum
menu it is enough to optimize $0\le\theta\le\pi$. There the
active minimum before drift is
$\min\{(1-\rho)\theta,\,2\pi-2(1+\rho)\theta\}$.
Balancing the increasing and decreasing lines gives

$$
 \theta_*=\frac{2\pi}{3+\rho},\qquad
 D_*=\Big[\frac{2\pi(1-\rho)}{3+\rho}-2\beta\Big]_+.
$$

If $D_*=0$ no choice separates the three classes. Otherwise
$\theta_*$ is the best relative angle within the unrestricted
symmetric two-control design. It is feasible in an ideal sampled
buffer for integer $d\ge1$ and frequencies at most Nyquist;
if instruments permit a narrower range or grid, first restrict
the effective frequencies to the admitted band, then maximize $D(\theta)$ over actual choices. A period-$M$ phase
table with $f=k/M$ has nominal
$\theta=4\pi d|k|/M$; illegal frequencies, wrapped aliases
and drift are never ignored in selecting a grid point.
At $M=12,d=1,\rho=1/3,\beta=0$, the ideal continuous gap
is $1/5$ turn and the admitted integer-frequency-grid gap
only $1/9$ turn. At $\rho=\beta=0$ the ready-made choice
$f=\pm1/(6d)$ has a $120^\circ$ relative angle and exact
terminal-read radius $\eta<1/2$. The normally attractive
two-class antipodal comparison has equal positive/negative
signed phase modulo $2\pi$, and is therefore blind to the
third class. This explains why the strongest-looking binary
order witness can be the wrong test for the fault diagnosis.

## 4. Minimal practical fault controls; what they rule out

Lock one guard frame with $d=1$ and unit complex pilots
at original indices 1 and 3. All other indices in the
declared offset menu $\{-2,-1,0,2\}$ are zero. This is a
legal finite complex waveform; only these addressed integer
samples are used. If a continuous bandlimited realization is
needed in the ideal linear model, choose seven distinct synthesis
frequencies in $(-1/8,1/8)$ cycles/sample. Their evaluations at
the seven consecutive guard indices $-2,\ldots,4$ form a
nonsingular Vandermonde matrix after a diagonal rescaling.
Thus finite tones can realize this exact guarded sample pattern;
the intended offsets and their admitted scale errors keep the
shifted band within Nyquist. This existence result places no
separate power or transmitter dynamic-range guarantee. First validate $\pm$
pure frequency modulation on the two pilots and the integer
shift alone. The latter moves the first known pilot to zero;
a wrong shift in the guard menu produces zero instead.
Those two magnitude intervals are disjoint for
$\eta<1/2$ even with the allowed free phase. An out-of-menu
shift that hits pilot 3 is not eliminated by this particular
guard and the menu/clock must be checked rather than assumed.

A **standalone** modulation check cannot show that the same
unit was actually used *inside* composition. Therefore in
the primary control also return **sample 2 of the same
composed waveform** (the other shifted pilot). With either
sequence, its phase relative to sample zero is
$\exp(\pm i\lambda\theta)$, since the order factor is common
to both samples and cancels. Thus it tests the effective
signed unit in the composed return under the independently
qualified within-wave phase chart. It is not an extra
acquisition from the old waveform, but it is a real extra
complex output per trial and must be counted. For a two-value
unit check with the same disk bound, any two compatible unit
phases are within $4\arcsin\eta$ geodesic angle by the same
orbit-separation identity. Enforce a predeclared no-alias
clock/unit range (phase alone cannot estimate unlimited
integer turns). The sharp theorem above concerns the
**terminal-only** negative/positive pair of values, not an
assertion of sharpness for all outputs after adding a
separate calibration witness.

Operationally:

1. Freeze the canonical waveform/cache before either order
   query, with separately certified sample rate, phase lineage,
   permitted displacement and dimensional conventions. Use
   isolated clones of the *same* state; no answers, masks or
   state from other calls are visible. Give the same terminal
   task and constants per matched order pair; swap only the
   chronological operator sequence. Alternate the order axes
   and index of presentation and keep both signs.
2. Score the timing/amplitude guard and both standalone
   primitives. Score the independent within-composition
   signed slope first. An invalid timing guard, incorrect
   slope, inconsistent phase chart, or impossible format is
   a **different** failure from an order classification error.
   The clock/frequency controls can show that negative
   relative phase reflects a sign-convention error rather than
   merely swapping the order.
3. On lawful-width returns with verified compatible guard
   and slope, require the intended nonzero/zero terminal
   phase classes for the two respective chronological words.
   If all unit/reference checks are in contract yet a
   different class fits, that cannot be explained by only the
   permitted static phase, bounded relative drift, or stable
   frequency scale. Score a zero-frequency commuting control
   separately if proposed; it doesn't substitute for either
   of the two informative signed contexts. The base assay uses
   four composition invocations (two signs for each order),
   one primary scalar per invocation, with the second scalar
   inside each used to audit composition-specific units.
   Calibration/primitives and any separate controls are
   additional, not free model inputs.

This is diagnostic *within explicit fault, gauge and readout
classes*. Passing does not prove internal use of the intended
operators or generalization across arbitrary waveforms and
programs. A sophisticated lookup can pass, and arbitrary
sample-dependent phase manipulation, undisclosed gain changes
or unconstrained unit recoding lie outside the theorem.
The harness distinguishes specific alternatives without
identifying a learner's architecture.

The [earlier rounding boundary](https://github.com/20171806011/EM-FloatFormer/commit/89f2db720a10c236e975bfd415675b428c7d13ad)
and [finite-depth address routing](https://github.com/20171806011/EM-FloatFormer/commit/156c71281b224f34db5b11f3c042db8587864c13)
address retained information, not detection of late order
faults at fixed waveform data;
[noncommutative prefix routing](https://github.com/20171806011/EM-FloatFormer/commit/eee724f421fdd0b3e692f554a1f27aae96c8b98e)
concerns internal layer dynamics. The
[Q2 coherent coordinate check](https://github.com/20171806011/EM-FloatFormer/commit/75455d65a2441f4d3242a8d4e2c7c41de29bbf1f)
establishes why conventions matter, not this three-class
optimal probe or its sharp two-output error margin.

## Reproduce and proof boundary

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true OrderDiagnostic.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The independent exact checker runs 19,845 modular/waveform
and gauge identities, 15,210 rational wrapped arc cases and
2,223 admissible-grid comparisons; it also checks the guard,
within-word unit example and the exactly ambiguous complex
midpoint at radius $1/2$. Lean 4.19.0 checks fourteen
finite/integer statements covering the two orders, one-word
gauge alias, same-word unit invariance, modular reference
cancellation, shift guard, grid optimum, antipodal alias,
piecewise optimum and drift loss. Circular metric geometry and
the complete complex error theorem are written, not fully
kernel formalized. No data acquisition, inference invocation,
payment or push.
