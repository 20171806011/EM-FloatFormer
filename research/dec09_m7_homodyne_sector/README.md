# M7: when choosing the second homodyne phase really helps

**Same waveform, same two reads, different answer depending on the
certified phase range.** For an unrestricted circular phase and
small bounded read errors, deciding the second local-oscillator
phase after seeing the first read gives **no** minimax improvement:
two fixed orthogonal reads are exactly optimal. If the same prior
information on both arms certifies one phase sector of length at
most π, adaptive steering is **strictly** better at every
nonsaturating positive error level. Both optima have exact formulas
in this continuous physical model.

This is not [the fixed-cache finite calibration library](https://github.com/20171806011/EM-FloatFormer/blob/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math/README.md),
[the finite noisy phase reliability exponent](https://github.com/20171806011/EM-FloatFormer/blob/bdb5f334e50f59eaaa7175688dc45971074a63ab/research/dec09_adaptive_pilot_exponent/README.md),
[the one-spare parity cache](https://github.com/20171806011/EM-FloatFormer/blob/ac4ad0781a74969e9e66f233bfe5ecd2c41ae0fb/research/dec09_single_spare_read/README.md),
or [M5's one-read, two-menu result after an old phase cache](https://github.com/20171806011/EM-FloatFormer/blob/749673a521b2330ca33a8d8ecc9760252425b794/research/dec09_m5_noisy_circle_orthogonal/README.md).
The measured outcome of [the Stage 9A replay](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING.md)
is not a calibration or test of this theorem.

## 1. Same physical measurement and budget

The unknown is the phase $\theta$ of a stable, calibrated unit
complex tone relative to a common reference across the two
sampling windows. A receiver may choose any oscillator reference
phase a for each read and keep **one signed scalar**
$$
                 Y=\cos(\theta-a)+e,\qquad |e|\le\sigma .
$$
This is a one-channel homodyne projection: multiply the real
tone by a constant-amplitude reference oscillator, low-pass
away the twice-carrier term, and calibrate the constant gain.
It needs no measuring-device access to true phase. In a real
bench, the measured amplitude normalization and a stable reference
must be independently verified. There is no free concurrent
second I/Q component, no additional range/power read, and no
ability to choose a projection of a previously stored full
complex waveform. A second read takes a second physical scalar
acquisition. No claim is made about switching overhead,
noise/variance after a hardware switch, or phase drift
between the two reads. The same phase stability, amplitude
knowledge, oscillator freedom, duration and error allowance
must be provided in both arms.

Compare deterministic policies using exactly two reads. The
fixed arm chooses both phases in advance (not necessarily
orthogonal or distinct). The adaptive arm chooses a first phase,
then chooses its second phase using only the first observed
scalar and the shared prior. Each may retain both scalars
for the final estimate and always consumes two reads, even
if its answer is already known. The two bounded errors range
over the full allowed box; we assume no distribution, common
sign, centeredness, or correlation between the errors. We
minimize worst angular geodesic error for a unit-direction
output. This is not a claim about randomized policies,
stochastic Gaussian risk, or a changed phase reference between
the two measurements.

## 2. Full circle: exact finite-noise equality

For $0\le \sigma<1/\sqrt2$, the best fixed and adaptive
worst angular radii on the full circle are both
$$
                        \arcsin(\sqrt2\,\sigma).
$$

**Fixed upper.** Take $a=0,\pi/2$ and answer
$\arg(Y_0+\mathrm iY_{\pi/2})$. With $\|x\|=1$,
$x=(\cos\theta,\sin\theta)$ and real report vector y,
$\|y-x\|\le\sqrt2\sigma<1$, so y is nonzero and
$x\cdot y>0$. Distance from x to the line through y is
the sine of the (acute) angular error, and is at most
$\|y-x\|$. There is no circular pairwise-diameter-to-arc
inference here. We do not extend this formula through
the singular boundary $y=0$ at $\sigma=1/\sqrt2$.

**Adaptive lower.** Rotate coordinates so the first
measurement axis is 0. Let $h=\arcsin(\sqrt2\sigma)$.
The two *reflected centers* $\theta_c=\pi/4,-\pi/4$
each admit the same report $\cos h/\sqrt2$ for both
states $\theta_c-h,\theta_c+h$:
their first means have that midpoint and half-gap
$\sin h/\sqrt2=\sigma$. Any policy must choose one
second axis b at this first report. Since the two centers
are 90° apart,
$$
 |\sin(\pi/4-b)|^2+|\sin(-\pi/4-b)|^2=1 .
$$
Take the center with smaller sensitivity. The second mean
gap for its two states is then
$2|\sin(\theta_c-b)|\sin h\le2\sigma$, so those states
also admit a common second report. Their circular separation
is $2h<\pi$, enforcing worst radius at least h for
any final estimator. This is one pair of fixed possible source
states for the given deterministic policy, not a source change
after seeing the second measurement.

## 3. Known sector: exact optima for both arms

Now a known closed arc has length $0<\ell\le\pi$ on which
theta lies. This is actual shared prior support, not a
sector assigned from the hidden answer or revealed only
to the adaptive policy. Define, for $0\le L\le\pi$ and
$n=1,2$,
$$
 H_n(L,\sigma)=
 \max\{h\in[0,L/2]: \sin h\cos((L-2h)/(2n))\le\sigma\}.
$$
For $L>0$, the product is strictly increasing on $[0,L/2]$.
Below saturation $H_n$ is its unique root at σ; otherwise
$H_n=L/2$. Put $H=H_1$.

The exact fixed two-read radius is $H_2(\ell,\sigma)$.
The exact adaptive two-read radius is
$$
                          H(2H(\ell,\sigma),\sigma).
$$
In particular the adaptive arm is strictly better for every
$0<\sigma<\sin(\ell/2)$. Both are zero at zero noise and both
saturate at $\ell/2$ when $\sigma\ge\sin(\ell/2)$.

### Fixed-read proof, including best placement

For a pair of candidate phases $\theta_c\pm h$ in the arc,
half the projection gap at axis a is
$|\sin(\theta_c-a)|\sin h$. All first and second reports
can coincide exactly if every chosen axis has half-gap≤σ.
Let $p=a+\pi/2$ modulo π be that axis's tangent center.
On the circle of circumference π the smallest possible
maximum distance to the nearest of n chosen centers over an arc
of length $\ell-2h$ is $(\ell-2h)/(2n)$:
n radius-$\gamma$ intervals cover length at most $2n\gamma$,
and n equal-cell midpoints attain the lower bound. Equivalently,
the best minimum sensitivity over the possible pair midpoints
is $\cos((\ell-2h)/(2n))$. This gives a worst-pair lower
bound of $H_n$ for n preselected reads, including n=1.
The zero-length midpoint arc at saturation is the single
midpoint, and does not need the positive-length covering proof.

For the upper bound choose tangent centers at the n
equal-cell midpoints of the arc trimmed at **both ends**
by $H_n$. For a pair with halfsep $h>H_n$, its midpoint
lies in that trimmed arc, while $\sin h>\sin H_n$ so
some sensor mean gap exceeds $2\sigma$. Thus any joint feasible
set has angular diameter at most $2H_n$. The original
sector length is ≤π, so take the midpoint of its feasible
extremes in the sector's linear angle coordinate (arbitrary
output on impossible reports). This attains $H_n$.
At saturation simply take the whole-sector midpoint.
For finite nonsaturating noise the best fixed pair is set
by the quartiles of this **trimmed** arc, not by locking
orthogonal probes regardless of the prior.

### Adaptive proof, including the essential first-read lower bound

Let $h_1=H(\ell,\sigma)$ and $w=2h_1$.
Take the first axis tangent to the sector midpoint. Its
sine projection is monotone across the sector, so the entire
first feasible set is one interval. The fixed one-read
calculation bounds its diameter by w. Choose the second
axis tangent to its midpoint and apply the optimal one-read
rule on that **actual** posterior interval. This gives worst
radius $H(w,\sigma)$, since H is nondecreasing in its first
argument (increasing L only decreases its root function
at a fixed h, and permits larger h).

For the converse **any** first axis has a report whose
compatible set contains one *whole* subinterval of length w:

1. If the first projection is monotone on the sector, the
   one-read coverage lower bound finds two endpoints separated
   by w with projection gap≤$2\sigma$. Every interior value
   lies between their projections. Supplying the midpoint
   report makes the entire intermediate arc feasible.
2. If there is a turning point in the sector, choose any
   length-w subinterval containing that point (there is one
   since w≤ℓ). Every point in the subinterval is at distance
   at most w≤π from that same extremum; the variation of the
   first projection is at most $1-\cos w=2\sin^2 h_1$.
   Below saturation this is at most
   $2\sin h_1\cos(\ell/2-h_1)=2\sigma$, since $\ell\le\pi$.
   At saturation the variation on the whole sector is at most
   $2\sin(\ell/2)\le2\sigma$ directly by the secant identity.
   Its midpoint report again admits the whole subinterval.

For either first report, the adaptive policy only has
one remaining scalar read and must serve **every** phase in
that common length-w arc. Applying the one-read lower bound
to that subarc forces $H(w,\sigma)$. This is stronger than
just knowing the distance between two possible first-stage
states, which would not support the composition argument.

### Strict separation

Write $h_A=H(2h_1,\sigma)$ and $h_F=H_2(\ell,\sigma)$.
For interior noise levels $0<h_A<h_1<\ell/2$ and
$\sin h_A\cos(h_1-h_A)=\sigma$.
We have $h_A>2h_1-\ell/2$: if the right side is nonpositive
this is immediate; otherwise set $\delta=\ell/2-h_1>0$.
The adaptive root function at $h=h_1-\delta$ is
$\sin(h_1-\delta)\cos\delta<\sin h_1\cos\delta=\sigma$.
It follows that $\ell/4-h_A/2>h_1-h_A$, and hence
$\sin h_A\cos(\ell/4-h_A/2)<\sigma$; strict monotonicity
implies $h_A<h_F$.

For small σ, $h_A/\sigma\to1$ and
$h_F/\sigma\to\sec(\ell/4)$. Exactly at ℓ=π the first
posterior can still have order-$\sqrt\sigma$ width, but
the second tangent is almost fully sensitive. For a full
unrestricted circle the two reflected branches prevent
that improvement. For example with a certified half-circle
and σ=0.1 of normalized full amplitude, the worst angular
radii are about 0.10263 rad adaptive and 0.13326 rad fixed;
on a full circle the common optimum is about 0.14190 rad.
These are calculations in the model, not measured receiver scores.

## 4. What changes in a real pilot plan

If the only record is a stable tone with **unrestricted** phase
and the apparatus just loses the other component, use preselected
orthogonal references; do not pay for a second-angle switch on
the promise of a worst-case improvement from adaptation alone.
If an **independently certified** coherent sector is already
available to both arms, steer the second phase tangent to the
first credible interval and compare against the best fixed
trimmed-sector placement, not an arbitrarily weak baseline.
Keep two actual observations in each arm. Verify the two reads
see the same physical phase and normalized amplitude, that the
second reference is genuinely selected prospectively, and that the
signed scalar noise envelope does not change with the switch.
If the first interval is inconsistent with the declared noise
or a separate sector reference is missing, do not silently take
an inverse branch. Do not equate this deterministic fixed-budget
risk result with Gaussian expected error, old-memory size, or
antenna-system energy/latency.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true TwoRead.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The replay's rational phasor tests are exact. The angle/root and
projection-range cases are numerical confirmations, not the proof
of the uniform continuous result. Lean 4.19.0 checks nine
integer statements for reflected-branch squares, the common
report and midpoint, fitting a subinterval around a stationary
point, nested trimmed arcs, and strict-angle comparison.
The ideal receiver contract, continuous geometry, coverings
and trigonometric minimax calculations are written proofs.
No acquisition, host run, or publication was performed.

