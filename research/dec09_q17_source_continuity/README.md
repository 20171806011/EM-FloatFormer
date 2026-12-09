# Q17: perfect window separation can coexist with impossible source continuity

**An exact physical ambiguity.** Two identical cochannel transmitters move
on disjoint rails. An axial receiver can separate their unordered projected
positions exactly in the declared model, but any number of fixed axial
views can give identical recordings when the original upper-rail transmitter
either passes through or turns back after the projected overlap. A trusted
initial identity label is not enough. The obstruction survives fixed
velocity/acceleration bounds and any finite number of point samples even
for real-analytic motion. One appropriately placed new scalar
amplitude read after separation resolves the two histories in a specified
wavelength/geometry band; another axial reading cannot.

## 1. A physical two-rail experiment, not an arbitrary permutation

The transmitters A and B are physically bound to rails $y=+h$ and $y=-h$,
$h>0$, respectively. At earlier separated positions the rail-to-source
binding is independently known (for example, a time-separated tagged
emission). During the experiment both are active and emit the **same**
known nonzero co-polarized narrowband waveform with equal coherent phase
and known, stable source amplitude. Work in a scalar line-of-sight
spherical-wave model with calibrated gain law
$H(R)=e^{-ikR}/R$, $k>0$, and one receiver complex gain independent of source.
Neither stable private source fingerprints nor unobserved antenna features
are admissible side information. Known fixed geometry, gain, waveform and
time/branch calibration are real assumptions. The [scalar free-space
Green function](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=18985)
motivates this idealization; real cables, multipath, directional antennas,
polarization, source coupling, clocks and motion within an integration
window need separate qualification.

Write the unknown source positions as $A=(x,h)$ and $B=(-x,-h)$.
At a receiver $(a,0)$, the squared ranges are
$(a-x)^2+h^2$ and $(a+x)^2+h^2$. Replacing $x$ by $-x$ only
interchanges the ranges; their coherent sum is identical, before
any quantizer or receiver demixer. The same is true if every axial
receiver receives a continuous scalar retarded propagation signal:
at each *emission time* the unordered pair of ranges is identical,
so summing the two equal-source Green-kernel contributions before
integrating over emission times still gives the same field. This
argument is for the ideal symmetric scalar propagation law; it does
not silently dismiss independent Doppler fingerprints, reflections
or observable body motion of real hardware.

The unwrapped narrowband read at $(0,0)$ has amplitude
$2/\sqrt{h^2+x^2}$ after the known source amplitude is divided out.
In a settled or sufficiently short calibrated snapshot it is strictly
monotone in $|x|$, so the two projected positions $\{-|x|,+|x|\}$
are exactly recovered, with no assignment to the rails. At projected
overlap they necessarily coincide. All pointwise separation
statistics computed from the axial reports and unordered snapshot
truth are the same in the two worlds; this does **not** claim arbitrary
unknown superpositions are separable, or that a noisy inversion near
$x=0$ is well conditioned. The two real transmitter positions remain
at least $2h$ apart, including at the apparent collision.

## 2. Identical records, opposite continuity

Let $g(t)=\exp(-1/t^2)$ for $t\ne0$, $g(0)=0$, or splice identical
flat ramps to put a fixed short interval of $g=0$ between them.
Keep the left history $x_A=-g$ in both worlds. In the pass world
put $x_A=+g$ on the right; in the return world keep $x_A=-g$.
In each case $x_B=-x_A$. These are distinct smooth trajectories
of the **same independently anchored physical radios on their own
rails**, not alternative naming of a fixed path. A is on opposite
sides at the late query and the two worlds have the same early
identity and the same entire axial record. Their velocities go
continuously to zero at the projected contact. On the observation
interval one can satisfy any fixed positive finite-order derivative
bounds by scaling the displacement and/or clock; no physical
interpenetration, jump or impulsive motion is needed. Old memory,
repeat reads along the axis, exact amplitude reconstruction, and
even an independent view **while $g=0$** cannot distinguish them.

There is a meaningful exception. Suppose the full noiseless
unlabeled continuous paths are known, there is one isolated contact,
and the admissible labeled paths must be $C^m$. At each uncollided
side the labeling cannot change. Switching the right-side assignment
at the contact glues one path's left jet to the other path's right
jet, so this alternative is $C^m$ **iff all derivatives through order
$m$ match** there. For this local criterion there are no extra
constraints beyond given admissible paths and $C^m$ gluing. If any
required derivative differs, the matching is unique from the trusted
left anchor. Two distinct real-analytic trajectories meeting at
an isolated point cannot agree in all derivatives there, hence
analyticity plus exact open-interval information suffices in this
model. In fact from the origin read an exact open interval fixes
the analytic function $x^2$ by identity, and a precontact sign
then fixes the analytic $x$; this is not a finite or robust
numerical algorithm. Apparent separation in an actual finite
record does not supply those derivatives.

## 3. Finite analytic samples still do not fix continuity

The following stronger experiment is about **finitely many exact
point-snapshot queries**, not a query that gives an entire exact open
time interval. Use normalized $t\in[-1,1]$. Denote the queried
nonzero times, together with $-1$ and $+1$, by $S$ and put
$\Pi(t)=\prod_{s\in S}(t-s)$. Compare

$$
x_{\rm pass}(t)=t^3,\qquad
x_{\rm return}(t)=-t^2\sqrt{t^2+\zeta^2\Pi(t)^2},\quad \zeta>0.
$$

The radicand is strictly positive on the real line because $\Pi(0)\ne0$,
so both trajectories are real analytic. At every queried time and at
both endpoints the absolute positions coincide: the product vanishes
at each nonzero sampled time, and at zero both expressions are zero.
Thus all point-sampled axial data (every axial receiver can be used
simultaneously), the early position with its **known rail label**,
and late **unordered** positions agree exactly. At $+1$ the upper-rail
source is on the opposite side. This also defeats any fixed finite
deterministic active time/sensor schedule restricted to axial point
samples: follow its actual queries on the pass trajectory, then
choose the polynomial for that finite sequence. By induction the
return world's replies yield that same sequence. No guarantee for
randomized average-risk policies is claimed here.

The analytic return need not move arbitrarily fast between
samples. Let $N_i=\|\Pi^{(i)}\|_\infty$ on $[-1,1]$, and write
$G=\sqrt{t^2+\zeta^2\Pi(t)^2}$. Directly from its derivative,
$|G'|\le 1+\zeta N_1$ and $G\le |t|+\zeta N_0$.
For the second derivative use $G=\|v\|$ with $v=(t,\zeta\Pi)$:
$G''=(\|v'\|^2-(G')^2)/G+(v\cdot v'')/G$. The first numerator
is nonnegative by Cauchy-Schwarz and at most $1+\zeta^2N_1^2$.
Since $t^2/G\le |t|$, the second derivative of $t^2G$ is bounded
by $7+\zeta(2N_0+4N_1+N_2)+\zeta^2N_1^2$ and its first
derivative by $3+\zeta(2N_0+N_1)$. Choose $\zeta$ appropriately
small for this finite set. Both worlds then fit **the same
predeclared** position, velocity and acceleration bounds
$|x|\le 2,\ |x'|\le 4,\ |x''|\le 8$, with a fixed physical rail
separation and exact known start/end unsigned magnitudes.
These numerical bounds are in normalized units and can be scaled
to physically suitable speeds and areas.

There is also no uniform noise robustness from analyticity
alone. Use only the polynomial roots $\{-1,+1\}$ and let
$\zeta$ approach zero. The unsigned trajectories are uniformly
within $\zeta N_0$, yet the late labeled targets stay opposite.
For the snapshot model, $|H'(R)|\le h^{-2}+kh^{-1}$ for all axial
ranges and $|dR/dx|\le 1$. Thus even **all** axial receivers'
complex snapshots are uniformly within
$2(h^{-2}+kh^{-1})\zeta N_0$, up to the known common amplitude.
An arbitrary positive deterministic per-report error radius
then permits common midpoint reports for both worlds; statistical
noise independence is not assumed. This is a minimax
counterexample, not a claim that each fixed analytic pair remains
indistinguishable with vanishing noise. A quantitative prior
on derivative separation or analytic bandwidth could change it.

## 4. The minimal new view in a qualified band

At a separated time let $r=|x|>0$. Add **one** simultaneous
(or demonstrably same-state) scalar amplitude read at $(a,b)$.
To avoid geometrical assumptions about generic receivers, explicitly
require $ab\ne0$, ranges nonzero, and one of the two calibrated
conditions below. Define $s=a^2+b^2+r^2+h^2$,
$u=2ar,\ v=2bh$.

- With $A$ on the positive-$x$ side, squared ranges are
  $s\pm(u+v)$; with $A$ on the negative side, they are
  $s\pm(u-v)$.
- Write the unordered squared-range pair as $s\pm d$,
  $d\ge0$, and let $P=\sqrt{s^2-d^2}>0$,
  $z=s-P$, $\psi=k\sqrt{2z}$. The actual coherent power is
  $$
       M(z)=|H(R_1)+H(R_2)|^2=
             2s/P^2+2\cos(\psi)/P.
  $$
  This includes the interference term; it is not the
  incoherent sum of individual powers. The spreads differ
  because $(u+v)^2-(u-v)^2=4uv\ne0$.
- On the interval of $z$ between the smaller and larger
  spread, an exact derivative is
  $$
    M'(z)=4s/P^3+2\cos(\psi)/P^2-2k^2\,\operatorname{sinc}(\psi)
                /P,\qquad \operatorname{sinc}(0)=1 .
  $$

Consequently the read distinguishes the two endpoints under
either of these lockable conditions:

| Band (maximum/minimum over both endpoints) | Strict value of derivative over the whole interval | Lower bound on absolute **power** gap |
|:--|:--|:--|
| $k^2s\le1,\ \psi_{\max}\le1$ rad | $M'\ge 2/s^2$ | $4\lvert uv\rvert/s^3$ |
| $k^2s\ge32,\ P_{\min}\ge s/2,\ \psi_{\max}\le1$ rad | $M'\le-12/s^2$ | $24\lvert uv\rvert/s^3$ |

For the small band, use $\cos\psi\ge0$ and $\operatorname{sinc}\psi\le1$,
then $4s/P^3-2/(sP)\ge 2s/P^3\ge2/s^2$. For the larger-band
condition, $P\ge s/2$ bounds the first positive term by
$16/(sP)$ and the second by $4/(sP)$, while
$\operatorname{sinc}\psi\ge1/2$ gives a negative contribution
at most $-32/(sP)$. In either case the endpoint separation in
$z$ is $4|uv|/(P_1+P_2)\ge2|uv|/s$. The phase bound is on
the **difference in propagation lengths**, not the absolute
standoff: the second regime permits many-wavelength ranges.
The restrictions rule out misleading interference lobes; no
general off-axis amplitude theorem is asserted outside them.

For a fully specified synthetic far-band fixture take
$(a,b,r,h,k)=(10,12,1/100,1/100,10)$ in consistent units.
Independent rational enclosures (alternating cosine and square-root
brackets) give pass power $[0.0160704319,0.0160704320]$ and
return power $[0.0163907422,0.0163907423]$. The ordering reverses
between the stated bands; the discriminator should not extrapolate
one fixed direction.

**Exactly what the added observation must provide.** The new
receiver's amplitude scale is independently calibrated. Its
absolute oscillator phase need not be known: an unknown
unit rotation leaves the modulus unchanged. With bounded complex
error of radius $\eta$ after normalizing the known gain,
the possible magnitudes are the two radial intervals centered at
$\sqrt{M_1},\sqrt{M_2}$ with radius $\eta$, truncated below at zero.
One amplitude observation guarantees separation exactly
when $|\sqrt{M_1}-\sqrt{M_2}|>2\eta$; equality allows a common
observation. A wholly unknown multiplicative amplitude gain
can make the two positive target-only magnitudes coincide,
so one unreferenced new spatial scalar is then insufficient.
Two mirrored off-axis views $(a,b)$ and $(a,-b)$ have exchanged
class amplitudes; if they share a known-equal (possibly
unknown) positive gain, their noiseless amplitude order
still suffices. Independent arbitrary gains do not. A trusted
nonzero same-gain amplitude reference is another remedy.

A receiver lying on either symmetry axis has the same unordered
distance pair and does not break the ambiguity. Reading during the
projected contact also cannot help, even off-axis. Given the admitted
flat/finite-sample histories, zero extra discriminating readings
are impossible and **one** qualified late off-axis amplitude
is sufficient in the exact two-world task. An independently verified
source-specific late side bit is another one-symbol remedy.
It is not equivalent to a stale earlier source label or to simply
measuring count again.

## 5. What to verify before calling it a tracking test

- Freeze physical rails, authorized source tags, positions, simultaneous
  reference convention, known source amplitudes and the expected receive
  transfer model. Establish central array calibration and a real shared
  ground-truth time/position system independent of model outputs.
- Score reconstructed aggregate, correct unordered separation and
  independently adjudicated rail-identity continuity separately. Equal
  separation should be a hard matched control across pass/return histories.
  If the old receiver can already see a stable unmodeled identifier, it
  is a different condition rather than a failure of the theorem.
- Prelock one late off-axis read with its known distance/frequency band,
  state match and required amplitude/noise margin. Include a symmetry-axis
  or too-early read as a negative control. A measurement made on another
  physical episode is not the paired late reference.
- The [POWDER count audit](https://github.com/20171806011/EM-FloatFormer/commit/b5d10a4c07778c4ba3d9e90101400661be066671)
  is not a source identity archive. The earlier
  [coherent mixture/gauge Q17 result](https://github.com/20171806011/EM-FloatFormer/commit/6c062cffa62e8073bdeb475de4959e8f0f00f6a2)
  uses an initially indistinguishable aggregate to assess roles/dropout;
  here pointwise unordered decomposition is already exact. The
  [cross-day antenna identity audit](https://github.com/20171806011/EM-FloatFormer/commit/03455eba3bc815c3a286b48eeded7a55e487e54d)
  and [independent held-view gauge test](https://github.com/20171806011/EM-FloatFormer/commit/22265b33b3cfc2cdcc58bdf05f67adb69ab5b67c)
  distinguish hardware mapping and reference gauging from this
  physical-label continuation problem. They do not supply an
  already acquired paired two-rail experiment.

## Reproduce and scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true SourceContinuity.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact oracle independently checks 4,352 distance/order and
known-radius cases, 2,368 finite interpolation/reconstruction and
normalized weight cases, 81 small-band and 132 far-band certified
rational power margins. In addition to the fixed-speed polynomial-root
construction, it checks the elementary nonnegative rational cardinal
interpolant whose normalized weights are proportional to
$\prod_{j\ne i}(t-t_j)^2$; that independent control, by itself, does not
establish velocity/acceleration bounds. Lean 4.19.0 checks 14
integer/scaled declarations: common axial range pairs and any
commutative coherent sum, off-axis spread, finite sample matching
and cardinal interpolation, and the sharp interval overlap.
Real analytic uniqueness, derivative bounds, interference calculus,
and the physical calibration premise are written proofs/conditions,
not full Lean formalization. No physical capture, hardware read,
model tests, spending or repository write.
