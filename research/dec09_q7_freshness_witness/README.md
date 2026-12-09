# Q7: a power-preserving differential phase cycle tests a newly measured scalar

**Finding.** A stable source and a saved scalar can legitimately give
the same value. In a controlled two-path bench, keep the actual target
power fixed and change *only* the relative phase delivered to the
readout. With just the original scalar retained, one deterministic
post-freeze setting cannot uniformly distinguish a new acquisition
from reuse. Two new settings can. The best two jointly preselected
settings are a 120-degree and a 240-degree phase shift from the old
setting. In the contract below, they give a sharp bounded-error gate,
including the original cached value: **4 eta < 3 C** against a
re-emitted stale center, or **2 eta < 3 C** against byte-identical
value reuse. These are properties of a calibrated civilian controlled
read, not proof of digital ancestry, independent noise, or findings
about an actual receiver.

## Physical fixture, saved state, and model alternatives

A stable narrowband source supplies two coherent modes with
complex amplitudes a,b, fixed during the episode. The physical
target is upstream total power P=|a|^2+|b|^2 (or any statement
of that P), not the output of the changing analyzer. A
downstream isolated phase actuator applies diag(1,exp(i phi))
before a lossless two-port hybrid; the receiver measures one
output intensity, in **twice physical bright-port-power units**:

$$
 F_\phi=|a+e^{i\phi}b|^2=P+2\operatorname{Re}(c e^{i\phi}),
 \qquad c=\bar a b.
$$

The phase operation preserves each incident magnitude and P
exactly. Its setting may redistribute power between the bright
and complementary ports; it does not vary or actuate the
source. Require a trusted contrast floor |c|>=C>0, common
matched phase over the acquisition interval, unchanged
calibration and bounded readout error eta in the *same
power units as F*. There is no independent value of P or
quadrature of c available to the decoder, nor a tight prior range
of P that would implicitly reveal one. In particular the family
allows every relative phase at |c|=C and all P>=2C there.
The standard interference law is physical, e.g. the
[BIPM SI-metre interferometry guidance](https://www.bipm.org/documents/20126/41489670/SI-App2-metre.pdf/0e011055-9736-d293-5e56-b8b1b267fd68#page=12);
it does not provide the independence, stability, or error
certificate for this bench.

The retained report r0 came from phi=0, and was locked **before**
the phase cycle. Each extra setting costs one actual scalar
acquisition in the live branch. There is no extra amplitude
channel or access to old raw I/Q. Compare these declared
physical/report models:

1. **Live:** the three underlying means are
   (F0,F_phi1,F_phi2) for the same stable P,c; each displayed
   value, **including r0**, has an unknown error in [-eta,eta].
2. **Stale center re-emission:** the same earlier underlying
   scalar F0' is used as the center for r0 and both later
   values instead. Bounded electronic readout errors may differ
   between all three emissions, independently *allowed* in a
   product of closed intervals, not assumed probabilistically
   independent. This allows a reused reference to return a
   numerically changed report. It does **not** add arbitrary
   stale values from other windows or applying a new digital
   operation to full previously stored raw data.
3. **Literal copy:** the later values equal r0 exactly (or the
   same decoded bytes at the declared interface), rather than
   a separately perturbed re-emission of an old center. The
   observed old report in the live model can still be noisy.

The stale and live calibration worlds may have different
unknown relative phases while keeping **the same true P**.
Each world keeps its own physical state unchanged within
the episode. Commands/metadata are the same in the paired
worlds and are not evidence. The guarantee is deterministic
worst-state discrimination over the bounded error model.
Probabilistic randomized phase selection with an allowed
failure rate, or choosing the second new phase after seeing
the first new read, is not analyzed here. The two phases may
both depend on the locked old scalar, but they are chosen
jointly **before** the new report is seen.

## Why one extra setting cannot certify a fresh reading

For a chosen phase phi the true difference to the original
setting is 2 Re[c(exp(i phi)-1)]. If the chord is nonzero,
take |c|=C perpendicular to it in the real plane; the
difference vanishes exactly. If it is zero every c works.
This is a true zero-error collision with a physically stable
target and both hypotheses giving the same old and new
reports. Even if the new phase is selected using the known
old scalar, first fix a sufficiently high reported level q0
(at least 4C), then choose the invisible direction for the
selected phase and set P=q0-2 Re(c)>=2C. The modes realizing
any such P,c exist: their squared amplitudes are the
nonnegative roots of t^2-P t+|c|^2=0, with relative phase
freely set. No inference from a nonzero effect on a typical
phase gives the clean worst-state assertion. In particular,
a continuously randomized angle can almost surely avoid the
noiseless blind angle of any fixed nonzero c; this is a
different probabilistic quantifier, not contradicted here.

## Two settings, exact separation from both stale models

Let D be the range (max−min) of the three **true** bright-port
values in the live world. The displayed range can decrease
by at most 2 eta. Stale center re-emission has range at most
2 eta, and literal copy has zero range. The inequalities are
sharp including the recorded old value:

- If D<=4 eta, take s halfway between the true extrema; every
  true live value f_i is within 2 eta of s. The common report
  vector r_i=(f_i+s)/2 is then feasible both with live means
  f_i and with a constant stale center s, with all errors
  within eta. At the same total P, that stale center is
  physically legal: |s-P|<=2|c|, so take c' of the same
  magnitude as c with Re(c')=(s-P)/2. Its old true report is s.
- If D<=2 eta, simply report s at all three slots. This is a
  legitimate error realization for a live receiver and exactly
  the same literal copy, including r0=s from that same-power
  stale control.

Writing v_i=(cos phi_i,sin phi_i), phi_0=0, D is 2|c| times
the span of projections of these three unit-circle points
onto the direction (Re c,-Im c)/|c|. The minimum over
directions is the triangle's **shortest altitude**, with
zero width when degenerate. One short proof: between
successive directions normal to its edges, extreme vertices
are fixed and the projected difference w is nonnegative
with w''=-w. Its minimum on that interval is at a boundary;
there a supporting side gives the corresponding altitude.
The shortest altitude is from the vertex with largest
interior angle A. Because the circumradius is 1, it is
2 sin B sin C, where B,C are the opposite end angles on
the longest side. With A>=pi/3, B+C<=2pi/3, so
sin B sin C <= sin^2((B+C)/2) <= 3/4. Equilateral attains
altitude 3/2. The best uniform D is therefore exactly 3C,
and depends on *relative* executed settings, not their
measurement order or absolute initial phase. For example
0/90/180 degrees has unit triangle minimum width 1, a worst
brightness separation of only 2C at the same three reads.

This matching lower bound still holds when choosing both
new settings from r0: fix an old display q0>=4C first,
pick a blindest direction for its resulting triangle with
|c|=C, then choose the true P by globally translating all
centers so the specified common-report construction has
r0=q0. The required shift obeys |q0-P|<=2C, so the chosen P
is physically feasible. In the collision the stale world
uses that same true P, same |c|, and potentially another
relative phase. This does not compare states with a changed
physical target to manufacture a larger report spread.
If the phase policy can consult a fresh first report to
choose its second setting, this old-display construction
alone supplies no optimality argument.

For the useful equilateral receiver, with u=Re(c), v=Im(c),
the three centered brightnesses are 2u, -u-sqrt(3)v,
-u+sqrt(3)v. As a separate check against scaling mistakes,
put A=3|u| and w=sqrt(3)|v|. Their range is
max(A+w,2w), with squared value at least A^2+3w^2=9|c|^2:
if w<=A expand (A+w)^2, whose excess is 2w(A-w);
otherwise expand (2w)^2, whose excess is w^2-A^2.
At real c=C the range is 3C exactly.

Thus if 4 eta < 3C, classify by displayed range greater than
2 eta for the re-emission model (zero for literal when
2 eta < 3C). This is full classification only under the
promised alternatives and verified operating contract.
At equality the closed error intervals really touch. Examples,
all values in the calibrated F units:

| Model | Same true P | C | eta | Live means (old, new1, new2) | Shared displayed reports | Stale center |
|---|---:|---:|---:|---|---|---:|
| Re-emission | 16 | 4 | 3 | 24, 12, 12 | 21, 15, 15 | 18 |
| Literal | 8 | 2 | 3 | 12, 6, 6 | 9, 9, 9 | 9 |

For the first stale control take c'=1+i sqrt(15); for the
second take c'=(1+i sqrt(15))/2. Each realizes the listed
center at the same true P as its live twin. Outside the
strict bound, a legal range exceeding 2 eta still rules out
the re-emitted scalar on that episode, but a small range
need not establish either provenance. Return inconclusive
rather than certify stale.

## The independent receipt that cannot be skipped

A deliberately matched **common phase** sham applies
exp(i phi) to *both* arms, with the same phase values and
same input waveform, clock and exposure. Because
|exp(i phi)(a+b)|^2=|a+b|^2, actual new captures remain
identical to the old mean. If the unknown reference
coupling permits this common instead of differential
action, the live sham and a stale replay of the same
underlying original scalar are exactly indistinguishable,
even with zero report error, identical P and **identical c**,
and arbitrarily many additional settings. If the visibility
floor C might be zero, one absent interfering arm gives
another indistinguishability. Thus log the independently
calibrated *differential* phase action and target isolation
over the aperture, not just actuator command or mode
name. The proposed live/sham check concerns a calibrated
physical bench; a stale system allowed to recompute the
new brightness from old raw coherent data is outside the
two models, and passing does not audit digitized provenance.
An amplitude change or unknown inter-read phase drift
that invalidates the source constraint may invalidate both
the decision and the target-preservation argument; neither
may be assumed away based on one flattering trace.

This differs from [Q7 innovation variance](https://github.com/20171806011/EM-FloatFormer/commit/9c631d62044b2679c2e9008ff33500ec11b73caa)
and [crossed covariance calibration](https://github.com/20171806011/EM-FloatFormer/commit/8f455e39c61f8f66f43d7286b9580978230f4d64):
both concern error covariances, not a controlled effect
with a physically unchanged target. [Q13 durable calibration link](https://github.com/20171806011/EM-FloatFormer/commit/e8dcdbd39f9567daa0c978fc2e46006bab84bc32)
conditions old evidence on a gain receipt; we generate
a new target-invariant contrast. [Q16 carrier/sideband pilots](https://github.com/20171806011/EM-FloatFormer/commit/6642cf425c116d1e813c1c046d05ac2d0943b87e)
use harmonic observations to identify a different held
coherent prediction, not to distinguish a re-emitted
scalar with bounded error. Angle cycling itself is a
standard interferometric technique; the operational
claims here are the sharp scalar reuse margins, the
same-P boundary examples, and the distinction from a
common-phase sham, not a new interferometer or general
authentication scheme.

## Checks and scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true FreshPhase.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail when replaying. Lean 4.19.0 checks nine
declarations: integer-scaled squared-width inequality,
bounded shared-report interval arithmetic, exact threshold
fixtures and integer rotation norm identity. Real circle
geometry, physical power normalization, equal-power lift
to complex amplitudes and policy quantifiers are written
proofs, not a full end-to-end formalization. The checker
uses exact fractions/radical comparisons for finite phase
triples and interval controls; it does not measure hardware,
open archives, run a model or provide empirical novelty.
