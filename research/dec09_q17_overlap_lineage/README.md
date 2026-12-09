# Q17: during a real cochannel contact, measure signed accumulated phase

**Result.** Two stationary, independently named civilian emitters can
keep continuous phase and monotone bounded-slew frequencies through a
cochannel interval, yet produce the **same** old, contact and separated
new observations in opposite lineage worlds. This holds even when
the guard windows resolve both complex tones and the common mean phase
is known. One independent **signed differential phase quadrature
during the contact**, not another instantaneous frequency read there,
supplies a sharp identity test in this fixture. A post-contact
slew/phase-noise guard is separately necessary. No field tracking
result is claimed.

## 1. Physically matched histories and admitted observations

Two labeled sources A and B have equal known nonzero amplitude.
Their instantaneous frequencies are $f_c+u(t)$ and $f_c-u(t)$ in Hz.
Their phase difference, in **turns** rather than radians, obeys
$\gamma(t)=\gamma(t_0)+2\int_{t_0}^t u(v)\,dv$; no source phase
reset or arbitrary step is allowed. The common mean phase
$\mu(t)$ follows the fixed $f_c$ carrier and is already independently
referenced in this controlled model. Thus the analytic phase factors
are $e^{2\pi\mathrm i(\mu+\gamma/2)}$ and
$e^{2\pi\mathrm i(\mu-\gamma/2)}$. Positivity of the actual RF
frequencies follows by taking $f_c>D>0$.

- **Old resolved guard.** $u=-D$, so the lower tone is A.
  An earlier independently tagged source binding qualifies that mapping.
  Both old complex components, their calibration and the initial
  lifted phase difference $\gamma_0=D\ell_1$ at pre-leg start are
  known. The same initial condition holds in every compared world.
- **Pre-contact leg, length $\ell_1$.** $u$ rises monotonically from
  $-D$ to 0 with Lipschitz slew at most $L>0$ Hz/s. This is an
  admissible interval with unresolved/withheld ramp data at the
  identifier, not an assumption that recording an entire extra
  coherent transition would be useless.
- **Contact plateau, nonzero declared duration.** $u=0$ exactly.
  The phase difference $\gamma$ is constant. Predeclare a controlled
  magnitude $0<g<1/2$ with $\gamma=\pm g$, both allowed.
  Exact summed contact amplitude can also verify $g$:
  after mean derotation the unit-normalized aggregate is
  $2\cos(\pi g)$ for either sign, and that cosine is one-to-one
  on the permitted positive range. No sign is supplied by that
  sum or by the independently certified collision time. Treat
  $g$ as known in the theorem, not an estimate obtained by
  opening a held identity label.
- **Post-contact leg and new resolved guard.** After a leg of
  length $\ell_2$ with the same slew constraint, $u=sD$ in the
  guard, $s\in\{-1,+1\}$. The leg has $u=s v(t)$ with $v$
  nondecreasing from 0 to $D$. High and low anonymous tones
  are separately detected and their phases reported with
  closed circular per-slot error at most $\eta_f$ turns in
  the already bound frame. Mode amplitudes/frequencies, their
  pairing within the guard, and the common mean phase are
  not unknown extra nuisances. This is a bound on *resolved tone
  phase reports*, not raw ADC samples or an assertion of demixing
  accuracy. Either sign of the per-slot errors is allowed, with
  no probability or independence premise.

Both ramps obey the same slew model (continuous frequency, hence
continuously differentiable phase). Piecewise linear frequency
is allowed. Smoothness/strict slew margins beyond that can make
the limiting equality cases change. More overlap may occur
along a ramp's stalled portion; the declared plateau's entire
interior is always an actual simultaneous cochannel interval.
If a real instrument also sees detailed in-ramp identity information,
it has more observations than this contract. No additional unlabeled
clock or gain ambiguity is used to create the alias.

The independent resolving view is **one** signed scalar at a verified
instant on the plateau. It uses calibrated real steering weights
$(1,-1)$ on the two labeled paths (or their unit-normalized version
and a known rescale). The ordinary contact path uses $(1,1)$.
After phase-referencing to the same $\mu$, the imaginary differential
divided by 2 in the unnormalized convention is
$$
 m=\sin(\pi\gamma)+e_c,\qquad |e_c|\le\eta_c .
$$
Count the needed relative-path phase, sign and gain qualification
explicitly. This could be a matched two-port combiner on a controlled
coherent two-emitter bench. It is not a read of a source ID, a second
frequency scan, or an uncalibrated magnitude channel.

## 2. Exact slew uncertainty and what the whole old/new comparison misses

For a nondecreasing ramp from 0 to $D$ of duration $\ell\ge D/L$,
the lower and upper pointwise envelopes are
$\max(0,D-L(\ell-t))$ and $\min(D,Lt)$. These ramps are both feasible.
Their integrals are $D^2/(2L)$ and $D\ell-D^2/(2L)$.
Their convex mixtures attain the whole interval, with no resets
and the same slew cap. Denote its midpoint by $D\ell/2$ and
its half-width by
$$ W(\ell)=\tfrac D2(\ell-D/L).$$
For the negative rising pre-leg take the negative time reversal,
so its integral is $-D\ell_1/2$ plus or minus $W_1=W(\ell_1)$.
Because $\gamma_0=D\ell_1$, both contact signs are attainable
**iff** $g\le2W_1$. Assume this nonempty condition, not a guess
based on separate old and new marginal scores.

The new high-slot phase **relative to the verified common mean**
is the half-difference with the high tone first:
$$
 p_s=D\ell_2/2+s\gamma/2+\xi,\qquad |\xi|\le W_2=W(\ell_2).
$$
Indeed the integral on the post leg is $s(D\ell_2/2+\xi)$.
The low slot has phase $-p_s$ relative to that same mean.
In the exact mirror comparison $(\gamma,s)\mapsto(-\gamma,-s)$
leave $\xi$ unchanged. The old separate guards **and entire
coherent aggregate contact waveform** agree in both worlds, and
the two complex new tones, in high/low order, also agree.
Both sources physically continue emitting and have continuous
phase. What differs is which original emitter is in the new
high slot. No appeal to poor demixing, aliasing of units, loss
of overall phase gauge, or copying a static source ID is needed.

A source-resolved **instantaneous frequency** at any plateau
instant is $f_c$ for both emitters, and cannot help. Likewise
the magnitude of this signed differential channel is the same
at $\gamma=\pm g$. This is not a claim that all possible
complex-weighted magnitude combiners are uninformative;
some such different menus may implement a sign-sensitive
measurement.

## 3. Sharp two-obstruction gate for one new scalar

Within the declared families, a guaranteed original-to-new labeling
is possible with that one resolving shot **iff**
$$
     \boxed{\ \eta_c<\sin(\pi g)
             \quad\text{and}\quad
             g>2(W_2+\eta_f)\ } .
$$

The first strict threshold separates the two closed report intervals
for the signed contact quadrature. At equality or above a common
report of zero and the mirror worlds defeat any reader—even with
exact final demixing and same IQ reference. The comparison measures
a phase **accumulated through the preceding hidden leg**, not an
instantaneous frequency difference. A known true contact frequency,
or increasing the precision of that frequency, cannot substitute.

Once $\gamma$'s sign is identified, the two high-slot phase arcs have
centers $D\ell_2/2\pm\gamma/2$ modulo one turn and common radius
$W_2+\eta_f$. Both true arc centers are attainable
including the limiting ramps. Their shorter-arc separation is $g$
because $0<g<1/2$. Thus they are disjoint iff the second
inequality holds. For a shared possible high-slot report, split
its lifted shift from the candidate center into a permitted true
post-slew shift and a permitted reporting error (at a wrapped
overlap use one lift per arc). Place the **opposite** report errors
on the low slots. The resulting *full* high/low complex report
pairs agree, including the common mean phase and frequencies, and
the old and contact records can agree with the **same signed**
$\gamma$. Hence a sharper use of the low-slot phase, or perfect
contact phase, cannot fix a violated post-slew guard under this
per-slot error model. Equality leaves the two possibilities
touching. A particular transcript can have a unique assignment
outside this uniform guarantee: accept only when the compatible
worlds all have the same label, not by choosing when tied.
If post-guard errors shared only a common mean shift rather than
allowing the above differential errors, this noise theorem
would not apply as written.

## 4. A minimal planned discrimination, not a new measurement

Use $D=1/4$ Hz, $L=1$ Hz/s, $\ell_1=1$ s, $\ell_2=1/2$ s,
any positive declared cochannel plateau, $g=1/8$ turn.
Then $W_1=3/32$ turn, $W_2=1/32$ turn, and both signs of
contact phase are physically feasible. Pass requires
$\eta_f<1/32$ turn **per late slot**, and the normalized
contact scalar guard is $\eta_c<\sin(\pi/8)$ (so $1/4$
suffices). For a boundary example at $\eta_f=1/32$,
keep the same positive contact sign. The two worlds can produce
high phases $1/32$ and $3/32$ relative to mean; add phase errors
$+1/32,-1/32$ respectively and low-slot errors with opposite
sign. Their full phase reports coincide at high $1/16$ and
low $-1/16$ relative to the mean. This is a two-world witness,
not a guessed uncertainty from absolute phase drift.

For a prospective controlled holdout, compare mirrored source
trajectories using the same constant amplitudes, independent source
binding, common phase reference and bounded-slew receipts. Price
the one cross-path signed quadrature separately from the primary
old/contact/new recordings. Keep its independent gain/polarity
binding, verify that the plateau is genuinely cochannel, and
guard and phase-score the two classified end slots separately
from anonymous detection. A positive margin can justify the
label, a boundary result must permit “unresolved.” Without the
binding/guards or with a reset, do not claim the test's threshold
for unstructured recordings. Contrast a same-contact frequency
measurement and (with declared steering) a differential magnitude
read to expose the wrong-observable shortcut.

Compared with [Q5 anonymous recurrence 3a486fb](https://github.com/20171806011/EM-FloatFormer/commit/3a486fb8),
both sources here continue emitting and no stable tag is used
to match a returning event. [Q17 relative-gauge cycles 308d161](https://github.com/20171806011/EM-FloatFormer/commit/308d161),
[two-rail pass/return ef27198](https://github.com/20171806011/EM-FloatFormer/commit/ef271982412194e875afa4fd0e6783b1396fd27d),
and [coherent dropout 6c062cf](https://github.com/20171806011/EM-FloatFormer/commit/6c062cffa62e8073bdeb475de4959e8f0f00f6a2)
address source-tag gauge binding, position projections, or
aggregate-only endpoint mixtures. Here physical chirp phase
accumulation, a signed read **while both frequencies coincide**,
and the post-slew error guard jointly determine label continuity.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true OverlapLineage.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks ten elementary algebra/finite facts including
piecewise ramp area relations in scaled variables, the mirror
and full-phase-pair relations, exact closed-line overlap,
signed-contact ambiguity, and both rational boundary regimes.
The integral envelope argument, circular arc reasoning and
instrument model are written proof. Exact rational replay
integrates physical ramps, matches full phase pairs and checks
endpoint collisions. No captures, host, sealed data or hardware
were used.
