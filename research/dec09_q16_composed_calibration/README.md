# Q16: exact module fits do not determine which paired pilot makes their composition predictable

**Result.** A device library and a propagation-path library can both be
exact **complex** calibrations and share a certified carrier phase, yet
fail to predict a held coherent port power. A common delay ties the
unbound upper and lower sideband phases, but this helps only if the
specific held answer uses that constraint. For a single real paired
pilot, an exact criterion concerns the relative phases of the first
and second harmonics in the held power. On one passive three-mode
fixture, every possible single paired pilot fails regardless of its
reference phase; two fixed quadratures suffice. Another fixture with
all three modes nonzero needs only the sideband-to-sideband contrast,
although it still cannot identify the delay.

## Physical and information contract

The two separate native libraries each already know their complete
relevant complex coefficients exactly, in their own calibrated frame.
Use a passive three-line coherent comb at \(f_0-\Delta f,f_0,f_0+\Delta f\),
with \(\Delta f>0\). The path's three output amplitudes \(p_j\) and the
receiver's fixed complex demodulation/mixing row \(r_j\) are known.
The device is downstream, order is known, the three mode identities
are fixed, and the nominal time/phase relation within each library is
known. Their **common carrier phase and scale** are locked independently.
An unbound stable interlibrary timing offset \(\delta\) still gives
relative transport \((e^{-i\theta},1,e^{i\theta})\) on lower, carrier,
and upper modes, where \(\theta=2\pi\Delta f\,\delta\) with a fixed sign
convention for the offset. Removing the common carrier phasor does not
remove this sideband phase slope. The feasible \(\theta\) covers the
**whole circle** modulo \(2\pi\); there is no known short time-of-flight
interval, integer lift, simultaneous three-line common-epoch sweep, or
extra relative basis receipt. A known short arc could make a selected
single cosine injective and is a different problem.

This is one coherent signal composition at a fixed synthesis tick:
after calibrated downconversion the three contributions are added as
complex numbers and squared. The predeclared held answer is
\[
 H(\theta)=|a+b e^{i\theta}+c e^{-i\theta}|^2,\qquad
 (a,b,c)=(r_0p_0,r_+p_+,r_-p_-).
\]
It is **not** the separate powers or the power averaged over a whole
relative phase period (which erases both harmonics below). A concrete
realization can retain raw independent sideband samples, coherently
demodulate each channel, and sum the three complex values at the same
declared output tick in an exact calibrated scale. Traceable physical
reference planes and common mode indexing are required; the
[NIST conducted channel-sounder verification](https://nvlpubs.nist.gov/nistpubs/TechnicalNotes/NIST.TN.2076.pdf)
is context for that calibration practice, not evidence that a real
record meets these assumptions.

Before scoring the held receiver × path output, a separate matched
loopback/reference pair at the interlibrary interface may measure **one
real contrast**
\[
              Y_{m,\psi}(\theta)=\cos(m\theta+\psi),
        \qquad m\in\{1,2\},\quad \psi\ \text{preselectable}.
\]
It must share the same unknown phase slope as the actual connection
through prediction. A carrier/sideband pair supplies \(m=1\);
a lower/upper sideband pair supplies \(m=2\) because the relative
sideband product is \(e^{i\theta}\overline{e^{-i\theta}}=e^{2i\theta}\).
A balanced interferometer returning one normalized signed power
difference, with a known phase control \(\psi\), realizes the
declared real contrast. It is one *contrast*; separately reading
both power ports to form it would require both hardware samples.
A sideband-only trial reads the **relative product**, not both
sideband phases separately against the carrier. The pilot uses a
matched interface fixture separate from the held response and cannot
be arbitrarily chosen to return the held three-mode power itself.
The held truth is sealed until scoring. No drift between pilot and
target, hidden disclosure of the held power, or per-mode independent
unbound phase is assumed.

## Exact one-paired-pilot criterion

Set
\[
 C=|a|^2+|b|^2+|c|^2,\quad
 h_1=b\bar a+a\bar c,\quad h_2=b\bar c .
\]
Expansion gives \(H=C+2\operatorname{Re}(h_1e^{i\theta}+h_2e^{2i\theta})\).
For a first-harmonic real pilot at a fixed phase \(\psi\), let
\(x=\cos(\theta+\psi)\) and \(y=\sin(\theta+\psi)\). Its two lifts
differ only in the sign of \(y\), and, with
\(v_1=h_1e^{-i\psi},v_2=h_2e^{-2i\psi}\), their *odd* power component is
\[
       -2y\bigl(\operatorname{Im}v_1+2x\operatorname{Im}v_2\bigr).
\]
At every \(x\in(-1,1)\) both signs are admissible, with
\(|y|=\sqrt{1-x^2}\). The exact necessary and sufficient condition
for this single contrast to determine the held answer is therefore
\[
            h_1e^{-i\psi}\in\mathbb R,\qquad
            h_2e^{-2i\psi}\in\mathbb R .
\tag{1}
\]
When it holds, the even part directly evaluates the held power
\(C+2\operatorname{Re}(v_1)x+2\operatorname{Re}(v_2)(2x^2-1)\);
recovering an unwrapped delay is not necessary. When it does not
hold, the exact worst conditional absolute estimation error at the
reported \(x\) is
\[
 2\sqrt{1-x^2}\,
 \big|\operatorname{Im}v_1+2x\operatorname{Im}v_2\big| .
\tag{2}
\]
Taking the midpoint of the two lifted powers attains this bound;
the two equal-report worlds force it (also for worst expected
absolute loss with decoder randomization). Maximizing over \(x\)
gives the exact worst-case loss for this fixed pilot phase.

With both harmonics nonzero, some first-order pilot phase satisfies
(1) iff
\[
                     h_2\bar h_1^{\,2}\in\mathbb R .
\tag{3}
\]
Any \(\psi\) aligning the first harmonic differs from \(\arg h_1\)
by an integer multiple of \(\pi\), which has no further effect on the
second harmonic phase. If only one harmonic is present, tune to its
phase. The product in (3) is unchanged by reparameterizing the unbound
phase origin \(\theta\mapsto\theta+\alpha\), so this constraint is not a
choice of undocumented library convention.

For a second-order pilot, \(\theta\) and \(\theta+\pi\) always have
identical output, even for the **complex** relative sideband product.
Their held powers differ by \(4\operatorname{Re}(h_1e^{i\theta})\),
so \(h_1=0\) is necessary. If \(h_1=0\), the fixed-phase condition is
\(h_2e^{-i\psi}\in\mathbb R\), sufficient by evaluating the single
remaining cosine and necessary by its two reflected lifts. Thus
a second-order phase can always be tuned when \(h_1=0\). If both
harmonics vanish, no pilot is needed. In all cases two first-order
contrasts at phases \(0,-\pi/2\) give \(\cos\theta,\sin\theta\) and
suffice. No allowed adaptive method with only one contrast can first
learn an unknown link phase from the exact native libraries, because
those libraries are identical across the entire admissible delay
family.

## Passive fixtures and control that changes the answer

For the obstructed instance take all path amplitudes \(1/2\) and
receiver weights \((1,2,i)/3\) in the \((0,+,-)\) ordering, so
\((a,b,c)=(1,2,i)/6\). The path and receive norms are respectively
\(\sqrt3/2\) and \(\sqrt6/3\), at most one; the differential phase
transport is diagonal unitary. In the unscaled numerators,
\(h_1=2-i,\ h_2=-2i\), and
\(h_2\bar h_1^2=8-6i\). Hence no \(m=1\) real paired pilot works at
any phase, and \(h_1\ne0\) precludes any \(m=2\) pilot.
The exact minimum is **two real paired contrasts**.

A particularly direct indistinguishable pair is \(\theta=0,\pi\):
the entire separate native fits and the carrier reference agree;
even a complex relative sideband reading equals \(1\) in both.
The held powers are nevertheless \(10/36\) and \(2/36\).
This is partial phase linkage, not reordering devices or
conjugating one measured native module.

For the positive boundary take \((a,b,c)=(1,1,-1)/6\), still all
nonzero. Its first-harmonic coefficient **cancels**
(\(b\bar a+a\bar c=0\)), and
\[
 H(\theta)=(3-2\cos2\theta)/36 .
\]
A single real sideband-pair pilot \(\cos2\theta\) therefore supplies
the entire held answer; ambiguity between \(\theta\) and \(\theta+\pi\)
survives but is irrelevant to this task. With a different passive
weight example \((1,1,1)/6\), both harmonics occur but have aligned
phase, and the first-order \(\cos\theta\) alone suffices. The useful
calibration is decided by the coherent **held functional**, not just
by having all three spectral lines present.

## Comparisons and verification

- [Ordered-transfer intensity and handedness, 2ee6d27](https://github.com/20171806011/EM-FloatFormer/commit/2ee6d27230f11e7822cc7d34e826173f58ee863a)
  shows an order/conjugation ambiguity under linear powers. The native
  data here are exact complex fits, topology is fixed and there is no
  conjugation ambiguity. The unbound quantity is a cross-library
  *differential* sideband phase slope, even after locking the carrier.
- [Adaptive Jones rays, d1e26f1](https://github.com/20171806011/EM-FloatFormer/commit/d1e26f12963b4b8a05bf486b6e90cbff05b7caaa)
  determines an operator class from adaptive trial rays. Here the
  operators are already known in their native frames and the requested
  output may be predictable **without** identifying the remaining
  interlibrary delay.
- [Q17 calibrated identity synchrony, 308d161](https://github.com/20171806011/EM-FloatFormer/commit/308d16194aba952cfa3a053667849d95d317f4a7)
  binds scalar burst gauges to reattach distinct named tracks. Here
  there is a fixed ordering of known modes and nontrivial harmonics
  of a coherent single-port sum; observing just a global reference
  scalar cannot supply their differential phase relation.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ComposedCalibration.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks ten scaled-integer statements: raw power expansion,
cancellation, the opposite-phase twin, the Fourier reflection and
half-turn differences, numerical misalignment invariant, and
two-point error lower-bound algebra. The full circle, calibrated
modes, trigonometric fibers and continuous minimax criterion are the
written proof, not formalized end-to-end. The independent Python
replay implements complex rational path/receiver composition and
checks 676 matched comparisons across 26 rational pilot phases,
the two exact held-world powers, and both one-pilot positive controls.
It samples finite rational phases for audit, not as a substitute for
the analytic result for every phase. No physical receiver, data access,
model output or real held prediction was obtained.
