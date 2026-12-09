# Q18: one feedback can fix an answer without identifying its scope

A positive correction on one recorded tone can mean **that episode only**,
**this receiver**, or **a shared cross-task readout rule**. Those are
different interventions, not three names for the same improvement. This
package gives a minimal held probe separating them in a one-cause model,
a sharp support/uncertainty condition before updating, a counterexample for
mixed causes, and one nontrivial output that must stay exactly unchanged.
It does not measure how a language model or a hardware receiver learns.

## 1. A three-tone signed phase task

Use equally spaced tones \(f=f_0+k\Delta f\), \(k\in\{-1,0,+1\}\), and a fixed
small unwrapped phase branch in radians with independent reference truth.
Write \(r=\phi_{\rm raw}-\phi_{\rm true}\) for the signed readout residual;
an action \(a\) subtracts \(a\) from the raw phase. Unknowns \(E,D,T\) are
modeled by
\[
 r(d,c,k) = E\,1_{\{(d,c)=(A,c_0)\}} + D\,1_{\{d=A\}} + kT .
\]
\(E\) is an offset attached to that exact captured episode (e.g. a reference
phase once reset), \(D\) an offset in receiver A's calibration that persists
on its other captures, \(T\) a common readout slope on the declared family
(e.g. the same incorrect digital delay correction, re-referenced to
\(f_0\); its per-tone phase is proportional to \(2\pi\Delta f\,\delta\tau\)
with convention-dependent sign).

Scope assumptions matter: hardware B has no such A-specific offset and
uses the same declared firmware/reference convention for this family.
Different hardware gain, reference planes, wrapped phase, a local B slope,
or differing tone units are *not* self-correcting. Unless known or checked
independently, each can add a different model column. The sources are not
required to have zero phase curvature; only the residual has this small
affine dependence on the declared grid.

In the three pure worlds, each only one of \(E,D,T\) is nonzero and equals
a small \(\Delta>0\). A first exact trusted label on \(A,c_0,+1\) says
\(r=+\Delta\) in every world. The raw uncalibrated file need not break
this ambiguity: choose the same observed raw phases, and set the
unobserved true phases to raw minus the world's residual. The sole
verified old tone is still identical across the worlds. These worlds
only differ in calibration/reference truth elsewhere, not in labels the
receiver is assumed to have already seen.

## 2. Optimal discrimination with one cause and one new scalar

Freeze a true new episode \(c_1\ne c_0\) and suppress the new truth until
the question and inference are locked. Probe a signed phase residual on
**A, \(c_1\), the opposite tone \(k=-1\)**.

| Actual scope | Old \(A,c_0,+1\) | Probe \(A,c_1,-1\) | Unseen \(B,c_1,+1\) |
|---|---:|---:|---:|
| Episode E only | \(+\Delta\) | \(0\) | \(0\) |
| Receiver A D only | \(+\Delta\) | \(+\Delta\) | \(0\) |
| Shared rule T only | \(+\Delta\) | \(-\Delta\) | \(+\Delta\) |

This is the **only three-way scalar** in the declared
\(2\) receivers × \(2\) episode slots × \(3\) tones menu. On an old A record
the episode and receiver scopes are indistinguishable; on B they are
both zero; on a fresh A record, center aliases E with T, and repeating
the same positive tone aliases D with T. Merely returning to another
tone of \(c_0\) does not test new-episode scope. A contemporaneous
independent phase reference plus waveform yields the signed *residual*;
the raw phase, magnitude, stale phase truth or a copied old output is
not that witness.

In particular, before this probe no common **nonzero** correction on the
target \(A,c_1,-1\) is even guaranteed non-worsening in absolute phase
loss. With \(r=+\Delta\) an innocuous update satisfies
\(0\le a\le 2\Delta\); with \(r=-\Delta\) it satisfies
\(-2\Delta\le a\le0\). Only \(a=0\) is common (and in the episode-only
world the held phase is already correct). In contrast, subtracting
\(\Delta\) on the observed old query is supported by the old feedback.

**Sharp noisy separation.** After old report \(y_0>\eta_0\) with bounded
error \(\eta_0\), the true common pure-world amplitude is in
\([y_0-\eta_0,y_0+\eta_0]\). If the new scalar residual measurement has
error at most \(\eta_1\), the three possible report bands are
\[
 [-\eta_1,\eta_1],\quad
 [y_0-\eta_0-\eta_1,y_0+\eta_0+\eta_1],\quad
 [-y_0-\eta_0-\eta_1,-y_0+\eta_0+\eta_1].
\]
They are pairwise disjoint exactly for \(y_0>\eta_0+2\eta_1\), with
ambiguity at equality. On band overlap report the compatible worlds or
abstain; a model can still separate particular reports outside the
overlaps. These are deterministic support conditions, not a Gaussian
claim or an empirical confidence level.

More generally, if available evidence identifies the held residual
only as an interval \([\ell,u]\), the only nonzero actions guaranteed
non-worsening in every compatible world are \(0<a\le2\ell\) when
\(\ell>0\), or \(2u\le a<0\) when \(u<0\).
Move strictly inside that range to guarantee strict improvement.
This follows by intersecting the legal actions for each residual; a
sign that remains unknown gives no blanket license to write.

## 3. Mixed causes: the best first diagnostic is not the best two-probe panel

With unrestricted mixtures, the two readings above are
\(y=E+D+T\) and \(v=D-T\). The shift
\((E,D,T)\mapsto(E-2s,D+s,T+s)\) leaves them unchanged but moves the
held B prediction by \(s\). Exact example:
\[
 (E,D,T)=(1/16,1/32,1/32)\quad\hbox{versus}\quad
 (3/16,-1/32,-1/32).
\]
Both give old \(y=1/8\) and fresh A/opposite \(v=0\), while B/+ gives
\(+1/32\) versus \(-1/32\). The middle observation no longer identifies
the scope even with zero noise. It diagnosed three particular worlds,
not all mechanisms.

In any open small-phase parameter set, with arbitrary mixtures the
linear target \(f^\top(E,D,T)\) is identified exactly if \(f\) is in the
span of the feedback rows: any row outside this span admits different
targets along a feedback null direction. Hence all three coefficients
require two new scalar probes after the original one. The dedicated
B check must actually carry new signed phase truth in the same declared
convention; no cross-device extrapolation is counted as its own evidence.

Keep one calibrated B read \(w=r(B,c_1,+1)\). Choose the other new read
\(v=r(A,c_1,k)\). The exact inverse is
\[
 T=w,\qquad D=v-kw,\qquad E=y-v+(k-1)w.
\]
For bounded errors of common radius \(\eta\) on the three measurements,
coordinate error radii in units of \(\eta\) are:

| A fresh tone \(k\) | Episode \(E\) | Receiver \(D\) | Shared \(T\) | Worst coordinate |
|---:|---:|---:|---:|---:|
| \(-1\), single-cause diagnostic | 4 | 2 | 1 | 4 |
| \(0\) | 3 | 1 | 1 | 3 |
| \(+1\), same tone as training | 2 | 2 | 1 | 2 |

Each coordinate radius is sharp for worst-case independent bounded
perturbations (the admissible errors fill the full box): choose the
corner signs to align with its inverse row. With no restrictive prior
on the coefficients, opposite corners give indistinguishable reports
and opposite coefficient offsets, so the midpoint is minimax for
that coordinate. Work at sufficiently small phase units/noise so
these fixtures remain in the unwrapped branch. A B read at \(-1\) merely
reverses the sign of \(w\) and has the same errors; a B center read
does not identify \(T\). Thus once the budget includes one A and one
B held read, the optimal worst-coordinate design measures the **same**
positive tone at A, not the opposite sign as in the best one-shot
sparse diagnostic.

A different receive topology could have an unknown B offset or
local B slope. In that wider model a single B tone does not certify
transfer; a B tone difference cancels an additional B offset but cannot
cancel an independently unknown B slope without also erasing the
target evidence. One tested B receiver and a promised common
convention are not the same as measured transfer to an unrestricted
class of receivers or tasks.

## 4. Exact unchanged control and experiment bookkeeping

For any true phase profile, take the legitimate readout
\(C=\phi_{-1}-2\phi_0+\phi_{+1}\) within a single source/episode/receiver
on the same unwrapped grid. It cancels constants and slopes, so **every
allowed episode, receiver or shared correction leaves this output
exactly unchanged**. It need not be zero: the fixture has true phase
profile \((1/16,-1/16,1/8)\), giving \(C=5/16\).
A host that subtracts \(1/8\) only from the stored high tone would instead
change the curvature by \(-1/8\). A wrong but affine scope can leave
\(C\) unchanged while worsening absolute phase; therefore this
unchanged control is necessary for the declared patch family, not
sufficient for declaring learning or transfer.

Lock the independently sourced reference truth, phase branch, episode
IDs, hardware scope and update support before writing. Score the exact
old episode, genuinely fresh same-device phase, separate-device held
phase, and already-correct invariant output independently. These are
three different assertions about generalization and an explicit
no-degradation check. If a later frozen host implementation has a
recipe with the right coefficients only on old examples, none of the
other three scores is established from that alone.

## 5. Reproducibility and proof boundary

```sh
python -B verify.py | cmp - exact-check.json
lean --version   # 4.19.0 used
lean FeedbackScope.lean | cmp - lean-axioms.txt
```

The verifier exhausts all 12 declared probes, 385 nondisjoint/disjoint
band cases, 4,374 exact mixed inverses, 97 finite update checks and
36 invariant controls. Lean checks ten scaled-integer lemmas,
including unique single-cause probe, no universally safe nonzero
action, closed noisy bands, curvature preservation, an explicit
unidentifiable mixed direction, inverse coefficients, and two sharp
error witnesses. The real-valued nullspace argument, physical phase
assumptions and complete experiment protocol are written, not fully
formalized; no actual waveform/model-weight experiment or measurement
of real generalization is claimed.

Primary technical background: [Keysight phase accuracy and the difference
between electrical delay and phase offset](https://helpfiles.keysight.com/csg/NA520xA/S2_Opt/Phase_Accy.htm);
[SAS/STAT linear estimability and row-space condition](https://support.sas.com/documentation/cdl/en/statug/66859/HTML/default/statug_intromod_sect003.htm).
The two observational regimes and their small fixture are the subject here,
not a new general result about linear estimability.
