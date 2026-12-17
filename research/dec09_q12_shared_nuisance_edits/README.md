# Q12: matched-size window edits can disagree because they move common gain

**Result.** A legal edit of a claimed window can flip a score, while an
equal-power edit of an irrelevant window does not, even if a reader uses
**only** a shared gain. In a declared scalar gain path with a binary target
edit, we give an exact intervention requirement: the best legal compensated
target edit reaches a gain distance \(d\) from the original gain, and the
minimax absolute error for the fixed-gain target effect is \(Ld+2\nu\).
Above the resulting strict margin, one properly chosen edit after a
baseline score suffices. Below it, even exhaustively re-scoring the
entire legal control menu cannot distinguish a global gain-only reader
from a large fixed-gain effect.

## A same-parent matched-size counterexample

Use two disjoint coherent four-sample slots with identical carrier and
duration, for example \(\sqrt{P_j}i^n,\ n=0,1,2,3\) and \(j=1,2\).
The calibrated pre-normalization powers are \(P_1,P_2\).
A weighted block automatic-gain calculation uses
\[
S=s_0+w_1P_1+w_2P_2+u,\quad g=1/S,\qquad
P_j^\mathrm{out}=gP_j ,
\tag{1}
\]
so \(g\) is the **power** gain, not the voltage/phasor gain
(which is \(\sqrt{g}\)). This can be realized as a buffered deterministic
gain applied to the record after both slots, or as a matched feed-forward
gain circuit; no acausal analog behavior is assumed. A unit calibration
probe under the same gain reads \(g\). The ballast \(u\ge0\) is a separately
calibrated non-answer input to the gain detector (e.g. a guard-band pilot
removed from the reader input after gain is determined).

Take \(s_0=1,w_1=2,w_2=1,u_0=2,P_1=P_2=1\) in fixed normalized units.
The nominal relevant replacement changes \(P_1\) to 2, and the matched
irrelevant control changes \(P_2\) to 2. Each edit adds identical incident
power for identical duration, hence identical incident energy, but their
weighted contributions to the gain control differ. Both controls are
attainable from the same underlying parent recipe, with the same carrier,
clock, remaining window, gain logic and full visible status tuple.
The weights reflect a deliberately known detector response, not measured
hardware AGC dynamics.

Here are two frozen, typed readers with exactly the same observations:
\[
T_{\rm content}=(P_1-1)/56,\qquad
T_{\rm gain}=\min\{1/56,\max(0,1/7-g)\}.
\]
The first may recover actual \(P_1\) from \(gP_1\) and the matched unit
reference \(g\), then ignore the gain. The second can use that reference
alone and never read \(P_1\). Both outputs are bounded in this example.

| Locked control | Physical \(P_1,P_2,u\) | Common gain | Content score | Gain-only score |
|---|---|---:|---:|---:|
| Original | \(1,1,2\) | \(1/6\) | 0 | 0 |
| Equal-size relevant edit | \(2,1,2\) | \(1/8\) | \(1/56\) | \(1/56\) |
| Equal-size irrelevant edit | \(1,2,2\) | \(1/7\) | 0 | 0 |
| Relevant edit with reserve drop | \(2,1,0\) | \(1/6\) | \(1/56\) | 0 |

Even noiseless score readout and an observed answer change only in the
nominal relevant arm do not establish a content effect. The compensated
arm, if legal, matches the *gain*, not just edit size: the required ballast
drop is \(2\), the weighted increase from the relevant rail.

## Declared causal variable, menu and what a receipt must certify

Let \(a=0/1\) label original/one **binary** target replacement, not a
continuous treatment. Write a frozen, signed **real-valued typed score**
as \(T(a,g)\), and define the intervention target
\[
 \tau=T(1,g_0)-T(0,g_0),
\]
where \(g_0\) is the original calibrated gain. This is a controlled local
effect; it neither names the sole origin of a signal nor establishes what
the reader did internally. A gain-only reader \(T(a,g)=G(g)\) has
\(\tau=0\), but not every zero local effect implies a globally gain-only
reader.

The audit can score the original at \(g_0\), repeat it, and choose ballast
with \(u\in[u_\mathrm{lo},u_\mathrm{hi}]\) on either target level. It can
also run the named target-unchanged irrelevant control. It cannot use
smaller target changes, change the unaffected windows in a joint target
arm to reach a different gain, free-track an unreported analog state,
override the AGC in an uncharged arm, or see any alternative truth for
free. The hidden operating state required in the model is exactly the
one calibrated scalar \(g\). External receipt requirements are:

1. The two treatment states regenerate just the declared original time
   slot on the same parent and coherent basis. Any separate ballast edits
   and irrelevant-control edits can affect the typed readout **only**
   through the declared \(g\), not by their own waveform, status fields,
   calibration flags, memory reset, or side channel. A control window
   routed only to the gain detector supplies that property. An ordinary
   visible window does not grant it by merely calling it irrelevant.
2. The gain response in (1) and span of legal ballast are certified,
   and the reference reads the same gain acting on the signal. The
   effect at \(g_0\) is a physical controlled counterfactual: for example
   an independently calibrated manual gain could render \((a=1,g_0)\),
   although such independent manual override is not in the audit menu.
   A gain label with no actual bounded effective gain is not a clamp.
3. The two real functions \(T(0,\cdot),T(1,\cdot)\) are separately
   \(L\)-Lipschitz in the **physical power gain**, over a declared common
   operating interval containing \(g_0\) and the attainable gains.
   \(L\) is an independent bound; a few observed edits do not establish
   it. No smoothness across **different** target levels is assumed.
   The error of a score read is an arbitrary \(|e|\le\nu\), even for
   repeat acquisitions. This is not an iid observation model.

The narrow gain-only foil in the table is real and Lipschitz with
\(L=1\), but the sharp theorem below ranges over arbitrary **real** scores
satisfying the bound, not scores clipped to the toy's interval and not
calibrated probabilities. It makes no claim that clipping preserves
the same exact worst-case lower bound.

## Exact calibration gap and score limits

Suppose the target replacement adds weighted AGC energy \(\Delta>0\).
Let \(S_0\) be baseline detector power including ballast \(u_0\) in the
allowed ballast interval. The attainable **target-level** gain interval is
\[
 \mathcal G_1=\left[
    \frac1{S_0+\Delta+u_\mathrm{hi}-u_0},
    \frac1{S_0+\Delta+u_\mathrm{lo}-u_0}\right].
\]
Its lower endpoint lies below \(g_0=1/S_0\). To reach \(g_0\) requires
\(u=u_0-\Delta\). In exact units, writing
\(r=(\Delta-(u_0-u_\mathrm{lo}))_+\), the nearest attainable gain differs
from \(g_0\) by
\[
 d=\operatorname{dist}(g_0,\mathcal G_1)
     =\frac{r}{S_0(S_0+r)} .
\tag{2}
\]
This is a physical leverage criterion; a quantized ballast would change
the actual reachable set. The stated detection lower bound below uses
the continuous interval generated by this menu.

**Estimation.** Score the target at the nearest gain \(g_*\) and
subtract the scored baseline at \(g_0\). The result \(\widehat\tau\)
has absolute error at most \(R=Ld+2\nu\) by Lipschitz control of
\(T(1,g_*)-T(1,g_0)\) and the two separate score errors. No other
legal score is needed for this guarantee.

Nor can allowing the whole menu improve the worst-case radius. Define
two response worlds indexed by sign \(\pm\), setting
\(T^\pm(0,g)=\mp\nu\) and
\(T^\pm(1,g)=\pm[\nu+L\operatorname{dist}(g,\mathcal G_1)]\).
They satisfy the Lipschitz bounds, and all allowed reports can be
exactly zero in either world by appropriate bounded score errors,
even on the target-unchanged irrelevant arm and on every adaptive
sequence. Their true effects are \(+R,-R\). An estimate on that single
transcript incurs worst error at least \(R\); randomizing the estimate
does not improve this bound for worst expected absolute error either.
Thus the radius is exact.

**Discrimination.** Suppose the possibilities are a global gain-only
mechanism versus a local fixed-gain effect of magnitude at least
\(\gamma>0\). Uniform distinction is possible **iff \(\gamma>2R\)**.
At that margin the same baseline/closest-gain score pair works: threshold
\(|\widehat\tau|>R\) rejects the gain-only alternative and also certifies
the sign, whereas a gain-only reader cannot cross it. Without the
promised separation, failure to cross does not mean agreement; abstain
as required. One target-level observation is necessary in the
discriminable regime if only baseline-side scores are available,
because no observations at level 0 alone constrain the level-1
function. This refers to the minimum *after a baseline*, not a minimum
number of arms in arbitrary observational records.

For the lower bound, even a **global** gain-only reader can match all
legal scores of a genuinely direct reader. In the null set \(T(0,g)=
T(1,g)=Lg\). In the alternative let \(g_{\rm top}=\max\mathcal G_1\) and
set
\[
 T(0,g)=Lg+2\nu,\qquad
 T(1,g)=Lg-2\nu-2L(g-g_{\rm top})_+ .
\]
The latter is continuous with slopes \(+L,-L\), and propagates the
target response differently toward the original gain. On the entire
legal target-level set its score difference from the null is \(-2\nu\);
on every baseline-level control the difference is \(+2\nu\). Midpoint
reports are feasible in both worlds. Since
\((g_0-g_{\rm top})_+=d\), its local effect is \(-(2Ld+4\nu)=-2R\).
This proves impossibility up to and including contact; it also holds
for noisy adaptive arm selection because every legal score can be
coupled simultaneously. These worlds are lawful deterministic
functions of the declared normalized power and common calibration
probe; the test does not allow a mechanism to change between readings.

**Protocol consequence.** In the table, with \(L=1,\nu=1/500\) and
\(\gamma=1/56\), ballast drop of 2 gives \(d=0\) and
\(\gamma>4\nu\); the one compensated relevant replacement can adjudicate.
If a hardware floor allows only a drop of 1, then \(d=1/42\) and
\(\gamma<2(d+2\nu)\); no number of same-menu scores offers the same
uniform guarantee. A larger reserve or an independent gain clamp is
a specific new control; another equal-duration replacement is not.

## Previous results and reproducibility

[Q10/Q12 anchored composed evidence, aab37f1](https://github.com/20171806011/EM-FloatFormer/commit/aab37f1373d15274bcc0ba578312725c2debb0c7)
separates ordinary numeric invariance from the effect of anchored
phase replacement, with explicit phase/gain conditions.
[Q11/Q12 lawful swap parity, 7c72fca](https://github.com/20171806011/EM-FloatFormer/commit/7c72fcacf6186471a351aa5b31ac720dbd3fc8ce)
rejects projected shortcuts under exact status/edge conditions.
The present result gives a **different** obstruction and remedy: the
original substitution causally changes the shared signal-processing gain,
and known incomplete compensation yields an exact real-valued causal
error floor, not a parity certificate. AGC's response to a signal
outside the desired decoded channel is physically relevant (see the
[NTIA receiver-design report](https://www.ntia.gov/sites/default/files/2025-08/best-practices-for-designing-interference-resilient-rf-receiving-systems.pdf));
(1) is a deliberately locked synthetic design, not a hardware or
archived native-interface claim.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true SharedGain.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 11 scaled-integer core statements: the two score
tables, reserve matching, uncertainty budget, folded score bound,
shared midpoint construction, two-world radius, strict threshold, and
fixture gaps. Real Lipschitz adversaries, gain laws, causal menu
semantics and the minimax theorem are written above, not end-to-end
formalized. Exact rational replay checks the two physical score tables,
216 gain/reserve/noise panels and 3,632 independent feasible finite
score tables. No capture, human action, or trained reader was tested.
