# M8/Q7: a clock step can hide the exact expiry of an old record

**Result.** Independently acquired ordinary reads can average away private
noise and still give **exactly** the same data law whether a cached
physical correction is still valid or has just become wrong. In a
two-step model the exact worst-case Gaussian decision risk tells how
many actual same-epoch reference and ordinary reads remedy this.
Also, certifying *current* validity, localizing a historical expiry,
and guaranteeing an online alarm by a deadline have different sharp
reference costs. Binary search through already recorded references is
not permission to acquire a reference retroactively.

## 1. A discrete-time physical and receipt contract

The old cache correctly stored the calibrated scalar at epoch 0;
subtract that known exact baseline. At integer epochs $1,\ldots,T$ the
underlying quantity of interest (e.g. signed frequency offset in Hz) is
$x_t=\Delta\,1[t\ge\tau_x]$, with known $\Delta>0$ and unknown
$\tau_x\in\{1,\ldots,T,\infty\}$. The old number counts as unusable
exactly after the step; choose any fixed usability tolerance in
$[0,\Delta)$. It is the physical $x_t$ being judged, not the
reported sum from a mismatched clock.

There is one unknown receiver step $b_t=\beta\,1[t\ge\tau_b]$
with $\beta\in[-B,0]$, $B\ge0$, and independently *allowed* time
$\tau_b\in\{1,\ldots,T,\infty\}$. “Independently allowed” means no
restriction against simultaneous steps; this is not a probability law
on the adversarial parameter pair. Both steps may occur right
at the requested epoch, or never. A true source positive offset
and a receiving clock negative offset are physically different;
the [NIST frequency-offset and step terminology](https://www.nist.gov/pml/time-and-frequency-division/popular-links/time-frequency-z/time-and-frequency-z-f)
motivates the toy model, not its abrupt one-step and sign assumptions.

Each **genuine** ordinary acquisition in a fixed epoch returns
$Y=x_t+b_t+\varepsilon$, $\varepsilon\sim N(0,\sigma_Y^2)$.
A matched reference from an independently known zero-frequency
offset, routed through the **same clock-bias domain** at that epoch,
returns $R=b_t+\xi$, $\xi\sim N(0,\sigma_R^2)$. Given the fixed
paths, private errors are independent over actual acquisition
IDs in both channels, including across channels, with known positive
variances. All observations within one epoch precede its inference
deadline while its state and bias are stable. A replay, copy,
different rendering or recomputation of an earlier receipt does
not generate a new private noise draw, even with a changed timestamp.
An unrelated reference with its own unconstrained offset does not
observe $b_t$. The same raw measurement reused in two calculations
also does not obey the independent-error formula.

This model deliberately admits abrupt steps rather than imposing a
known physical slew limit. There is no prior over lifetimes, no
absolute-phase recovery from unsigned data, and no guarantee for
more general drift/shared reference errors unless independently
calibrated. Old cache baseline is exact by contract; an uncertain
old baseline is additional nuisance/noise and not free.

## 2. Exact endpoint risk and why the time of a reference matters

Fix the target epoch $T$, with the choice between **not yet expired**
($x_T=0$) and **expired by this time** ($x_T=\Delta$). Both states
allow any $b_T\in[-B,0]$. Allow arbitrary older receipts or older
acquisitions and copies, but no samples after the target deadline.
At the target epoch there are at most $n$ actual ordinary and $m$
actual matched reference samples. For $n,m>0$ write
$v_Y=\sigma_Y^2/n,\ v_R=\sigma_R^2/m$. The exact minimum of the
maximum error probability over those two cases, over all such
protocols, is

$$
 \boxed{\bar\Phi(D/2),\quad
 D^2=\min_{0\le s\le B}\left(
          (\Delta-s)^2/v_Y+s^2/v_R\right),\quad
 s_*=\min\{B,\Delta v_R/(v_Y+v_R)\}.}
$$

Here $\bar\Phi$ is the upper tail of the standard normal, not a
deterministic validity guarantee under Gaussian tails. This is a uniform
minimax statement over full allowed histories; particular earlier
histories may in fact certify a result.

**Sharp lower bound.** Before $T$ choose both worlds to have $x=b=0$,
the same old cache, and the same entire noise and report *laws*.
In the safe world keep both zero. In the stale world jump to
$x_T=\Delta,b_T=-s_*$. These are admissible worlds with arbitrary
amounts of genuinely independent, earlier data of the same law.
Because errors are independent conditional on the fixed paths,
all earlier data and independent private algorithm coins are a
common side experiment independent of the two distinguishing
target sample arrays. Exposing all $n+m$ latest samples can only
help relative to any adaptive scheme selecting subsets; couple
common earlier observations and replay/selection rules to simulate
that scheme. The sufficient two sample means are Gaussian with
the same covariance and standardized mean separation $D$ (the
remaining centered Gaussian variability carries no hypothesis
information). For two simple equal-prior Gaussian hypotheses with
this common covariance, project onto their standardized mean
difference. The scalar normalized means are separated by $D$;
the likelihood-ratio midpoint rule has error $\bar\Phi(D/2)$ in
each world and minimizes their average error, a lower bound on
maximum error in the larger class.

**Attaining rule.** Read both kinds at the target, and define
$w=(\Delta-s_*)/v_Y,\ q=-s_*/v_R$. Use $w\bar Y+q\bar R$
with threshold $D^2/2$. Its conditional variance is $D^2$.
The net nuisance loading $w+q\ge0$. If the stationary point is
in the interval, it is zero: this is scaled subtraction of the
simultaneous means and the conditional risk is
$\bar\Phi(\Delta/(2\sqrt{v_Y+v_R}))$. If $s_*=B$ clips the
stationary point, the safe mean is at most 0 (attained at
$b=0$) and the stale mean at least $D^2$ (attained at $b=-B$).
Partial calibrated subtraction therefore attains the same stated
formula; treating a tightly bounded bias as arbitrary is not optimal.

**Missing measurements are separate cases.** With $m=0$ and $n>0$,
the raw means fall in $[-B,0]$ and $[\Delta-B,\Delta]$. If
$B<\Delta$, use the midpoint of the gap and the nearest pair to
obtain exact risk
$\bar\Phi((\Delta-B)/(2\sqrt{v_Y}))$. If $B\ge\Delta$, the
ranges overlap: take $b_T=0$ versus $-\Delta$, whose full raw
laws (including all previous epochs) coincide. Worst error is
then $1/2$ no matter the number of genuine raw reads; a fair coin
attains it. In particular no earlier reference or duplicated old
acquisition can provide a **uniform** deadline guarantee. With
$n=0$, both cases may have the same bias throughout, so even
target references alone can be useless in this full model:
the worst error is again $1/2$. All these are minimax over
admissible histories, not statements that every report is inconclusive.

**Concrete scale.** With $\Delta=1$ Hz, $B=1.2$ Hz and both
private noise SDs $0.2$ Hz, 1,000 latest ordinary samples alone
still have worst error $0.5$. One latest ordinary plus one
latest matched reference gives about $0.03855$; four plus four
about $0.0002035$. Infinitely many ordinary samples with one
noisy reference leave $\bar\Phi(2.5)\simeq0.00621$.
Repeated copying of that one reference does not change this limit.

## 3. When the time of expiry is already visible, and when it is not

In an idealized thought experiment disclose the exact
**ordinary means at all epochs** (even stronger than infinitely
many genuine reads interpreted without uncertainty). In the
one-step model, examine the observable increments:

- A positive increment locates the physical step, whether or not
  a negative receiver step occurred simultaneously.
- A lone negative increment $d$ at $s$ is consistent with
  no source step. An exactly coincident source step is also possible
  iff $d-\Delta\ge -B$. Those two compatible cases need a
  reference at or after $s$, not before it.
- A completely flat trajectory certifies no source step if
  $B<\Delta$. If $B\ge\Delta$, it allows any
  $\tau_x=\tau_b\in\{1,\ldots,T,\infty\}$ with offset $-\Delta$
  upon the paired step. All ordinary **distributions**, not just
  means, remain identical over this subfamily. Equality of finite
  noisy records is not itself evidence that the exact means are
  flat, and the timestamp is not a source/clock-step diagnosis.

The flat cancellation subfamily is now an exact timing problem:
a **noiseless** calibrated reference at time $t$ returns the
threshold bit $1[\tau_x\le t]$, including the never-expired case.
Compare three contracts in that subfamily:

| Question and legally available action | Sharp number of noiseless reference checks |
|:--|:--|
| Is the old memory stale **now** at $T$? | 1 at $T$ |
| Find past $\tau_x$ by randomly accessing **already physically acquired and retained** exact reference receipts at arbitrary timestamp IDs | $\lceil\log_2(T+1)\rceil$ adaptive accesses; $T$ fixed timestamps |
| Live monitoring: if a step starts at $s\in[1,T]$, issue the first correct alarm within $[s,\min(T,s+d)]$; never alarm on the no-step path; stop observing at $T$ | $\lceil T/(d+1)\rceil$ genuinely referenced epochs, even with adaptive scheduling |

The historical adaptive count is the binary search depth among
$T+1$ possibilities. Static threshold access must cover every
adjacent cut: trajectories with $\tau_x=t$ and $t+1$ disagree
only at timestamp $t$. A physical archive guaranteeing every
such query still must have acquired receipts at all $T$ possible
cuts; the logarithm is an access count, **not** an acquisition
count or a way to backdate an anchor.

For the live lower bound examine the *no-step* path, on which
no alarm is permitted. Any skipped interval wider than $d+1$
epochs between actual anchor checkpoints, starting from epoch
0, admits a step just after one checkpoint and a matching
transcript through its allowed delay deadline. If the final
epoch $T$ is not probed, a step at $T$ is missed. Thus every
gap, including the first, is at most $d+1$. Periodic checkpoints
with that gap and a final (possibly shortened) interval ending
at $T$ attain the count. Zero delay recovers $T$, and
$d\ge T-1$ needs just the endpoint. This contract **does not**
allow monitoring to $T+d$; to use readings after $T$ one would need
to predefine whether a post-$T$ step is possible and whether a
deferred response still serves the user's original deadline.
Fresh source IDs, co-timing, and true raw or reference lineage
are not optional metadata for any of these distinctions.

## 4. Independent noisy references cost actual samples per live deadline

Still restrict to the exactly cancelled subfamily (not a claim
about classification of arbitrary finite noisy ordinary logs).
Let $K=\lceil T/(d+1)\rceil$ disjoint blocks of length $d+1$,
last block truncated at $T$. Require probability at most
$\delta\in(0,1/2)$ of any false alarm on the no-step history,
and probability at least $1-\delta$ of a **first** alarm in
$[s,\min(T,s+d)]$ if expiry is $s$. A fresh reference in a
post-step epoch has mean $-\Delta$, and a pre-step one mean
zero, with private variance $\sigma_R^2$.

If the schedule and repeat counts are **fixed** in advance,
let $N$ be the total number of prescribed reference acquisitions
(whether or not one stops early to save them in deployment), and
write $z_p=\Phi^{-1}(p)$. The exact necessary inequality and a
constructive sufficient count are

$$
 N\ \ge\
   K\,(\sigma_R/\Delta)^2(z_{1-\delta/K}+z_{1-\delta})^2,
\qquad
 N_{\mathrm{suff}} =
   K\,\left\lceil(\sigma_R/\Delta)^2
      (z_{1-\delta/(2K)}+z_{1-\delta/2})^2\right\rceil .
$$

For the lower bound, put the true expiry at the start of each
block in turn. Let $p_i$ be the no-step probability that its
first alarm is in block $i$, so $\sum_i p_i\le\delta$. Up to
the end of block $i$, only the $m_i$ genuinely acquired references
from that block have differing laws between this expiry and
no step. Past data and raw updates have equal law and are
independent of those measured differences. Even a test offered
all those $m_i$ references needs
$\sqrt{m_i}\Delta/\sigma_R\ge z_{1-p_i}+z_{1-\delta}$
by the simple-hypothesis Gaussian receiver operating curve (the
midpoint argument above moved to the specified false-alarm
threshold). With $p_i=0$ no positive power is possible for
finite $m_i$ by absolute continuity. On $p_i<1/2$ the function
$p_i\mapsto (z_{1-p_i}+z_{1-\delta})^2$ is decreasing convex:
$z_{1-p_i}$ has second derivative
$z_{1-p_i}/\phi(z_{1-p_i})^2>0$. Sum and apply Jensen.
For the upper bound place the indicated repeats at the last
epoch of each block. A Gaussian mean test can have false
alarm at most $\delta/(2K)$ and miss at most $\delta/2$
when the step has occurred. Union bound earlier false alarms and
the miss at the first eligible checkpoint. These counts are
within changed quantiles/rounding, not claimed exactly equal for
noisy fixed scheduling.

For arbitrary causal **adaptive** policies one still gets a
per-block necessary condition on actual expenditure under no
step. Compare the no-step law with expiry at the block start.
Couple all earlier/raw outputs until the first real block
reference: the alarm probability gap of at least $1-2\delta$
requires a probability at least $1-2\delta$ of acquiring one.
Also, the KL chain rule up to the block deadline charges each
such independent observation $\Delta^2/(2\sigma_R^2)$ under
no step and charges zero for repeats of an old receipt and
unchanged channels. The event of an alarm in this block must
discriminate probabilities at most $\delta$ versus at least
$1-\delta$, giving
$$
 \mathbb E_\infty[m_i]\ \ge\
 \max\{\,1-2\delta,\ (2\sigma_R^2/\Delta^2)
                 \operatorname{kl}(\delta,1-\delta)\,\}.
$$
This lower bound can be summed over disjoint deadlines. Here
$\operatorname{kl}$ is binary relative entropy and each policy
uses only legally revealed histories and independent private
randomness. It does not assert that the full fixed-schedule
$\log K$ dependence is necessary for an adaptive *expected*
budget. Noisy active changepoint optimization under looser
deadlines remains outside the claim.

## 5. What to test, and what this is not

Preregister the true source step and the receiver relock independently,
including no step, staggering and exact cancellation. Freeze old
calibration and time/lineage binding. Separately count literal duplicates,
new ordinary receiver observations, and synchronized known-reference
observations; label inference deadline and confirm the same unknown
bias loads on both channels. Include true source-referenced truth
for correctness and false alarms; do not infer it from the
measurement being judged. A time-shifted or wrong-LO reference is a
separate negative control. Acquisition IDs and the verified
conditional private-noise model are prerequisites for claiming
$n^{-1/2}$ averaging; a repeated row or same receiver name alone
gives neither.

The [prior monotone-slew guard](https://github.com/20171806011/EM-FloatFormer/commit/a0339db02c10d2cae3705004b9b3e27d40f24ef1)
uses deterministic bounded errors and one no-sudden-rise prior;
[Q13 joint errors](https://github.com/20171806011/EM-FloatFormer/commit/6b454457a51f926f6dadd7e67787d034964c2837)
treats linear contrast estimation under a known deterministic
joint box, not stochastic two-class error and live first-alarm deadlines;
[the M8 lineage rank-k study](https://github.com/20171806011/EM-FloatFormer/commit/3760e26a4a2ac02dc5e3e237687675eb4c7be62e)
uses sparse binary source-row corruptions. The
[Q7 provenance audit](https://github.com/20171806011/EM-FloatFormer/commit/91769b208d3d0fba92f522429f42026084eb221e)
warns which BRAMS numbers do not mark a new acquisition and does
not establish this jump model or independence.

## Reproduce and scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true StalenessWitness.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The independent oracle exhausts 8,820 passive finite worlds,
1,350 rational minimax profiles and 6,750 projection checks,
45,056 schedule/coverage pairs with 77 matched minimal counts,
and 4,224 threshold and adjacent-lifetime checks. The displayed
Gaussian numerical examples use a standard-library CDF and
are illustrations, not an accuracy claim on real recordings.
Lean 4.19.0 checks fourteen integer algebra and finite
declarations (equal temporal histories, one possible distinct
anchor, interval alias, clipped squared separation, bias
cancellation, endpoint timing and bounded spacing).
Gaussian likelihoods, conditional KL and causal acquisition are
written proofs/assumptions, not end-to-end Lean or new RF
evidence. No collection, model invocation, payment or push.
