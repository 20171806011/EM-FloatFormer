# Q1/Q5: knowing the burst began is cheaper than certifying when it ended

**Result.** Unknown duration does not increase the order of early alarm or old range-cache requirements beyond the shortest admissible burst in this calibrated model. It does change the latency of an **irrevocable signed answer about the actual full support**. With J independently distinguishable shorter endings, the worst-case delay after a short end is order $\theta^{-2}\log(J/\delta)$ in the feasible gap regime. A warning can issue much earlier. The longest duration can even be certified **before its own end** when all the shorter choices have been excluded.

This is the same finite hard-limited civilian model as the [fixed-duration support/relation result](https://github.com/20171806011/EM-FloatFormer/commit/13d2e7d3bb643b9a537096fde36a2eb0a72c4543), with a finite extra uncertainty at the end. No real data/reader/hardware result is claimed.

## 1. Two deadlines, one immutable terminal release

First an old continuous epoch presents N exact BPSK signs $X_i$. Later an N-sample monitoring epoch has either no burst or one burst starting at an unaligned sample index $\tau$ and lasting $L_j=2^j L_0$, $0\le j\le J$. Let $N\ge2L_J$; onset $\tau\in[0,N-L_J]$ is free and common to all length alternatives. The common calibrated symbol clock and phase match the old and new indices. Later observations are independent signed bits with mean $\theta s$ in the unknown support and zero outside, $s\in\{\pm1\}$, known $0<\theta\le1/2$. **The same amplitude/strength is legal for every duration**; in particular it gives no early length tag. No extra noise guards, analog gain estimates, raw rewind or inaccessible recording counts as new evidence. This is not arbitrary unknown background scale or an unconstrained drifty carrier.

- A **warning** is the first online alert. Empty monitoring epochs have probability at most $\alpha$ of any alert. On a burst a good warning is inside it and by $\tau+L_0/2$ (round integer sample boundaries as in the pinned detector). It is not an assertion of the final duration or range mean.
- A **terminal answer** must irrevocably commit the same frozen relation that will be used if asked later:
$$
       R_j(\tau,s)=s L_j^{-1}\sum_{i=\tau}^{\tau+L_j-1}X_i .
$$
Within each world's prescribed deadline $\tau+L_j+d_j$, require one answer accurate to $\varepsilon$ with probability at least $1-\delta$, including a successful warning and, if asked, onset tolerance $g$. No rewriting after seeing more samples. Abstaining or only issuing a provisional prediction does not meet this joint requirement. Subsequence no-burst false alerts and false terminal answers under a continuing burst are **different** error events.

Use $0<\alpha,\delta\le1/8$, $0<\varepsilon\le1/8$, and set $J\ge1$ for this follow-up. The correct support means the true physical end, not the best detected prefix or an imputed timeout. A hard deadline is measured in **new elapsed physical samples**, not CPU steps or repeated access to old reports.

## 2. Why short terminal deadlines pay a log J tax

First ensure that J genuinely distinct earlier outcomes can matter. Suppose $J\le\lfloor1/(16\varepsilon)\rfloor$ and $\varepsilon L_0\ge4$. Fix onset zero, sign +1, and the same old X in all the compared worlds. Set target nested averages $\rho_j=4\varepsilon(j-J/2)$, which lie in $[-1/8,1/8]$. For each $j$ take $S_j$ to be the nearest integer of the same parity as $L_j$ to $L_j\rho_j$, with $|S_j-L_j\rho_j|\le1$. These are feasible BPSK prefix sums: the first is in its admissible interval, and the next block of length $L_j$ needs signed sum $S_{j+1}-S_j$, with the correct parity and magnitude at most $L_j|2\rho_{j+1}-\rho_j|+2\le3L_j/8+2\le L_j$. Thus a **single physically admitted old record** has exact means $S_j/L_j$ separated by more than $2\varepsilon$, since consecutive nominal spacing is $4\varepsilon$ and total rounding error at most $2/L_0$. There is no assumption of arbitrarily many distinguishable fixed-tolerance scalars on $[-1,1]$. One could instead establish any suitable separated shorter subset and compare it to one longer distinct world.

Let $E_j$ be the event of an irrevocable terminal commitment by the short world's deadline with a relation lying within $\varepsilon$ of $R_j$. In the short world j its probability is at least $1-\delta$. In the longest world define $q_j=\Pr_J(E_j)$ for all $j<J$. These events are pairwise disjoint (one commitment, disjoint answer intervals), and all are errors there, so $\sum_{j<J}q_j\le\delta$. Trace the policy on the complete observation prefix through the short deadline. Up to the short end its law is **exactly the same** as the longest law, even with known polarity/onset and unlimited access to that prefix. On the suffix only $\min(d_j,L_J-L_j)$ bits can differ. Each directed quiet-to-live KL is at most $\theta^2/(1-\theta^2)\le4\theta^2/3$. Data processing bounds, for every earlier j,
$$
 \frac43\theta^2\min(d_j,L_J-L_j)
   \ \ge\ {\rm kl}(1-\delta\,\|\,q_j)
   \ \ge\ (1-\delta)\log(1/q_j)-H_{\rm nat}(\delta),
$$
where the second inequality follows from the Bernoulli KL expression and $H_{\rm nat}$ is binary entropy in nats. In particular some j has $q_j\le\delta/J$, so under a common hard deadline d
$$
       \frac43\theta^2 d\ \ge\ {\rm kl}(1-\delta\,\|\,\delta/J).
$$
The min-cap matters if a claimed reply is long after both possible ends: waiting on identical post-max noise cannot buy additional evidence. A sharper simultaneous necessary deadline allocation is
$$
 \sum_{j<J}\exp\!\left[-\frac{4\theta^2\,\min(d_j,L_J-L_j)}
                                {3(1-\delta)}\right]
     \ \le\ \delta\,\exp\!\left[\frac{H_{\rm nat}(\delta)}{1-\delta}\right].
$$
Nothing in this argument assumes a particular scan, estimator, cache or use of early warnings. Giving true $\tau,s$ and fixed old X to the tester does not remove the obstruction. If all still-compatible old means fit a common error ball, one **can** certify the scalar without deciding among those durations. Comparing each short world only to its next longer neighbor separately also gives $(4/3)\theta^2\min(d_j,L_{j+1}-L_j)\ge {\rm kl}(1-\delta\,\|\,\delta)$, so an arbitrarily narrow feasible gap cannot be repaired by waiting past both ends. The $\log J$ statement is a worst-short-deadline bound across the family, not an extra tax at every j.

## 3. Matching attainable order, two costs kept separate

Use the pinned shortest-window warning/fine onset procedure, with probability at least $1-\delta/2$ of a timely first alarm, correct polarity and $|\hat\tau-\tau|\le h$. Its proof applies to each longer duration unchanged: on good paths its alarm and fine buffer end by $\tau+L_0/2$, when all durations have the same observation model. For explicit parameters write $m=h\lfloor L_0/(4h)\rfloor$, $B=\lfloor N/m\rfloor$, $a_0=\min(\alpha,\delta/16)$, and require
$$
 \theta m\ge\left\lceil\sqrt{2m\log(2B/a_0)}\right\rceil+
                         \sqrt{2m\log(8/\delta)},\qquad
 \theta^2 h\ge16\log(16/\delta).
$$
The shortest-scale disjoint-position alert KL lower still applies with $K=\lfloor(N-L_J)/L_0\rfloor+1=\Theta(N/L_0)$. Thus the common-strength early-warning rate is unchanged (joint target also needs the onset resolution used below). Keep the same five-symbol rounded old prefix increments with stride $a=\lfloor\varepsilon L_0/16\rfloor\ge1$, and choose $h\le a$ and $g\ge h$.

At each **short candidate** end $L_j$, $j<J$, observe one new post-candidate witness from time $\hat\tau+L_j+h$ through its next $r_j$ samples. Hold the coarse sign convention fixed; no extra physical channel is used. Choose
$$
 \sum_{j<J}\beta_j\le\delta/4,\qquad
 r_j=\left\lceil8\theta^{-2}\log(1/\beta_j)\right\rceil, \qquad
 2h+r_j\le L_{j+1}-L_j .
$$
On a good onset/sign estimate, this block is wholly **quiet** in duration j and wholly **live** in every longer duration, for which the inequality keeps the block before the next candidate end or at its exclusive boundary. The first such block is after warning and all such blocks are within the original monitoring epoch: $\tau+L_{j+1}\le N$. If a proposed witness is past the available trace, begins before it can be observed, or violates the prelocked guard, it is not a qualified witness; don't fill it from a repeat or a baseline.

Call it ended if its signed bit mean is below $\theta/2$; otherwise continue to the next candidate. Conditional on history at the warning, the good estimate is already determined and every subsequent witness sample is fresh with its stated conditional mean. Hoeffding bounds each relevant mistake by $\exp(-\theta^2r_j/8)\le\beta_j$. Use the first declared end or commit to $L_J$ if all shorter tests report continuing. In a shorter world the tests before the true end check continuation and its own witness checks quiet; at most the sum of those individual risks is paid. In the longest world only continuation tests apply. Adding onset/warning failure gives total at most $\delta$. On correct paths the terminal commitment by $\tau+L_j+2h+r_j$ for short j both uses the actual new witness and respects the declared deadline when $d_j\ge2h+r_j$. In the longest world the final witness is before its end whenever the last guard inequality is strict. It is then legitimate to compute the old support mean for that length **before any observation of its actual end** because all admissible longer continuations are excluded by model, not sensing.

With uniform $\beta_j=\delta/(4J)$, a choice $h$ of order $\theta^{-2}\log(1/\delta)$ gives $d=O(\theta^{-2}\log(J/\delta))$. Together with §2 this is a matching worst-case hard-delay order **when these bounds fit $\varepsilon L_0$, the warning requirements, and the physical next-end gaps**. For dyadic lengths all gaps are at least $L_0$; the result is not an assertion for arbitrarily close duration candidates. Unequal $\beta_j$ give explicit deadline allocations with the same exponential-risk structure as the necessary condition; constants are not optimized. In particular, it is impossible to deliver both the prescribed pre-short-end warning and the irrevocable true relation in **that same message** on every alternative. A delayed final answer and a timely warning are compatible.

**Old memory and peak.** Estimating the longer support mean from the old sketch costs at most $3a+2h$ in sum units (two rounded prefixes and one shifted start); normalization by $L_j\ge L_0$ leaves $\varepsilon$ margin after final quantization. The old-state lower still embeds the physical shifted shortest support: use the pinned zero-sum bumps in the first half of the old N indices so all resulting onsets $\tau\le N/2$ remain legal even against $L_J$. It gives $\Omega(N/(\varepsilon L_0+1))$ at the pre-burst cut (fixed $\delta$), even with perfect later timing and phase. No factor J is needed in old cache. With the fine ring and the scheduled online counters, peak is $O(N/(\varepsilon L_0)+L_0/h+\log N)$; the **extra late** ring uses the shortest detection horizon, not $L_J$, and the end tests reuse one counter. One may choose a wider h up to a to match leading old-space order (when it dominates counters), paying guard and deadline cost $2h$; the sharp-delay choice uses the displayed potentially finer ring. These are not a joint optimality theorem for late arithmetic space and delay; the old-cache bound does not claim a lower on that ring. Full-past replay is not used in any arm. An earliest-warning CPU deadline is separate from the internal arithmetic cost to prepare the final range answer.

## 4. If longer pulses are allowed to be weaker: discovery only

A distinct calibrated discovery comparison may have unknown duration and unknown individual strength $\theta_j$ that is smaller for longer bursts. Shortest-size scanning alone then need not suffice. No additional $\log J$ is needed in the **order of the warning threshold** for this dyadic menu. On each scale use disjoint $m_j=L_j/4$ blocks (take $4\mid L_0$ here) and allocate whole-epoch false budget
$$
            a_j=a_0\,L_j/(2L_J),\qquad a_0=\min(\alpha,\delta/4).
$$
The sum is at most $a_0$. A scaled threshold of order $\sqrt{m_j\log(B_j/a_j)}$, $B_j=\lfloor N/m_j\rfloor$, suffices by union of the calibrated block tail probabilities, without assuming independence across scales. Indeed
$$
  \log(B_j/a_j)\le \log(8/a_0)+\log(N/L_j)+\log(L_J/L_j)
              \le \log(8/a_0)+2\log(N/L_j).
$$
Thus order $\theta_j^2L_j\gtrsim\log(N/(L_j\alpha))+\log(1/\delta)$ gives first alarm by half of the true burst, at fixed type-II target / explicit log confidence, without dividing the budget equally across scales. For fixed confidence the disjoint-position lower on each individual scale has the same order; with variable $\delta$ a second per-scale post-onset power constraint against an empty trace gives the same $\log(1/\delta)$ order when $\alpha\le1/8$: apply KL in the null-to-live direction to the event of **no** successful alarm in the designated interval. Parallel signed counters need $O((J+1)\log N)$ live bits here, not extra old samples. The detector still presumes the declared sign noise model. This observation is a calibrated multiscale control, not an unknown-noise-variance theorem, and does not establish joint end certification when amplitudes themselves might reveal duration during a shared active prefix.

## 5. Reproduction

[The Q1 aligned known-vs-unknown scale results](https://github.com/20171806011/EM-FloatFormer/commit/dde110d1ae1e2ea5c136cb28872df37d919de824) concern genuine noise-reference budgets; none is charged or supplied here. [M8 sequential deadlines](https://github.com/20171806011/EM-FloatFormer/commit/ddade59d00c7f72acd755e22fc9a6d3ca59f8ea4) already studies asymmetric multiple testing in a **separate** masked-reference, expected-read model. The related information inequality here acts on irrevocable *nested-support relation* answers in one observed stream with a hard physical deadline; the old BPSK feasibility, false warning versus end commitment, and less-than-full-event maximum certificate are the point of the comparison.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true UnknownDuration.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 verifies twelve finite/integer statements: witness guard/sign timing and early maximum case, true prefix-difference cap, disjoint terminal-answer intervals, rounded BPSK support feasibility ingredients, an arithmetic bound forcing one small false-terminal contribution, and dyadic budget arithmetic. KL and concentration are written proofs; there is no end-to-end formal probability development. Exact rational replay verifies actual attainable nested means, guards and strictly early longest certificates, finite Bernoulli stopping allocations and dyadic budgets. No real signals, recordings, model calls or hardware.
