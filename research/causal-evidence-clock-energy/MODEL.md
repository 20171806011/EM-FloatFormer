# Model and exact compiler

## Contract

A single fair bit $Y$ stays fixed. At each of $n\ge1$ mandatory slots the controller chooses one positive execution duration $t$ **before** starting the slot. At its end it observes $Y$ with probability $1-f(t)$ and otherwise a single erasure symbol. These are fresh draws conditionally on the selected duration, independent of truth and all earlier randomness. There is no within-slot information, no option to restart, no early release of a hit, and no label or latency hidden in an erasure. One synthetic realization of $f(t)=1-t$ on $[0,1]$ is an independent uniform readiness threshold in each slot: a result is ready iff its threshold is at most the allotted time. The threshold itself is never observed. The calibration law is a stipulated input, not something inferred from a detector flag or from a clock equation.

The controller finally says 0 or 1, or abstains. Wrong, right and abstention cost $1,0,r$, respectively, with $0<r<1/2$. The output is optimal by copying the first hit or abstaining if none occurred. Indeed the all-erasure path has identical probability under both truths, including conditionally on any independent policy seed. Its posterior is still fair, and on other paths the truth is known. Thus minimum risk is precisely $r$ times all-erasure probability. The same rule has the same risk at both truths; averaging over the fair prior also lower-bounds worst-truth risk. Our energy objective is **expected** energy under this prior. The optimum below also holds for the maximum over truths of expected energy since our attaining rules do not branch on the sign.

The deadline $D>0$ applies to **every** realized path and each seed, not on average. Exactly $n$ slots execute even after the answer becomes known; for example another service may require a complete scan. No unpaid idle time supplies information. The storage is reserved from the start through the final slot, then released immediately. There is no post-completion holding charge. With switching scale $\alpha>0$ and holding power $H=\gamma m>0$ constant, charge

$$
c(t)=\alpha/t+Ht,\qquad \tau_*=\sqrt{\alpha/H}.
$$

There is no gate fee per hit, erasure, or attempt. For $H=0$ the same results about tight deadlines use $\tau_*=\infty$. The positive-memory case is the focus. Read count and allocated storage capacity are the same for both sides. Setting $D=\alpha=1$ selects normalized units: $t'=t/D$, $c'=(D/\alpha)c$, $H'=HD^2/\alpha$, $f'(t')=f(Dt')$. Changing the deadline of one fixed physical kernel also changes $f'$; one cannot silently rescale it away.

**Preallocated** means a whole word of durations, possibly unequal, chosen before observing any report. The decoder still uses all reports. **Causal** means the next duration may depend on earlier reports, never future ones. Both may privately mix strategies before the trial, independently of its truth and read noise. Fresh auxiliary coins are equivalent to a pre-drawn random tape for the purpose of a lower bound. The mean constraints concern one trial drawn from this lottery, not separate per-seed risk constraints. If a risk constraint must hold at each seed, the lottery-only example does not apply.

Program tables, the stage index, setting the prescribed duration, and drawing an independent seed are not separately priced. A clock cannot encode uncharged history in its current reading: the attaining policies below work without reading elapsed time. Reserve the **same** fixed-width register throughout, including the result, control flag, and initial binary mixture choice if one is used. Conditional on a chosen word, before the terminal report the register needs at most $1+2(n-1)$ states: unresolved or the first-hit index and sign. The last report can go directly to the output. With a two-word lottery, twice that capacity suffices. Thus the two-slot lottery needs at most six states and the pure three-slot optimum at most five; each fits a fixed three-bit register. Both sides may reserve it even when some states are unused. In each numerical case choose $\gamma$ so the **total** holding power of that register is the stated $H$. The lower bounds allow even more working information. The ideal clock accepts real constants; exact rational ticks are also tested separately. Neither storage of program constants nor analog timing precision is claimed to be free on hardware.

## The word of misses

Assume $f$ is continuous and nonincreasing, with $0<f(t)<1$ for $0<t<D$ and $0\le f(D)\le 1$. Fix all independent controller coins, but not the read noise. Until a first hit there is a unique observable history of each length. Write its prechosen durations as $w=(t_1,\ldots,t_n)$, $\sum_i t_i\le D$. In particular **the first duration is shared by all outcomes**. Write

$$
P(w)=\prod_i f(t_i),\quad F(w)=\sum_i c(t_i),\quad
B_i=\sum_{j\le i}t_j,\quad
\pi_i=(1-f(t_i))\prod_{j<i}f(t_j).
$$

For $k>0$ and residual time $R>0$, set $J(k,R)=k c(\min(R/k,\tau_*))$ and set $J(0,R)=0$ for $R\ge0$. By strict convexity and the minimum of $c$, this is the least cost of $k$ mandatory slots finishing within $R$. It applies path by path, hence also to any conditional expectation.

**Exact compiler.** Among plans with that word, the lowest causal expected cost is

$$
K_D(w)=F(w)-\sum_{i=1}^{n-1}\pi_i
 \left[\sum_{j>i} c(t_j)-J(n-i,D-B_i)\right].
$$

To prove it, partition outcomes by the first hit, or no hit. Up to and including the first hit the cost agrees with the word. Later outcomes can no longer improve the answer, and the bracket is precisely the greatest possible conditional saving. Attain it by switching to the indicated equal schedule when that first hit actually arrives. This simultaneously attains every conditional lower bound without knowing future replies or the hidden bit. Each bracket is nonnegative. Thus for a given word a gain occurs exactly when a positive-probability first hit leaves a nonoptimal suffix. A fixed-price-per-attempt model would make all same-count policies cost the same.

**No gain under a peak-only budget.** For $n\ge2$, the all-erasure word has positive probability, so pathwise energy at most $E$ implies $F(w)\le E$. Replaying the word unchanged on every outcome preserves its failure probability, and respects the same hard energy and time caps. Apply this per seed; the reverse inclusion is immediate. For $n=1$ there is no feedback decision anyway. This compares minimum risk at fixed peak energy, not expected energy under an additional peak constraint. Indeed the optimized suffix also never exceeds the original suffix cost, so for a joint peak-and-mean problem the compiler remains exact after simply excluding words with $F(w)>E$.

**If one can stop after a hit**, halt at that point. A preselected miss word with that same stopping right realizes the same optimal behavior as feedback. Allowing a fixed maximum number of attempts and stopping even on a string of misses does not change this reasoning: the chosen all-miss length is fixed once the independent seed is fixed. The comparison here is not between early stopping and mandatory completion.

## Exact randomized envelopes and a strict test

For a failure cap $p$, use either $G=F$ or $G=K_D$. The exact optimum is the minimum of

$$
\lambda G(w)+(1-\lambda)G(w')
\quad\text{subject to}\quad
\lambda P(w)+(1-\lambda)P(w')\le p,\qquad 0\le\lambda\le1.
$$

Here each word separately has positive durations and respects the deadline. A pure plan is included. With no permitted lottery, use just one word.

Proof of the two-word assertion, including existence for feasible caps:

1. $P$ is bounded, and $G$ is continuous on the positive word domain. Its finite sublevel sets are compact. For preallocation this follows from $c(t_i)\ge\alpha/t_i$. For the compiler, allow a residual deadline $R\le D$ and a bound $G\le M$. The first slot costs at least $\alpha/t_1$; when a slot remains, on *all* branches another costs at least $\alpha/(R-t_1)$. Thus $\alpha/M\le t_1\le D-\alpha/M$ if the tail is nonempty. The first miss has probability bounded below on this closed interior interval. Its conditional suffix budget is therefore at most $M$ divided by this positive lower bound. Recurse. At the last slot only its positive lower bound is needed. This rules out escape through a vanishing time with a rare prefix.
2. A finite mixture with three or more positive weights admits a nonzero perturbation preserving both total mass and mean $P$. Choose its sign not to increase mean $G$, and move until a weight vanishes. Repeat. Any distribution with finite expectation can first be approximated in the two means by finite mixtures: truncate the integrable tail by replacing it by a fixed feasible-duration word, then approximate the bounded pairs by finite boxes with representatives. No promise about each intermediate mixture satisfying the cap is needed.
3. Take a sequence approaching the infimum with limiting mean $P\le p$ and reduce each member to at most two words. Pass to a subsequence of convergent weights. For each positive limiting weight, compactness in step 1 gives a convergent word. A weight tending to zero contributes vanishing failure mass; dropping its nonnegative energy can only improve the limit. The resulting feasible mixture attains the infimum. This also justifies comparing against arbitrary seed laws, not just a chosen finite menu.

Let $t_0=\min(D/n,\tau_*)$, $p_0=f(t_0)^n$. If $p\ge p_0$, using $t_0$ everywhere simultaneously attains the pathwise energy floor $J(n,D)$ and meets the risk constraint.

**For $n\ge3$, every feasible $p<p_0$ gives a strict causal saving, even against optimal randomized preallocation.** In an optimal preallocated mixture there is a positive-weight word with failure probability below $p_0$. Permutations preserve $P$ and $F$. If the word is unequal, put an unequal pair in the suffix after slot one. A first-slot hit has positive probability and strict convexity makes that suffix strictly improvable. If all entries are equal, their length must exceed $t_0$ because $f$ is nonincreasing. Then $t_0=\tau_*$ and shortening the suffix to $\tau_*$ is a strict improvement. The modified mixture has exactly the same failure probability and the same worst path charge per seed. This proves an if-and-only-if test among feasible caps, not merely pointwise domination of individual words.

### When the deadline binds

If $D\le\tau_*$, extending just the last duration on each path to fill the deadline never increases energy or failure. It preserves preallocation when applied to a preallocated schedule. For a full word, $J(k,R)=\alpha k^2/R+HR$ and every bracket is exactly a Jensen gap in reciprocal times. For two slots the only suffix has length one and already fills its residual deadline, so there is **no** improvement. Three slots are the smallest separation in this regime. With a full word at $n=3$ the saving is

$$
(1-f(x))\,\alpha\,\frac{(y-z)^2}{yz(y+z)},\qquad x+y+z=D.
$$

All paths pay the same $HD$. The reduction on these full words is a switching-energy result, not a reduction in holding time. If $\log f$ is convex, Jensen gives $P(w)\ge f(D/n)^n$ in the tight regime, so the uniform word already minimizes both criteria. For example $f(t)=1/(1+t)$ has this property. In contrast, for $f(t)=1-t$ on $[0,1]$, uniform timing maximizes failure among full positive words: concentrating success probability into fewer slots helps the chance of **at least one** success. The lower caps used in [the three-slot example](THREE.md) are feasible.

For $D>\tau_*$, a one-slot suffix may strictly prefer to release memory before the deadline. [The two-slot theorem](TWO.md) quantifies the transition and shows why comparing only the best deterministic miss word can be misleading.

## What the compiler requires

Timing must affect the **new observation law**, not just the book-keeping price. If all observations have a fixed duration-independent law and the same mandatory work is performed regardless of receipt, using $t_0$ everywhere leaves the observation distribution unchanged and minimizes the clock charge pathwise. Conversely, the miss-word compiler uses the stronger property that a first hit settles the relevant information and erasures have only one continuation. Distinct informative misses, dependence on hidden history, training-dependent read quality, a sign-noise posterior that can still improve, or arrival-side metadata require another analysis. No claim is made that the physical EM experiments have this kernel.
