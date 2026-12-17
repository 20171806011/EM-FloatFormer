# Knowing the edited window, its value and the old power still leaves a phase to remember

**One bit does not improve worst-case power forecasting for a genuinely late edit direction on a continuous phase circle.** Zero and one phase bit both have optimal worst-case absolute error $2Rd$. Two bits reduce it to $\sqrt{2}Rd$. If the direction is public **before** encoding, one bit already cuts the zero-bit error in half. This is an exact conditional result for a synthetic coherent receiver, not an RF or host measurement.

## The test and what is free

Use a noiseless phase-locked linear accumulator: each registered window contributes a complex number and the measured output is squared magnitude of their sum $z$. The encoder sees the original complex record once. The ordinary questions ask the old output power and which window had the largest individual magnitude. Lock the edited address externally before the late challenge. Give the decoder the correct address, the full **old value of that window**, and the exact old power $R^2>0$ for free. The $M$ different fixed messages below quantify *additional* information. For $b$ extra bits use $M=2^b$. No reread. Query, sham flag and edit direction cannot affect the encoder, and an address may not be used to leak phase.

A concrete three-window family, permuted into any independently selected target slot, is
$$
              A,\qquad (z-A)/2,\qquad (z-A)/2 ,
  \quad |z|=R,\quad A>R,\quad A\,\text{real}.
$$
The sum is $z$; the named first window is **uniquely** strongest since the two other magnitudes are at most $(A+R)/2<A$. Every phase remains possible even after the correct ordinary answers and the exact old target value have been supplied. One can vary the location, $R$, and $A>R$ across trials, then condition on them. With only two windows and the same fixed nonzero target value, the other window would have magnitude $A+R$ at phase opposite to the target, so two windows cannot realize the *entire* circle while preserving this genuine strongest-window certificate. “Strongest individual window” is not synonymous with “only cause of total power.”

Run a sham with the same window unchanged, or a genuine overwrite by the **known new complex value** $A+d u$, where $d>0$ and the unit vector $u$ is revealed after encoding. All remaining windows, clock registration, gain, calibration and the phase reference are held fixed. Score the paired sham/genuine scalar forecasts before disclosing the separately computed powers. The decoder knows the command/arm it is forecasting; it need not infer an unobserved actuator failure. A sham carries no information about the hidden phase. For an actual measurement, whether the specified change occurred must be independently witnessed. A synthetic numerical substitution is not such a receipt. The model has no unknown receiver parameters: raw complex samples *do* identify the original total phase before compression.

### Why the missing information matters

Identify complex numbers with plane vectors and write dot for their real inner product. The genuine outcome and its sham-subtracted change satisfy
$$
 P_z(u)=R^2+d^2+2d\,z\cdot u,\qquad
 P_z(u)-P_{\rm sham}=d^2+2d\,z\cdot u .
$$
Thus two possible old sums $z,w$ have worst directional discrepancy $2d|z-w|$, attained along their difference. For example $z=i,-i$ have identical old power 1 and identical power 2 after a real +1 increment at the target; an imaginary +i increment gives 4 versus 0. Arbitrarily many sham trials or real-axis changes cannot resolve this reflection. This identity is ordinary interference, not a new law of physics; see [University of Arizona phase-shifting demonstration](https://webs.optics.arizona.edu/gsmith/PhaseShift.html).

For **any** message fiber $C$, the best worst absolute scalar error is exactly $d\operatorname{diam}(C)$. Lower bound: one prediction must serve $z,w\in C$ for the same direction, so at least one error is half the discrepancy. Conversely, after the direction is given, return the midpoint of the supremum and infimum of $P_z(u)$ over $z\in C$. Their separation is at most $2d\operatorname{diam}(C)$. No convexity, connectedness, or decoder continuity is assumed. In particular this is not a bound just on phase-quantizer/reconstructor pipelines.

## Exact finite and continuous answers

On $N\ge2$ equally spaced possible phases $z_j=R e^{2\pi i j/N}$, with continuous edit directions, define
$$
 k_*=
 \begin{cases}
 \lfloor N/2\rfloor & M=1,\\
 \lceil N/M\rceil-1 & M\ge2 .
 \end{cases}
 \quad E_{N,M}=2Rd\sin(\pi k_*/N).
$$
$E_{N,M}$ is the **optimal** supremum absolute error. This gives zero for $M\ge N$. For odd $N$, already $M=1,2$ tie. For even $N$, two messages improve on one; the improvement vanishes as $N$ grows. Fixed $M=2$ must not be extrapolated from even grids without this limit.

**Counting arbitrary fibers, including dispersed ones.** Use cyclic step distance $s(x,y)=\min(|x-y|,N-|x-y|)$. A step distance $k\le\lfloor N/2\rfloor$ gives chord $2R\sin(\pi k/N)$, increasing with $k$. If $2k+2\le N$, any nonempty set with all distances at most $k$ has at most $k+1$ elements. Take a member as origin. All other positions must be among $1,\dots,k,-1,\dots,-k$. Pair $j$ with $j-(k+1)$ for $1\le j\le k$; their two paths around the cycle are $k+1$ and $N-k-1$, both greater than $k$. One can take at most one member per pair. This works even when the fiber cannot be put in a $k$-step arc, e.g. $\{0,2,4\}$ in a hexagon with $k=2$. So $M$ cache words at threshold $k$ require $N\le M(k+1)$. Conversely partition into consecutive blocks of size at most $k+1$. At the saturating threshold $k=\lfloor N/2\rfloor$, one cell handles everything. Together these give the formula; the case $k_*=0$ is immediate. This packing is the familiar circular-complete-graph structure, not a claim of a new graph-coloring theorem; compare [Zhu, *Circular colouring and graph homomorphism*](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/circular-colouring-and-graph-homomorphism/8CB833D09FF9FE73E2CA75F4A3E9E0F4).

**Continuous phase, deterministic worst-case scalar forecast:**
$$
 E_1=2Rd,\qquad E_M=2Rd\sin(\pi/M)\quad(M\ge2).
$$
For the lower bound, restrict *any* encoder/decoder on the circle to each regular $N$-gon, and let $N\to\infty$. No regularity of the fibers is needed. Equal arcs of length $2\pi/M\le\pi$ attain the upper bound by their chord diameters and midpoint decoding. For $M=1$ use the entire circle, diameter $2R$. In a control where the direction is fixed **and known to the encoder**, just the scalar projection in $[-R,R]$ matters. Interval quantization has exact worst-case error $2Rd/M$: $M$ output intervals of radius $e$ must cover the response interval of length $4Rd$, and equal intervals attain it. The late-direction plateau is therefore not forced by phase ambiguity in the raw data, nor by output dynamic range alone.

**If the decoder must commit to a single physically admissible old sum per message**, change the loss contract. Its predictions must all equal $P_{\hat z}(u)$ for some *single* $|\hat z|=R$, including the old-power constraint. Now
$$
 E^{\rm state}_M=4Rd\sin(\pi/(2M))\quad(M\ge1)
$$
on the continuous circle. Worst directional error for using one center is $2d|z-\hat z|$. If the angular radius about each center is $\alpha\le\pi$, it covers at most $2\alpha$ radians. The $M$ arcs must cover $2\pi$, hence $\alpha\ge\pi/M$; equally spaced centers with nearest-center encoding attain the bound. For example $M=2$ gives $2\sqrt 2 Rd$ rather than $2Rd$; $M=1$ gives $4Rd$ rather than $2Rd$. A scalar forecast reports a best bounded answer given uncertainty; it need not pretend its point estimates all came from one feasible measured old state. These conclusions compare *different requirements*, not inconsistent estimators for the same task.

## Relevance and limits

- [Late retraction](https://github.com/20171806011/EM-FloatFormer/commit/80d26c8d089e0d733d180d336859ee682dd6d063) excludes ranked entries without supplying a new score. Here one supplies the **actual replacement value** at the pre-registered window and leaves its competitors alone.
- [Cross-view evidence localization](https://github.com/20171806011/EM-FloatFormer/commit/657ab9e81e986ffc7218c430d0fbcb8235f159ff) constructs unknown passive transfer laws that remain ambiguous even with the old archive. Our transfer law and window identity are known; the missing phase *is present* in the original samples, and the question is exactly what a finite cache must keep.
- [Calibrated-edit audit](https://github.com/20171806011/EM-FloatFormer/commit/83f26f7de44c9dcf6d52bd14ca0ed214504c5fdc) asks which population revisions helped with partly known truth. [In-place calibration memory](https://github.com/20171806011/EM-FloatFormer/commit/4c66c447c1d98df2faf86d8729f1631ffdb53a39) composes updates into bounded state. This result has only one edit and no population score, update chain, exclusion, or ambiguous receipt.
- A falsifiable benchmark should balance old power, old window value and citation across many phases; commit the citation before choosing sham/late direction; freeze the cache before either; score absolute **per-pair worst** error plus ordinary answers separately. Held directions may be finite in practice, so the continuous formula is not automatically their lower bound. Rereads, access to the sealed old sum, uncalibrated relative phase, average error, randomized expected loss, receiver noise, nonlinear recombination, and on-device energy are different contracts. No measured RF, model run, or priority claim.

## Verification

In a directory with Lean 4.36.0 (611c117) and mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 available on LEAN_PATH:

```sh
python3 -B replay.py | cmp - EXACT.json
lean --trust=0 -DwarningAsError=true -o CoherentEdit.olean CoherentEdit.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".:${LEAN_PATH}" leanchecker CoherentEdit
sha256sum -c SHA256SUMS
```

15 declarations actually compiled and batch kernel-rechecked, no sorry or extra axioms: field response and projection bounds, interval upper/lower error, the **general** arbitrary-fiber cardinality bound and $N\le M(k+1)$, block-diameter sufficiency, archive construction and concrete reflection. The trigonometric identification, continuous-limit and compatible-center covering arguments, and end-to-end optimal-coding conclusion above are written proofs, **not** claimed as Lean theorems. The Python oracle enumerates all 8,188 candidate masks (including empty) for $N=2,\ldots,12$, solves exact set partitions at 47 thresholds and checks 88 cache-alphabet frontiers, without imposing arc fibers. A separate rational complex fixture checks 468 legal edits/shams, 1,728 directional inequalities and 132 collinear sharpness cases; all comparisons are exact. No downloaded waveforms.
