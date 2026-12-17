# The cost of a sticky noisy threshold scan

Here we solve the exponent within a narrower width-three controller class, not within every width-three adaptive protocol. A phase T is uniform in [0,1), and the late output estimates exp(2πikT), with no archive. A paid ordered comparison against x returns 1{T≥x} through fresh independent BSC(p), 0<p<1/2 fixed. Public time supplies the preset schedule, not an input-dependent phase stamp. Write q=1−p and
```
α = ln q / ln p in (0,1),      β = α/(1−α) = ln(1/q)/ln(q/p).
```

**Controlled class.** Thresholds are fixed, strictly increasing, and processed in stages. One stage uses a hard fixed number of paid slots all against its threshold; it either retains the previous binary output or updates it to a predeclared target label. If already at the target label, it stays there. Otherwise it runs a clocked test with exactly two available live states and sticky acceptance to the target, consuming only those scheduled slots including repeats. Stage-specific coins may be fresh and independent, and no other state or timing is carried across stages. It is fine to pad a stopped test. A deterministic extra terminal update can be folded into a final slot or charged one additional slot (a constant factor for nontrivial stages). The theorem also applies conditioned on a predeclared independent common seed, with the same hard path cap and fresh stage noise; the utility bound then averages. It does not apply to arbitrary cross-stage controller logic, changing threshold inside a stage, a hidden timestamp or extra output channel. This explicit subclass is implementable with three states.

In this class, retaining any fixed positive average harmonic utility requires Ω_p,c(k^(1+β)) paid slots. For any fixed c<4/π², O_p,c(k^(1+β) log(k+1)) slots suffice. This removes the extraneous powers of log in the earlier generic symmetric-accuracy scan and makes the polynomial exponent necessary for this class, **even when only average Fourier utility, not every pointwise sign, is demanded**.

## A width-three one-threshold ROC exponent

Start a stage with the label opposing its target. The exact threshold bit is false under P and true under Q, so delivered ones have probabilities p and q respectively. Consider first a deterministic live-state transition table. Let v be its probability of ever accepting under P by N slots. Suppose v≤1/2. At time t, for any live state s,
```
Q(alive in s at t) ≤ [p(1−v)]^(−α) P(alive in s at t)^α.
```
Trace the state's backward ancestry through time until its target state has two live predecessors with nonzero transition probability, or reaches initialization. With a unique live predecessor, each step multiplies its probability by a factor in {p,q,1} (under either law). The Q factor is at most the P factor to the α power since q=p^α and p≤q^α. If two nonzero predecessors first appear, the P mass at that point is at least p times P live survival at the previous layer, which is ≥p(1−v); the Q mass is at most one. The common initial law obeys the same comparison. Unreachable states under one law are unreachable under the other because both replies have positive probability.

For first acceptance at a particular slot, sum the probabilities from the two live states. Applying the same factor inequality and x^α+y^α≤2^(1−α)(x+y)^α gives Q first-hit mass ≤C_p times P first-hit mass to power α. Concavity over slots gives Q total acceptance u≤C_p N^(1−α) v^α. For randomized stage tables fix all its fresh coins independently of the hypothesis. The tables with v_table>1/2 have probability at most 2v and can contribute at most this much Q mass. Jensen on the remaining tables proves
```
u ≤ 2v + C_p N^(1−α) v^α .
```
The same display is immediate when v≥1/2. It bounds any time-varying deterministic or randomized two-live/sticky controller in this one-threshold model. In particular constant power, vanishing false update v, requires time Ω_p(v^−β); the result is not a property of arbitrary width-three coin testing without absorbing acceptance.

The nearly matching one-threshold test uses disjoint runs of r repeated comparisons. If all replies in any run are positive, accept permanently; otherwise keep trying. The two live states are viable/failed for the current run, with its boundaries in the public clock. Given fixed true miss budget ε0 and false update target v, use
```
r = ceil[ ln((1+ln(1/ε0))/v) / ln(q/p) ],
n = ceil[ln(1/ε0)/q^r].
```
Taking r at least one, true miss ≤exp(−nq^r)≤ε0 and false acceptance ≤np^r≤v. Paid slots are nr=O_p,ε0(v^−β log(1/v)) for small v. A finite hard schedule can charge slots after a locally failed run or already accepted state too; no savings from uncharged idle timing are used in this upper.

## Monotone scan lower without pointwise sign recovery

For thresholds x_i in increasing order, let stage i have false/true update probabilities v_i,u_i when its incoming label opposes that stage's intended output, and length N_i. Let z(T) be the final probability of output one. It is constant within each interval between thresholds. Just to either side of threshold i, the comparisons in earlier stages are all true, so the initial distribution for that stage is identical. Its jump in output probability is at most |u_i−v_i| times the probability of being in the opposing state. Every later stage's underlying comparison is false on both nearby inputs, and its affine update map contracts this probability difference by exactly 1−v_j, independent of the later target label. Define S_i=prod_(j>i)(1−v_j). Then
```
TV(z) ≤ Σ_i |u_i−v_i| S_i,
Σ_i v_i S_i = 1 − prod_i(1−v_i) ≤ 1.
```
The total false hazard enters through that survival factor, not through assuming equal v_i or that all stages must be accurate. Apply the ROC bound and Hölder:
```
Σ_i u_i S_i
 ≤ 2 + C_p Σ_i (N_i S_i)^(1−α)(v_i S_i)^α
 ≤ 2 + C_p A^(1−α),             A=Σ_i N_i .
```
Thus TV(z)≤3+C_p A^(1−α), for arbitrarily many strictly ordered stages. The periodic boundary jump between x=0 and x=1 adds at most one. If r=E z(T), the best squared-complex improvement from the final bit is J_k=|Fourier_k(z)|²/[r(1−r)] (zero at constant bit). Since |Fourier_k(z)|≤min(r,1−r), this is ≤2|Fourier_k(z)|. Integration by parts bounds that by O((TV(z)+1)/k). A fixed positive utility therefore requires A≥Ω_p,c(k^(1/(1−α)))=Ω_p,c(k^(1+β)), independent of whether the reader even tries to get each sign right. This calculation exploits the affine carry-label interface, not geometric cut counting alone.

## Asymmetric scan attaining the exponent

Scan the 2k internal sign boundaries of cos(2πkT), with initial label for the first interval. At each boundary the target label is the sign in the next cell. The rare-run construction fits exactly in three states: one sticky target and the two viable/failed states that retain the opposite label until acceptance. Choose per-stage false update v≤ε/(4k) but a **constant** true miss ε0≤ε/2 for a chosen small ε. For a fixed T only the last true boundary needs to update (or find its target already stored), since success there overwrites all earlier mistakes. If no boundary is true the initial label is already right. The later false boundaries can spoil it with probability at most their union bound 2k v. Thus final sign error ≤ε uniformly outside null boundaries, with total cost O_p,ε(k^(1+β) log(k+1)). This is why setting every true miss at O(1/k) wastes time. An ideal sign bit gives 4/π² harmonic utility; use the same conditional-mean prediction based on the possibly wrong sign and the loss increases by at most 4ε. Choose ε depending on a desired c strictly below that benchmark. An exact full benchmark under nonzero noise is not asserted with this binary output.

The general width-three circuit may refine thresholds across paths, use non-monotone schedules and use non-sticky state logic: neither its necessary exponent nor this log factor is settled. A width-four/staged test has three live states instead of two and need not satisfy the backward unique-predecessor power bound. Coin laws here are freshly flipped, not latched repeats. Clock and final label are separately specified, with the same hard scheduled samples under either truth of the comparator. Run `python audit.py` for 5,184 exact rational transitions (ROC comparisons numerical only), eight exact jump identities and asymmetric upper-bound examples. No I/Q, real device, host, training, or outbound action was used.
