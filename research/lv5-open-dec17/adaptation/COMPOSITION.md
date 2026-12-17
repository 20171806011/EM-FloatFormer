# What must an early calibration hand to an online reader?

This note connects the one-shot expenditure of an early experiment to repeatable, prefix-budgeted acquisition after a late query. It is a mathematical construction and reproducible CPU replay, not a calibration of physical sensors. The [previous drift theorem](./CONTINUUM.md) had no incoming intervention. The [early/late calibration theorem](../intervention/README.md) had one terminal query rather than a growing stream of shared credit. Neither by itself determines what to retain at the interface studied here.

## 1. Model and the stage boundary

Nature chooses a fixed hidden drift promise \(p\) from a finite menu \(P\subset(0,\gamma)\), where \(\gamma=1-1/m\) for \(m\) first-read modes. A promise is a bound, not a mode identity and not an observable frequency. In every legal history the true mode changes \(K_t\) satisfy \(K_t\le pt\) at **all** prefixes, from a known initial mode. The controller never receives the promise unless the allowed calibration encodes it.

There are \(N\) initial quiet ticks, no tasks or record-dependent information, and no spending until the calibration point at tick \(N\). The length \(N\) may differ between instances and is counted from arrivals. The controller chooses a calibration arm before receiving any world signal. For a fixed arm, at the end of the quiet prefix it irreversibly spends \(C_N=\lfloor cN\rfloor\) physical units, \(0\le c\le a\), and receives \(y(p)\). The known arm may be silent (\(y\) constant). The linear scaling represents **one** setup experiment or calibration exposure consuming a prescribed fraction of the available quiet-time resources, not \(N\) independent draws or an unreported energy source. A fixed \(O(1)\) setup cost has zero first-order effect here, although it still must be paid.

At the handoff the controller can retain a deterministic tag \(z=h(y)\). All new information about \(p\) or \(y\) that crosses the handoff must be represented in that tag: if a code index, modified weight, seed, side register or chosen program differs by outcome, that difference counts as part of the tag. The fixed cost \(c\), elapsed count \(N\) and first mode of the suffix are identical within the class tested for a tag; the last preamble mode is the known initial mode. An extension treats known differing costs and hardware interfaces as part of the tag's public context below. No external memory or admission meter is free.

In the suffix the [base packet protocol](./README.md) applies: at each tick the encoder sees a fresh record \(x\), crosses a \(B\)-bit **packet** seal, and only then sees its query \(i\). Its first action either returns the target or a tagged miss. Mode telemetry is supplied after that action; it is an additional observation for \(m>2\). A miss can be followed by one exact repeat read, costing \(r>0\) physical units. Otherwise a fallback answer is given. A retained calibration tag is separately charged persistent state **at the seal**, not a free part of the \(B\)-bit string. No dependence on the new record outside \(B\) may cross that packet seal. The raw early response need not remain available if the tag suffices.

All physical spending obeys
\[
C_N+r A_t\le at\qquad (t\ge N)
\]
on **every** supported trajectory, even outside the performance classes, where \(A_t\) counts paid repeats. The normalized physical budget and setup cost in repeat-read units are \(a'=a/r\), \(c'=c/r\). For each \(p\) let \(J_p\) be the desired upper bound on
\[
\limsup_{N\to\infty}\ 
\sup_{\substack{T\ge N\\ \text{fixed legal mode, record, query suffix}}}
\frac{1}{T}\mathbb E\sum_{t=N+1}^{T}\ell_t .
\]
The denominator includes the setup prefix. Neither the future traffic nor the terminal time is given to the controller. The suffix is oblivious to private coins. The finite packet game and the calibrated interfaces are fixed as \(N\) grows. We count persistent bits, not an assumed bound on within-tick computation.

## 2. An exact composition test

For a given tag \(z\), let \(S=\{p:h(y(p))=z\}\) be its remaining possible promises and sort them as \(p_1<\cdots<p_k\). Let \(F\) be the packet seal/late-query fallback curve from the base theorem:
\[
F(s)=\max_{0\le\lambda\le1}\{L(\lambda)-\lambda s\},\qquad
L(\lambda)=\min_{\pi}\max_{(x,i)}\mathbb E_\pi[\ell+\lambda z_{\rm ask}].
\]
The loss is zero for an intended repeat read; \(z_{\rm ask}\) denotes that request, not the retained tag. Put \(f_0=F(0)\) and \(G(v)=\min\{s\in[0,1]:F(s)\le v\}\). If \(f_0=0\), take \(G(0)=0\). Otherwise convexity makes \(F\) strictly decreasing before its first zero, so this inverse is continuous on its stated range.

Define exposure knots, spacings and cumulative risk caps
\[
x_j=\frac{\gamma p_j}{\gamma-p_j},\qquad w_j=x_j-x_{j-1},\quad x_0=0,\qquad
d_j=(1+x_j/\gamma)J_{p_j}.
\]
Let \(e_j\) be the slopes of the greatest convex minorant pinned to the origin, under \((x_j,d_j)\), with slopes in \([0,f_0]\). This is the finite-menu hull of [TIERS.md](./TIERS.md); its knots and slopes are a finite calculation.

**Theorem (priced handoff).** The \(J_p\)'s in this context are simultaneously attainable by one controller if and only if
\[
\boxed{\quad I(S):=\sum_{j=1}^k w_j[G(e_j)-a'/\gamma]_+\ \le\ a'-c'.\quad}
\]
Use the test for every possible tag. The criterion is equivalently the existence of nonincreasing service rates \(s_j\) with
\[
\sum_{i\le j}w_i F(s_i)\le d_j,\qquad
\sum_{i\le j}w_i s_i\le (a'-c')+(a'/\gamma)x_j .
\]
For the second display it suffices to use \(s_j=G(e_j)\). The debit changes the **intercept**, not the slope or task hull. A fixed arm's \(r\) rescales both intercept and slope. The physical ledger and delayed data representation are still needed after a signal; the signal does not itself buy any read.

### 2.1 Necessity: spend on exactly the same prefix

Take the same \(N\) quiet ticks for every \(p\in S\). Following them draw independent uniform mode proposals in a single burst with candidate endpoints \(T_j=\lfloor N(1+x_j/\gamma)\rfloor\), enforcing the \(p_j\) prefix cap on segment \(j\) by clipping prohibited changes. The \(T_j\) prefix may continue quietly to give a complete fixed legal world under \(p_j\). In particular these are common-prefix test laws for a **single** policy given that tag.

The expected number of blocked ticks is \(O(\sqrt N)\). The proposed change indicators are independent Bernoulli\((\gamma)\); the integer cap is nondecreasing and stays above the proposed mean minus one at each suffix prefix. Thus the number of clipped proposals is the positive peak deviation above that cap, with expected size \(O(\sqrt N)\) by the centered-sum maximal inequality. At a tick with no capacity for a change the proposal is still an independent Bernoulli\((\gamma)\) event, so the expected count of such ticks is the expected clip count divided by \(\gamma\). At every other tick the uniform proposed mode is independent of both task and encoder. Consequently the tagged miss has chance \(\gamma\), and on a miss its mode signal can be simulated with independent randomness given the chosen first arm.

Choose \(\lambda_i>0\) attaining \(F(s_i)=L(\lambda_i)-\lambda_i s_i\) on each strictly priced face of the minorant, \(s_i=G(e_i)\). Prices can be chosen nondecreasing in \(i\) and constant on each face. Draw the records and queries in segment \(i\) independently from the finite zero-sum game's **fixed** maximizing dual distribution at \(\lambda_i\). The full test is sampled before running the controller. It does not condition tasks on the private choice of representation. Conditional expected intended loss plus price times actual request is bounded below via the null-path fallback code; one may treat a denied request as the ordinary answer actually given. On segment \(i\), cumulative realized expected loss \(R_i\) and paid repeats \(P_i\), both divided by \(N\), satisfy
\[
(R_i-R_{i-1})+\lambda_i(P_i-P_{i-1})
 \ge w_i(e_i+\lambda_i s_i)-o(1).
\]
If \(E_i=\sum_{\ell\le i}w_\ell e_\ell\), division by \(\lambda_i\) and telescoping up to contact \(j\) gives
\[
P_j-\sum_{i\le j}w_i s_i
 \ge \frac{E_j-R_j}{\lambda_j}+
 \sum_{i<j}\left(\frac1{\lambda_i}-\frac1{\lambda_{i+1}}\right)(E_i-R_i)-o(1).
\]
The coefficients are nonnegative and nonzero only at a cap contact. There \(E_i=d_i\) and \(R_i\le d_i+o(1)\). The available suffix repeats at \(T_j\) are at most \((a'-c')+(a'/\gamma)x_j+o(1)\) per quiet tick. This proves the budget inequality at contacts, and between them by linear interpolation. Terminal slope \(f_0\) has no service, and if a zero slope prevents a positive supporting price one can relax the loss caps by \(\epsilon>0\) and pass to the continuous finite-hull/inverse limit. To see continuity, if every \(J_p\) is increased by \(\epsilon\) then subtracting \((\epsilon/\min S)x\) from the relaxed hull and taking the positive part makes it feasible for the old caps. This sandwiches the ordinates, then slopes on the fixed intervals converge. The maximum cumulative gap between service and slope \(a'/\gamma\) is precisely \(I(S)\), because the \(s_i\)'s are nonincreasing. This proves necessity.

### 2.2 Sufficiency: use the post-calibration ledger, not a fresh account

Use the same competing sticky/uniform predictor as the [continuum controller](./CONTINUUM.md), independently of packet and code. Initialize after the quiet prefix with zero misses and the correct last mode. For all \(u\le t\le T\), \(M_t\le K_t+R_T'\) and \(M_t-M_u\le\gamma(t-u)+R_T'\) with \(\mathbb E R_T'=O(\sqrt T)\); this uses the squared-distance potential on intervals inside doubling calendar epochs. The quiet counter
\[
N_t=\max_{0\le h\le t}(h-M_h/\gamma)
\]
satisfies \(N_t\ge N\) for all \(t\ge N\) and \(t-M_t/\gamma\le N_t\le t-M_t/\gamma+R_T'/\gamma\).

Before seeing the next record, select the first tier with fewer prior assigned misses than \(\lfloor w_iN_t\rfloor\); if none is available use an overflow tier with zero service. Assignment is made only if the first action misses. If \(S_0(z)\) interpolates the cumulative service through exposure \(z\), then \(S_0(z)\le a'-c'+(a'/\gamma)z\) everywhere, including beyond the largest knot. Thus planned service through prefix \(t\) cannot exceed
\[
N_tS_0(M_t/N_t)
\le (a'-c')N_t+(a'/\gamma)M_t
\le a't-c'N+(a'/\gamma)R_T'.
\]
Here \(N_t\ge N\) and \(c'\ge0\) are essential. Including the calibration debit, the real ledger never spends beyond \(at\). It starts with \(aN-C_N\) physical units and allows a repeat only after it has accumulated \(r\). The known quiet prefix enters both resource calculations, without storing its observations.

For the loss bound, the number \(O_i(t)\) of misses sent beyond tier \(i\) is exactly
\[
O_i(t)=\max_{N<h\le t}\left[M_h-\sum_{\ell\le i}\lfloor w_\ell N_{h-1}\rfloor\right]_+.
\]
This follows by induction: a miss overflows exactly when all preceding integer quotas are used, and quotas are nondecreasing. On any stream with \(K_h\le p_jh\), it gives
\[
O_i(t)\le \frac{(x_j-x_i)_+}{1+x_j/\gamma}\,t+
(1+x_i/\gamma)R_T'+x_i+i .
\]
The identity \(e_1 M_t+\sum_{i=1}^k(e_{i+1}-e_i)O_i(t)\), \(e_{k+1}=f_0\), expresses assigned fallback loss, and all coefficients are nonnegative. Substitution yields at most \(tJ_{p_j}+O(1+R_T')\).

Use the debt/code update of the continuum note, with an epoch of \(d=1,2,4,\ldots\) misses, price \(Q/\lceil\sqrt d\rceil\), update \(Q'=(Q+z_{\rm ask}-s)_+\), and a never-request minimizer at prices at least one. Its pathwise debt cap is \(1+\lceil\sqrt d\rceil\). The squared potential gives \(O(\sqrt T)\) expected maximum positive intended-loss excess over the assigned fallback loss on all prefixes through \(T\), with the forecast path held fixed independently of code coins. The same order of maximum positive request discrepancy controls total greedy refusals, which equal the peak shortage relative to accrued account, rounded into whole reads. Refusal adds at most one loss unit, and the debit bound above shows expected refusals \(O(\sqrt T)\) for the qualifying streams. This yields the asserted uniform error term, which also controls a late observer's supremum of realized average losses by dyadic summation. It is not necessary to know \(T\).

At fixed menu and packet task the physical account, quiet/forecast state, tier counters and debt require \(O(\log T)\) persistent bits, and the fixed tag requires its own bits. Service rates may be rounded via a rational price grid and dyadic rates in each miss epoch: choose the smallest grid rate whose grid value of \(F\) is at most \(e_i+1/d\); rounding the exact \(s_i\) up is feasible, and rate and value error are \(O(1/d)\). The grids and debt can be represented with \(O(\log T)\)-bit counters, solving finite rational packet games on demand. No high-dimensional codebook generation or efficient runtime claim is made.

### 2.3 Precisely when early results may be merged

The downstream contract for a deterministic arm is **joint**: remaining attainable drift promises, residual prefix budget (including actual debit), and the acquisition/packet interface. For fixed \(c,r,F\), multiple calibration outcomes can use the same tag exactly when the union of their world sets passes \(I(S)\le a'-c'\). The tags give a cover by compatible sets; since feasibility is hereditary, partitioning by any such cover does not require extra labels. Thus the minimum deterministic boundary tag count is the chromatic number of the hypergraph whose hyperedges are minimal *infeasible* sets of original outcomes. This is not necessarily the coloring of a pairwise incompatibility graph.

If costs or the later interface differ by outcome and are known, test and charge that context as well. A differing retained balance may itself encode an outcome; it cannot be counted as a constant external register while claiming zero retained context. If a richer measurement can simulate a coarser one's signal and its charges are no larger on every coupled world and every action, it can run an equivalent continuation with a virtual conservative debit. Information dominance alone does not give such a simulation. The theorem concerns exact deterministic signals. It also gives the branchwise test for stochastic calibration if one requires the risk bound *conditional on every signal of positive probability* and the worlds in that support have identical post-signal interface. It does **not** assert exact decomposability for average risk under arbitrary stochastic signals. That can permit compensating errors across signals. The randomized-arm counterexample below is proved separately under unconditional evaluation.

## 3. A calibration reversal and a genuinely three-way memory obstruction

Use the [ternary task](./DRIFT_REGRET.md): two modes, bits \(B=1\), record alphabet \(\{0,1,2\}\), wrong-answer costs \((1,1,1/5)\). The late question asks for a class (it may permute output names without changing the game). In the branch used here,
\(
F(s)=(1-\sqrt s)^2/5
\)
for \(4/49\le s\le4/9\). Use \(a=1/20\), \(r=1\) unless stated otherwise, and
\[
\begin{array}{c|ccc}
j&1&2&3\\ \hline
p_j&13/176&26/177&13/51\\
x_j&13/150&26/125&13/25\\
J_{p_j}&13/7920&1079/191160&4823/275400
\end{array}
\]
The joint minorant slopes are \((1/45,1/20,4/45)\), with services \((4/9,1/4,1/9)\). The full set needs
\[
I(\{1,2,3\})=1391/27000>1/20 .
\]
Thus even a free silent arm cannot attain all three. But every pair needs less than \(49/1000\): the largest pair cost is between \(0.04828603\) and \(0.04828605\), checked by exact radical enclosures. Let the inexpensive arm reveal **one bit**, whether \(p=p_3\), at cost \(c=1/1000\). This is feasible with its two tag classes. An equally priced three-outcome perfect signal can be compressed to the same bit; all three raw labels are unnecessary. Even ignoring the distinction for one pair is safe, yet discarding the tag completely is impossible. A check of every pair alone would miss the obstruction. Zero bits means the same state in all three worlds (up to independent randomness); the one-bit lower bound therefore also holds against randomized implementations trying for zero bits here.

An expensive arm learns the exact cap at \(c=1/25\). Its remaining intercept is \(1/100\), below the single-world requirement in world 2 (between \(0.04481936\) and \(0.04481939\)). **The strictly more informative measurement fails where the cheaper, coarser measurement succeeds**, including after optimal retuning. That is not a counterexample to information comparison for equal action menus and costs: the calibration changes affordability.

### 3.1 Even randomizing between skipping and expensive calibration cannot fix it

Use the same quiet prefix, burst endpoints and clipped mode draws from §2.1 for all arms. On segment \(i\) choose independently from
\[
\mu_1=(1/3,1/3,1/3),\qquad
\mu_2=(1/4,1/4,1/2),\qquad
\mu_3=(1/6,1/6,2/3).
\]
Prices are \((1/10,1/5,2/5)\). For every price \(\lambda_j\) with \(j\ge i\), the minimum scalar cost against \(\mu_i\), over the 128 two-label deterministic encoders and decoders, is \(e_i+\lambda_i s_i\). At \(\lambda_i\) this is the curved-branch lower-bound prior; for higher prices the never-request code sacrificing class 2 at cost \(\mu_i(2)/5\) is still optimal (monotonicity supplies the lower bound). An arbitrary adaptive policy sees no independent extra key to the next task.

Let \(R_j\) denote expected loss through \(T_j\), divided by \(N\), and use the weighted deficit statistic \(\sum_j\alpha_j(R_j-d_j)\), where \(\alpha=(5,5/2,5/2)\). For **skip**, the telescope in §2.1 gives lower bound
\(I(\{1,2,3\})-a-o(1)=41/27000-o(1)\).
For **full calibration**, compare each independent \(j\)-run at its constant price \(\lambda_j\), even though it knows \(p_j\). The earlier segment priors still give the same scalar lower bound. Thus
\[
R_j-d_j\ge
\sum_{i\le j}w_i\lambda_i s_i-\lambda_j(a-c+(a/\gamma)x_j)-o(1).
\]
The weighted sum of those bounds is \(1133/67500-o(1)>0\). Since the same test distributions are used and the initial branch probabilities cannot depend on \(j\), any hidden random mixture of those two arms has a strictly positive weighted deficit. The conclusion is about **unconditional** per-world losses; it does not exchange per-arm suprema and expectations. It does not rule out mixtures that use other experiments.

### 3.2 Same marginals, different composition; and an informative result from silence

**Cost–world pairing.** On the two-world subproblem \(p_1,p_2\), compare two perfect readouts with per-world debit rates \(\{1/1000,2/125\}\). The first attaches the higher rate to \(p_1\), the second to \(p_2\). Both have identical experiment-output and debit **marginals under a uniform reference on worlds**, and both know the world exactly. The first is feasible, the second not: after the higher debit the residual intercept is \(0.034\), strictly between the respective singleton requirements \(0.02985185\ldots\) and \(0.04481937\ldots\). Branch-dependent known debits are evaluated on their own realized branch, not averaged. This distinguishes joint compatibility from treating each stage's outputs as independent resource statistics.

**Silent hardware setup.** On all three worlds a setup costing \(c=1/100\) and revealing no signal can still help if it lowers the post-setup physical cost per repeat read without otherwise changing the protocol. At \(r=9/10\) it fails the joint composition test; at \(r=4/5\) it passes it. These two exact inequalities come from replacing \(a,c\) by \(a/r,c/r\). There is no claim that actual hardware realizes either discount.

## 4. Evidence and limits

[compose_certificate.py](compose_certificate.py) computes the seven nonempty tag-class thresholds using exact rational enclosures, verifies the 128 deterministic-code dual tests, checks both separator margins, and tests the cost pairing and silent-hardware example. [Exact output](compose_certificate.json).

[compose_replay.py](compose_replay.py) uses the one-bit coarse controller and the silent discounted-hardware controller. Across 11 fixed synthetic paths it executes 212,138 post-calibration ticks, plus 176,000 analytically accounted quiet ticks; two paths stress all-switch input outside the performance classes. The actual classification label is one bit, the context is separate, and the query permutation arrives after sealing. The simulation tests the hard ledger, observed mode, and virtual budget envelope, not whether every finite run meets its asymptotic risk target. An independent scheduler enumerates 92,160 prefix checks, including impossible miss histories, and tests the pre-packet priority offer and overflow identity. It caught an implementation that used a fractional capacity instead of its floor. A separate ledger negative control loses track of a 40-unit initial debit: the old account buys its eleventh repeat at tick 1011 and wrongly spends 51 when only \(1011/20\) is allowed. The corrected account has spent 50. [Outputs](compose_replay.json).

Run both standard-library scripts from this directory:
\[
\texttt{python3 -B compose\_certificate.py}\quad\hbox{and}\quad
\texttt{python3 -B compose\_replay.py}.
\]
The tests do not retrain a carrier, touch an existing blind set, or verify the protocol against a real waveform. The mathematical certificate presumes a fixed finite list of drift promises, same tagged-miss mechanism within each test, and bounded post-calibration terminal loss. It does not extrapolate to calibration that irreversibly changes unknown propagation dynamics, motion, observation noise, or the query distribution.

**Relation to prior work.** The distinction between comparing information at fixed decision resources and comparing a costly intervention is related to [Blackwell's comparison of experiments](https://doi.org/10.1214/aoms/1177729032). The tag construction is analogous to a [zero-error characteristic coloring](https://ieeexplore.ieee.org/document/1055607/), but its incompatible sets come from cumulative credit/loss envelopes and can be strictly higher-order. The analytic contribution here is the exact residual-intercept operator and the matching late-query controller, including separation against mixtures in the example. We make no priority claim.
