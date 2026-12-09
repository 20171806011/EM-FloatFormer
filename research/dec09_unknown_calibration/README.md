# When unknown calibration erases an adaptive phase advantage

Two noise/calibration regimes can each support reliable phase answers when individually known, yet an unknown choice between them can make every number of adaptive reads useless. The obstruction is a controlled observational equivalence class with no answer shared by its members. An independent calibration cue restores the lost distinction, but if it too is noisy its sampling cost cannot be ignored in the exponent.

This extends the [two-pilot active exponent](https://github.com/20171806011/EM-FloatFormer/blob/bdb5f334e50f59eaaa7175688dc45971074a63ab/research/dec09_adaptive_pilot_exponent/README.md). Its old anchor is exact or otherwise available; the decoder can return any of the six phase centers. No claim about a real clock's calibration drift is made.

## 1. Finite controlled identifiability

Let W be a finite set of possible worlds (including the regime and target state), a finite set of pilots a, a finite report alphabet, and known one-read laws P_w^a. Conditional on the world and selected pilot, each report is a fresh draw, even when the choice uses previous reports. The true world is unknown, and arbitrary finite answer sets B_w specify the acceptable outputs. If a final bridge label has to work for several old inputs, define B_w to contain only labels that work for **all** those inputs, as in the earlier conflict model.

Define w∼w' iff P_w^a=P_w'^a for every available pilot. There exists a fixed-horizon protocol with positive worst-state failure exponent **iff each equivalence class has a common acceptable answer** (with zero error interpreted as infinite exponent). In particular no amount of pilot adaptivity can split an equivalence class.

- If a class has no common answer, every controlled transcript law is identical across that class: fix random tapes and induct successively over reports. Every final answer fails somewhere within it, so the sum of state risks in the class is at least one. For the all-old-input version, sum over the finitely many old inputs as well. This gives a sample-independent positive risk floor.
- If all classes have a common answer, cycle through all pilots and treat one complete cycle as a product observation. Distinct classes have distinct product laws, whose pairwise affinities are strictly below one. With n complete cycles, a maximum-likelihood class estimator has error at most (number of classes − 1) times the largest affinity to the n-th power, by summing geometric-mean likelihoods over the error events. Then choose a common answer for the estimated class. Thus no adaptivity is needed for **qualitative** positivity, although it may increase the exponent.

Adding a calibration pilot refines the equivalence classes by intersecting with equality under its own one-read law. Learning a regime label is unnecessary if every unresolved class already has an answer that works.

## 2. Two full-support regimes where blind minimax error is exactly 1/2

The true new phase is y in Z/6, the regime is θ in {0,1}, and the target is y to within one tick (adding a known old x merely translates answers). Every ordinary pilot behaves exactly as in the earlier two-pilot model, but responds to the **effective** phase v=y+3θ mod 6. Thus its independent cue G reports parity(v) through crossover 1/16, and its second bit H tests the distinguished effective phase of the matched parity through crossover 1/4 (and is a fair bit for a nonmatched pilot). Both regimes have full support. For known θ one estimates v and translates by −3θ, giving the exact known-regime exponents κ=log(2/sqrt(3)) with active choices and κ/2 with arbitrary preselected mixtures.

Without calibration, worlds (θ=0,y=v) and (θ=1,y=v−3) have the same joint laws under all adaptive pilot sequences. Their radius-one answer arcs are disjoint and together cover all six centers. Thus their two errors sum to one under a shared transcript law, so worst risk is at least 1/2. A uniform random center gives exactly 1/2 at every world. The regime-blind minimax error is therefore **1/2 for every horizon**, not merely subexponential. An extra noiseless regime bit fixes the problem and restores the known exponent at cost of a single read; the next section instead keeps calibration fully noisy.

## 3. Noisy calibration: exact finite-sample risk at fixed allocation

A separate calibration pilot reports θ through independent BSC crossover 1/4 and carries no other information. It is also full-support, illuminates the missing distinction, and costs one read. Let m be the fixed number of calibration reads and n the fixed number of ordinary reads. For ordinary reads use either the active class, or an arbitrary preselected signal schedule (the result for the latter also permits choosing that entire schedule based on calibration alone). Let R_known(n) be the corresponding exact worst-state minimax risk for the known-regime effective-phase task, allowing randomization. Let τ_m be exact symmetric BSC calibration testing error: the upper binomial tail beyond half plus half the tie probability. Then the **exact** fixed-allocation risk, not just its exponent, is

    R_unknown(m,n) = τ_m + (1−2τ_m) R_known(n).

**Upper bound.** Estimate θ from the m calibration reads with symmetric majority; estimate v through a known-regime minimax protocol on the n ordinary reads, independent of the calibration data. When θ is correct, phase success is exactly the original success event. When θ is wrong, it is its complement because an antipodal translate of the acceptance arc is its complement. Each physical world's risk is τ_m plus (1−2τ_m) times its original v risk, proving the upper bound.

**Lower bound.** For fixed counts, providing all m calibration samples at the start cannot make a protocol worse: it can simulate any permitted delayed/feedback-dependent consumption of them. Under a product prior uniform on θ and least favorable on v for the known-regime finite game, conditioning on the m calibration samples changes only the θ prior. Such a least-favorable prior exists by finite minimax: for fixed n, the finite alphabets and horizon give a finite set of pure strategies, including the allowable schedules. Conditional on the calibration tape, the likelihood of any adaptive signal transcript factors by v alone, so the θ and v posteriors remain independent. Let e_c≤1/2 be the conditional probability of the less likely θ. For any signal posterior and any chosen center relative to the more likely θ, if its effective-phase error is u then its actual error is e_c+(1−2e_c)u. The optimal ordinary pilot/decoder strategy thus minimizes original Bayes risk, which equals R_known(n) by the chosen prior (and the signal prior is still unchanged by calibration). This reasoning also applies if the controller chooses a preselected signal schedule based on the tape. Averaging e_c gives τ_m. This lower bound is attained by the upper construction, even if the active protocol had been allowed to interleave its fixed read counts.

Consequences:

- One noisy calibration sample gives τ_1=1/4 and exact risk 1/4+(1/2)R_known(n): the floor is not removed. No fixed finite number of these reads suffices for risk tending to zero.
- At total q=m+n with m/q→λ, the exact exponents are min(λγ,(1−λ)κ) for active and min(λγ,(1−λ)κ/2) for preselected signal pilots, with γ=κ here. Endpoint fractions give zero exponent. The best fixed allocations give **κ/2≈0.07192052** and **κ/3≈0.04794701**, respectively (rather than known-regime κ and κ/2).
- Even a fully adaptive policy using at most m calibration reads on every path cannot beat the binary testing floor τ_m on an antipodal alias pair: simulate that protocol from m iid calibration samples and a regime-independent tape that generates the original reports given chosen pilots. Its answer on that pair induces a test with no greater failure. A cap m=o(q) therefore precludes positive exponent.
- The necessity holds even with only a constraint on **expected** calibration count. On any of the antipodal alias pairs, the chain rule gives transcript KL from world 0 to world 1 equal to (log 3)/2 times the expected number of calibration samples under world 0; ordinary reports have zero KL and the policy is the same conditional on each history. If worst failure is ≤δ, the answer induces a binary test whose event “choose world 0” has probability ≥1−δ under 0 and ≤δ under 1. By observing just this event, KL is at least (1−δ)log(1/δ)−log 2. Swapping the worlds gives the corresponding other-direction bound. Thus a positive worst-state exponent requires Θ(q) expected calibration reads on every relevant world, even if rare paths are permitted a longer calibration.

## 4. A dynamic allocation strictly improves on every fixed allocation

This is an explicit lower bound on the achievable exponent when the count itself is allowed to depend on reports, **not a claimed dynamic optimum**.

At horizon q, first take floor(q/3) calibration reads. If the proportion of zero reports lies outside the open interval (2/5,3/5), commit to the majority regime; otherwise take calibration up to floor(11q/20) and then commit. Use all remaining reads on the ordinary active strategy. For a true regime, each calibration reading is correct with probability 3/4. The following four contributions to the failure probability have the indicated exponential rates, with rounding only o(q) in logarithms:

| Failure contribution | Rate at least |
|---|---:|
| Early stop and wrong regime | D_B(2/5 || 3/4)/3 = 0.09127926… |
| Early stop, right regime, ordinary phase failure | 2κ/3 = 0.09589402… |
| Continue and wrong regime | 11κ/20 = 0.07911257… |
| Continue, right regime, ordinary phase failure | D_B(3/5 || 3/4)/3 + 9κ/20 = 0.08276691… |

Here D_B is binary relative entropy. The two early calibration tail bounds use the usual binomial Chernoff estimate (apply Markov to exp(tK), optimizing the tilt). The fourth item multiplies the probability of the continuation event, bounded by the early correct count falling below 3/5, by the conditional ordinary phase risk. For the third item, imagine pre-generating the late calibration tape: the unconditional probability of majority error at that length bounds the joint event even if the controller did not always continue. The two strict entropy comparisons follow from integer-powered inequalities checked in Lean; the decimals are illustrative.

The resulting achieved exponent is **at least 11κ/20**, strictly above the best fixed allocation κ/2 with active ordinary pilots. The ambient upper bound κ still follows from the calibration-only discrimination bottleneck (at most q calibration reads). Determining the exact optimum for state-dependent counts, or optimizing finite-q worst-state risks under unrestricted interleaving, remains open here.

## 5. Reproduction and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true UnknownCalibration.lean | cmp - lean-axioms.txt

Lean 4.19 checked 12 declarations, including identical controlled transcript weights, the antipodal complement, the monotone unnormalized Bayes risk identity, calibration likelihood-ratio domination, allocation inequalities and the two strict powered comparisons. The finite minimax theorem, likelihood-to-probability steps and relative-entropy asymptotics are written proofs, not an end-to-end Lean theorem. Exact independently enumerated Python checks use the four-symbol signal kernels and two-symbol calibration kernel; they verify four unsafe raw equivalence classes and eight safe calibrated classes, and solve 104 finite Bayes problems over four phase priors including 4,264 adaptively interleaved posterior states. These Bayes audits do not assume uniform effective phase is least favorable.
