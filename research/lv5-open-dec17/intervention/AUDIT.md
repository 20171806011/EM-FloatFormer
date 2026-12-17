# Weak audit channels and a stopping-rights phase transition

This is a separate extension to Theorem B in **ONLINE.md**. The audit is a mathematical monitoring interface, not a claim that real systems leak their error or answer repeated physical questions before a stop. We show that observing even an arbitrarily noisy, increasingly faint trace can cost the controller as much asymptotic memory as exposing its entire checkpoint. The relevant sum concerns **conditional audit laws**, not a scalar SNR attached to the original sensor.

## 1. Protocol and restrictions

Use the finite transitive-alphabet, finite-world, early/late local-reader model of Theorem B, or its single fixed-law fractional-cover variant. Assume the compact family of joint risk tables for each arm permits arbitrary randomized mixtures under the same terminal experiment budget. There is one absorbing stop. Each checkpoint t follows group t. The terminal experiment at any checkpoint can target any old group, not only the latest. Its conditional law, given the relevant input, world and chosen arm, has the same available menu at every time. The **entire** information state crossing a checkpoint is counted: given the checkpoint label, a fixed future raw suffix and fresh coins, the controller can perform all subsequent updates. No future reread of the old raw input is free. All that persists from earlier random choices is either included in the label or independent fresh randomness; there is no hidden random tape correlated with previous records.

The questioner may precommit any finite sequence of candidate questions, each being a group and a task. It knows the actual deterministic input sequence and world θ, but does not see the controller's private state or arm. Every question remains unannounced until the decision to stop. The controller sees neither the candidates, audit outputs, nor a description of the stopping rule. Continuing entails no intervening physical action by the controller in response to the questioner. Therefore there exists a well-defined no-stop trajectory generated independently of the candidates and audit noise. This independence, not smoothness or predictability of the private trajectory, is essential.

Let ρ_t in [0,1] be the true conditional expected loss for the candidate at t if asked now, determined by the checkpoint state, relevant raw data, world and protocol. At t the questioner decides whether to stop **before seeing that time's audit sample**. If it stops, the real terminal reading is taken with fresh randomness; expected loss conditional on the state remains ρ_t. If it continues, the questioner alone gets an audit sample Z_t from

    P_t^ρ = (1−ρ) P_{0,t} + ρ P_{1,t}.

Here the endpoints are known distributions on a finite alphabet. Conditional on the entire no-stop trajectory, fixed input, world and candidate sequence, hypothetical audits are independent. This can be implemented abstractly by passing an independent Bernoulli(ρ_t) through a known noisy binary-input channel. Neither actual future sensor values nor the controller's internal random tape are provided. A stopping rule may ignore all audits. All guarantees are over every bounded rule and fixed sequence, averaging over all private coins and physical noise. Computation and waiting time of the observer are not budgeted.

Put Q_t=(P_{0,t}+P_{1,t})/2, δ_t=(P_{1,t}−P_{0,t})/Q_t on its support, and

    J_t = E_{Q_t}[δ_t²] ∈ [0,4].

If Z_t is Bernoulli(a_t+b_tρ_t), then J_t=b_t²/[μ_t(1−μ_t)], μ_t=a_t+b_t/2, with 0/0 defined as zero. More generally J_t is comparable, within fixed factors, to squared Hellinger distance: the sum of squared differences of endpoint square roots lies between J_t/4 and J_t/2. This follows by multiplying and dividing by the squared sum of the square roots. No assumption of absolute continuity between the endpoints is needed.

## 2. The result

**Theorem C.** Under the protocol above, the following statements hold.

1. If Σ J_t diverges, the exact minimum asymptotic hard rate and the liminf converse are those of **full checkpoint exposure** in Theorem B. In the fixed-law, one-arm case with no symmetry assumption the corresponding rate is log₂ τ*. It is not necessary to reveal a full label, an exact risk, or even a noiseless ordering of risks.
2. If Σ J_t converges and all unfinished raw data can be answered exactly without using an arm-dependent state, the hidden-label region is attainable in closure with arbitrarily small error slack. For the noisy one-outage family of the main note at every fixed positive scalar tolerance, the asymptotic infimum is the hidden-label rate at the specified tolerance, with **no positive error slack required in deployed policies**. At zero error, a pointwise zero-error hidden-label policy already suffices at each bounded stop.
3. For symmetric noisy bits a_t=(1−b_t)/2 one has J_t=4b_t². Thus b_t=c t^(−γ), 0<c≤1, gives full-exposure cost for γ≤1/2 and hidden cost for γ>1/2 under the stated conditions. For the rare positive-only audit a_t=0, b_t=c t^(−γ), J_t=2 b_t/(1−b_t/2): the boundary is instead γ=1. These are asymptotic statements with no upper bound on the finite waiting time required. A bounded-horizon physical experiment need not show a sharp crossover at these exponents.

The two rates may coincide, but need not. In the uniform-final-outage numerical case d=4, p=.01, ε=.035, q=.75, full exposure requires exactly .5 bits/input, while hidden seals need at most .26229. The audit is only a change of the observer's information; neither the raw noise nor the one-read physical budget changes.

## 3. The easy side: a summable tail

Fix N. Keep the first N groups raw permanently, give exact responses to requests within them, and start a hidden-state streaming construction on the remaining stream. Initial private timing decisions may already have been taken. While only the initial prefix is in play the risk is identically zero, so initial audits do not reveal those decisions. Replace every later audit by an independent sample from Q_t. Under this fake process the selected time and question are independent of the controller's private marks for every fixed input, world and candidate schedule. Its expected loss is at most the hidden guarantee.

For any deterministic ρ, KL(P_t^ρ || Q_t) in nats is at most the chi-square divergence (ρ−1/2)^2 J_t≤J_t/4. Condition on the full no-stop trajectory and extend the audit sequence through any finite horizon irrespective of the stopping rule. The chain rule and Pinsker's inequality give total variation at most

    sqrt( Σ_{t>N} J_t / 8 ).

The same bound applies to the change in expected terminal loss in [0,1]. The finite raw prefix adds constant storage. For a positive target ε in the one-outage model, first add a small fraction ξ of exact raw records to both hidden timing branches, with assignment symmetrized as in Theorem A. This reduces errors to at most (1−ξ) ε with rate overhead at most ξ bits per input, up to arbitrarily small approximation errors. Choose N so the displayed bound fits strictly in this margin. Let ξ↓0 after taking the streaming rate infimum. For a zero cap, each conditional risk is nonnegative and vanishes almost surely at every fixed time and candidate under the hidden policy. Intersecting these countably many probability-one events suffices; no appeal to a strictly smaller cap is needed. The reverse inequality follows by ignoring the audits.

## 4. A predictable stopping subroutine

This is the part that accommodates arbitrary, rapidly changing controller states. In a finite test interval let r∈[0,1] be a threshold fixed at its start. For the mathematical no-stop path set

    D_t = δ_t(Z_t) − J_t(r−1/2).

Conditional on the path, E D_t=J_t(ρ_t−r), |D_t|≤4, Var(D_t)≤2J_t and E D_t²≤6J_t. Indeed P_t^ρ/Q_t=1+(ρ−1/2)δ_t≤2. These expectations also hold conditional on all preceding audit samples. Do not confuse D_t with a physical read.

Start with potential F_1=η>0. Use 0<λ≤1/8. Before seeing the next audit assign stopping probability mass

    w_t = min(1−sum_{j<t} w_j, J_t F_t);
    F_{t+1} = F_t (1+λ D_t)     if continuing.

Implement the mass rule with one independent uniform variable on [0,1] and disjoint consecutive intervals of these lengths. Let W=Σ w_t≤1. If the mass is not exhausted, the remaining probability continues to the following stage. This is a causal rule: each weight is fixed using only past samples and the predetermined schedule. To evaluate it one can draw the full no-stop path even though a real stop truncates observations. For any fixed path of controller states, expectations over audits satisfy

    E Σ w_t(ρ_t−r) ≥ −η/λ.                                  (1)

Indeed the left side equals E Σ (w_t/J_t)D_t, taking zero at J_t=0. Before the last possible truncation this telescopes as (F_{t+1}−F_t)/λ. The last truncated term keeps a convex combination of two nonnegative potentials, and after exhaustion the remaining weights vanish. This also holds conditionally on the observer's information at interval start. No reward prediction or stationary private state has been assumed.

Here is a uniform power bound. Choose 0<γ<1/8 and λ=γ/384. Reserve a main interval with total information H=Σ_main J_t, followed by a tail of total information between 1 and 5 (possible by divergence and J_t≤4). For any η>0 take H sufficiently large depending only on η and γ. On any controller path for which

    Σ_main J_t ρ_t / H ≥ r+2γ,

one has Pr(W=1 | path)≥1/2. To see this, the main sum of D has mean ≥2γH and variance ≤2H. It is at least γH except with probability ≤2/(γ²H). The downward shift in tail means is at most 5; the maximal inequality for independent centered sums bounds the chance of any tail partial sum reducing the cumulative score below γH/2 by at most 10/(γH/2−5)^2 on this main event. Finally, Σ_{main+tail} D_t²≤48(H+5) except with probability ≤1/8 by Markov. The joint success probability is ≥1/2 for large H. Since log(1+u)≥u−u² when |u|≤1/2, throughout the tail

    log(F_t/η) ≥ λγH/2 − λ²·48(H+5) ≥ λγH/4

for H≥5 on this event. Take H so η exp(λγH/4)≥1. The tail alone then exhausts all remaining mass. The argument controls arbitrarily uneven J_t, including long zero intervals.

## 5. Divergent audits recover the full lower bound

Suppose there are infinitely many deficient prefixes m with B_m/m≤R−Δ. Take K such prefixes m_1,...,m_K arbitrarily far out, each after the previous main and tail intervals. Divergence ensures that all intervals in Section 4 can be completed before the next chosen deficient prefix. At each epoch k draw one uniform candidate among the m_k s old tasks, and keep exactly that same question throughout its main and tail intervals. These draws are independent of everything else and can be fixed in advance. Between selected epochs use any fixed questions and ignore all additional audits. A last forced stop after all intervals makes the procedure bounded. Random schedules here are a proof device: the controller must meet the cap for every deterministic schedule and every deterministic realization of any independent observer coins.

**The old task remains a lawful reader.** Given the memory label at m_k and the future raw suffix, average the subsequent local response tables over their future private randomness and the main-interval weights J_t/H. Updates before the terminal request never see the audit or candidate. Since the full retained state is counted and the menu is stationary, this is a single legitimate randomized local reader for each old group. For late labels this reader is common to all worlds, and for early labels only the actual world is needed. The same construction works if later memory grows much larger, since a fixed continuation supplies no additional information about which old input led to the label.

**Counting.** Use the iid input law of Theorem B: uniform for the transitive case, dual fractional packing for a fixed nonsymmetric law. The suffix is independent of the prefix. At each selected epoch and for each θ define v_{θ,k} as the upper α-quantile of the old tasks' expected future weighted losses just constructed. Condition on the raw suffix when applying Theorem B's count; it holds for **all** possible current labels, regardless of their selection bias. With α sufficiently small in terms of Δ, the rounded-up vector belongs to the corresponding V set at rate R except with exponentially small probability. The early trajectories across worlds are coupled through the same initial timing decision, which precedes θ. This coupling is used only to place the different coordinates in one joint vector; it is not data available to the observer.

**Why every world is tested at the same epoch weights.** Fix θ for the next argument. Restrict the observer to revealing its independently precommitted candidate for each epoch only at the start of that epoch. The observer may know the entire raw stream through the bounded horizon. Let V_k be the optimal conditional stopping value just before the kth candidate is revealed, in the finite game permitting stops in these epochs and a forced terminal stop. It is defined by backward maximization of current conditional expected loss versus continuation. On the no-stop observation process, 0≤V_k≤1 and E[V_{k+1}|past]≤V_k. This is the elementary finite-horizon Snell envelope at epoch boundaries. In particular E V_1≤e_θ by the assumed guarantee, since the observer could pre-sample the schedule and merely refrain from using future candidates. Further,

    Σ_k E(V_{k+1}−V_k)² ≤ 3,
    K^{-1} Σ_k E|V_{k+1}−V_k| ≤ sqrt(3/K).

The first estimate is the telescoped difference of expected squares plus 2Σ E[V_k(V_k−V_{k+1})]≤2, using conditional nonnegative drift and V_k≤1. The second uses Cauchy–Schwarz.

At the start of k, if V_k>1−γ skip the subroutine and set W_k=0. Otherwise set r=V_k+γ. Run Section 4's rule on the selected question and continue optimally if no stop occurs. On the event v_{θ,k}>V_k+4γ at least an α fraction of candidates have conditional mean weighted loss above V_k+4γ given the hidden checkpoint and suffix. Future updates are independent of the previous audit history given this checkpoint and suffix. For each such candidate, because losses are in [0,1], the realized path's weighted loss is at least r+2γ with probability at least γ. The uniform power bound then gives

    E W_k ≥ (αγ/2) Pr(v_{θ,k}>V_k+4γ).                        (2)

This does **not** assert that high expected losses are realized on every trajectory.

By optimality and (1),

    E V_k ≥ E[Σ w_t ρ_t + (1−W_k)V_{k+1}]
           ≥ E V_{k+1} + γ E W_k − E|V_{k+1}−V_k| − η/λ.

In the first line the continuation simply uses the usual next-epoch policy on the observed history, ignoring the auxiliary mass-draw coin. Such a policy is admissible even if the event of no earlier stop might permit a better one. Combining with (2),

    K^{-1} Σ_k E v_{θ,k}
      ≤ e_θ + 4γ + [2/(αγ²)] [1/K + sqrt(3/K) + η/λ].          (3)

The epoch weights in (3) are uniform for **every** θ. For a fixed small γ choose η so that the last term from η/λ is arbitrarily small, and then take K large, with sufficiently long but still finite intervals. The counting exceptions vanish as the first deficient prefix moves out. Let the rounding mesh and γ go to zero. The common convex condition of Theorem B follows by closure, contradicting any proposed smaller limiting rate. In the fixed-law nonsymmetric case use the strict cell gap and the same scalar bound. Exposure-safe constructions are automatically safe for this weaker monitoring channel, since every selected task in an initial profile branch is already pointwise safe. This completes the claim.

## 6. Boundaries and an independently evaluable witness

The terminal question must remain eligible arbitrarily long. If each old group gets only its own single decision deadline and the next group's envelope is independently refreshed, a delayed audit of an expired candidate can be useless despite ΣJ_t=∞. For instance, at each epoch encode a fresh 15-bit word with the masked [15,11,3] Hamming projection from ONLINE.md, selecting a fresh uniform mask independently at each epoch. Give a local decoder the mask as **external same-epoch** randomness if this is the chosen test convention, or charge all 15 mask bits. Any stop decided before that epoch's audit has bit-error 1/16 for a predetermined coordinate, since only previous masks have leaked. Reusing an old candidate is exactly what this countermodel removes; this illustration concerns observability of risk, not a separate low-memory theorem.

For correlated audit samples, even repeated candidates need not suffice: one hidden coin determining all nominally repeated reports generally violates the conditional-independence assumption. A proxy unrelated to conditional risk is not covered by J_t calculated for some other signal. Likewise, seeing only the physical pilot, rather than an independent risk-dependent audit generated before the physical read, does not satisfy this model automatically.

For a reproducible finite witness use the all-zero Hamming stream in ONLINE.md. Ask the same 15 prescribed candidate positions in order. At each of the first 14 positions continue for 512 repeated copies, receiving independent Bernoulli(.25+.5ρ) audits; stop on the following copy if the number of ones is at least 162. Otherwise continue to the next position. Always stop at position 15 if reached. Only one real terminal read occurs. Good and bad risks are .01 and .255. With false-positive probability α₀ and miss probability β₀, the bad-coordinate selection probability is

    [(1−β₀) Σ_{j=0}^{13}(1−α₀)^j + (1−α₀)^14]/16.

The 15th candidate may also be audited 512 times before the forced stop; this does not change the formula. The test is fixed before observing any samples. See **audit_replay.py** for exact finite calculations. These are not physical sensor results or kernel-checked proofs.

Classical background: [Snell (1952)](https://www.jstor.org/stable/1990670) for martingale stopping methods; [Kakutani (1948)](https://doi.org/10.2307/1969123) for infinite-product measures and the Hellinger criterion; [Ben-Eliezer et al.](https://arxiv.org/abs/2003.14265) for robust streaming in settings where adversaries can change future inputs. The present observer instead fixes the entire input and all candidate questions and adapts only the stopping decision. A product-measure dichotomy alone would not control the controller's nonstationary, hidden sequence of risks. No claim of priority or unrestricted universality is made.
