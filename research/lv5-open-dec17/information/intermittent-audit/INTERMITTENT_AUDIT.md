# R34: Paid intermittent audits of a drifting evidence rule

## Model and contract

Discrete time t=1,…,T is public and free to read, but the audit score is **not**. A controller may purchase at most one trusted labelled capture per tick (every capture has the same cost). There is no unlabelled leakage signal: the law of all unaudited observations, conditional on seen audit data and audit choices, is the same under all regimes; for the construction they may be omitted. The controller begins with the old evidence rule validated. In the no-change regime its potential audit scores are independent Bernoulli(1/2). Under a change at unknown integer τ, scores before τ have that same law and scores from τ onward are independent Bernoulli(1/2+λ), 0<λ≤1/4, known for design. The only ways to learn which regime applies are to pay for audits and use their scores. Choices may depend on preceding scores, time, and private coins, but not the current potential score before paying. Potential scores on skipped ticks are never observed.

A one-time alarm requests stopping use of the old memory-saving policy and entering conservative mode for **future** captures. It does not recover erased past data, nor does the model assert safe operation between the change and alarm. The audit budget B is a hard cap on every realization, not the permanent archive width nor an expectation. Let α bound P0(alarm≤T). For each admissible τ with τ+d−1≤T require
`P_τ(τ ≤ alarm ≤ τ+d−1) ≥ 1−β`.
An early false alarm counts against this requirement. This is a worst change-time, high-probability delay requirement, not an expected delay, nor a conditional-on-last-alarm convention. Results below attain α≤1/8 and β≤1/4; the sharp separation concerns constant α and β.

A nonadaptive calendar may preselect randomized times independent of all scores and true τ, and can still stop on its data-dependent alarm. If it computes which future captures to skip, delay, or request based on prior scores other than such terminal stopping, it is an adaptive controller.

## Necessary budget and latency

Use W=floor(T/d) disjoint length-d windows I_j and alternative τ_j=start(I_j). Write A_j for the event the (first) alarm lies in I_j, a_j=P0(A_j), b_j=P_τj(A_j), and N_j for the number of paid audits in I_j. The A_j are disjoint, sum a_j≤α, and each b_j≥1−β. Retain the transcript through the end of I_j, pad after stopping with no further requests, and include private randomness independently initialized. Before the window the distributions coincide. In the window the conditional actions have the same algorithmic law given each history. A paid score contributes the one-score KL; a skipped tick contributes zero. Thus (natural logs)
`D(P0^j || P_τj^j)=d0 E0 N_j`, `D(P_τj^j || P0^j)=d1 E_τj N_j`,
where d0=D(Bern(1/2)||Bern(1/2+λ)) and d1 is the reverse. KL equalities are for the full controller record; data processing handles any reduced record. Directly bounding by χ² gives d0≤(16/3)λ²≤6λ² and d1≤4λ².

**Budget, even adaptive.** If α≤1/4 and β≤1/4, each binary alarm event separates probabilities by ≥1/2. Pinsker gives a reverse KL of ≥1/2 per window. Hence B≥sum_j E0 N_j≥W/(12λ²).

**Clock time, even adaptive.** For some a_j≤α/W. In forward direction binary KL is at least (1−β) log(1/a_j)−log 2. Since E_τj N_j≤d, necessarily
`4 λ² d ≥ (1−β) log(W/α)−log 2`.
The single-monitor per-tick capacity matters; one cannot buy arbitrarily many independent captures at an instant in this model.

**Nonadaptive budget.** Reveal the precommitted calendar, independently seeded if desired, and all its padded potential score results through window end, including those that would have been skipped only because of the earlier terminal alarm. A calendar specifies at most B offers (truncate at B even the schedule not reached in practice). Its padded transcript dominates actual alarm output. Its forward KL for alternative j is d1 times the expected calendar count M_j in I_j, where calendar law is the same for all alternatives. Sum forward binary bounds over all W alternatives and use Jensen on sum a_j≤α:
`4 λ² B ≥ W[(1−β) log(W/α)−log 2]`.
Full support lets one use the usual continuity convention if an alarm event a_j=0 (then b_j=0 too). Thus the clock constraint's log cost must be paid in **every** window for precommitted schedules, not just because the schedule was deterministic or periodic.

## An adaptive controller meeting both constant-risk orders

Choose an integer K≥2 full blocks of length m and take T=Km (a trailing incomplete block can be dropped). Set a=log 16, A=log(16K), and
`m=ceil(max{A,32 log 16}/λ²)`.
In each block reset S=0; audit consecutive ticks from block start while active and accumulate the true one-score log likelihood ratio of the changed against old score law. If S≥A alarm; if S≤−a, abandon that block and buy no more captures until the next block. Stop block sampling at its end if neither boundary was crossed. Stop and alarm when the total audit budget cap B is reached (conservative fallback); use
`B=ceil(16 K (a+1)/(2λ²))`
or any larger budget. If B>T, the horizon itself trivially bounds the used budget by T. Boundary/cap ties alarm; an alarm consumes no extra audit.

Under null, exp(S) is a mean-one martingale on each complete block's potential independent scores, so upper crossing probability is ≤exp(−A). Union over K blocks costs ≤1/16. With no global cap, a block stops after a bounded N, and S_N≥−a−4λ≥−a−1 (one bounded increment overshoot). Since E0 S_N=−d0 E0 N, via the sum over i of expected increments times the predictable event N≥i, and d0≥2λ² by Pinsker, E0 N≤(a+1)/(2λ²). This also bounds expected total if terminal alarms stop the system early. Markov for the uncapped audit total shows a cap alarm adds ≤1/16 to the no-change error. Hence α≤1/8, on top of the hard pathwise cap B.

Under change take the first full block beginning at or after τ (possibly the block beginning exactly at τ). Any admissible τ≤T−2m+1 has such a full block ending by τ+2m−1. Any alarm from τ before that block is already timely. Alarms strictly before τ have probability ≤1/8 by the null-prefix identity. In the full block exp(−S) is a mean-one changed-world martingale, so ever crossing −a costs ≤1/16. Even if the physical block would end early, analyse its independent phantom future scores: their mean sum at m is m d1≥2mλ², each increment lies in [−4λ,4λ], and A≤mλ². Hoeffding gives
`P_1(S_m<A)≤exp(−mλ²/32)≤1/16`.
Other early cap alarms after τ are already valid. Conditional on the past, the potential full block uses a fresh independent scores sequence, so union of the prechange false alarm, lower-boundary and timeout events proves the required success ≥3/4 at delay d=2m.

At these horizons, as K grows the adaptive resource point is d=Θ(λ⁻² log(1+K)), B=Θ(K/λ²); the lower window count W=floor(T/d) is floor(K/2). For the same delay and constant errors, every randomized precommitted calendar costs Ω(Kλ⁻² log(1+K)); matching order is achieved simply by auditing every tick and applying the block high-threshold test without early abandonment, so B=T=Θ(Kλ⁻² log(1+K)). This is a factor Θ(log(1+K)) fewer paid captures through evidence-dependent within-block continuation, not a faster clock. The statement does not optimize B's dependence on a vanishing α or β. A known effect size and independent trusted fresh labels are part of the model; repeated samples with common noise, optional unavailable labels, changing reversibly, or uncharged observation side channels need new analysis.

## Replay boundary

The proof is analytic. `python3 audit.py` independently enumerates a small rational score regime (λ=1/4 in a short horizon), verifies likelihood accounting, costs, mode-independent unseen-score paths and both test thresholds produce the expected tiny examples. Its short toy thresholds are for path-semantics checks, not the displayed theorem's risk guarantees. No physical sampling, training, RF, host, or spend.
