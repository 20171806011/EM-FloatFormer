# An aggregate score cannot decide whether to buy one bit or one read

[EM-FloatFormer Q19](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) asks where an extra resource is worth most. An aggregate validation score answers only for its validation task mix. Worse, even knowing the separately optimized ceiling on **every** task does not say whether one pre-query cache can serve those tasks together. The following finite example reverses the resource recommendation while holding all those numbers fixed.

## 1. Three distinct future questions

An old recording exposes two independent fair bits U,V, not accessible again. Before knowing which one of three queries will be asked, choose a single resource upgrade:

- **Memory:** store one arbitrary bit of U,V, before the query. There is no later measurement. The decoder can depend on the query.
- **Read:** store nothing; after the query, choose one of three available pilot indices. Pilot j measures target T_j through an independent BSC with error 1/4. The knob is exactly one read, not one read per task.

Upgrade choice is made from calibration before generating the deployment recording; it cannot itself act as an old-state side channel. With neither resource, all three targets are fair and accuracy is 1/2. The old encoder and the decoder are not given the target label noises. In device A, targets (T1,T2,T3) are generated as follows, with three **independent** bit flips of probability 1/8:

    A: (U xor E1, U xor E2, V xor E3).
    B: (U xor E1, V xor E2, V xor E3).

Thus even two tasks sharing a latent bit are not duplicates: they disagree with probability 7/32. All eight target patterns have positive mass. Reading the asked target gives exact optimum 3/4 for every task and both devices. Reading a different target in the same group gives only 41/64: the three independent flips from T_i through its latent bit, T_j, and the pilot compound. Reading the other group gives 1/2. A one-read policy is free to select any of the three pilots after the question.

### The one-bit upper bound

For any deterministic one-bit code, let S be either of its two cells in the four-point old source space. Put A_U=sum over S of (−1)^U and A_V=sum over S of (−1)^V. Because the sums across the full old space vanish, the posterior-majority gain over 1/2 is |A_U|/4 for U and |A_V|/4 for V. Pick signs aligning those two sums. Across the four old points the signed sum of the two coordinate values is a permutation of (2,0,0,−2). No subset has sum above 2. Consequently the two latent gains are nonnegative and sum to at most 1/2. Storing U or V achieves the two extremes. Independent label noise scales latent gains by 1−2/8=3/4. Randomizing between deterministic encoders cannot improve a linear weighted objective; shared randomness can attain their convex combinations.

Write g for the total weight of the tasks attached to U in a deployment mix. Then the exact optimal one-bit memory accuracy is

    1/2 + (3/8) max(g,1−g).

This assumes the **same** encoder is used for every possible query, not that each question can choose its own extra cached bit.

### Identical validation, opposite deployment choice

| Score | Device A | Device B |
|---|---:|---:|
| No upgrade, any query | 1/2 | 1/2 |
| Upgrade memory, uniformly weighted validation | 3/4 | 3/4 |
| Upgrade read, uniformly weighted validation | 3/4 | 3/4 |
| Memory ceiling when each query can train its own encoder | 7/8 on all three | 7/8 on all three |
| Read ceiling on each query | 3/4 on all three | 3/4 on all three |
| Optimal memory, deployment weights (2/5,2/5,1/5) | **4/5** | 29/40 |
| Optimal read, same deployment weights | 3/4 | **3/4** |

Even with the deployment weights known to the chooser, the displayed calibration data above the deployment rows cannot justify the correct decision. Same per-query ceilings mean only that different one-bit encoders can each solve their chosen question, not that they can do so from the same cache.

**Exact price of this certificate.** If a platform may retune its chosen implementation to the true device but the selector sees only the common summary, the best selector randomizes: choose memory with probability 2/3. Its worst-device regret is exactly 1/60 of accuracy. In fact if p is the memory probability, regret is (1−p)/20 in A and p/40 in B, so no other p improves the maximum.

If the **encoder itself** must also be device-blind, the exact minimax regret is 1/30. Every code's latent gain pair is dominated by a convex mixture of storing U or V; this upper bound on its performance holds even if the decoder could learn the device. In units of 1/40, the regrets of (cache U, cache V, read) are (0,9,2) in A and (4,1,0) in B. For probabilities (u,v,r), a weighted average with weights (2/3,1/3) of these two world regrets equals (4+15v)/3 in these units; hence the greater regret is at least 1/30. Cache U for one third of trials and read for two thirds attains equality. The cache decoder can remain device-blind: predict T1 and T2 from U and make a fixed guess for T3. In B, the T2 guess is then chance, as required by the bound. These are expected utility regrets relative to the device-specific ideal; coin probabilities are fixed before each deployment recording.

## 2. Which task-wise certificate is enough?

**Two frozen resource policies.** Use the difference vector Δ with Δ_t=read accuracy minus memory accuracy for task t, including both resources' actual deployment constraints. For a task distribution π, the decision is the sign of π·Δ. For a known allowed set Π of task distributions, read is uniformly no worse iff inf over Π of π·Δ≥0; memory is uniformly no worse iff its supremum is ≤0. For arbitrary mixtures this is the coordinatewise dominance test. If some tasks favor each option, one of them necessarily loses on an allowed deployment. With a=max_t(−Δ_t)_+ and b=max_t(Δ_t)_+, and arbitrary mixtures, the exact minimax regret of unknown task weights for a resource lottery is ab/(a+b) when a,b>0: select memory with probability a/(a+b) so the two worst pure-task regrets agree. If either side is zero, use the dominating option.

If a compact certificate is restricted to **linear aggregates** and must support arbitrary later weights, fewer than K independent scores on K tasks cannot work uniformly. A linear map of rank below K has a nonzero kernel h, giving identical summaries on Δ=δh and Δ=−δh; a pure query on a nonzero coordinate reverses the choice. The lower bound also applies to deterministic adaptive linear measurements with fewer than K rows: run the all-zero transcript to select their rows, and use a kernel vector orthogonal to those rows. These gain vectors are realizable, not just algebraic. With one fair latent U, set the memory target crossover to 1/4+Δ_t/2 and its task-named pilot crossover to 1/4−Δ_t/2, then the performance difference is exactly Δ_t. Restrict |Δ_t|≤1/8 so a different task's noisy pilot is uniformly worse than the direct one (its reliability factor is the product of three factors, each at most 5/8, whereas the direct factor is at least 3/8). This is a no-go for aggregate linear reporting, not a lower bound on every possible nonlinear description. If the future weights are known at calibration time, their one specific weighted comparison suffices for two frozen policies.

**Resource pipelines that may be retuned before deployment.** For resource R, let S_R be the vectors of taskwise scores jointly achievable by its allowed policies. The optimized value at π is its support function sup over s∈S_R of π·s. The canonical sufficient statistic for these values is the closed convex downward closure of the joint score region, not the componentwise upper envelope. Assuming a compact region (automatic for finite deterministic policies and their lotteries), this statistic is exact: for s in the downward closure, all nonnegative linear inequalities from the support function hold. If s is outside, separation gives a distinguishing linear inequality, and its coefficient vector must be nonnegative because the downward closure is unbounded in every negative coordinate. Normalize it to a task distribution. Thus equality of all optimized weighted values is precisely equality of these downward convex closures. Comparing two resources may require less than recovering the entire closures (only the sign of the support difference for the relevant weights); reporting standalone bests is not enough. The three-task example's two cache closures are different even though all their pure-coordinate support values and their uniform-weight support value agree.

## 3. What this changes in a benchmark

1. **Freeze the representation before revealing the task.** Load an unfamiliar recording, retain the one allowed shared cache, and draw its question after encoding. For after-query sensing permit one read at the same time it is allowed at deployment. Do not let the “one extra bit” retrain its encoder separately per task in the primary score.
2. **Report paired task-wise gains, not only aggregate accuracy.** Evaluate both resource upgrades separately on paired held-out recording/task instances with the same base budget. For frozen pipelines publish Δ_t and its uncertainty. If retuning is allowed, train candidate shared encoders under several predeclared weight mixes, freeze them, and report the resulting joint profiles or support at the deployment mixes. Independent single-task ceilings are useful only as an additional control.
3. **Use an explicit decision rule.** State the allowed task-mix set Π in advance. With n_t independent held-out recording units per task, the paired correctness difference is in [−1,1]; Hoeffding and a union bound give simultaneous half-width sqrt(2 log(2K/α)/n_t) at confidence 1−α. A sign is certified only if the corresponding extremal weighted sum of the confidence box is strictly on one side of zero. Correlated windows in one recording are not independent units. Use held-out grouped recording units, or another justified dependence analysis. Even with exact scores a truly mixed tradeoff has no universally better upgrade: say which future tasks change the answer.

This measures accuracy per added bit/read under the stated protocol, not latency, radio power or hardware energy. Those require separate recorded costs.

## 4. Validation and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true ResourceCertificate.lean | cmp - lean-axioms.txt

Lean 4.19 checked nine declarations including the exact shared one-bit latent bound, the matched uniform values, individual ceilings, opposite deployment inequality, and both sharp regret certificates. The convex separation and concentration arguments are written, not end-to-end formalized. The independent rational verifier checks all sixteen one-bit encoders, each four possible binary decoders on each task, all three read actions, and the exact two-world regret games. No hardware or recorded data is used.
