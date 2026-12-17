# Choosing the next pilot doubles an approximate phase answer’s reliability exponent

There is a sharp distinction between one obstruction and several. With **only one minimal group that has no common acceptable answer**, a receiver cannot improve the fixed-horizon error exponent by choosing pilots adaptively. But two context-specific triples can give a strict advantage. On a six-phase circle, a fully supported two-pilot model gives exact worst-state exponents **0.0719205 nonadaptively** and **0.1438410 adaptively** (nats/read), with identical numbers of reads. Asking for exact phase instead of an approximate answer gives exponent zero in both systems.

This extends the [incompatible-group exponent for iid fixed measurements](https://github.com/20171806011/EM-FloatFormer/blob/01c1e1699df2dc606221f58fd928c0ba1c2f46bd/research/dec09_type_conflict_exponent/README.md). These are toy models and do not assert a measured gain on a particular receiver.

## 1. Model and upper bound on adaptive reliability

The horizon q is a fixed read budget, not a stopping time. The hidden new hypothesis y lies in a finite set Y. At read t, the controller selects a pilot a_t from a finite alphabet; given y and the chosen pilot, the finite-alphabet report is a fresh draw from P_y^a. This means conditional independence of fresh read noise given the past, the chosen action, and the state. The pilot can depend on previous reports and private coins but not on the true y. The old cache is fixed and arbitrary. As in the previous model, a final answer label must work for all old states compatible with the rule, and B_y is the set of labels which are acceptable for y at every old input x. A conflict F has intersection of B_y over y∈F empty. All pilot laws below are strictly positive on the finite report alphabet, so tilted log-likelihood increments are bounded. We assume independent old and new domains, finitely many old inputs, and a fixed finite answer table.

For a fixed pilot a and conflict F, define its entropy radius

    R(a,F) = min_Q max_{y∈F} D_KL(Q || P_y^a).

Take all minima over the finite-alphabet probability simplex, with natural logarithms. The adaptive error exponent cannot exceed

    min_{conflict F} max_a R(a,F).

**Proof by controlled change of measure.** Fix F and for each a choose a minimizing report law Q_a; write C_F=max_a R(a,F). Run the same controller under a reference law that draws the next report from Q_a whenever it chooses a. Preserve the policy's random tapes, which can be sampled at time zero. For each y∈F define L_y as the sum of log(Q_{a_t}(Z_t)/P_y^{a_t}(Z_t)) over t=1…q under that law. Its conditional expected increment is D_KL(Q_{a_t}||P_y^{a_t})≤C_F. Subtract these conditional expectations to obtain a martingale with bounded increments: positive Q_a support is finite, and all P_y^a are positive. If K is a common absolute bound on the martingale increments, the variance after q reads is at most qK² by orthogonality. Chebyshev and a union bound give reference probability at least 1−|F|K²q^(−1/3) that **all** L_y≤q C_F+q^(2/3). On any such path one final label is chosen, hence some y∈F and old x must reject it. On this good set, for events of transcripts including all tapes, the physical probability under each selected y dominates the reference probability times exp(−q C_F−q^(2/3)). If some Q_a has zeros, use the density only on the reference-supported transcripts; the physical measure can also put extra mass elsewhere. Summing the physical failure probabilities over |F||X| inputs gives at least this exponential factor times the good-event probability. Dividing by |F||X| gives the worst-state lower bound on failure, independent of the policy. If the controller is explicitly given the exact old phase, the same converse can be applied at a fixed old phase to its particular conflict; that is how it will be used below.

**No gain with one minimal conflict.** When there is exactly one inclusion-minimal conflict F, repeat any pilot maximizing R(a,F). The fixed-pilot type theorem gives achievable exponent R(a,F) and matches the adaptive upper bound. Mixing pilots cannot beat the best repeated pilot, even if chosen adaptively. In particular, a model with precisely three hypotheses whose only obstruction is the triple itself cannot show an active gain. This is not an assertion that all models containing a triple have no gain.

## 2. Six phases, two pilots, one read budget

The old phase x is stored exactly; the new phase is y∈Z/6. We want a center within one tick of x+y. The bridge can send six possible centers and the receiver translates by x. In each parity group, the distinguished hypothesis is y=0 for group 0 and y=1 for group 1. The other two states of each group are at circular distance 2 and share a valid answer, but the whole triple has no common answer.

There are just two pilots a=0,1. Each read gives two binary symbols (G,H), drawn independently of each other conditional on y and a:

- G is the true parity b=y mod 2 through a BSC with crossover η=1/16. This group cue has **the same law under either pilot**.
- If a=b, H is the binary indicator of being the distinguished state through a BSC with crossover p=1/4.
- If a≠b, H is a fair coin. It carries no further information about the true phase.

Every one of the four report symbols has positive probability in each state/pilot. Let

    ρ=2 sqrt(p(1−p))=sqrt(3)/2,     C=−log ρ≈0.143841036226;
    σ=2 sqrt(η(1−η))=sqrt(15)/8,   γ=−log σ≈0.725416441129.

A binary majority test on m matched samples (ties arbitrary or fair) has per-state error at most ρ^m, by the likelihood-ratio/geometric-mean bound. The group cue majority similarly has error at most σ^m on m reads.

### Nonadaptive optimum: C/2, including arbitrary mixtures

Take any deterministic preselected schedule, with m_b uses of pilot b. For a fixed old x and within parity group b, there are two transcript laws: the representative's law, and the common law of the two nonrepresentatives. They differ only in the m_b matched H samples. Any answer fails for at least one state in that group. Thus the sum of the three state risks is at least the overlap of the two laws, namely 2τ_(m_b), where τ_m is the exact symmetric BSC(p) testing error with ties fair. This follows by integrating the smaller likelihood weight at each possible transcript. Each nonadaptive schedule has min(m_0,m_1)≤q/2. The central binomial term gives

    τ_m ≥ sqrt(p/(1−p)) ρ^m / [2(m+1)].

For even m use half the tie term, for odd m use the first strict-majority error term; the relevant binomial coefficient is maximal and at least 2^m/(m+1). For randomized preselected schedules the same lower bound on the uniform average of the six risks holds conditional on each schedule, so mixing schedules also cannot improve the exponent. Conversely, use a balanced schedule, estimate b from all G, and test the distinguished state with the H samples for estimated b. On correct group and correct test, answer y=b if distinguished, and y=b+3 otherwise; both nonrepresentatives then lie within one tick. Risk is at most σ^q+ρ^floor(q/2), proving the nonadaptive exponent C/2. No restriction to schedules that use a single pilot is imposed.

### Adaptive optimum: C, using the same q reports

At each read t choose a_t by the majority of G_1,…,G_(t−1), with an arbitrary choice for an empty history and fair ties if desired. Estimate the final parity with all q cues and use the same distinguished-vs-other decision and answer as above. For the finite-q implementation in the checker, **all** ties are fair; the exponent bound does not require this.

Given any fixed true group, Pr(wrong pilot at t)≤σ^(t−1). Let L_q be the last wrong pilot time (zero for none), M_q the number of wrong pilots. Then M_q≤L_q and

    Pr(M_q≥k) ≤ Pr(L_q≥k) ≤ sum_{t=k}^q σ^(t−1) ≤ σ^(k−1)/(1−σ),   k≥1.

No independence of wrong choices is needed. Put R=1/ρ. With Rσ<1, tail summation gives a bound uniform in q:

    E[R^M_q] = 1 + (R−1) sum_{k≥1} R^(k−1) Pr(M_q≥k)
             ≤ 1 + (R−1)/[(1−σ)(1−Rσ)] = K₀.

Conditional on the entire G sequence and pilot tie coins, matched H samples are still the same independent BSC(p) draws, since the policy depends only on the cues and each report is a conditional product. On the event that the final group estimate is right, at most ρ^(q−M_q) conditional failure probability remains. The overall risk is ≤σ^q+K₀ρ^q, proving exponent at least C. It is at most C by the controlled converse at any fixed old phase: select either conflicting parity triple, use the same G under the reference law as that group and let H be fair. For the matched pilot the KL from that reference is C for all three states, and for the unmatched pilot it is zero. That proves the adaptive optimum exactly at the exponent level.

**Why this is an approximate-answer effect.** The nonrepresentatives 2 and 4 have identical joint report laws under both pilots (as do 3 and 5). Consequently every controlled transcript, including the chosen pilots, is identically distributed within each such pair under any adaptive policy. For an exact answer one of a pair must have failure at least 1/2, so both exact-classification exponents are zero. Approximate radius-one answers can serve both nonrepresentatives simultaneously and need not resolve their identity.

## 3. Validation and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true ActivePilot.lean | cmp - lean-axioms.txt

Lean 4.19 checked ten statements, including the late-error witness/count and nonadaptive allocation lemmas, the complete positivity and mass of the finite pilot law, two incompatible triples, success of the two terminal answers, exact indistinguishability pairs, and the squared-affinity ordering. The adaptive concentration argument, finite risk and probability tail/moment calculations are written proofs, not an end-to-end Lean theorem. Exact rational Python evaluated 17,768 terminal cue-history summaries and separately enumerated each true state's complete paths through q=4. It verifies realized last-wrong/count tail inequalities and compares the two **specified** finite-q policies, not the optimal finite-q risks over all policies. For example, the active policy's exact evaluator is about 0.073413 at q=8, and the balanced preselected policy's worst-state risk is about 0.156407. The exact asymptotic optima above, not these particular policy risks, are what is minimized over the whole respective strategy classes.
