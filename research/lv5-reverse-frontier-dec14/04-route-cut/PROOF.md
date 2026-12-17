# What to keep before a delayed question

**Written model reduction, exact frontier and limits.** The binary noisy design in [PREREG.md](PREREG.md) was frozen before its synthetic scores. Its extension to a selectable, asymmetric experiment menu, below, is supplementary mathematics. It does not change the registration.

## 1. Interface: a router and two independent payloads

Use signs ±1 here (binary 0 means +1). The old hard decisions H and P are independent fair signs. H is the scout for a route R ∈ {+1,−1} and P the noisy observation of the old payload X. Assume:

* The old task obeys E[X | H,P] = g_x P with g_x ≥ 0. Given H, the route process and potential auxiliary outcomes for any fixed admissible plan are independent of (P,X). The plan actually selected from an old label can of course depend on P. A more general conditional mean for X is not assumed.
* At acquisition a data port a ∈ {+1,−1} is selected. On a=R the output is a fresh fair payload Z through an independent symmetric binary channel of reliability g_z ∈ [0,1]. Otherwise the output is an independent fair cover sign, not −Z. Z and its channel noise are fresh and independent of the route, old pair and pilots. Only the selected binary output V reaches the controller.
* Before selecting a, one can use a **fixed common menu** of route-only experiments under the same hard resource limits in every branch. A plan π specifies an experiment (possibly none) and the action after every receipt. It cannot observe X, P or a hidden truth; the choice of plan can depend on the charged old label. The menu contains all allowed plan choices at this budget; take a finite menu, or one with attained maxima. Its read, timing and computation limits are per path. Any internal memory of this module is separate, explicitly bounded and not used to preserve P. A one-shot binary pilot needs no persistent module state between receipts beyond the registers specified below.
* The old encoder may be arbitrary, mapping (H,P) to at most K names. Until the pilot receipt only this name survives. At that receipt an overwrite computes two bits (predicted X, selected a); after V the final register contains two bits (predicted X, predicted Z). For no pilot, compute the first overwrite at the port decision. No question, source seed or raw sample survives as side memory. The query arrives only then: X with probability q, Z otherwise, independent of everything else. The objective is mean binary error, not worst simultaneous correctness. A public age and phase clock are allowed; data-dependent timing is not.
* Independent controller coins are allowed. Fixing all coins gives a deterministic encoder/controller with the same hard caps. The average risk of a mixture cannot beat the best deterministic member. The result does not allow common coins correlated with the source, nor a budget enforced only in expectation.

For each feasible route plan define (u,v) = (E[R a | H=+], E[R a | H=−]) under **that same** plan. Values on both conditions are defined even if a given code will call the plan only on one side. Compute the following three support values of the prior-independent menu and retain the associated witnesses:

    b0 = max_π (u+v)/2,      b+ = max_π u,      b− = max_π v,
    b1 = (b+ + b−)/2,       Δ = b1 − b0 ≥ 0.

There is no assumption of a symmetric menu; the optima may require three different plans. Binary per-route means alone, without their available **joint pairs**, do not determine b0.

## 2. The exact all-controller frontier

Let A = q g_x / 2, B = (1−q) g_z / 4, C = B Δ. For K=1,2,3,4 or more the optimal error is

    R*(K) = 1/2 − B (1+b0) − F_K(A,C),

    F_1 = 0
    F_2 = max(A,C)
    F_3 = max(A,C) + min(A,C)/2
    F_K = A+C                              (K ≥ 4).

A and C are **prices of useful distinctions**, not bit counts. K=3 is a three-valued register, not an integer-width saving from K=4. For error target e and a named hard read budget, take the first K with R*(K) ≤ e; the required binary width is ceil(log₂ K). If no K works, the old record is insufficient even without compression. With multiple allowed hard read budgets, compute each menu's two numbers and take the lower boundary. No encoder is fixed in advance.

### Converse

Condition on a label, pilot transcript, selected port and any controller coins. V remains fair and independent of X and the route. The conditional mean of Z after V is

    g_z V · Pr(a=R | label, transcript, a).

Its sign never opposes V. So outputting V is Bayes optimal even with unrestricted final memory; something stricter than mean binary loss could change this. The success gain over guessing Z is g_z Pr(a=R)/2, giving the weighted term B(1+E[R a]). For X, information beyond (H,P) cannot help, and revealing the old scout H as a genie *after* the label gives an upper bound even if the policy extracts payload information by exploiting pilot/label dependence.

Use one cell for each old name j. Write a,b,c,d for the probabilities of that name on input (++,+−,−+,−−) respectively; they lie in [0,1], and each column sums to one. The letters a,b here are cell entries, not port choices. Define

    t = a+b, s = c+d, h = t−s, x = |a−b| + |c−d|.

For the old answer the genie's unnormalized payload correlation is at most x: the two possible known H rows have P differences a−b and c−d. Even if each receives its own best guess with extra independent randomization, it cannot exceed those absolute values. Revealing H for this bound matters: **P and H need not be independent after conditioning on a compressed name**. A proof simply treating the pilot as uninformative about X given the name can fail.

For the route, using a single plan on the cell yields at most

    t u + s v ≤ (t+s)b0 + h (b+−b−)/2 + |h| Δ.

If t≥s, pair s of each row and bound that portion by 2s b0; bound the remainder by (t−s)b+. Reverse when s≥t. Summing cancels the signed imbalance h. Write x̄=∑x/4, ȳ=∑|h|/4. The gain beyond B(1+b0) is at most A x̄+C ȳ. Each bar lies in [0,1]. Moreover

    |a−b| + |c−d| + |a+b−c−d| ≤ 2.

For t≥s use |a−b|≤2−t and |c−d|≤s; use the reverse when s≥t. Thus x̄+ȳ≤ K/2. If K=1 both bars vanish. For K≥2 place the first unit on the larger price and the remaining min(1,K/2−1) on the smaller. This yields exactly the claimed converse. This argument does not enumerate possible encoders or identify an optimum with a program search.

### A single bounded online controller attains it

Use a neutral witness when the selected cell leaves H equally likely; use the corresponding conditional maximizer when H is retained. Output P for X when known, otherwise choose a fixed sign. After the pilot, remember **only that old answer and the port**, then replace the port by V. This uses two post-pilot bits; no transcript or action index survives to the late question.

| Names | Old code, before seeing the pilot | Achieved additional gain |
|---:|---|---:|
| 1 | constant | 0 |
| 2 | retain P if A≥C, otherwise retain H | max(A,C) |
| 3 | retain the higher-priced sign, split only one of its two cells by the other sign | max(A,C)+min(A,C)/2 |
| 4 | retain both | A+C |

The encoder and steering rules are chosen from physical law and task weights, not a supplied policy. A full-history benchmark has access to the **same old hard inputs and feasible experiment menu**, not source truth. It reaches the four-name result. In the preregistered paired-arm comparisons the full-information decision for any already selected port is also V; the difference between restricted and unrestricted *steering* is recorded separately.

### Transfer and hard resource composition

At common g_x,g_z,q with B>0, two admitted route-only menus give identical optimized errors for all K **if and only if** their pairs (b0,Δ) agree. Sufficiency follows from the curve. Necessity follows at K=1 and K=4. The pair determines values; construction still requires witness policies. It is not a full distributional equivalence, nor a replacement for the menu when the query, loss or protocol changes. For example with q=1 there is no identification of the route terms.

For an optional finite sequence of conditionally independent route pilots, static R during the sequence, hard count n and unrestricted *within-module* finite branching, these values can be computed before coding the register. For unnormalized nonnegative masses (s,t) on R=+,−, define

    W₀(s,t) = |s−t|,
    W_{n+1}(s,t) =
      max{ W₀(s,t), max_j ∑_y W_n(s K_j(y|+), t K_j(y|−)) }.

Condition on the next outcome for the upper bound and concatenate maximizing continuation plans for attainment. The stop term is optional, not a covert timing channel: use fixed external deadlines with padding or remove the term for exactly n probes. Evaluate at the neutral and two H-conditional priors. For the static route kernels this finite recursion produces b0,b+,b−. It does not need to enumerate old encoders. The posterior may be represented by a finite tree node for finite n and alphabets; that node and any retained old label must be charged during the pilot sequence. This recurrence is **not** a claim that two physical bits implement its whole tree. Hard per-label budgets, route-only signals, a common feasible plan set, arbitrary initial selection of a program at the available budget and four accessible states at data handoff are essential. Expected pooled budgets, shared writable memory, leaked timestamps, constraints on changing program index or non-route pilot dependencies need another calculation.

### Estimating the supports is itself falsifiable

In separate calibration, pin a finite catalogue of complete plans (not different conditional optima selected after viewing held-out answers). Independently randomize H strata and measure true R by independent instrumentation. Estimate each u,v by the signed mean R a from its own matched stratum. With n independent examples **per plan and stratum**, bounded in [−1,1], the union probability of any error above d is at most 4|Π| exp(−n d²/2). If H is not controlled directly, it must be the actual pre-cut observation on the same channel law and strata must be sampled without post-outcome selection.

On that event's complement, b0 and b1 are each accurate to d. Every one of the table's candidate gains uses a convex combination of b0 and b1 times B, plus a known payload term, so the optimum risk error is ≤ B d, **not** the sum of independent errors for b0 and Δ. A controller built with the empirical witnesses and empirically best row incurs ≤ 2 B d regret. This follows also from uniform error of every fixed candidate's normalized route contribution, then two applications of the max inequality. Example: |Π|=8, d=1/40, error probability ≤0.01 needs 25,827 per plan/stratum by this crude sufficient bound. This is not a request to collect that many or a recalibration of v1; no such data have been acquired. Unknown payload errors, omitted plans and source drift are not covered.

## 3. The locked cabled instance

Here q=1/2, g_x=g_z=7/8, A=7/32 and B=7/64. H is the initial route bit through a BSC with crossover 1/16. The route flips with probability 1/8 independently on each of t transitions, so E[R|H]=r H for r=(7/8)(3/4)^t. With no pilot b0=0 and b1=r. For a binary independent pilot T with reliability f, a policy using signs s,t′ ∈ [−1,1] on positive/negative T yields

    u = ((r+f)s+(r−f)t′)/2,
    v = ((−r+f)s+(−r−f)t′)/2.

Hence b0=f, b+=b−=max(r,f), Δ=max(r−f,0). Neutral follows T; conditional steering follows the more reliable of the pilot and retained H. Set f=7/8 for FRESH, so **old routing no longer has value, but old payload still does**. PLAY, ZERO and SWAP supply no extra route information beyond the sealed register. Their optimized frontiers equal the one-read curve; the specified one-bit controls attain its K=2 point. For a fixed port the unconditional route hit rate is 1/2 at every age. DROP preserves H but not P, so it pays A extra relative to FULL.

At e=1/8, full one-read memory succeeds exactly for t≤2, three labels exactly at t=0 and two labels never. The fresh-pilot arm succeeds with two labels at all ages. This concerns the *controlled count of transition opportunities*, not how long a carrier can physically remain coherent. At t=1 the conditional X error remains 1/16 for CUT and FULL; the Z error rises from 141/1024 to 9/32. The different outcomes when dropping H or P are predicted in advance, not explained via a fit.

**Conditional robustness, not a laboratory claim.** If every allowed implementation along a common path couples the two old decisions and selected data receipt to the ideal system with discrepancy ≤1/512 per slot, with the same source, public schedule and independent coins, the chance of a first difference is at most 3/512. The same fixed policy therefore differs in risk by at most 3/512. Taking infima in both directions gives the same bound on optimized risks if the legal policies coincide. Since the age-2 clearance is 57/8192 and the age-3 miss is 213/32768, both exceed 3/512; the full cutoff survives. The empirical per-stream gate on **eight fixed arms** does not prove a uniform coupling bound for all policies, and the observed t=1,6 experiment does not test the t=2,3 transition directly. The smaller age-0 three-label clearance is just 1/1024 and is not covered by that perturbation argument.

## 4. A sharper, unregistered counterfactual for a future experiment

Keep age 1 (r=21/32) and choose a different late prior q=1/32, g_x=g_z=7/8. One pilot reports a negative sign with probability 3/4 when R is negative and never when R is positive. Compare this experiment alone against a menu containing it and its mirror, still one pilot plus one data read. For action signs s,t′ as above its conditional correlations are

    u=(201s−33t′)/256,     v=(−9s−159t′)/256.

The mirror swaps the attainable coordinates. Both menus have b0=3/4, i.e. 87.5% neutral routing accuracy. The single one has (b+,b−)=(117/128,21/32), the pair (117/128,117/128); Δ increases from 9/256 to 21/128. A=7/512, B=217/1024. Thus the optimal one-bit encoder retains **P** in the first case and **H** in the second. At error target 1/10 the single pilot fails even with all old information (28,319/262,144), whereas the pair passes with one bit (12,371/131,072). A fixed choice of either single pilot is insufficient. The one-bit controller selects its pilot type using the old bit, then chooses a data port from the receipt. This requires identical hard timing and access for both choices; no changing arms after the test.

This calculation is a post-lock analytic extension with a separate exact CPU check. It is not an additional success criterion retrofitted to v1, nor an assertion of physical performance. A future bench implementation would need its own commitment and an actual second selectable pilot type.

## Verification boundary

* [RouteMenu.lean](src/RouteMenu.lean): real-valued label-row bounds, linear support cap, genie cap, joint budget, weighted converse and singleton case; input hypotheses on conditional gain and allowed port correlations are explicit.
* [RouteCliff.lean](src/RouteCliff.lean): attaining table arithmetic, binary response support and witnesses, natural-age inequalities and exact constants.
* [RouteTransfer.lean](src/RouteTransfer.lean): two-price equivalence for the stated formula, asymmetric support caps and witnesses, separation and age robustness conditional on its scalar risk bound.
* The generative probability reduction, mapping of arbitrary randomized controllers into the algebra, actual register semantics, finite-horizon recursion, statistical concentration and coupling are written. No claim of a Lean formalization of the entire stochastic or physical experiment. Exact CPU scans cross-check the selected models, not every possible channel. No claim of external novelty.
