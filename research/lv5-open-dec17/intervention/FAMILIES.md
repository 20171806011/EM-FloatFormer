# Learning a representation from the observed history: arbitrary finite alphabets

Companion to **ONLINE.md** and **AUDIT.md**. This note removes the transitive-alphabet restriction from the multiple-world exposed-stop formula, treats a noisy or destructive initial experiment, and compares it to an exact hidden-stop formula. A two-sign example separates a fixed local response channel from a single program that **changes** its channel with the empirical type. No unknown physical law is estimated by looking at the synthetic responses.

## 1. Scope

* A fixed unknown world θ belongs to finite Θ. Symbols x_g lie in a finite alphabet A and arrive once, with arbitrary unknown terminal length m. Each group has s possible questions. The raw stream and a candidate question at every potential stopping time are fixed independently of the controller's private randomness. There is only one **actual** terminal query, including one choice of old group. It can target any prior group.
* A finite initial experiment occurs before the stream. Its entire discrete transcript c, called the context, is known to the encoder; it may give incomplete evidence about θ and may disable or change later measurement options. Its law π_θ(c) is independent of the history. One may optimize over a finite collection of initial experiment trees and their lotteries: include the identity of the realized tree in c. To compare hard budgets restrict to legal arms/leaves first; there is no borrowing of bits across a rare outcome. No continued private observations of θ occur during the stream. Conditional on c, the stream updates have the same law in all θ with π_θ(c)>0.
* At stop the possible local terminal decision procedures for c have a compact convex set U_c of risk tables. Each u specifies r_{cθ}(x,i;u) in [0,1] for every symbol x, task i and supported world θ. Tables are fixed before a terminal measurement; they include all possible contingent responses and randomization. They may describe a finite adaptive decision tree of fresh experiments changing a local sensor. All non-label terminal observations depend only on c,θ, the requested symbol/task and terminal actions, with a common menu over time. Any assignment of these local readers by the label and group is allowed. For a finite list of deterministic trees the convex hull suffices. In these results only retained bits are optimized; there is no implicit complexity guarantee for general table synthesis.
* Every persistent carrier is charged, including the O(1) context tag. The state is sufficient to continue on a given future raw suffix with fresh randomness. The controller sees no candidate questions, auditing signals or stopping decisions before the actual request. The observer knows the world and input. A hidden stop sees no controller data; full exposure includes c and the present state. The weaker noisy observer sees only the samples defined in AUDIT.md, with ρ_t conditional on the actual c and state. The budget e_θ is a bound on expected loss for **every** fixed input, query schedule, world and admissible bounded stopping rule, not a conditional-on-c bound.
* Rates are asymptotic hard bits/group. For a specified initial experiment drop leaves with zero probability everywhere. The formulas first apply to fixed π. To choose an initial experiment or a randomized tree, take the infimum over these choices outside the formulas. The controller must use the same design at all prefixes. Exact arbitrary real-valued randomization is an information-theoretic convention. A finite computable library with rational approximations may instead be used when strict slack is available.

## 2. Hidden stop: channel-optimization formula

Write X for one random symbol with distribution P on A. For every context choose a channel W_c from symbols to local readers U. Impose the **pointwise** constraints

    Σ_c π_θ(c) E_{u∼W_c(·|x)} r_{cθ}(x,i;u) ≤ e_θ       for all x,i,θ.        (H)

A zero-probability symbol under P is still subject to (H). Then

    R_hidden = sup_P inf_{(W_c) satisfying (H)} max_c I_P(X;U_c).               (1)

An empty feasible set has infinite cost. The maximum over contexts is a **hard** rate. It is not generally legal to move the infimum outside the supremum.

**Converse.** Use iid P as a test input and stop deterministically at m. At fixed c let U_g be the response table selected by the label M and index g, before seeing the question. Define W_c by averaging the conditional laws of U_g when x_g=x over g and the other iid symbols. This construction is defined by *forcing* x_g=x even when P(x)=0. Pointwise correctness gives (H) simultaneously. Conditional on c the input is still iid. By independence, data processing, and convexity of mutual information in its channel,

    B_m ≥ I(X^m;M|c) ≥ Σ_g I(X_g;U_g|c) ≥ m I_P(X;U_c).

This holds for every supported c with the same length budget. Arbitrary nonlinear state updates and nonuniform group-specific choices are covered.

**Finiteness of representation.** If U_c is compact, one can use bounded finite output support independently of P. For example, sample the reader under a uniform input prior, and attach its posterior vector z over A. The support can be reduced by preserving the means of z_x, of z_x r_{cθ}(x,i;u) for every x,i,θ, and of the continuous scalar (Σ_x P(x) z_x) H((P(x) z_x)_x / Σ_x P(x) z_x), defined as zero at zero mass. The last quantity, after multiplying by |A|, is the contribution to conditional entropy under P. Finite-dimensional convex combination (Carathéodory) gives a uniform bound on the required number of outputs. If the same reader appears twice it may be kept as two tags or merged by data processing. This is only an existence argument.

**Realization with no rounding risk.** For each length-b microblock compute its empirical type P, and use a corresponding family of feasible channels near the inner optimum in (1). This is one nonanticipating selection rule specified for all types before data are observed. Let k_x be the count of symbol x. For each positive row, round the numbers k_x W_c(u|x) to integer counts adding to k_x, with each count either the floor or ceiling of its target and its **expectation equal to its target**. Such a lottery exists: after subtracting integer floors the fractional vector is in [0,1]^L with integer sum. A point with two fractional entries can be split along their difference until one reaches 0 or 1; iterate to get a mixture of binary vectors. A single fractional entry is impossible. Call the realized conditional type V. It costs O(log b) bits to store the type and table counts for fixed alphabets and support bound. There is no separate charge for a private coin discarded after writing these counts.

For each P,V choose a finite set of reproduction words u^b covering all words in the type class of P with exactly this joint type. For any such source word, a uniform reproduction word of type P V hits the joint type with probability

    ∏_x [ k_x! / ∏_u k_{xu}! ] / [ b! / ∏_u (Σ_x k_{xu})! ]
    = 2^{−b I_P(X;U_V)+O(log b)}.

Averaging or greedy covering gives index length b I_P(X;U_V)+O(log b). The joint type differs from P W_c by O(1/b) in total variation, hence the entropy terms change by O(log b/b), uniformly including rare symbols. The elementary continuity estimate follows by coupling two finite-alphabet symbols differing with probability δ and bounding each conditional entropy by H₂(δ)+δ log₂(alphabet size).

To remove within-type position bias, uniformly permute the b input positions before deterministic covering; invert the permutation at decode. For any fixed input and index with symbol x, conditional on the permuted word the index is uniform among its x-positions. Its reader distribution is therefore exactly V(·|x), and averaging the rounding lottery gives exactly W_c(·|x). The table and the permutation are independent conditional on the type and context. One uniform permutation per block length may be reused across all blocks of that length; only a single predetermined query is answered. The permutation is retained explicitly. With b growing as in Theorem A the sum of permutation lengths is O(b² log b), negligible relative to m. Retain the unfinished block raw, using the known symbol to draw a feasible single-letter response at the actual stop. This also covers menus where even a known symbol does not allow a perfect response. The input type is independent of context for a fixed stream. Thus (H) holds at every permitted hidden stop, including endpoints at which there is no slack. Completed block lengths are known from the schedule; use a deterministic padded length or an O(log b) size prefix. This proves (1), without imposing an oracle for the eventual stopping time.

If there is one supported context the minimization does separate into the familiar compound channel-capacity expression under the standard convex minimax hypotheses. What matters in (1) is that the **same P** is used for all contexts, but the worst context can change with P.

## 3. Exposed stop: simultaneous fractional-cover profiles

For a vector v on Θ_c={θ:π_θ(c)>0}, let H_c(v) be the hypergraph on A containing every nonempty C for which a *single* u∈U_c satisfies all the losses r_{cθ}(x,i;u)≤v_θ for x∈C, all i, all θ∈Θ_c. Write τ* for fractional covering number, infinite if a symbol is not covered. For each realized context truncate at rate R first:

    D_c(R) = {v∈[0,1]^{Θ_c}: log₂ τ*(H_c(v)) ≤ R}.

The full-exposure minimum rate is the least R admitting

    z_c ∈ conv D_c(R) for each c,
    Σ_c π_θ(c) z_{cθ} ≤ e_θ  for every θ.                                  (2)

The same formula holds for AUDIT.md's conditionally independent mixture audits when ΣJ_t diverges. The converse applies even to the liminf. Transitivity is not needed. When a group acts transitively on the alphabet preserving the safe cells, τ*(H)=|A|/max |C| by uniform dual weights and averaging translates, recovering Theorem B. For one fixed law without an initial lottery this recovers the single fractional covering threshold.

**Sufficiency.** After observing c choose an initial profile from a finite mixture for z_c, retaining its index. Use the product-box cover of Section B2 of ONLINE.md with H_c(v); a normalized fractional cover covers each symbol with probability at least 1/τ*. Each coordinate in a chosen box has a single reader satisfying all its requirements simultaneously. This works at every stopping time and every observer transcript without further slack. The unfinished raw block uses any cell containing the requested symbol. Mixing these conditional guarantees after truncating each hard rate yields (2).

**A potential trap.** A lower bound that tests one source distribution per arm and then averages the arm costs is insufficient. A controller can change its local profile after detecting a new source type, as Section 4 illustrates. The following proof forces common feasibility while allowing such adaptation. All stress input laws, test intervals and candidate schedules are fixed independently of all initial experiments and private coins.

**Necessity.** We give the argument for the weak audit of AUDIT.md. A full observer can simulate a Bernoulli(ρ_t) audit after continuing, using only the visible state, context, known experiment laws, input and world; this has J_t=4 and is an admissible special case. It therefore suffices to treat the noisy case.

Assume infinitely many prefixes with B_m/m≤R−Δ for some Δ>0. It suffices to take R≤log₂|A|, since any hypergraph covering the alphabet has τ*≤|A|; if no profile covers the alphabet at all, the argument can instead use any finite R larger than the proposed rate. All families D_c(R) are closed upper sets: there are finitely many possible hypergraphs and each individual cell feasibility condition is closed by compactness.

For **every** hypergraph H on A with τ*(H)>2^R, include one input law P_H in a fixed list. If H covers A, use its normalized optimal dual fractional packing, so P_H(C)≤1/τ*(H)<2^{−R} for all C∈H. If H omits a symbol, use a point mass on that symbol. The list length L is finite, possibly large; it does not depend on the arm, actual input, state, risk profile or observations. A list with no forbidden H would make the condition trivial.

Use K cycles of L successive test epochs. In each epoch with list entry H, at a deficient prefix select a **new** block of m' iid P_H symbols comprising at least 1−ζ of that prefix of length m. Choose ζ small enough that B_m/m'≤R−Δ/2. Previous test intervals and earlier blocks are negligible by taking the next deficient length sufficiently large. For instance, choose m' equal to m minus the entire length used previously and fill precisely these new positions with P_H. Follow each deficient prefix by the finite main and tail audit windows of Section 4 of AUDIT.md with a fixed filler input. They end before the next new block. Such a deterministic choice of lengths exists even for arbitrarily sparse deficient prefixes. All blocks are independent. In the epoch repeat one pre-drawn uniform question among this new block's m' s old tasks. A questioner may know the entire raw sequence, but its future candidate draws are revealed to its own stopping rule only at their epochs. These randomizations can all be sampled at the start; the policy has to work for every deterministic realization.

For each candidate epoch and c, construct the vector v_c of upper α-quantiles of future expected task losses, as in Section 5 of AUDIT.md, using just the new block. These expected losses are obtained by mixing future local tables conditional on the current complete label, c and fixed future raw suffix. The same reader is legal in all worlds supporting c; neither the candidate nor the audit feeds back into updates. For any target vector w such that H_c(w)=H, the event v_c≤w implies that all but βm' of the new symbols are in cells of H for the respective readers, where β=|Θ|sα. Count all labels, and all exceptional groups. Conditional on the suffix and preceding raw blocks, the probability that this happens is at most

    2^{B_m + m'H₂(β) − (1−β)m'R} ≤ 2^{−m'Δ/4}

provided H₂(β)+βR<Δ/4 and β<1/2. If H omits a symbol the probability is zero. No conditioning on the actual chosen label is needed. Use a fixed finite upward grid for w and union bound over grid vectors and supported contexts. This controls the epoch for its own preassigned H only; the next step is what prevents evasion by changing profile across epochs.

For each true θ take the stopping-value process V_{θ,k} at epoch boundaries exactly as in AUDIT.md. It knows the raw sequence and θ but does not require a direct view of c. The index k now ranges over all KL test epochs. If every loss cap is respected, E V_{θ,k}≤e_θ for each k, and the same estimates give

    Σ_k E |V_{θ,k+1}−V_{θ,k}| ≤ sqrt(3KL),
    (KL)^{-1} Σ_k Pr(v_{cθ,k}>V_{θ,k}+4γ)
      ≤ [2/(αγ²)] [1/(KL)+sqrt(3/(KL))+η/λ].

In this line c is the actual random context under θ. For a **fixed** supported c each expectation or probability conditional on c is bounded by its unconditional bound divided by the fixed positive π_θ(c). The conditional processes need not themselves be supermartingales. This distinction avoids a conditioning error. For each c we couple all supported θ by drawing the identical raw stream, no-stop controller path conditional on c and pre-sampled candidates, with separate audit samples for each world. Conditional on c, the path has the correct marginal in every supported θ. The value processes in this coupling are still the original θ-observer functions, not oracles for the other coordinates.

Select a uniform cycle from the K cycles. For fixed c and θ, expected total variation **within** this cycle is bounded by sqrt(3L/K)/π_θ(c). Hence, with probability approaching one, all its boundary values differ from the first by at most γ. The chance any of its L epochs violates the second display is at most L times that display's right side divided by π_θ(c). For fixed γ,α and finite list choose η sufficiently small, then K sufficiently large, and move the first deficient length arbitrarily far out. Take finite unions over supported θ and contexts. Except for an arbitrarily small probability, in each such coupled cycle **one** vector

    w_{cθ} = upward_grid(min(1, V_{θ,first}+5γ))

dominates v_{cθ,k} throughout that cycle. If H_c(w_c) were forbidden, the epoch specifically assigned that hypergraph would contradict the count. Therefore w_c∈D_c(R) on the good event. This is the simultaneous-source step: the actual labels and their response channels may vary without restriction between epochs.

The average of w_c, up to a vanishing exceptional mass, lies in conv D_c(R). For every θ, averaging the first-epoch values conditional on c with weights π_θ(c) recovers the ordinary expectation at that common cycle boundary, no larger than e_θ. Thus Σ_c π_θ(c) E w_{cθ}≤e_θ+5γ+mesh, with negligible exceptional losses. Compactness and a sequence of choices with γ and the grid mesh tending to zero give (2). If some D_c is empty, the same good-event argument already gives a contradiction. Since only finitely many different covering thresholds occur, a strict liminf deficit allows a choice of R separated from the boundary. This completes the proof.

## 4. A concrete failure of exchanging the type supremum and the channel choice

There is one world, binary input, and a hidden fair context telling the encoder which sign can be revealed. In context 1, a fresh terminal sensor reveals a true 1 with probability 3/4 and otherwise outputs blank; a true 0 always gives blank. Context 2 reverses the signs. Replacing a response on a reveal by the revealed truth never hurts. A local reader can therefore be reduced to its hypothetical binary answer on blank. If that hypothetical answer is randomized, sampling it conditionally and applying data processing cannot increase the mutual information. This is an effective binary channel, not a free extra bit.

Let a be the probability of a wrong fallback on input 0 in context 1 and b that on input 1 in context 2. At tolerance e=.05, the other two wrong fallback probabilities may be taken to be .4−4b and .4−4a respectively, with a,b∈[0,.1]. Indeed (H) gives these as upper bounds, and for these parameters increasing either crossover lowers mutual information. With H the binary entropy define

    I_p(r,t) = H((1−p)r+p(1−t)) − (1−p)H(r) − p H(t),
    F(p,a,b) = I_p(a,.4−4b).

The two context rates are F(p,a,b) and F(1−p,b,a), where p is the empirical fraction of ones, **not** the BSC parameter of the main note.

For a fixed fallback channel in each context, independent of empirical type, a valid lower bound is

    inf_{a,b} max{ sup_p F(p,a,b), sup_p F(1−p,b,a) }
      = min_r sup_p F(p,r,r) > .40292.

The objective is convex in (a,b) and symmetric under exchange, so averaging a design with its reflection suffices. For the strict inequality use p=.42 and the supporting tangent of the convex function r↦F(.42,r,r) at r=.0044. The smaller endpoint of this affine tangent on [0,.1] exceeds .40292. This is a lower bound on type-independent effective kernels, not on an arbitrary fixed program that can adapt its representation to its input.

**Exact hidden rate.** In (1) the order is instead sup_p min_{a,b} max{F(p,a,b),F(1−p,b,a)}. This equals

    min_r F(.5,r,r) = .393780… bits per input.

At p=.5 symmetrization proves the lower bound. Let r be the minimizer, with .00278<r<.00279. The derivatives along the diagonal change sign within this interval by direct evaluation and convexity. Put k=−F_p/(F_b−F_a) evaluated at (.5,r,r); .030<k<.031. When .45≤p≤.55 use a=r−k(p−.5), b=r+k(p−.5). The derivative of F along this path is zero at p=.5. The reflected objective is the same path with p replaced by 1−p.

For completeness, write t=.4−4b and y=(1−p)a+p(1−t). Along the path y'=1−t−a+(5p−1)k and y''=10k. Its second derivative is

    H''(y)(y')² + 10kH'(y) − 2kH'(a) − (1−p)k² H''(a)
                + 8kH'(t) − 16p k² H''(t).

Here .00123≤a≤.00434, .38264≤t≤.39508, .27<y<.345 and y'>.60. Since H''(z)=−1/(ln(2) z(1−z)), the negative first term is less than −2.05, and the positive terms total less than 1.36; −2kH'(a) is negative. Thus both rates are below the central value off center. For 0≤p≤.45 use (a,b)=(.0052,.002). Upper tangents in p at .418 for the first objective and at .55 for the reflected channel's own argument bound both by .392 throughout. Reflect for .55≤p≤1. These inequalities, with rational enclosures for logarithms and no grid-inference step, are checked by **families_replay.py**. This proves the equality.

Finally, any overlapping cell containing both signs forces conditional maximum loss at least 1/5 in either context (on a blank, equalize u and (1−u)/4). For a hard rate below one, the two-letter hypergraph must contain this cell in each realized context. Thus (2) gives exactly **one bit per input** under exposed stopping or divergent independent audits, compared with .393780… for the private terminal protocol. Conditional risk must be computed using the active context in the audit model.

## 5. Relationship to known ideas

Type covering and mutual-information converses are classical: see [Csiszár and Körner, A covering lemma and the error exponent in source coding](https://www.cambridge.org/core/books/abs/information-theory/covering-lemma-and-the-error-exponent-in-source-coding/43C7E08BDC5ED6DE9F31522B6C2A6B84) for the source-coding setting, and [Permuter and Weissman](https://arxiv.org/abs/0904.2311) for sensing side information. [Lovász's covering bound](https://doi.org/10.1016/0012-365X(75)90058-8) is relevant to rounding fractional covers. Our arguments isolate a delayed single-query minimax problem, context-by-context hard rates, and the stopping observer's information. They do not establish priority, nor do they cover law learning through repeated public terminal answers, arbitrary dynamics across input groups or unknown unbounded experiment costs.
