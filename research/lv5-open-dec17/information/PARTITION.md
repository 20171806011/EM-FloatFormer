# Learning a hidden failure partition before sealing: a Θ(q log q) calibration law

**Result.** There are $q^2$ tracks. An unknown balanced partition divides them into $q$ groups of $q$. Every future possible failure contains exactly one track per group. If the encoder learns the partition before sealing, it needs only $q$ bits and $q-1$ surviving-bit reads. If the true partition is revealed only at query time, even all surviving values do not remove the need for $\Theta(q\log q)$ memory when there has been no sufficient calibration. A common exact controller can learn enough to use the $q$-bit code with high probability after $O(q\log q)$ **complete failure samples**. Before $a q\ln q$ such samples for any fixed $a<1$, with probability tending to one even an adaptive policy still needs $\Omega_a(q\log q)$ seal width. It may freely preview one track per independent replica before deciding what to buy. This is a **minimax zero-error** theorem, not a neural or physical experiment.

## 1. Causal and resource protocol

Let $q\ge2$ be any integer and let $\Pi$ be an unknown fixed partition into $q$ unlabeled groups of size $q$. A true transversal is a set with exactly one element per true group. Each calibration replica independently draws one uniformly chosen element from each group. Before sealing, an agent may take arbitrarily many cheap previews of **one binary membership indicator per replica**, at a track it chooses. It may instead reveal that replica in full, or upgrade it after a cheap preview. Count each full reveal as one paid sample. The assumption is at most one distinct cheap coordinate on a replica until a full opening, including if requests are issued under different names or interleaved. Joint two-coordinate tests or pooled cross-group queries are not in this menu. The unknown partition is common to all replicas.

The calibration policy finishes before observing the arbitrary binary archive $x\in\{0,1\}^{q^2}$. It may choose its seal width based on calibration. The future asks one cell and supplies an adversarially selected true transversal $F$ of unavailable tracks. Every fixed payload, $\Pi$, $F$ and target must have zero error, not just a high-probability correctness under random evaluation. Only calibration cost and the event of using the compact mode are probabilistic.

**Late metadata is an explicit external signal.** At the query, both competing policies receive the true partition as well as $F$; this is not a retained copy of their own calibration. For the compact decoder just the target's actual group plus its canonical group index would suffice. No player can consult a free history of its own calibration, changed weights, coin tape, or intermediate files after the seal: every such internally retained value counts in seal width. This comparison isolates what knowing the same information **before** the irreversible archive changes. If no external partition description is available, a different no-go result in Section 5 prevents the $q$-bit claim.

Upper compact mode costs $q-1$ actual surviving-bit reads. For the lower bound one may grant the decoder **all** surviving bits. This can only help. A high fallback can store the whole archive and requires no live reads, or with all surviving reads it can use the usual universal zero-error code for every $q$-element erasure, of order $q\log q$ bits. We do not assert its matching upper under $q-1$ side reads. The low code is the storage outcome of interest.

## 2. Controller after learning; why calibration follows the support, not frequencies

List groups in a canonical order by their smallest track index. If the writer knows $\Pi$, store one parity bit per group. With actual failed set $F$ a true transversal, recover the lost target by XORing its parity with the $q-1$ actual surviving bits of its group. The reader gets the applicable group/order from the late external signal. The code works on every payload and does not use calibration bits at readout. At least $q$ bits are necessary even if the writer knows $\Pi$: for one fixed transversal and fixed surviving data, its $q$ erased bits can vary arbitrarily.

Each cheap preview by itself gives Bernoulli probability $1/q$ on its chosen track in every world. Adaptively taking such previews on fresh independent replicas conveys no partition information. After a replica is upgraded, its preceding preview value is already part of the revealed set. More precisely, for a finite calibration path and a fixed private action tape, the posterior **support** consists exactly of the balanced partitions for which all fully revealed sets are transversals. Along such a path, a cheap unupgraded indicator gives its prescribed value with positive probability in any candidate. An upgraded fully read set in any compatible partition has uniform probability $q^{-q}$ before a preview; if conditional on a known indicator, its conditional probability is $q^{-q}/(1/q)$ or $q^{-q}/(1-1/q)$ whenever the indicator agrees. These factors are independent of the candidate partition. Across interleaved independent replicas, a policy choice depends only on the already observed values and coins, so it introduces no extra candidate constraints. This also shows that a uniform prior would remain uniform over compatible partitions, although the theorem does **not** require a prior.

A practical rule in the model is answerable by finite search: find all balanced partitions consistent with the complete observations. If there is exactly one, certify before sealing and use $q$ parity bits. If there are multiple, use an independent universally correct fallback. This is **not** a claim that unique partition identification is necessary for every possible compact code; the lower bound tests compact recovery even when a different representation is allowed.

## 3. Paid-sample upper bound

Draw $m$ unconditional full replicas. Consider the true partition and a fixed distinct candidate partition. Their overlap matrix $A_{ij}$ counts tracks in true group $i$ and candidate group $j$; it has row and column sums $q$. Put $P_{ij}=A_{ij}/q$. Given the true groups, the candidate group labels of one random true transversal are independent draws from the rows of $P$. The sample is also a candidate transversal iff every candidate label appears once. Its probability is $\operatorname{per}(P)$.

We show that this probability drops exponentially in a natural disagreement distance. Put
\[
 D=q^2-\max_\sigma\sum_i A_{i,\sigma(i)},
\]
the number of misassigned tracks after best relabelling. If $M_j=\max_i P_{ij}$, the chance column $j$ is empty is $e_j=\prod_i(1-P_{ij})$. If $M_j\ge1/2$, the product over other rows is at least $1-\sum_{i\ne i_*}P_{ij}=M_j$, so $e_j\ge(1-M_j)/2$. If $M_j\le1/2$, the chord bound $\ln(1-p)\ge-2(\ln2)p$ for $0\le p\le1/2$ gives $e_j\ge1/4$. Thus always $e_j\ge(1-M_j)/4$. For columns with $M_j>1/2$, their unique maximizing rows must be distinct, since a row sums to 1. Extend those matches to a permutation of all groups. Unmatched/weak columns cost at most 1 and have $1-M_j\ge1/2$; hence
\[
 \frac Dq \le \sum_{\rm strong}(1-M_j)+\#\{\text{weak columns}\}
 \le2\sum_j(1-M_j),\qquad \sum_j e_j\ge D/(8q).
\]

For completeness the negative-dependence step can be shown directly. One row's one-hot indicator vector is negatively associated: for increasing functions of disjoint indicator subfamilies, subtract the functions' values at the all-zero subvector. These nonnegative differences cannot both be positive since the one active coordinate cannot be in both subfamilies. Their covariance is nonpositive. The union of independent negatively associated families is negatively associated: condition on one family and use the inequality for the other, then apply the first inequality to the resulting conditional expectations, which remain increasing in disjoint coordinates. This iterates over independent rows. Occupancy of each column is an increasing function of a disjoint set of row indicators (one per row). So multiplying the increasing nonnegative occupancy indicators and using negative association iteratively bounds the probability all columns are occupied by the product of their probabilities. Therefore
\[
 \operatorname{per}(P)\le\prod_j(1-e_j)\le e^{-D/(8q)}.
\]
The argument permits different distributions in each row. It is a discrete occupancy proof, not an independence assertion about different columns.

For each $D>0$, the number of candidate unlabeled partitions is at most $\binom{q^2}{D}(q-1)^D\le q^{3D}$. Just choose one optimal relabelling for each candidate, mark moved tracks, and label their destinations. Equal-sized partitions cannot differ in only one track. Thus for $m=\lceil32q\ln q\rceil$ the chance any wrong partition fits the observations is at most
\[
 \sum_{D\ge2} q^{3D}\,e^{-m D/(8q)}
 \le \sum_{D\ge2}q^{-D}=\frac{1}{q(q-1)}.
\]
This bound is uniform in the unknown true partition. Independence of replicas is used here. The algorithm needs no independence between different candidate compatibility events. Sample count is not computational complexity: checking all partitions has up to $(q^2)!/((q!)^q q!)$ candidates and may be infeasible in a large system. Once certified, computing the group parities uses $O(q^2)$ XOR operations; reading a known group and repairing a target uses $q-1$ charged live reads and at most $O(q)$ parity operations after group lookup. Discovering groups computationally efficiently is not established.

## 4. Lower bound for adaptive screening and arbitrary exact memories

### 4.1 Compatibility creates an unobserved smaller complete-support problem

Fix a calibration transcript of positive probability and any compatible partition. Let $U$ be tracks that have appeared in **no fully revealed sample**, and let $h$ be the number of its groups that contain a track from $U$. The agent may have cheaply previewed arbitrary individual members of $U$ on other replicas; by Section 2 these impose no new support restrictions. Choose a true future transversal with one unobserved track from each of those $h$ groups; call its $q-h$ observed elements $E$. Any permutation of $U$ fixing everything else gives another compatible partition, since the already fully revealed sets contain none of $U$. For every $h$-subset $S\subset U$, some such permutation sends the chosen unobserved members to $S$; thus $E\cup S$ is possible in some still-compatible world.

Consider two archives differing on at most $h$ positions in $U$ while agreeing everywhere else. Choose the same $E\cup S$ covering those differences, one target on which they differ, and one compatible partition for which $E\cup S$ is a true transversal. At query time, both archives see **that identical late partition**, target and full surviving values. They cannot share a sealed label. This use of the late signal is crucial: the adversarial pair can be compared within one compatible world even though a different pair may use another. Hence the required width on this transcript is at least
\[
 \left\lceil\log_2\left(\sum_{j=0}^{\lfloor h/2\rfloor}\binom{|U|}{j}\right)\right\rceil .
 \tag{1}
\]
This is the clique of archives obtained by perturbing at most $\lfloor h/2\rfloor$ previously unobserved bits of a fixed archive. The encoder may use an arbitrarily nonlinear representation. With zero error, private coins do not bypass (1): there are finitely many worlds, archives, targets and future sets; fix policy/encoder/decoder tapes outside the corresponding finite union of probability-zero failure events. For any fixed such policy tape, a finite calibration leaf possible under one compatible partition has positive probability under each. Equivalently, use this argument almost surely for each tape; it does not require the decoder to share a free tape or choose worst-case payload after a realized random trial. Calibration strategies under discussion stop before sealing almost surely in every world.

### 4.2 A cheap-adapted full sample changes at most one group

At the instant an agent selects a replica for full opening, its posterior under the actual fixed partition is the product of independent uniform choices in each group except possibly the one containing the cheap-previewed track. In that group the sample is uniform conditioned on either inclusion or exclusion of that track. This is true even if the agent previously explored many other replicas before choosing this one. Formal reasoning: for fixed policy coins, the likelihood of the entire observed history factors across independent replicas; all dependence on an unopened replica involves only its own queried coordinate and answer. Posterior parameters of the *agent* may be uncertain, but this coupling is a probability construction at the fixed true partition. It does not give the policy its group index. When nothing in that replica was previewed, no modification is needed.

Sample an independent passive true transversal at each full step. To produce the corresponding active full observation, keep all group choices except possibly the one conditioned by the preview; in that group keep the passive value if admissible, else resample uniformly among admissible values. This yields exactly the conditional law and changes at most one selected track. The passive choices can be drawn independently of the prior coupled history at each step, because they are generated afresh rather than reused as the cheap draw. One can pad a stopped policy with extra no-preview opens to a fixed step count when proving a worst-budget bound; the actual recorded seen set can only be smaller. Thus after at most $m$ full reveals, compared with $m$ passive replicates, active screening can add at most $m$ tracks to the observed union, regardless of its adaptivity. It can also lose some, which only increases uncertainty in the lower-bound direction.

### 4.3 Quantitative bound before \(q\ln q\)

In each true group, the $m$ passive draws are independent uniform samples on $q$ tracks. Let the expected unvisited count be
\[
 \mu=q(1-1/q)^m .
\]
The variance of the unvisited count is at most $\mu$: indicators of two different still-unvisited tracks have negative covariance because $(1-2/q)^m\le(1-1/q)^{2m}$. Chebyshev bounds the probability a group has fewer than $\mu/2$ untouched tracks by $4/\mu$. Markov then shows, with probability at least $1-4/\sqrt\mu$ (vacuous when negative), that at least $g=q(1-\mu^{-1/2})$ groups have $\mu/2$ or more passive-unvisited tracks. Rounding the lower count downward is harmless.

On this event, screen coupling gives
\[
 |U|\ge g\mu/2-m,\qquad
 h\ge g-2m/\mu ,
\]
with trivial clipping at zero if needed. The second inequality holds because an active policy would have to newly visit at least $\mu/2$ tracks to erase a whole good group's uncertainty, and can add at most $m$ new observed tracks total. These inequalities only use an upper bound on paid whole samples, irrespective of how many cheap attempts preceded them.

For $m\le a q\ln q$ with fixed $a<1$, $\mu\ge (1-o(1))q^{1-a}$; hence $h=(1-o(1))q$, $|U|=\Omega(q^{2-a})$ and the event has probability $1-o(1)$ uniformly in the true partition and the adaptive choice policy. Substitute in (1):
\[
 B \ \ge\ \left(\frac{1-a}{2}-o(1)\right)q\log_2 q
 \quad\text{with probability }1-o(1).
\]
Use $\binom{|U|}{\lfloor h/2\rfloor}\ge(|U|/\lfloor h/2\rfloor)^{\lfloor h/2\rfloor}$. This is a **seal-width** lower bound even for a controller that does not try to identify the partition. For an expected-budget variant, truncating any exact policy after $a q\ln q$ opens to universally safe high storage preserves correctness; if the original expected full cost were $o(q\ln q)$, Markov makes that truncation negligible. More directly, a low-mode probability $\eta>0$ implies a probability at least $\eta-o(1)$ of exceeding the hard cutoff, so the expected cost is $\Omega(q\ln q)$ for any $\eta$ bounded away from zero. The proof matches the order, not the exact identification threshold constant. It is valid together with the low-mode $q-1$-probe upper, since the lower itself grants unrestricted final reads.

## 5. Boundary if late external metadata is removed

Even if the **writer** knows the true partition before sealing, $q$ exact bits are impossible in a separate protocol where the reader is not told the partition and gets no separate calibration memory. The proof makes explicit why a learnt architecture cannot be counted as a free seed.

Any two balanced partitions have a common transversal: put their groups on the left and right of a bipartite multigraph, with a track as an edge between the groups containing it. This graph is $q$-regular on both sides. Every subset of left vertices sends $q$ times its size edges to right neighbours of degree at most $q$, so Hall gives a perfect matching, corresponding to a common transversal $F$.

Now suppose a world-blind reader could exactly decode every target with $q$-bit labels, even with all survivors. For any one known writer partition, fix any permissible $F$ and any surviving values. The $2^q$ erased configurations need distinct labels; with precisely $2^q$ labels, they use every label once. In particular both encoder choices for any two partitions exhaust all labels for every common survivor value on their common $F$. On that $F$ the same decoder, with no world metadata, assigns the same erased bits to a label and surviving values. Thus both encoders must have identical label fibres as sets of full archives. This holds for every pair of partitions; the encoder effectively becomes a universal one for every $q$-subset (each such set is a transversal of some partition). The binary Hamming clique above requires more than $q$ bits for every $q\ge2$. For example, $q=2$ needs 3; for $q=3$ the clique size is $1+9=10>8$, and for $q\ge4$ the volume dominates $2^q$ by the binomial lower bound. This proves only the strict obstruction at the $q$-bit boundary, not an optimal width for the no-disclosure variant. The main theorem's disclosure condition is therefore a genuine resource premise.

## 6. Independent finite checks and reproducibility

The fixed test plan is **PARTITION_PREDICTIONS.md**. Replay:

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 partition_audit.py > replay.json
cmp partition_audit.json replay.json
lean -t 0 Partition.lean
~~~

* All 3 balanced partitions for $q=2$ and all 280 for $q=3$ are generated directly. For $q=2$ the oracle exactly verifies $1-2^{1-m}$ for $1\le m\le6$. For $q=3$ it counts exact complete-history outcomes through $m=4$: one to three observations never suffice for uniqueness in this model; at four it occurs with probability $8/2187$. These small values are computed, not extrapolated to the theorem. Three disjoint complete observations covering all nine tracks leave 36 partitions; the separate nine-transversal Latin-table fixture is unique. In this small model 39,060 distinct pairs of candidate partitions all have a common transversal, with smallest common count 6.
* Across all 55 integer $3\times3$ overlap matrices with row/column sums 3, the checker independently compares the permanent with direct row-choice enumeration and verifies the empty-bin upper bounds. This finite check is not the proof of the all-size negative-association inequality. Eighteen exact screened conditional laws (567 coupling atoms) match their direct marginals and modify at most one true group. In an explicit $q=4$ case with one full sample, the unseen relabelling test constructs all 495 extensions containing four chosen unseen tracks. The Hamming clique bound is 79 labels, hence at least 7 bits there, stronger than the known-partition $q=4$ bits.
* The $q=3$ known-partition live-read code passes 41,472 exhaustive target recoveries with exactly two actual surviving reads, and includes the externally supplied late partition. The occupancy panel records all 24 fixed seeded runs, including both sample sizes for each tested $q$. For example at $q=128$ and 434 paid full samples, actively forcing one previously unseen track per sample still leaves 430–469 unseen tracks on the four seeds, and respective certified transcript-width lower bounds 220–226 bits. This is one named screening policy, not optimisation over active policies or evidence of a physical trace. The deterministic coupling and proof, not those empirical ranges, apply to every allowed policy.
* The Lean file checks the shared-decoder saturation implication assuming full survivor fibres and the one-group change implication for a screening update. Its kernel log has no sorryAx. It does not formalise occupancy probabilities, asymptotic bounds, Hall's theorem or the entire zero-error state-space argument. None of the checks use an RF measurement, an existing training holdout, or a model.

## 7. Position relative to prior theory

The one-hot negative association argument is the standard balls-and-bins tool; see [Dubhashi and Ranjan](https://www.brics.dk/RS/96/25/index.html). The observation graph is a planted balanced colouring problem, but its edge samples arise as dependent cliques from hyperedge transversals, not from the independent-edge models in, for example, [Robust Algorithms for Recovering Planted r-Colorable Graphs](https://proceedings.mlr.press/v291/louis25a.html). The sphere argument is classical [Hamming](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x). The contribution here is their combination into a single **calibration-to-retention** lower/upper bound with active one-bit screening, plus the explicit late-side regime in which learned structure actually reduces counted memory. There is no general priority claim about planted partitions or sample complexity.

A physical validation would need genuine repeated sessions with a common hidden group structure, new observations revealing which tracks lost access, and an independently justified timing/cost for the late group signal. A simulated assumption of a known partition at readout is not an experimentally measured ability to infer it.

