# When to spend a one-shot calibration: a memory law for delayed local sensing

**Scope.** Mathematical model with a disposable calibration opportunity, one terminal experiment, noisy local reads, delayed requests, and an unknown common fault. No physical measurements, model training or holdout reuse. Proofs below are analytic; the accompanying CPU checks are not a formalization of the theorems. There is no priority claim.

## 1. Information structure

There are m groups of d binary signs, n=md. The encoder initially sees an arbitrary X in {0,1}^n. A fixed unknown world θ in [d] gives the initially dead slot in every group. Independently of X, the dead slot drifts to K: it stays θ with probability h=1−q, otherwise each other slot has probability l=q/(d−1). Assume d≥2 and 0≤q≤(d−1)/d. This law is known; θ and the random realization K are not. There is no free readback of the old input.

Spending the sole calibration opportunity **early** reveals θ before sealing but prevents a late observation of K; spending it **late** reveals K after sealing and before the terminal read, but never reveals θ directly. The controller chooses one of these actions; it may ignore the outcome. This is an irreversible change to the *remaining observation menu*, not a claim that the calibration changes propagation physics. After the seal an arbitrary index (g,i) arrives. One fresh read from slot j of that group returns a distinguishable blank if j=K and X[g,j] passed through an independent binary symmetric channel of crossover p otherwise. Here 0≤p<1/2. Allowed j are i and its neighbors in a known undirected graph G on [d]; by default G is complete. No second read, old table lookup as a new experiment, feedback from other queries, or external memory is allowed. An ignored self read implements abstaining from acquisition. The performance test is one queried bit, not simultaneous success on a sequence of destructive requests.

B counts all bits crossing the seal, including action tags, random indices, weights and any retained calibration. No shared random tape is free. The late K observation uses a current working register of ceil(log2 d) bits, not pre-seal memory. The gate is used or unused as prescribed; when timing is randomized its one-bit record is charged. The terminal decoder sees its label, request, lawful calibration result and fresh local read, no other θ oracle. Algorithms/codebooks are fixed public designs, with no data-dependent state except that reported. We optimize B only. Worst error is max over X,g,i,θ of probability of error, averaging over independent drift, channel noise and the controller's private coins; nature chooses before seeing those coins. A fixed early/late design or a choice of timing T using X and private randomness before knowing θ is allowed as specified below. No timing choice can anticipate the question.

## 2. Finite deterministic sealing

### 2.1 Menu packing lemma

First take any set of n binary coordinates and any family of nonempty legal live menus J(w,i) revealed at decode, where w is a world unknown to the encoder. A single read is BSC(p). An admissible group S is a nonempty coordinate set such that J(w,i) intersects S for every i in S and every w. Write ν for the maximum number of disjoint admissible groups. With deterministic sealing and arbitrary randomized decoding, the exact minimum is

    B = n − ν

if p≤ε<1/2 and η=(ε−p)/(1/2−p)<1/max |J(w,i)|. Empty menus can also be handled by requiring the target be constant in each cell for such a world. With deterministic choice of probe the small-margin condition is unnecessary for ε<1/2. If ε<p all n bits are necessary (unless there are no tasks).

**Proof.** Inside a cell of inputs with the same label, group nonconstant columns that agree up to complement on the entire cell. For any two rows differing at target i, expose the chosen action. Under equal priors the minimum testing error is p if the probed entries differ and 1/2 if they agree. Therefore actions unable to distinguish that pair have total probability at most η. A most probable action has mass at least 1/|J|>η; as the choice distribution cannot depend on the hidden row, that single column distinguishes *every* such pair. Binary columns then coincide up to complement. Each class is admissible and contributes at most one free bit of row identity. Hence all cells have size ≤2^ν. Conversely, for disjoint optimal groups save each non-anchor bit XOR its group's anchor; save uncovered bits raw. One member from the current menu recovers the target up to the one fresh BSC error. This proves the bound without assuming linear encoding.

### 2.2 Stochastic drift and deterministic sealing

For complete G assume p≤ε, η<1/d and q in the range above. For fixed **late** timing and every θ, K is random rather than adversarial. Averaging the guarantees over uniform θ makes K uniform. If a target column is nonconstant with no same-group mate equal up to complement, conditional on K=i a pair not separated by a heaviest legal action has testing error at least p+(1/2−p)/(d−1). This alone gives the late packing lower bound only if η<1/[d(d−1)]. A stronger argument uses the actual worst θ=i: conditional on K=i the same pair occurs with weight h and at every other K the pair still costs at least p. Thus the clean pair-count formula is guaranteed whenever

    η < h/(d−1).

This restriction is on **averaged drift**; the earlier menu lemma itself uses worst revealed menu. For the entire drift range a sufficient uniform condition is η<1/[d(d−1)]. In that band, at least two nonconstant mates per free bit within each group are required and

    B_late = m ceil(d/2).

Pair adjacent slots and store their XOR; for an odd leftover save the bit raw. A live target reads itself and a dead target its mate. This scheme reaches error ≤p for all q even outside the converse band.

For fixed **early** timing and h>η, the light (non-θ) columns determine each row inside a fixed (label,θ) cell. Indeed, two rows agreeing on every light column but differing in a heavy coordinate are indistinguishable except by the heavy probe, whose error is at least p+(1/2−p)h. Thus B≥m. If l>η even the least failure-prone probe has too much risk on any differing pair, so B=md exactly. If l≤η, save θ and the m heavy bits. On light targets read directly, replacing an erasure by a fair guess, for error p+(1/2−p)l. Thus

    m ≤ B_early ≤ m + ceil(log2 d)  when q ≤ (d−1)η;
    B_early = md                      when q > (d−1)η.

In the smaller low-drift band p+(1−p)l≤ε, omit the θ tag: always probe the requested slot, returning the saved bit in its group on any erasure. This costs exactly m bits and achieves the bound. At the other endpoint l=η>0, h>l, d≤2^m, the tagged upper bound is exact. For this, consider a label shared between two worlds θ and θ'≠θ. Within θ, in any group, look at the light column θ'. If it is nonconstant, any pair that differs there faces testing risk at least p+(1/2−p)l=ε. Equality forces every supported action to read a light column distinguishing every opposing pair. If no other light column agrees up to complement, the decoder must always read θ' itself; it must report successes faithfully and guess fairly on blanks (both rows meet equality; l>0). In world θ' that same decoder is impossible since h>l. Consequently in each group one light column is constant or redundant. Such a label covers at most 2^{m(d−2)} histories per world; summed over worlds at most d times that. A single-world label covers at most 2^{m(d−1)}. Counting d·2^{md} world/history pairs gives at least d·2^m labels.

A strict early-to-late reversal in these bands requires m(ceil(d/2)−1)>ceil(log2 d) as a sufficient condition for a strict advantage even at the tag endpoint. d=2 cannot have this strict deterministic early advantage. Away from the stated converse band the trivial late upper bound still proves strict late advantage over raw storage for d≥2. The q threshold for deterministic early storage is **not** a claimed threshold for randomized seals.

## 3. Exact randomized rates at fixed d

Write f(t)=1−H₂(t), 0≤t≤1/2. For a target with erasure probability a put

    S_a(t)=a t+(1−a) min(p,t),     P_a(t)=p+a(1−2p)t.

A singleton record of a bit with distortion t has rate f(t), and achieves S_a(t) by trusting the record on blanks and taking the better of record/read on successes. A pair record of the XOR of adjacent bits with distortion t costs f(t) **for both**; a live target reads itself and a dead target reads its live mate, at risk P_a(t). In a pair the same t applies to both ends, but each end uses its own a.

The following closed regions are in the limit m→∞ at fixed d, with vanishing rate/error slack. For any fixed ε>0 vanishing error slack can instead be removed by mixing an arbitrarily small fraction of exact raw records into each branch and slightly increasing the rate. Only the sealed width is constrained, not the computational cost of a codebook.

**Early.** Let s_a(e) be the least vertical coordinate with horizontal coordinate ≤e in the convex hull of (S_a(t), f(t)). Then the minimum asymptotic rate per input bit is

    R_E(e) = [ s_h(e)+(d−1)s_l(e) ]/d.

**Late.** For each ordinary matching in G, choose t separately on every pair and unmatched singleton. Its rate r is the total of their costs divided by d. For each world θ and target i, assign the singleton or pair risk at a=h if i=θ, a=l otherwise. Take the convex hull of these rate-and-risk vectors. R_L(e) is the smallest rate r with every risk at most e. More generally the late formula holds with a=Pr(K=i|θ) for any input-independent one-outage law on [d]. The graph need not be symmetric under relabeling. For complete G all coordinates may be symmetrized. Since h≥l, only high-risk targets i=θ bind for late timing. Equivalently R_L(e) is the lower hull of singleton (S_h(t), f(t)) and pair-per-bit (P_h(t), f(t)/2) options with total fraction of paired coordinates at most 2 floor(d/2)/d. The latter restriction matters for odd d.

**Early converse.** Give the decoder θ as a genie. Use uniform independent X and fix a label u and θ, conditioning on events of positive probability. The conditional erasure rates a_i are unchanged. Order all coordinates by increasing a_i and apply the entropy chain rule. For each i condition also on all earlier bits, and let t be the smaller posterior probability of the target bit. A probe to an earlier coordinate now carries no unknown input information and cannot improve upon error t. For a later or equal coordinate j, a_j≥a_i. A direct probe of i is no worse: on success generate a binary output by applying to the observed noisy bit the stochastic matrix with rows Pr(X_j=1|X_i=b,u,earlier). To be precise, this row matrix alone need not commute with noise. If these rows are r_0,r_1, use instead rows

    b_0=p+(1−p)r_0−p r_1,  b_1=p+(1−p)r_1−p r_0.

Both lie in [0,1]. Passing the BSC(p) output through them gives probabilities p+(1−2p)r_b as required; thin successes independently to probability 1−a_j. If a_i=1 every such probe is blank. Thus the risk given this conditional prefix is at least S_{a_i}(t), also for mixtures and label-dependent probe choice. The terminal Bayes decision on a direct live read indeed has error min(p,t) because its only deterministic binary rules are constants, identity and complement. The conditional entropy contribution is H₂(t), so

    B ≥ I(X;M|θ) = n − H(X|M,θ) ≥ sum of the convexified costs.

Here the last step averages over labels, coordinates and revealed prefixes, and uses the individual or orbit-average risk constraints. No prefix is disclosed to the actual controller. This argument works with arbitrary stochastic sealing, including correlations between groups.

**Late converse.** For fixed label u, X has the same posterior at every K and θ. The late decoder does not know θ. On a live target, the same binary comparison shows that probing itself is Bayes-optimal with conditional error min(p,μ_i), where μ_i is the minority mass of X_i given u. On a dead target K=i, the optimizing rule is either a constant (error μ_i), or the value of an allowed neighbor j, possibly complemented. Reorient the latter so t_i=Pr(X_i differs from the oriented X_j |u)≤1/2. Its error is p+(1−2p)t_i≤μ_i, so the optimal live error in this case is p. This table simultaneously lower bounds the conditional error for every θ because the conditional distribution of X is independent of K. Choices use the posterior *before* the read, not the unobserved true answer.

Within a group draw an arc i→j for each cross-reader. Each vertex has zero or one outgoing arc. Each component ends at a constant-response root or a directed cycle. Break every cycle by removing an arc of smallest f(t_i), pay at most one entropy bit at that new root, and order the remaining vertices with the reference first. A constant root contributes at most H₂(μ_i); any remaining arc contributes at most H₂(t_i) by conditioning on its reference. Conditional entropy is subadditive across groups. Therefore the conditional information cost in each group is bounded below by

    sum_roots f(μ_i) + sum_arcs f(t_i) − sum_cycles min_{i in cycle} f(t_i).

For each cycle choose any two consecutive vertices i,j, and use a pair with t=min(t_i,t_j). Its cost max(f(t_i),f(t_j)) is at most their old sum minus the cycle minimum. The pair does not increase either risk, since both reads are legal on an undirected edge. Replace every other cross-vertex by a singleton with t'=p+(1−2p)t_i. Then t'≥t_i, f(t')≤f(t_i) and S_a(t')=P_a(t_i) for every a. Keep the constant roots as singletons. We obtained a matching and singletons with no larger costs or coordinate risks. Averaging over groups and u proves the convex-hull converse. In particular the parity structure was **derived**, not imposed on the original decoder.

**Achievability and the price of randomness.** For any finite mixture of those designs, allocate its proportions of the m groups to each design. For early timing one knows θ and encodes the positions of each type separately, charging ceil(log2 d) extra bits. For late timing no θ is available and no such tag is used. Each length-k list of bits or pair parities can be encoded within Hamming radius floor(kt) with k f(t)+O(log k) bits: draw sufficiently many uniform centers to cover the cube (a fixed word is missed with probability at most exp(−N·Vol/2^k); take N≥(k ln 2+1)·2^k/Vol). The schemes are fixed in advance. Trust the stored approximation on a blank; on a live singleton use it only if t≤p. For a pair use the approximation only when the target is missing, XORing with the mate's reading.

To convert average coordinate distortion into pointwise guarantees, permute the m groups uniformly, randomly mask the old vector by XOR, and undo these on reads and answers. This keeps vertex labels fixed and respects G. For complete-graph vertex symmetrization, also sample a common slot permutation and relabel the calibration accordingly; the common drift law is permutation-equivariant. Alternatively allocate all slot permutations as separate matching designs in the initial convex hull. For each fixed X,θ,g,i the expectation over this randomization and channel noise meets its assigned risk. Fix a public list of L such transformations by independent sampling. A Hoeffding union bound over at most 2^n·d·n tests gives simultaneous slack δ for L > [n ln 2 + ln(d n)+1]/(2δ²). Store the uniformly chosen list index, at cost ceil(log2 L) bits, not the mask as a free tape. Taking δ polynomially small makes this O(log m). Rounding mixture sizes costs o(n); no assumption of polynomial computation, free persistent randomness, or communicated codebook choice is needed.

## 4. Optimal selection of timing and strict benefit of mixing

For the symmetric law and complete G, keep both orbit errors (high when i=θ and low otherwise). For early form the hull of

    (S_h(u), S_l(v), [f(u)+(d−1) f(v)]/d).

For late form the hull of (S_h(t), S_l(t), f(t)) and (P_h(t), P_l(t), f(t)/2), with the pair-fraction cap. At a hard rate R first truncate **each** hull at r≤R and project to the risk plane. The attainable risk upper set is the upward closure of the convex hull of those two projections. The order of operations matters: a per-realization bit budget cannot be lent across timing branches.

For necessity, T can depend on X but not θ or on the as-yet-unobserved K. Under uniform X, for a branch of probability b>0 one has H(X|T=t)≥n−log₂(1/b), since no conditional atom exceeds 2^(−n)/b. The two entropy converses apply to that conditional source with just this o(n) loss on every branch having limiting positive probability. Take a converging subsequence; vanishing branches contribute no limiting risk. Uniform θ and the two respective query orbits give the two averaged constraints in each branch; the encoder has the same timing probabilities in both orbits. For sufficiency choose independently between the two symmetric constructions, charge the branch bit, and use each at its own hard rate. This proves that adaptive dependence on X cannot improve the limiting region, but **private randomization of experiment timing can**.

Example: d=4, p=.01, ε=.035, q=.42. Use early timing with probability 3/8; in that branch store the heavy position exactly and the light positions at t=.35. Otherwise use late timing with disjoint pairs at t=.08. The two resulting risks, .03467 and .03471, both meet the requirement. The larger branch rate is <.29945. For any fixed early policy S_a(t)≥a t implies the lower bound [f(ε/h)+3 f(ε/l)]/4 > .30933. Every fixed late policy costs at least f(ε/h)/2 > .33559 because both options cost ≥f(t)/2 and have high risk ≥h t. The comparison uses convexity and monotonicity of f, extended as zero for t≥1/2. If the user or environment chooses the task after learning T, this mixing argument does not apply.

## 5. Synthetic reproduction and restrictions

Run Python 3.10+ from this directory:

    python3 -B replay.py

The prediction file precedes the replay. At m=13, d=4, p=.01, ε=.035, low/critical/high drift are .03, 15/98, .75. Here η=5/98<1/12. Deterministic early widths are 13,15,52; late widths are 26 throughout. The endpoint stochastic comparison is also strict: low early ≤.25, low late ≥.38798; high early ≥.41576, high late ≤.26229 by pairing at t=(ε−p)/(h(1−2p)). The deterministic and stochastic transitions need not coincide.

The script checks rational information inequalities via bounded logarithm series, 27,456 exact small strategy risks at d=2,3,4,5 and p=0,.01, and 540,000 generated 52-bit histories using the same drift and noise for both timings. The measured tagged light risks were .0149481, .0348672, .1316818 versus .0149, .035, .1325; matching risks were .01004 to .01035. The .42 mixed example is an additional analytic witness, not an out-of-sample estimate. Recorded outputs are in replay.json. The synthetic generator validates policies and numerical predictions, not universal lower bounds or physical realism; the asymptotic covering-code construction is proved, not instantiated at n=52.

Limits: only one local terminal read and one query; complete knowledge of the drift law but not its mode; finite alphabet and symmetric fresh BSC errors; no hardware-energy or time-optimality claim. At d=4 the exact counters use data-dependent state, not a free read of an old signal. Early tagging and late matched parity can be written on a stream in O(n) elementary operations with output storage and O(log n+log d) other bits (read adjacent pairs together); the generic randomized construction has no such efficiency guarantee. An actual EM test would require naturally available, independent post-seal reads, a one-shot calibration, measured conditional outage probabilities, and channel noise compatible with the law. Replaying the same old numeric table is not that test.

## 6. Prior work and differences

- [Permuter and Weissman, Side Information Vending Machine](https://arxiv.org/abs/0904.2311): action-dependent side-information acquisition and rate-distortion-cost optimization predate this exercise. Here the experiment is a one-shot, local decision after an adversarial delayed coordinate, with a choice of when to spend a calibration opportunity.
- [Tamo, Barg and Frolov, Bounds on the Parameters of Locally Recoverable Codes](https://arxiv.org/abs/1506.07196): local recovery and combinatorial restrictions on codes are established tools. We use label-conditional dependencies and a noisy single-probe converse; this is not a new theory of locality.
- [Ong, Ho and Lim, The Single-Uniprior Index-Coding Problem](https://arxiv.org/abs/1412.1520): graph components and XOR savings with given side information are close antecedents. Here the decoder chooses one noisy neighbor and the graph of choices itself can depend on the memory label; there is no predetermined perfectly known side bit.
- [Ambainis, Nayak, Ta-Shma and Vazirani, classical random access construction](https://people.eecs.berkeley.edu/~vazirani/pubs/qc.pdf): the entropy-rate covering and finite randomization method is classical. We use it for weighted mixtures of per-sensor and relative-bit records.
- The project previously studied [one controller at unknown times](https://github.com/20171806011/EM-FloatFormer/blob/0e8ada649196c3c04b3c36cd558af41c70191c71/research/lv5-resource-realization-dec14/autonomous/README.md), [two-read common-fault and reset choices](https://github.com/20171806011/EM-FloatFormer/blob/9c4a810da73de1fd61c392933b8593f67aa3b8ef/research/lv5-pair-reset-robust-switch-dec14/README.md), and [late parity/read budgets](https://github.com/20171806011/EM-FloatFormer/blob/0a4c7cef368a82c5580c97e3d7dd47e798f556e8/research/lv5-memory-measurement-exchange-dec14/README.md). The present question is a growing family with a hard sealing budget, posterior-induced repair graphs and adversarial-index risk under one-shot timing, not a rerun of those finite benchmarks.

See DIRECTED.md for a separate extension.
