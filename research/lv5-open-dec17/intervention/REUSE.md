# Several adaptive questions about the same sealed record

This paper changes the reset assumption. There is **one** arbitrary n-bit history and k subsequent questions about **distinct** positions of that history. An answer may expose actions and sensor results to the next questioner. A genuine new measurement can consume credit, reveal a lasting hidden world or change a physical mode. The criterion is the probability of answering **all k** questions correctly, not the mean accuracy. The exact result is an asymptotic hard-rate theorem for fixed k. It does not assume a product posterior on the actual compressed message.

## 1. Information order

* The n-bit string x and initial hidden physical mode h are fixed before private randomness. There are finitely many possible initial modes. A fixed unknown world can be included in h. The encoder sees x but does not see h or take physical measurements before sealing. It writes a possibly stochastic classical label M with at most 2^B values. Every private carrier from this step is counted, including a used seed or decoder program selection. The initial mode has no side channel to the encoder. The label is hidden from the questioner.
* k is fixed independently of n. Each round the questioner asks for an unused coordinate. It knows x and may know the physical world. It may adapt to all **previous** released answers, actions and physical observations, even to previously disclosed prediction classes. It does not see the unopened coordinates of the reproduction, the label, private planning randomness, or any pre-query display about remaining items. The index is the only task sent to the controller. There is no announcement of future indices. The controller is permitted to remember previous requests and feedback; an unrestricted decoder is allowed in the lower bound. The construction uses only O(k log n) additional live bits for indices and bounded control information besides M, with k fixed. We charge these if peak cross-round storage is desired.
* With remaining visible resource state b, the controller chooses a legal action a from a finite menu, receives a finite observation y, and outputs a bit. The next visible budget state b'=B(b,a,y) is determined by public rules, enforcing hard credits on every branch. Feedback may reveal measurements or status, not a read of any other old coordinate. Credit legality never requires a guess about an invisible budget. The only physical dependence on x in this round is through its requested bit and the carried finite mode. The mode includes any lasting sensor wear or common latent randomness; there is no other temporal dependence.
* **Sign symmetry.** If a known reference bit r is used and the true requested bit is r XOR e, legal actions and observations can be bijectively relabeled, preserving ledger updates, so the normalized response law is P_{b,a,y,e}(h,h'). It depends on e, not on r or the coordinate name. The returned estimate is r XOR the estimate of e. The normalized P are substochastic matrices on modes, summing over y,h' to one for every h,b,a,e. A truthful read, a binary symmetric noisy read, an identifiable blank and hidden port failure satisfy this condition when their mode changes are invariant under the same relabeling. An action doing nothing may be included. A finite contingent sensor procedure can be represented by an action and its observation transcript when the same symmetry holds.
* There is no truth feedback required after answering. Any reported information available to the controller for subsequent rounds is included in the finite observation or already determined on correct paths. The questioner may see extra independent public reports about past physical events; the achievability construction uses none of them to select future coordinates. In the converse the questioner can always ignore all feedback.

For a sequence of codes the hard rate is limsup B/n. The objective is the supremum of limiting lower worst-case joint success at rate at most R. The worst case is over inputs, initial modes and adaptive distinct queries; all noise and private coins are averaged. The same value upper bounds the limiting upper success. We use ideal real-valued lotteries in the information-theoretic statement. For rational channel parameters, finite code synthesis and rational approximations with arbitrarily small performance slack are possible without claiming efficiency.

## 2. The formula

Write f(d)=1−H₂(d) on [0,1/2], and p_d(0)=1−d, p_d(1)=d. A probability measure π on [0,1/2] is feasible if

    ∫ f(d) π(dd) ≤ R.                                                       (1)

It describes **heterogeneous item precision**, not a lottery over total memory budgets. For a nonnegative row q of hidden-mode masses and visible credit b define

    V₀(q,b;π) = Σ_h q_h,
    V_j(q,b;π) = ∫ max_a Σ_y max_{e∈{0,1}}
                      p_d(e) V_{j−1}(q P_{b,a,y,e}, B(b,a,y);π) π(dd).       (2)

The brackets enclose the entire sum and maxima inside the integral. The next question's precision is not known in advance. For a prior λ on initial modes and a fixed initial ledger b₀ let

    S_k(R) = min_λ  max_{π satisfying (1)} V_k(λ,b₀;π).                      (3)

**Theorem K.** The operational value is exactly S_k(R). A finite mixture of finite precision alphabets and finite response policies suffices. The maximizing design for a particular least-favorable prior need not by itself be the robust design; use the minimax mixture. Each mixed-in design separately meets (1).

**Why the recursion is causal.** In the surrogate game, a new d∼π is observed by the controller on each round, with a private error bit e∼Bernoulli(d). The d,e pairs are iid and independent of the initial mode. The row q carries only mass of trajectories still correct so far. Choose a before y. On observing y and answering e, the surviving next row is p_d(e) qP_{b,a,y,e}. The controller need not be told whether it was right: it runs the next policy under the hypothesis that all previous guesses were correct. On a wrong path the joint objective is already zero. On all paths the ledger is still enforced. Assign arbitrary legal actions at a zero-mass node. Positive homogeneity of V in q moves p_d(e) outside V, giving (2). An independent extra variable, such as an item name that supplies no further evidence once d is given, cannot improve this Bayes optimum.

**Finiteness and minimax.** For fixed λ the tree of unscaled belief rows qP, qPP,… has at most N=Σ_{j=0}^{k−1}(2 a_max |Y|)^j nonterminal nodes, where a_max is the maximum number of actions. The possible directions are independent of the continuous d's: a correct answer fixes the error branch, leaving d only as a scalar. At a given π preserve the integrals of f and the one integrand of (2) at each such node, evaluated using its original successor values. They are continuous piecewise linear functions of d apart from f. Carathéodory and backward substitution give a distribution with at most N+2 atoms, preserving cost and value. This bound is uniform in λ. Hence one can optimize over a compact finite-dimensional simplex of weights and atom locations, allowing zero weights. At finite depth there are finitely many deterministic policies on these atom labels, observations and action histories. Duplicating equal-valued atoms merely supplies optional independent randomization. The resulting vectors of success under each initial h form a compact set. Convexifying these vectors by a private design lottery and using finite-dimensional minimax gives exactly (3), and at most |H|+1 components suffice. The same compactness gives right continuity from above in the rate budget for the fixed-prior maxima.

## 3. Converse: why arbitrary correlations and favorable label mixtures do not evade (3)

Test any proposed code with independent fair input X, initial prior λ independent of X, and a uniformly random ordered k-tuple of distinct requests independent of both. This is a mixture of allowed deterministic tests. We temporarily strengthen the decoder with additional true bits. The extra information is only a proof tool.

**Random conditioning.** Draw iid uniform coordinate names J₁,J₂,… with replacement, independent of X,M. Let

    h_r = H(X_{J_{r+1}} | M,J₁,…,J_{r+1}, X_{J₁},…,X_{J_r})

in bits. These numbers are nonincreasing and lie in [0,1] by exchangeability and conditioning. Choose r uniformly in {0,…,t−1}, and give the decoder G=(M,r,J₁,…,J_r,X_{J₁},…,X_{J_r}). For k fresh iid names I₁,…,I_k, compare the true conditional law of their bits given G and the names to the product of its one-coordinate conditional marginals. Its expected KL divergence in bits (total correlation) is

    (1/t) Σ_{r=0}^{t−1} Σ_{j=0}^{k−1} (h_r−h_{r+j}) ≤ k(k−1)/(2t).             (4)

The identity follows from the entropy chain rule; all future names are independent, even though repeated names can induce identical bits. The inequality telescopes. Pinsker and Jensen bound mean TV by √[ln(2) k(k−1)/(4t)]. Replacing sampling without replacement by iid names costs at most k(k−1)/(2n) in TV; define any legal extension of the decoder on index collisions. Crucially the original controller's decisions are still **online**. Giving the observer all names in the probability comparison does not grant the controller their future values. Conditional on these bits, the label and names, the complete interaction with the fixed decoder and the sensor is a stochastic map independent of unqueried raw bits. Thus the stated TV errors bound the change in joint success.

**A per-label bound, not just an average.** Fix r and the helper names. There are at most 2^(B+r) possible pairs (M,helper answers). Except with probability 2^(−u), the realized pair has probability at least 2^(−B−r−u). Since each particular X has probability 2^(−n) and the encoding can be stochastic,

    max_x Pr(X=x | G) ≤ 2^(−n+B+r+u)

on this event. Its conditional Shannon entropy is therefore at least n−B−r−u for that realized G. Let d_i be the smaller posterior probability of bit i, and r_i a posterior-majority reference bit (ties arbitrary). Subadditivity applied **within this conditional law** gives

    (1/n) Σ_i f(d_i) ≤ (B+t+u)/n                                               (5)

except on the indicated small event. A bound only on the mean of the left side would not justify a nonlinear joint-success optimization.

Under the product replacement, conditional on G, each iid request presents a fresh d from the empirical distribution of the d_i and a normalized error of probability d. Its index and r_i do not carry additional mode or error information after d is known. Past physical observations can change mode beliefs but not the law of the next fresh pair. By sign symmetry (2) bounds this conditional expected success. The helper and label were independent of the initial mode, so λ has not been changed. For every λ the original worst-case success is at most

    max_{π: ∫f≤(B+t+u)/n} V_k(λ,b₀;π)
       + 2^(−u) + k(k−1)/(2n) + √[ln(2) k(k−1)/(4t)].

For instance t=⌈√n⌉ and u=⌈log₂(n+1)⌉ suffice for fixed k. Take limits, then minimize over λ. This inverse permits any nonlinear stochastic seal and arbitrary later state updates based only on legal information.

## 4. Exact finite-order channel synthesis

The following lemma avoids a hidden shared permutation and also avoids assuming that the adversary's next queried class stays typical after seeing earlier answers.

**Lemma.** Let W(z|x) be a fixed finite channel and Q a reference output distribution positive on the union of row supports. Fix k. Put R₀=max_x D₂(W_x||Q), where D₂ here denotes ordinary relative entropy **in bits**, not Rényi order two. For every n there is a public finite list of at most

    2^[ n R₀ + O(√(n log(n+1)) + log(n+1)) ]

output words of length n. For each input word xⁿ one can randomly choose one list index so that at every set of at most k positions the selected outputs have **exactly** the independent channel marginals ∏ W(·|x_i). All persistent information is in the selected index. The fixed list and encoder rules are program descriptions, not source-dependent side information. The constants can depend on the channel and k.

**Proof.** For a fixed input word restrict each coordinate to its W-row support. Under the product target P=∏W_{x_i}, take an orthonormal basis of functions at each coordinate containing the constant 1. Form Φ from all nonconstant products involving at most k coordinates, padding to a common dimension bound D=Σ_{j=1}^k C(n,j)(|Z|−1)^j if needed for estimates. Work on the actual span, not zero padding. If this span is zero the product is deterministic and sampling its single support point suffices for this input. In the random-list union below include the event of hitting that point, of Qⁿ-mass at least 2^(−nR₀).

Let p_min be the smallest positive row entry. For any unit direction v on the actual feature space, F=v·Φ has mean zero and second moment one. Each one-coordinate basis function has magnitude at most 1/√p_min. Thus both ||Φ|| and |F| are bounded by L=max(1,√D p_min^(−k/2)). Since E F_+=E|F|/2≥1/(2L),

    P{ F>1/(4L) } ≥ 1/(4L²).

The single-coordinate information densities log₂(W_{x_i}(Z_i)/Q(Z_i)) are uniformly bounded on these supports. Their mean sum is at most nR₀. Hoeffding supplies a common T=nR₀+O(√(n log(n+1))) with P{log₂(P/Qⁿ)>T}≤1/(8L²). Therefore under Qⁿ the event of landing in the target support with F>1/(4L) and information density at most T has probability at least 2^(−T)/(8L²).

Cover the unit sphere of each actual feature space by a Euclidean 1/(8L²)-net of size at most (1+16L²)^D. Draw N independent words from Qⁿ with

    N ≥ 8L² 2^T [ n ln|X| + D ln(1+16L²) + 2 ].

A union bound over all input words and all their net directions gives a list hitting all the required events. The deterministic-support cases also satisfy this bound. For any unit direction, a hit at its net representative has inner product greater than 1/(8L) in that direction. Consequently zero belongs to the convex hull of the feature vectors of the list members inside each input's support; otherwise a separating direction contradicts these hits. Choose a convex combination giving mean zero. The products through degree k, together with the constant, span every function of any k coordinates. Their expectations thus agree exactly with P on each such set. At most D+1 list indices per input suffice, though the public list is larger. Taking logarithms of N proves the claim. □

**Applying the lemma.** For a chosen finite precision alphabet with probabilities p_a and error levels d_a, the output is (a,r), where the reference sign r equals the true input bit with probability 1−d_a in class a. Take Q(a,r)=p_a/2 and discard zero-probability atoms. Then for either input D₂(W_x||Q)=Σ p_a f(d_a). The selected list index and the finite design tag therefore have the required rate. No uncharged n-bit mask or random permutation is needed.

**Adaptive queries.** For any fixed x the pairs (A_i,E_i), E_i=x_i XOR r_i, have the exact product law on every set of at most k coordinates. Independent physical and observer randomness can be fixed first. For any possible distinct index path, the event producing its history up to the next request is a function of the already opened pairs only, the fixed x and these external coins. This includes all previous predictions, classes, actions, observations, ledger states and answers. Conditional on any such positive-probability path, the next unqueried pair has its original independent law. Equivalently, if the visible response alphabet has size D₀ there are at most D₀^j histories through j steps for a fixed deterministic strategy, and for each of them the conditional identity holds exactly. This is not an inference from average error over a fixed list. The induction remains true within each private design component if the questioner updates its belief about that component. Consequently the finite policy in (2) achieves its per-initial-mode success against **all** such questioners. Observe that the controller chooses which action to take using only the opened class and its legal history, not features of unopened coordinates. This proves the other direction of Theorem K.

**Unknown pre-seal length.** Use independent index choices for growing deterministic microblocks, for example lengths 1,2,3,…, under the same one-time design lottery. At every prefix keep the unfinished block raw. At sealing draw its prescribed local channel independently for each remaining raw position, or generate it lazily when requested. Any k distinct coordinates across all blocks have the same exact product law within the chosen component. The sum of the list overheads is o(n), and the unfinished length is O(√n). Length and offsets are explicitly describable with o(n) extra bits. The converse already applies at each n. There is no evidence about the eventual length or private labels supplied to the questioner before sealing. This construction is information theoretic and does not claim efficient codebook search.

## 5. Exact two-query optimization with one paid read

With L noiseless measured bits allowed among k requests for distinct positions, the visible ledger is simply the number of remaining reads. There are no hidden modes in this specialization. For fixed π,

    V_{0,l}=1,      V_{j,0}=(1−E d)^j,
    V_{j,l}=E max{V_{j−1,l−1}, (1−d)V_{j−1,l}}      (j,l≥1).

The budget holds on every branch, not only in expectation. At k=2,L=1 the optimal joint error equals

    min_{π: E f(d)≤R} E min{d, E d}.

Read now exactly when the current d exceeds the mean uncertainty of the not-yet-seen item. If the code contained only one distortion level, this expression would equal D(R), the inverse of f on [0,1/2]. There is no requirement that the optimal code be homogeneous.

Split π at its mean and replace each side by its conditional mean. This preserves E d and E min(d,E d); convexity of f weakly lowers rate. Thus writing p for the mass on the less reliable class and a≤b for the two distortions, the **exact** scalar problem is

    min (1−p²)a + p² b   subject to   (1−p)f(a)+p f(b)≤R,    0≤p≤1.             (6)

At R=1/2 its optimum is in (.08211794, .08211795). One witness is p=.37587418, a=.04568161, b=.30358063, costing less than .5. A homogeneous surrogate costs .110027864438… in joint error. The reduction to (6) was from all stochastic seals, not just a choice between these two candidates. In contrast, the .1100 comparison is to the **one-precision surrogate**; it is not a finite-n converse for some verbally described class of neural architectures.

For a check on the global minimum define g_s(w)=min_{0≤d≤1/2}[f(d)+s w d], s=3.1869086. Every feasible value is at least

    [(1−p)g_s(1+p)+p g_s(p)−R]/s.

At any rational t∈(0,1/2] the supporting tangent of f gives the lower bound

    g_s(w) ≥ 1+log₂(1−t) + min(0, [s w−log₂((1−t)/t)]/2).

Each g_s is concave in w. Interpolating lower bounds at the endpoints of a p interval gives a quadratic lower bound for the numerator. **reuse_replay.py** checks its minimum over every point of 19 intervals covering [0,1] with rational enclosures, not an optimizer grid. A floating-point proposal for t does not enter any inequality except after exact rational conversion. It also checks the upper witness.

## 6. A short explicit code and an unknown-port test

**A finite, actually implementable code.** Index n=31²=961 raw positions by (u,v) over the field of 31 elements. Pick three independent uniform field elements A,B,C and set

    z(u,v) = uv + A u + B v + C  mod 31.

Positions with z<8 are fragile. Store the 15-bit packed seed and the raw bits at all other positions in canonical order. At every query to a fragile position spend the one credit if available; otherwise flip an independent fair guess. Every nonfragile bit is read from the stored payload.

Any two distinct positions have independent uniform residues: the two linear forms in (A,B,C) have linearly independent coefficient rows (u,v,1). Even revealing the full first residue, action and correct answer does not bias the second residue at an adaptively chosen *different* coordinate. This holds conditional on the arbitrary fixed raw input; the seed itself must remain private. The identity z=(u+B)(v+A)+C−AB shows that each field value occurs 30 times except one, which occurs 61 times. Thus exactly 240 or 271 bits are omitted and the payload is at most 721 bits. The total seal is 736 bits; the mutable one-bit credit is extra. Worst joint error is exactly (8/31)²/2=32/961. This is a finite example with raw storage on some items and no storage on others, **not** the R=.5 optimum. Its program and query-time work are distinct from the 736-bit seal.

The replay packs and reads a fixed nonconstant 961-bit test word over all 29,791 seeds. Its second position depends on the public first residue and answer. Each of the 961 ordered residue pairs occurs 31 times; among 59,582 paths including both fair-guess values, 1,984 fail. A table of input-dependent payload fragments is used by the test harness **only in packing**, not as a decoder oracle. A read counter checks the hard physical limit.

**A persistent hidden mode.** Suppose exactly one of two ports works. Its index h is fixed and unknown. A paid request names one port: a hit returns the true requested bit; a miss returns an identifiable blank. Either observation reveals h for subsequent questions. Without paying, no information is returned. By port exchange symmetry the fair prior is least favorable. For a fixed π the known-port recursion is the preceding V. The value U before the mode has been learned satisfies

    U_{0,l}=1,   U_{j,0}=(1−E d)^j,
    U_{j,l}=E max{ (1−d) U_{j−1,l}, (1−d/2) V_{j−1,l−1} }.

For example two credits and two distinct questions give U_{2,2}=1−E d/2. The script independently computes (2) with full mode transitions and compares both known- and unknown-port recursions for three precision laws and all 1≤k≤4, 0≤L≤k. This test distinguishes observing a useful failure from silently receiving no information about the mode.

## 7. Scope and related tools

The rule is for fixed k as n grows. The representation synthesis costs constants depending on k and the menu. It does not establish the same formula for a growing fraction of adaptive queries, free cross-position measurements, exposed complete labels, simultaneous offline revelation of the requested tuple, non-flip-invariant sensing, or prior side information about the initial mode. It prescribes no blanket substitution of arbitrary interactive strategies by independent errors at every finite n. The inverse uses a random conditioning argument and a small **average** TV comparison only for a test law; the direct result uses a different, exact finite-order construction for each input.

For related tools compare [Nayak on random-access encoding](https://arxiv.org/abs/quant-ph/9904093), [Ben-Aroya, Regev and de Wolf on the k-bit recovery problem](https://arxiv.org/abs/0705.3806), [Jain, Koehler and Risteski on correlation rounding](https://arxiv.org/abs/1808.07226), and [Permuter and Weissman on action-dependent side information](https://arxiv.org/abs/0904.2311). The present controller is classical; the quantum literature is included as related problem formulation, not as a proof of (3). No claim of priority or experimental confirmation on physical signals is made.
