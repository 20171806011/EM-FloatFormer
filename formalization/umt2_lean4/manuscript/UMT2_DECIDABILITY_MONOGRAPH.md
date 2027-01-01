# UMT-2 · The computability boundary for whole-string delayed-query memory

**Independent mathematical audit and exact comparison theorems**  
Rational tables · deterministic storage · randomized answers · uniform guarantees  
Source snapshot: 29 December 2026 · Theory A only

### Abstract

A finite input word must be encoded before a word of questions arrives. Every input–question pair must have mean expected excess loss at most $D$. A decoder seeing the entire question word can sometimes use fewer bits per symbol than one seeing only the current and previous questions. We study the minimum asymptotic rate $R_J$ of this whole-word decoder when the complete finite rational loss table is given.

For every fixed rational $0<D<1$ and every fixed positive rational $r$, the decision $R_J<r$ is computably enumerable complete. Both $R_J\le r$ and $R_J=r$ are $\Pi^0_2$-complete. Exact hardness persists for suitable **fixed dimensions** when rational precision is unbounded. For growing alphabets no uniform algorithm estimates the rate to any prescribed constant absolute error. Approximation with a halting oracle is possible, and the degrees of individual rates are precisely the c.e. degrees. In contrast comparison to **zero** is a finite linear program. Each fixed aligned query window admits exact algebraic comparison. The failure of the one-letter formula, including the strict advantage over causal decoding, is itself c.e.-complete.

The distinction between a gap and equality drives the proofs. We audit the U and E gap reductions, including an independent proof for cyclic metrics and two endpoint actions. We then construct a separate equality-preserving reduction: a finite game gives tests on permutations; a finite local simulation tests a countable list; noisy signals and a cyclic auxiliary alphabet force an exact entropy optimum. Arbitrary joint coding, private randomization, and sparse sacrifices of positions are allowed in the converse. We give exact positive formulas, an all-graph price boundary, and small rational separations. One separation has just three inputs and two actions, another three inputs and two questions.

Two further constructions explain the scope of these results. A linear estimate embeds finite permutation-test scores in the information rate **at each block size**. A transport on balanced tag partitions transfers all those block rates to binary losses without a limiting perturbation of the table. For binary losses there is a sharp boundary for universal additivity: two actions always suffice for a one-letter formula, but three permit a strict separation. This is not an undecidability claim for three actions. On two-action tables, a 50-input, 18-question witness with only two positive prices ($1/2$ and $1$) preserves the exact one-letter curve and strict separation $R_J\le R_2/2<R_C$ across $17/1000\le D<28/75$, while its one-price control is additive at positive rate.

There is also a sharp distinction between finding an improvement and recognizing that the limit has been reached. Testing whether **some** finite visibility block attains the rate is $\Sigma^0_2$-complete. Recognizing tables with a computable rate, a rational rate or an algebraic rate gives three $\Sigma^0_3$-complete problems. The rate itself need not have high information content for the first optimal block to be unfindable. Adding a single scaled guard question preserves all one-letter data until an explicit critical scale $a$ (e.g., $s=1/2 < s_L < a$ on the §11.5 witness), and estimating $a$ itself has sharp uniform absolute-error threshold $1/2$.

Finally, **reconstruction metrics**—symmetric loss matrices zero strictly on the diagonal with all off-diagonal entries in $\{L,H\}$—separate one price from two. With one price, Hamming loss is always decidable and additive. With fixed prices $0<L<D<H\le 2L$, the full undecidability, inapproximability, degree and recognition hierarchy reappears, together with an exact bandwidth threshold $\sup_t t\eta(t)<\infty$ on alphabet $2^t$ and fixed-dimension $[L,H]$-metric hardness. When the budget lies **below** the low price ($0<D<L<H<2L$), fixed-cutpoint and input-cutpoint decidability diverge sharply: for every fixed $r>0$ all six cut predicates are nonuniformly decidable by alphabet truncation, whereas with $r$ supplied in the input $(T,r)$, $R_J<r$ is $\Sigma^0_1$-complete, $R_J\ge r$ is $\Pi^0_1$-complete, and constant-error approximation has degree $0'$ (while $D=0$ is uniformly decidable).

### Results at a glance

| Fixed assumptions | Answer | Proof |
|---|---|---|
| Rational $0<D<1$, $r>0$; entire table given; alphabets can grow | $<:\Sigma^0_1$; $\ge:\Pi^0_1$; $\le,=:\Pi^0_2$; $>,\ne:\Sigma^0_2$, all complete at positive cuts | [§7](#s7) |
| Request an estimate, growing alphabets, even to a fixed finite positive tolerance | impossible uniformly without an oracle; degree $0'$ | [§7.2](#s7) |
| Promise of a prescribed absolute gap, **input** threshold | undecidable; low side semidecidable | [§7.2](#s7) |
| $D=0$ or separate loss bound at every position | log of a finite fractional cover | [§8.1](#s8) |
| Zero rate; or $D=1$ | finite LP; or always zero | [§8.1](#s8) |
| Positional, causal, or fixed aligned visibility block | exact comparisons by a finite game and univariate polynomial signs | [§8](#s8) |
| Two actions, one positive price; arbitrary conflict graph | exact fractional coloring formula for every budget | [§9](#s9) |
| Decide whether $R_J<R_C$, or $R_J<R_b/b$ for fixed $b$ | c.e.-complete; the first prescribed finitely many information rates can all be one | [§10](#s10) |
| Two actions and two distinct positive prices | universal additivity fails even with very close prices | [§11](#s11) |
| Cyclic group of size $2^t$, equal-endpoint translation-invariant metric prices within $\eta(t)$ of $1/2$, total computable rational $0<\eta(t)\le1/8$, $D=1/4$ | some fixed finite error possible iff $\sup_t t\eta(t)<\infty$ | [§12](#s12) |
| A single finite rational table, interior rational budget | a noncomputable rate is possible; all and only c.e. degrees | [§13](#s13), [§16](#s16) |
| Fixed dimensions, unbounded bit length | exact hierarchy above already possible; each fixed accuracy has a nonuniform finite-net solution | [§17](#s17), [§18](#s18) |
| Binary losses, growing sizes | the full hierarchy; three actions are necessary and sufficient **for existence of non-additivity** | [§19](#s19) |
| Two actions, two prices $\{1/2,1\}$, $50\times 18\times 2$ | same $R_1$ curve as $100\times 30\times 3$; $R_J\le R_2/2<R_C$ on $17/1000\le D<28/75$; 1-price control additive | [§19](#s19) |
| Decide if the limit is attained by some information block | $\Sigma^0_2$-complete; no effective block bound even on a simple promise of attainment | [§20](#s20) |
| Recognize computable, rational or algebraic rates; scaled guard $T_s$ | each $\Sigma^0_3$-complete; critical scale $a$ ($s=1/2 < s_L < a$) has degree $0'$ and $1/2$ uniform error threshold | [§20](#s20), [§21](#s21) |
| Reconstruction metrics, fixed two prices $0<L<D<H\le 2L$ | full hierarchy and recognition classifications; one-price Hamming control always decidable and additive | [§21](#s21) |
| Reconstruction metrics, prescribed prices $D\pm\eta(t)/2$ on alphabet $2^t$ | fixed finite error iff $\sup_t t\eta(t)<\infty$ | [§21](#s21) |
| Fixed-vs-input cutpoint below low price, $0<D<L<H<2L$ | fixed $r>0$ decidable (nonuniformly); input $(T,r)$ is $\Sigma^0_1$/$\Pi^0_1$-complete, no constant-error algorithm (degree $0'$); $D=0$ uniformly decidable | [§21](#s21) |

### Reading guide and external premise

[1. Model and minimax](#s1) · [2. Source and countable tests](#s2) · [3. Rational compiler](#s3) · [4. Entropy](#s4) · [5. Rigidity](#s5) · [6. Fixed threshold](#s6) · [7. Classification](#s7) · [8. Positive cases](#s8) · [9. Graphs and symmetry](#s9) · [10. Detecting non-additivity](#s10) · [11. Witnesses](#s11) · [12. Sparse metric boundary](#s12)  
[13. One noncomputable score](#s13) · [14. Score embedding](#s14) · [15. Sequential rigidity](#s15) · [16. Individual degrees](#s16) · [17. Direct halting and index selection](#s17) · [18. Fixed dimensions](#s18) · [19. Exact binary transfer](#s19) · [20. Recognition](#s20) · [21. Metrics and two prices](#s21)  
[A. Pinned acquisition](#appa) · [B. Adversarial audit and corrections](#appb) · [C. Proof and code map](#appc)

The monograph proves the reductions **from a named undecidable problem**, not from a proof of quantum game compression. The sole non-elementary hardness input is the effective promise theorem of [Bowen, Chapman and Vidick, *The Aldous–Lyons Conjecture II*, Theorem 2.31](https://arxiv.org/pdf/2501.00173#page=20). Its precise required content and a direct reduction to Boolean permutation tests are in §2.1. No proof from the candidate manuscripts, precomputed table of capacities, entropy-cone conjecture, physical assumption or unfinished research program is required to read the arguments. If the game theorem is withheld, the combinatorial and quantitative implications remain theorems with the stated source hypothesis. A foundational reproof of that outside theorem is **not** included. This is a mathematical manuscript with independent review files and replayable finite checks, **not** a proof-assistant certification.

**How to read without that external theorem.** The ordinary strict decision $R_J<r$ is already undecidable by the direct counter construction §17.4, with the elementary reductions in §§1, 3–5, 8, 13–16. For fixed dimensions and cuts use S₁ and §18, for binary losses add §19, and for reconstruction metrics add §21.1 and §21.3 (with the critical-scale $0'$ threshold and $1/2$ uniform error bound in §20.8 and §21.3 obtained via §18.7, and fixed-cutpoint $r>0$ / $D=0$ decidability in §21.5 items 1 and 3 unconditional). None of these strict or critical-scale lower bounds requires S. Nor do the recognition lower bound in §20.3 or the impossibility of finding an attaining block in §20.6. In contrast, the uniform fixed-error impossibility, single-number spectrum, second-level exact rate-cut hardness, supplied-margin hardness, third-level recognition lower bounds, and **§21.5's input-cutpoint $\Sigma^0_1$/$\Pi^0_1$-completeness and constant-error unapproximability below $L$** (via §7.5's constant-gap Boolean test) use the quoted game result S. The different dependencies are part of the conclusions.

The labels H, P, F, A, B, C, G, N, E′, W, V, X, Y and Z are local to this work. References of the form “U 505”, “M §81” or “A §§8–11” instead denote the pinned sources `EMFA_U.typ`, `EMFA_M.typ`, `EMFA_A.typ`, etc. Unless a chapter explicitly imports notation, long constructions use local parameters. Throughout, logarithms are in bits except for $\ln$.

---

<a id="s1"></a>

## 1. The model and elementary tools

### 1.1 No source distribution in the guarantee

Let $X,Q,A$ be finite nonempty sets, $m=|X|$. An input table $c_{xqa}$ consists of rationals in $[0,1]$. Subtract the least entry in **each** row $(x,q)$; denote the resulting excess loss by $\rho$. Our constructions have row minima zero. We sometimes display raw prices in $[0,M]$ and a raw budget $d=MD$, meaning division of **both** by a specified positive rational $M$ before use. The slope for an exponential test of raw prices is in inverse raw units. Unless otherwise stated the budget is rational, $0\le D\le1$.

Before questions are available a **deterministic** encoder maps $x^n$ to one of $K$ labels. The input is no longer accessible. In the joint or whole-string model J, for every label and query string $q^n$ a decoder specifies a law on $A^n$. The exact requirement is
\[
 \text{for every }x^n\in X^n,\ q^n\in Q^n:
 \qquad \sum_{i=1}^n E_{\rm dec}\rho(x_i,q_i,A_i)\le nD. \tag{1.1}
\]
Every pair of strings is admissible. Only the marginals of the law matter and their product realizes them. L requires the $i$th marginal to depend only on label, $i,q_i$; C allows the prefix $q^i$ instead. These include correlated private-randomness decoders: for each fixed allowed query history use the induced marginal. The adversary need not observe the sampled actions. Neither encoder randomness averaged into (1.1), nor free common randomness, nor adapting queries to sampled outputs, nor a bound on the realized rather than expected loss is being assumed. The code may vary arbitrarily with length.

An action called refusal has precisely its tabulated price. It can be decisive. A dominated extra action (e.g. unit normalized cost) can always be ignored. An undominated one may change the problem, but need not: for two identical Hamming questions, add an action of cost $1/4$ on both letters for the first question and unit cost on both for the second. It is undominated on the first, but the second retains the old function $g$ of §1.2. Different action sets per question can be made common by duplicating available actions or taking a Cartesian product and reading the relevant component. An added constant refusal above every other price leaves the feasible input families and minimum label counts unchanged even with private randomization, as it can be replaced at each use. This is a mathematical model of stored descriptions, not a bit-count theorem for a physical device with noisy states.

Let $K_T(n,D)$ be the least label count for timing $T$, and abbreviate $K_n=K_J(n,D)$. Exact transmission gives $1\le K_T(n,D)\le m^n$ since every row has a zero. Existence of one label serving a specified family of words is a finite rational LP: one simplex per allowed query observation and position, and all inequalities (1.1) on that family. Taking the fewest such families covering $X^n$ gives exactly $K_T$, because overlapping words may be assigned to the first covering label. This is a finite algorithm, not an efficiency claim. Feasibility of a rational linear system can be decided by eliminating one variable at a time, comparing every lower bound with every upper bound and retaining constraints with coefficient zero; back-substitution gives rational witnesses. Finite integer covers can simply be enumerated.

All three label counts are submultiplicative by concatenation, since (1.1) sums and the decoder may ignore observations outside a block. With $\log=\log_2$,
\[
 R_T=\lim_{n\to\infty}n^{-1}\log K_T(n,D)
     =\inf_{b\ge1}b^{-1}\log K_T(b,D),\qquad 0\le R_J\le R_C\le R_L\le\log m .
\]
Indeed for $n=jb+i$, $0\le i<b$, transmit the last $i$ letters exactly; the upper limit is at most the displayed block value, and the infimum is a lower bound at every length. No assumption of stationary, product, periodic, shift-invariant or zero-leakage labels is made. Time sharing between two different budgets pays the exact length-weighted average of their costs and at most the corresponding total log label count; round toward more of the cheaper code. This also proves convexity of the rate in the budget by repeating the two finite codes, approaching the intended proportions from the feasible side and taking infima.

A **strict loss** requirement in (1.1) has the same asymptotic rate if $D>0$: append one exactly transmitted position to an arbitrary feasible weak code, obtaining a strict code at the next length with at most $m$ times the labels. At $D=0$ strict loss is impossible. This observation does not interchange $R_J<r$ and $R_J\le r$. Requiring a separate bound at **every position** is yet another problem (§8).

### 1.2 A label is tested by all posteriors, not merely by its counting law

For a distribution $p$ on $X$ write
\[
 h_q(p)=\min_a \sum_xp_x\rho(x,q,a),\qquad g(p)=\max_q h_q(p).
\]
Use the same definitions in raw units when specified. Denote by $\widehat g$ the upper concave envelope, the maximum of $\sum_i\lambda_i g(p_i)$ over distributions of posteriors with barycenter $p$. Finite mixtures suffice: the graph is a finite union of compact polytopes, cut out by ordering the finitely many linear forms. Its convex hull is generated by their finitely many vertices. A bounded polytope is the convex hull of its vertices by repeatedly extending a line in a positive-dimensional face to two boundary points and descending in dimension.

We recall the finite minimax argument. For a mixed player minimizing a vector of losses let $C$ be the convex hull of its attainable pure vectors. The smallest largest coordinate on $C$ is at least $\max_{p\in\Delta}\min_{v\in C}p\cdot v$. For any $t$ below it, $C$ and the box $v_i\le t$ have positive distance realized by closest points (first project coordinatewise onto the box). The vector from the box point to the hull point is nonnegative, nonzero, and supports the two sets on opposite sides, by differentiating squared distance along each segment. Normalize it to sum to one. Its minimum on $C$ exceeds $t$. Taking $t$ up to the optimum proves equality. Compactness gives attainment. This works as well for compact convex $C$ and finite coordinates.

For a nonempty family $\mathcal B\subseteq X^n$ the **minimum worst total** loss is
\[
 J:\quad \max_{\mu\in\Delta(\mathcal B)}\sum_i g(\mu_i),\qquad
 L:\quad \max_{\mu\in\Delta(\mathcal B)}\sum_i \widehat g(\mu_i). \tag{1.2}
\]
For J fix a complete question string. Minimax exchanges the decoder and a law on $\mathcal B$, then the decoder can minimize each coordinate separately. The maximum over strings commutes with the maximum over laws and gives $g$ at each coordinate. Different strings are allowed their own decoder. For L apply minimax with an adversary on word–question pairs. Conditional on the current question, the best answer costs $h_q$ of the current posterior, giving at most the envelope. Conversely split each marginal optimally, assigning to each piece a maximizing question. Pieces assigned the same question may be merged, losing nothing by concavity of $h_q$. Each resulting kernel from a letter to a question can be sampled independently conditional on the word, simultaneously realizing all splits. This proves (1.2). In particular, equality $g=\widehat g$ makes even the finite label counts identical in all three timings. A violation of concavity alone does **not** imply a rate separation.

A useful weighted form for J is the following. A vector $l=(l_x:x\in X^b)$ majorizes the worst total losses of some $b$-strategy exactly when
\[
 E_\mu l\ \ge\ \sum_i g(\mu_i)\quad\text{for every }\mu\in\Delta(X^b).
 \tag{1.3}
\]
Subtract $l_x$ from the total loss before applying the first minimax argument. Conversely any such strategy works pointwise by taking the inequalities before minimization. In particular only the function $g$, not an assumed correspondence of action names, is needed to transfer these tests.

A group transitive on the input letters and preserving $g$ (acting on laws by push-forward) gives a covering argument. If $\mathcal B$ is J-feasible then so is any independent coordinate translate, by (1.2). Draw from the finite induced permutation group uniformly per coordinate. A fixed word is covered with probability $p=|\mathcal B|/m^n$; $\lceil(1+n\ln m)/p\rceil$ independent translates miss some word with probability at most $m^n\exp(-(1+n\ln m))<1$. This is a deterministic existence argument after selecting a successful list. Thus the exponential family size is enough in a transitive problem. No single global permutation of the actions is necessary. For a product alphabet one may also fix a short suffix of the family, charging no loss on that suffix, and translate it in the same way. This is the padding used below.

### 1.3 Elementary entropy conventions

For a law $p$ put $H(p)=-\sum p_x\log p_x$ with $0\log0=0$. Conditional entropies are averages; expansion of the logarithm of a product gives the chain rule. Divergence $\mathrm{KL}(p\Vert q)=\sum p_x\log(p_x/q_x)$ is infinite for positive mass over a zero, otherwise nonnegative by $\ln t\le t-1$, with equality only at $p=q$. Against the uniform law this gives $H(p)\le\log|\operatorname{alphabet}|$. Mutual information is the divergence of the joint law to the product of the marginals, equivalently $H(X)-H(X\mid Y)$. Conditional mutual information is its conditional average. The chain rule and nonnegativity give conditioning reduces entropy, subadditivity, and data processing: if $X,Y,Z$ form a Markov chain then $I(X;Y,Z)=I(X;Y)\ge I(X;Z)$. Divergence is jointly convex by grouping summands (the log-sum inequality is nonnegative divergence after normalizing the grouped masses); thus mutual information is convex in a channel at fixed input. Total variation is $\|p-q\|_{\rm TV}=\frac12\sum_x|p_x-q_x|$, the maximal discrepancy on an event. A coupling attaining this mismatch probability matches the common masses first, then pairs the disjoint residuals arbitrarily.

For a type (empirical law) $p$ of length $n$ on $d$ letters, its class has size between $(n+1)^{-d}2^{nH(p)}$ and $2^{nH(p)}$. Indeed all its words have probability $2^{-nH(p)}$ under the product law. Its counts are a mode: from any other positive-probability count vector, transferring one excess count to a deficient coordinate increases multinomial mass by the ratio of the old excess coordinate count to the incremented deficient count times the corresponding probability ratio, at least one. There are at most $(n+1)^d$ types. These bounds also apply row by row to conditional types. Entropy is continuous even at zero by the limit of $x\log x$, uniformly on each fixed finite simplex.

We distinguish the three lengths used later: a finite source model size (unbounded), a word length chosen for a single label, and the number of repetitions used for coding. No limit over changing input tables occurs when computing a single $R_J$.

---

<a id="s2"></a>

## 2. Source problem and the precise imported result

A **test** consists of a finite list of formal permutation generators, a finite list of words in them and their formal inverses (multiplication is composition, rightmost first), and a Boolean function of the bits “this word fixes the sampled vertex”. A model is a nonempty finite set with actual permutations, with its uniform measure. Write $v$ for the supremum of acceptance fractions. The empty word fixes everyone. Test descriptions, permutations and individual scores are all effective finite data. We bound neither the tests nor their images in bit length. There are **no** promised relations on the generators. Equality of the endpoints of two walks at a root is a word-fix bit, using the inverse of one walk. A Boolean combination may inspect tests at endpoints of other walks by conjugating. We use these conventions throughout.

### 2.1 The single non-elementary hardness input S

We use the following named undecidability theorem as the choice of **source problem**. All reductions *from* it below are proved here; we do not claim a reproof of the underlying nonlocal-game compression theorem.

**S.** From a machine on blank tape one can effectively produce a test and a positive rational $\lambda\le1$ such that halting gives a perfect finite model, while nonhalting gives $v\le1-\lambda$.

**A direct derivation with $\lambda=1/2$.** We include a finite, deliberately inefficient alternative to the part-I conversion. We only invoke the following source theorem from [Bowen–Chapman–Vidick, Theorem 2.31](https://arxiv.org/pdf/2501.00173#page=20), with [Definitions 2.13–2.21](https://arxiv.org/pdf/2501.00173#page=14) and [Definition 2.27](https://arxiv.org/pdf/2501.00173#page=18). A machine effectively gives a finite game: questions $x$ have finitely many answer bits, and a pair of questions has a Boolean predicate on their answers. A bounded sampler and decider can be expanded to the finite support and full tables: unfold the sampler on both values of each fresh random bit until every branch has terminated. The finite tree gives the support and exact rational probabilities. No polynomial-size expansion is claimed here. The arXiv editions used in this section are [2501.00173v1](https://arxiv.org/abs/2501.00173v1) and [2408.00110v1](https://arxiv.org/abs/2408.00110v1). A synchronous strategy chooses on one common finite-dimensional space a projective measurement $(P^x_a)_a$ per question; the probability of a pair of answers is the normalized trace of $P^x_a P^y_b$. If the machine does not halt, no such strategy wins with probability above $1/2$. If it halts, there is a perfect strategy in which the bit observables (joint signs, $(-1)^{a_i}$) are signed permutations, commute within each question, and commute across each sampled pair. This is a weakening of the yes condition in the cited theorem. In the signed-permutation convention the basis consists of the differences on pairs of points under a free involution $J$; permutations commuting with $J$ act faithfully there, since a signed difference identifies its ordered pair.

Use one permutation letter per question bit and one for $J$. For an edge $xy$ let $D_e$ consist of $J$ and the union of both bit lists, sharing the variables when $x=y$. For $v\in\mathbb F_2^{D_e}$ let $P_v$ be the product of the indicated letters in a fixed order. At a root $z$ require simultaneously for every edge in the support:

1. $Jz\ne z$ and $dP_v z=P_{v+\mathbf e_d}z$ for each letter $d\in D_e$ and every $v$.
2. For every rejected assignment $a$ extended by $a_J=1$, some $v$ with $a\cdot v=1$ has $P_vz=z$.

These are Boolean combinations of finitely many fix bits. Rule 1 makes $O=\{P_vz\}$ an entire orbit of commuting involutions with $J$ free: the formula realizes translation by each basis vector even in the presence of identifications. Thus $O$ is a quotient of the binary vector space by the subgroup $K_z$ of vectors fixing the root. A sign pattern $a$ occurs in its joint eigenspaces exactly when it annihilates $K_z$: necessity follows because those elements act identically, and sufficiency by the nonzero well-defined vector with entries $(-1)^{a\cdot v}$ at $P_v z$. The antisymmetric part selects $a_J=1$. Rule 2 is exactly exclusion of all losing patterns there.

A perfect signed strategy passes: commuting observables give the corresponding commuting permutations, and a losing pattern on even one orbit would give positive normalized rank to a losing outcome. Conversely let $G$ be the passing roots on a finite set $\Omega$. If nonempty, $W=\{z:J^2 z=z,\ Jz\ne z\}$ contains $G$. For each question separately retain the union of its original orbits (its bits and $J$) on which the letters commute, are involutions and $J$ is free. They lie in $W$. On the complement inside $W$ set the question bits to identity, keeping $J$; the complement is $J$-invariant. This gives one common strategy on the antisymmetric space, using the joint eigenspaces per question. For each edge the union $V_e$ of its original orbits through $G$ is retained by both endpoint repairs, since their question orbits there are suborbits. Both measurements reduce that subspace; on its antisymmetric part every outcome wins. The complement contributes nonnegative trace probabilities ($\mathrm{Tr}(PQ)=\mathrm{Tr}(PQP)\ge0$ for projections). Each edge therefore wins with probability at least $|V_e|/|W|\ge |G|/|\Omega|$. The strategy does not change with the edge. This proves S with the stated constant, including diagonal edges. This is a proof from the named game theorem, not a claim of a new compression theorem.

**Original interface check for U/E.** In [Bowen–Chapman–Lubotzky–Vidick, part I, pp. 38–40](https://arxiv.org/pdf/2408.00110#page=38), Theorem 7.3 gives finite perfect completeness and soundness loss $C\Lambda^4 2^{6\Lambda}$ for maximum answer length $\Lambda>0$; combine with 7.4 as in the proof of Corollary 7.5. One can add an ignored identity bit and replace a diagonal edge by a question paired with a new ignored dummy, substituting the same answer twice, to avoid empty-length and duplicate-variable conventions. This preserves the game values by marginalization and preserves the required perfect strategy. The [sofic value in part I, Definition 1.4](https://arxiv.org/pdf/2408.00110#page=8) takes exactly the supremum over uniform finite actions. Conjoining all positive-probability challenges preserves perfect completeness and cannot increase any score; a fixed integer majorant $C_0$ of $C$ gives a computable gap e.g. $1/(4C_0\Lambda^4 2^{6\Lambda})$. The alternative above avoids needing this integer. Neither existence of a non-sofic object nor mere noncomputability of some supremum suffices as a substitute for S. The executable risk compiler starts at the finite-test interface, not machine-to-game translation.

### 2.2 Why an ordinary halting gap is insufficient

A family with halting $\Rightarrow R<r-c$ and nonhalting $\Rightarrow R>r+c$ settles the strict comparison, but does not put a hard instance at equality. To settle that case we first prove a stronger source result. The construction uses only finite permutations, elementary local constraints and S. In particular it does not assume any zero-gap theorem about tailored games.

**Theorem H (countable tests).** Deciding $v=1$ for Boolean tests is $\Pi^0_2$-complete under computable many-one reductions.

Membership is $\forall k\ge1\ \exists$ a finite model of defect $<1/k$. For hardness start with an arbitrary predicate $\forall i\ \exists j\ R(e,i,j)$ with recursive $R$. For each $i$ the machine that searches for its $j$ gives, by S, a test $T_i$ with either a perfect finite model or defect bounded away from zero. We will implement all of them in one finite test. The two compilation steps follow.

### 2.3 Three common permutation letters for a countable list

First produce a computable list of Boolean constraints on just $s,a,m$. Let $b(x)=[mx=x]$. Assign the finitely many generators of $T_i$ fresh distinct nonnegative heights $h$ in order, and reserve a fresh height $d=d_i$ larger than all of them. Continue strictly above it for the next test. At a vertex $x$ use the event
\[
 E_i(x)=[b(x)=d\bmod2]\ \wedge\ [b(s^{2^d}x)\ne b(x)] .
\]
Use the following finite group of constraints for $i$:

1. At least one of $x,sx,\ldots,s^{2^{d+2}-1}x$ satisfies $E_i$.
2. On $E_i$, each $a_h=s^{-2^h}a s^{2^h}$ sends the vertex into $E_i$.
3. On $E_i$, $T_i$ accepts with the indicated $a_h$ in place of its generators.

All exponents denote literal finite repetitions. If the constraints for $i$ hold except on fractions tending to zero of a sequence of finite sets, the set $E_i$ has measure at least $(1-o(1))2^{-d-2}$. Restrict each $a_h$ to the arrows internal to this set; it is a partial bijection missing only $o(|E_i|)$ sources and equally many targets. Match them arbitrarily. The inverse arrows change on equally few points. Along any of the finitely many test walks the new permutations preserve uniform measure on $E_i$, so the union of all positions at which a walk first uses a replacement arrow has measure $o(1)$. Thus $v(T_i)=1$.

Conversely, if all $T_i$ have perfect finite models, every finite initial segment of the constraints holds **exactly** on a common finite set. Use a cyclic coordinate of order $2^N$, $N>\max d_i+2$ for the segment, the product of the needed model sets, and a spare bit. Let $s$ add one on the cycle. Set $b$ to the parity of the 2-adic valuation of the cyclic coordinate (arbitrary at zero), implemented by letting $m$ fix or toggle the spare bit. Then $E_i$ implies valuation exactly $d$: smaller valuation is unchanged by adding $2^d$, and higher valuation becomes $d$. Every coordinate congruent to $2^d$ modulo $2^{d+2}$ is a start. At valuation $h$ let $a$ act by the assigned generator on its factor only, identity at unused slots. From an $E_i$ start adding $2^h$ reaches valuation $h$; the conjugate returns to the original coordinate and performs the correct generator. This proves the claim even for repeated tests, arbitrary inverse words and tests with no generators.

### 2.4 A finite local machine checking a computable list

We give the finite-rule construction in detail, since simply asking for all radii would not give a finite output. Write $g$ for any of the common letters $s,a,m$. Use new permutation letters $S,T$ for horizontal and time steps and $h_1,\ldots,h_8$ for inter-panel steps. Use finitely many vertex colors. Each Boolean color is implemented by the fixed-point bit of a fresh permutation; a finite alphabet uses finitely many bits and a legality test. In the forward construction a single extra two-point factor suffices to realize every such bit by a local identity or flip. When imposing commutations below we do **not** impose them on the permutations used to read colors.

Require the following finite local rules at every root, with a single Boolean predicate accepting their conjunction.

* $S,T$ commute, and each common letter commutes with $S,T,h_j$. Structural colors (including the program tape, head, instruction and geometry) are unchanged by every common letter. The work bit for evaluating a clause is not structural. A leaf flag is invariant under $S,T$. On nonleaves use two parity bits flipped respectively by $S,T$ (the other bit stays fixed). Write $I_{00}$ for internal vertices of parity $(0,0)$. Boundary flags $X,Y$ are invariant under $T,S$ respectively. At leaves both boundary flags are one.
* Each vertex has an index $j\in\{1,\ldots,8\}$ (its index **as** a child). Require $[j(x)=i]=[h_i x\in I_{00}]$ for each $i$. Put $p(x)=h_{j(x)}x$. Require
\[
 p(Sx)=S^2 p(x),\quad p(Tx)=T^2 p(x),\quad
 X(p(x))=X(x),\quad Y(p(x))=Y(x),\quad
 X(Sp(x))=Y(Tp(x))=0 .
\]
The formulas using $p$ are finite case distinctions, not a new operation available to the test.
* Run a deterministic one-sided, one-tape machine generating the common constraints one after another, in conjunctive normal form. A Boolean function of finitely many bits can be expanded into a conjunction excluding each false assignment. An empty clause is allowed. Use an infinite computable stream over a finite instruction alphabet, with idle steps between outputs. For each clause emit CLEAR, then for each literal emit RESET, successive LEFT-$g^{\pm1}$ in the order in which the walk acts, and OR-FIX or OR-MOVE; finally emit CHECK. Pad a finished enumeration with idle steps. The generating machine never branches on work-bit values. A single-tape implementation stores the current constraint index, the finite expanded formula and a cursor on the tape, emitting at most one instruction per transition. It starts at the left end and moves by at most one cell per step.
* On every $Y=1$ row require a blank tape, with just the initial head at each $X=1$ cell. On a transition to a noninitial row require the ordinary radius-one tape update. More explicitly, store the tape letter and either no head or a machine state at each cell. The head writes its prescribed letter; other letters stay; the new head is determined by arrivals from the two neighbors or stay. Forbid multiple arrivals, use the left-end rule at $X=1$, exclude a neighbor across a boundary ($X$ at the current cell on the left or at its right neighbor on the right), and forbid escape to the right on transitions being checked. These are finite truth tables. Require the instruction color to agree across each row segment and to equal the instruction prescribed at a head (idle included). Equality of horizontal instructions is required at $x,Sx$ only when $X(Sx)=0$. Tape updates, escape checks, work-bit and accumulator updates and CHECK are required only when $Y(Tx)=0$. Thus a square of side $L$ starting at boundaries carries the first $L$ configurations; we use only its first $L-1$ transitions. At step $j<L-1$ the head is at distance at most $j$ from the left boundary.
* One extra permutation $U$ implements an accumulator. On initial rows require $Ux=x$ and clause bit zero. On a checked transition at $x$ let $W_x$ be identity for RESET, $g^{\pm1}U$ for LEFT-$g^{\pm1}$, and $U$ otherwise. Require $U(Tx)=T W_x(x)$. CLEAR sets the next bit to zero. An OR takes the old bit OR the indicated literal $[Ux=x]$ or $[Ux\ne x]$. All other instructions preserve the bit; CHECK requires the old bit one. Each comparison is an equality of two walks at one vertex. Only command colors, not the evaluated truth bits, must be invariant under common letters.

The list of local rules is finite and effective from the enumerating program. Local tests on colors near a vertex and all endpoints above are Boolean functions of fixed-point indicators by §2. The machine is a classical local transition table; no universal quantification over a program run is part of the output predicate.

### 2.5 Soundness in finite approximate models

Let the failed fraction tend to zero. For **any fixed** finite radius $r$, all local rules hold throughout that walk ball at all but $o(1)$ of the roots. This is the union bound over finitely many words in permutations. Paths chosen by inspecting colors are included by taking all paths of the required bounded length. The index rule gives $8\Pr(I_{00})=1+o(1)$; parity and the leaf rules give $\Pr(\text{leaf})=1-4\Pr(I_{00})+o(1)=1/2+o(1)$. We need more than a positive leaf fraction: we must detect common constraints on almost **every** vertex. No assumption that siblings have equal lower depths is made.

For a fixed constraint let $B$ be the set of vertices where it fails on the common letters. Membership in $B$ is invariant under $S,T,h_i$ up to $o(1)$: commute each of the finitely many tested words past a step, including inverses, and use bijectivity. The same counting argument **inside $B$** gives
\[
 8\Pr(B\cap I_{00})=\Pr(B)+o(1),\qquad
 \Pr(B\cap\mathrm{leaf})=\tfrac12\Pr(B)+o(1).
\]
In the first equality sum the index indicators over $B$, then change variables by each $h_i$. In the second, the four parity classes within $B$ have equal masses up to $o(1)$ by the two shifts.

At a good leaf $x$, $p^k(x)$ is the bottom left corner of a panel of side $2^k$ for any fixed $k$ for which all necessary local rules hold. Indeed at a leaf both boundaries occur at every grid point. Passing to the next panel doubles their spacings by the even-site and odd-site rules, with the other direction invariant. Commutation pulls the grid back to a rectangle of coordinates even if the finite model has identifications. This induction is finite: to check the boundary pattern on $[0,2^k]^2$ one goes one level down at even indices and uses the odd rule or invariance at odd indices. The program on this square is forced by its initial row. Along the first column, induction on the accumulator update and commutation with $T$ show that the literal bits are exactly the word tests at the corner: if the current accumulator sends $T^j y$ to $T^j w y$, multiplication on the left gives $T^{j+1}g w y$ at the next time. Their truth transfers to the original leaf by commutation with the selected $h_i$: freeze the word of steps used on this path and use its bijectivity, not injectivity of the parent map. Choose $k$ large enough to include the CHECK of every clause of the fixed constraint. The required radius is finite, independent of the finite model. Hence $\Pr(B\cap\mathrm{leaf})=o(1)$ and $\Pr(B)=o(1)$. This holds separately for every fixed constraint. By §2.3 every source machine therefore halts.

### 2.6 Finite approximants and the direction of reduction

Suppose all machines halt. Truncate at height $k$. Use $8^{k-j}$ disjoint toroidal panels of side $2^j$ at level $j=0,\ldots,k$, with $S,T$ cyclic steps, leaf flag at zero, boundaries at coordinate zero, and the indicated checkerboard parities above level zero. Group each eight sibling panels into the next one and map their pixels to the even-even pixels by doubling coordinates. For each index $i$ this prescription is a bijection from the union of the $i$th children onto **all** internal even-even pixels. Extend it to a permutation $h_i$ by any bijection of the complements. Give the top arbitrary child indices. The geometry rules hold off the top (no rule needs a child index of a parent to check the child's forward step). Use the product with a common finite model satisfying every constraint touched by these finite program prefixes; the common permutations act on this factor only. Run the program on each panel. At each pixel the accumulator acts within its common-model fiber by the currently accumulated word, so is a permutation. Put the actual clause truth bits on those fibers, and implement all colors using a new spare bit, separate from the marker bit in §2.3. All checks off the top succeed. The top occupies
\[
 4^k\big/\sum_{j=0}^k8^{k-j}4^j\le 2^{-k}.
\]
This is a sequence of honest finite permutation models. No single finite model for all levels is asserted. Together with §2.5 this proves Theorem H. $\square$

---

<a id="s3"></a>

## 3. Exact reduction: the table

Here and in §§4–6 we give a separate proof. It borrows the idea of representing a permutation by its action on long strings, and the composition and color checks of U/E. **It does not pass to a limit of different risk matrices.** The new ingredients are an entropy optimum attained by noisy signals, two kinds of posterior contacts, a local encoding of color data by a slope, and a rational adjustment of a Gibbs normalizer. They are needed because an error of even a millionth of a bit in a reduction is not a proof about equality.

**Theorem P (quantitative exact contact).** From a Boolean test one can compute a finite transitive rational excess-loss table, $D=1/4$, and positive rational numbers $r,L_*$, $L_*\ge1$, such that
\[
 R_J\ge r,\qquad 1-v\ \le\ L_*\sqrt{R_J-r},\qquad
 v=1\ \Longrightarrow\ R_J=r .
\]
In particular $R_J=r$ if and only if $v=1$, whether or not a finite model attains one. The actions here are unrestricted in number. No fixed input size is claimed.

### 3.1 Controls and weights

Use a set of distinct tested formal words $\mathcal W$ and a Boolean predicate $P$ on their fixed-point vector. Repeated words may simply be identified in $P$. Let $\mathcal O$ contain the empty word $1$, every generator, its formal inverse, and every literal prefix of a tested word. Never freely reduce names in this list. Retain the following relations $u=vw$:

* $u=u\,1$ for all names;
* $1=s\,s^{-1}$ for each generator;
* each prefix of length at least two as its previous prefix times its last letter.

A label $j$ here means an **internal color datum**, not the transmitted label. It assigns $c_w,b_w\in\{0,1,2\}$ to each tested word. Write $I_w=[c_w=b_w]$, $J=9^{|\mathcal W|}$ and index the data $0,\ldots,J-1$ lexicographically. Choose $q=2^k$ the smallest power of two at least $\max(32,2J)$. Work over the cyclic **set** $\mathbb Z/q$, not a field. Datum $j$ is represented by the affine symbol permutations
\[
 t\longmapsto (2j+1)t+\gamma\pmod q,\qquad \gamma\in\mathbb Z/q.
\]
Any two with different data agree at at most half the symbols: the kernel of multiplication by a nonzero residue has size at most $q/2$. Equal slopes and different intercepts never agree.

An input before the two final auxiliary alphabets has four **raw** letters $R_1,R_2,R_3,t$, and **signal** letters $A_\ell$, all $q$-ary. The latter are the fields $(u,i)$, $u\ne1$, $i\in\{1,2,3\}$, plus a marker $m$ with designated raw field $t$. For $(u,i)$ the designated field is $R_i$. Write $r(\ell)$ for the designation. There are $l=3(|\mathcal O|-1)+1$ signals; index them from zero in any fixed order. In expressions involving name $1$ use the raw field itself. Define
\[
 w_\ell=2^\ell,\quad a_\ell=A w_\ell,\quad A=64q,\quad
 S_a=\sum_\ell a_\ell,\quad G=\prod_\ell(1+w_\ell).
\]

We specify a polynomial $\Psi_j$ in flags $z_{u,i}\in[0,1]$, writing $z_i=z_{1,i}$. Start with
\[
 1-P((I_w)_w)+\sum_{w\in\mathcal W} I_w(z_{w,1}-z_1)^2 .
\]
Add the following terms, **each with its own distinct weight** $1,2,4,\ldots$:

1. $z_{u,1}z_{v,2}-z_{w,1}z_2$ for every retained relation $u=vw$;
2. $z_{u,1}z_{u,3}-z_1 z_3$ for every name $u$;
3. for each $w$ and each color $d$,
\[
 [b_w=d]\, z_{w,1}(z_{w,2}-z_{w,3})
 -[c_w=d]\, z_1(z_2-z_3).
\]

Let $K=1+|\mathcal W|+2\sum b$, summing the distinct weights $b$ just assigned. Thus $|\Psi_j|\le K$ (a color difference can cost two). Take
\[
 \epsilon=\frac1{1000 q K(l+1)G},\quad
 B=100(S_a+K+1),\quad T=2^{16(B+1)} .
\]
Append a free tag $z\in[T]$ to the input. The flag variables are not this tag. Denote the resulting main letter by $(R,A_{\rm sig},z)$; the scalar $A=64q$ will always be used without a subscript. All parameters are chosen before the blocklength or a model is known.

### 3.2 Posterior prices

For a distribution $p$ on $\mathbb Z/q$ put
\[
 d_U(p)=\|p-U_q\|_{\rm TV},\qquad
 V(p)=\min(1-\max_x p_x,\ d_U(p)-1/q),\qquad
 F(p)=\min(1,\max(0,2-4d_U(p))).
\]
Total variation is half the $\ell^1$ distance. Both parts of $V$ are 1-Lipschitz. $V$ equals zero at a point mass, $1/2$ at a fair pair of distinct symbols, and $-1/q$ at the uniform law. Use “pure” and “Latin” for an ordered $q$-tuple of identical letters and a tuple listing every letter once, respectively. Their flags $F$ are 0 and 1. Call a distribution **near** a prototype if within $1/q$ in total variation of a point mass or the uniform law; its flag is then that of the prototype. These neighborhoods are disjoint.

Each main question specifies distinct main letters and a height $H$. For support size $b\in\{2,q\}$ take $b$ actions, each costing $bH$ only on its own specified letter and zero elsewhere. Pad to $q$ actions by duplication, not by an all-zero action. Thus the Bayes loss for a question is $bH$ times the minimum of the specified probabilities, exactly $H$ at the uniform contact. Questions are the following finite list; duplicates are harmless.

* **Pair.** Two distinct main letters with identical entire raw tuple. The tags may coincide. Signals arbitrary. Use
\[
 H=B+\tfrac12\sum_\ell a_\ell [A_\ell\ne A'_\ell].
\]
* **Probe.** $q$ different tags, each raw field separately pure or Latin. Compute empirical distributions $p_D$ for each field $D$ across these roles. Use
\[
 H=B+\sum_\ell a_\ell\{V(p_{A_\ell})-V(p_{r(\ell)})\}+\epsilon\, \psi .
\]
If any signal is not near a prototype, take $\psi=-K$. Otherwise read the flags by $F$. For Latin $t$, look for an affine marker above agreeing with the observed $m$ on at least $q-1$ roles. If none exists use $\psi=K$; if one exists its datum is unique and use $\psi=\Psi_j$. For pure $t$, use $\psi=K$ if the marker flag is 1 and otherwise use $\psi=\min_j\Psi_j$.

Every height is in $(0,2B)$, because the oscillation of $V$ is at most $1+1/q$ and $\epsilon K<1$. Hence $g_{\rm main}$, the maximum over questions of Bayes loss, lies in $[0,2B]$, even though the individual prices can be much larger. Translations of each raw and signal field independently, and tag permutations, preserve the list up to relabeling. In particular translating $t$ or $m$ changes the permitted intercept, not the slope. Order the roles and include every order to transport action names unchanged.

### 3.3 Making the limiting rate rational

For each signal put
\[
 Z_\ell=1+(q-1)2^{-a_\ell},\quad
 \delta_\ell=(Z_\ell-1)/Z_\ell,\quad
 d_s=\sum_\ell a_\ell\delta_\ell,\quad Z_s=\prod_\ell Z_\ell .
\]
The distribution $N_\ell(c)$ on a signal has probability $1/Z_\ell$ at its center $c$ and $2^{-a_\ell}/Z_\ell$ elsewhere. Its entropy is $\log Z_\ell+a_\ell\delta_\ell$. Here and below logs are to base two. We have $\delta_\ell\le1/(8q)$, $d_s<1$, $1<Z_s<2$: indeed the sums of $q2^{-j}$ and $qj2^{-j}$ over integers $j\ge64q$ are respectively $q2^{1-64q}$ and $q(64q+1)2^{1-64q}$; the first is below $1/4$ and the product is bounded by the geometric series in that sum.

Take $h=2qB$ and
\[
 p_0=\frac{2/Z_s-1}{2^h-1},\quad
 Z_b=p_0+(1-p_0)2^{-h}=2^{1-h}/Z_s,\qquad
 d_b=\frac{h(1-p_0)2^{-h}}{Z_b}.
\]
Use a cyclic buffer alphabet of size $N$, the reduced denominator of $p_0$ (or any multiple of it). A guess $y$ costs $b(x-y)$, with $b=0$ on the first $Np_0$ residues starting at 0 and $h$ on the others. The normalizer of $2^{-b}$ is $NZ_b$ and its tilted mean is $d_b$. Since $p_0\le1/(2^h-1)$ and $Z_s-1\ge2^{-A}$ with $h>A+2$, we have $(1-p_0)Z_s\ge1$, so $d_b\ge h/2$. 

The final input appends this buffer. A question ignores it; each action is a main action **and** a buffer guess. Add their prices. Scaling all prices by $1/(4D_0)$ for
\[
 D_0=B+d_s+d_b
\]
puts them in $[0,1]$, since their sum is at most $2h\le4D_0$. The threshold is $D=1/4$. Every row has minimum zero. Bayes loss in original units is exactly $g_{\rm main}+g_b$ with $g_b(p)=\min_y E_p b(x-y)$. This remains true for correlated posteriors. The full input alphabet has size $M=q^{4+l}TN$. It is transitive, with buffer guesses translated as needed. Define
\[
 H_* =4k+\log T+\log Z_s+d_s+\log(NZ_b)+d_b,\qquad
 r=\log M-H_*=lk+h-1-d_s-d_b>0 .
\]
The right side is rational. The extra buffer is important: an arbitrary real-valued threshold would not prove the claimed arithmetic classification for rational inputs.

### 3.4 One-coordinate domination for arbitrary posteriors

For one coordinate allow any joint law of the main input and hidden centers $C_\ell$. Assume just that $C_m=(2j+1)t+\gamma$ for some **fixed** $j,\gamma$ at this coordinate. Write $p_D$ for its one-field marginals; evaluate $\Psi_j$ with flags of the **center** fields and the raw fields, using $F$. Then
\[
 \boxed{\quad g_{\rm main}\ \le\
 B+\sum_\ell a_\ell\{\Pr[A_\ell\ne C_\ell]+V(p_{C_\ell})-V(p_{r(\ell)})\}
 +\epsilon\Psi_j .\quad} \tag{3.1}
\]
There are no independence or injectivity assumptions on this law.

First verify the bound on a uniform contact, for its own question. The excess
\[
 E_\ell=\Pr[A_\ell\ne C_\ell]+V(p_{C_\ell})-V(p_{A_\ell})
\]
is nonnegative by coupling and the Lipschitz property. At a pair contact, if every center flag is zero then all cross terms vanish, the remaining terms are nonnegative, and $V(p_{A_\ell})$ is the half-disagreement. If a flag is positive, $d_U(p_{C_\ell})<1/2$ and $V(p_{C_\ell})=d_U(p_{C_\ell})-1/q$ since $\max p\le1/q+d_U(p)$. The error plus $V$ is then at least $d_U(p_{A_\ell})-1/q\ge1-3/q$, leaving more than $1/4$ extra on that field. This pays any adverse $\epsilon K$.

At a probe, $\psi=-K$ needs no check. If all signals are near but some center flag differs, there is again ample excess. For a signal near pure and a positive center flag the previous estimate applies since $d_U(p_A)\ge1-2/q$ and $V(p_A)\le1/q$. For a signal near uniform and center flag less than one, $d_U(p_C)>1/4$, hence $E_\ell\ge1/4-2/q$ using $V(p_C)\ge-1/q$ and $V(p_A)\le0$. These bounds pay $2\epsilon K$. With all flags equal, pure $t$ forces a pure center marker, so the minimum over data suffices. With Latin $t$ the center marker is uniform. If its actual affine map does not agree with the observed marker on at least $q-1$ roles, the mismatch probability is at least $2/q$. Since $V(p_{A_m})\le0$, this leaves $E_m\ge1/q$. Otherwise the datum was read correctly. This proves the contact bound.

For a general law and a fixed question of size $b$, put $u=b\min p(\text{specified letter})$. Remove a submeasure of mass $u$ uniform on its specified letters, preserving each conditional center law. For $u>0$ its normalization is a contact within TV $1-u$ of the original joint law. The right side of (3.1) has TV Lipschitz constant at most $3S_a+32\epsilon K$: an event costs one, either $V$ costs one, a flag costs four, and the displayed products, squares and differences cost at most 32 per weight. This constant is smaller than every height $H$ by the choice of $B$. Thus the right side is at least $H-(1-u)H=uH$, the Bayes loss of this question. If $u=0$ use positivity of the right side. Taking the maximum proves (3.1). The dominating expression applies to every question; the maximizer may change at every coordinate.

### 3.5 Attainment in the limit when $v=1$

Given a finite action on $[n]$, let $P_u$ transport a column by $(P_u x)_i=x_{\pi_u^{-1}(i)}$. For each tested word color each cycle properly on its nonloop edges using three colors (alternate two and use a third at the end if necessary), take the resulting column $c_w$, and put $b_w=P_w c_w$. Then $I_w$ is exactly the fixed-point indicator. These data prescribe $j_i$ independently of the raw records. All raw words are free. Take center columns $C_{u,r}=P_u R_r$ and $C_{m,i}=(2j_i+1)t_i$.

For **any** posterior on records, in (3.1) the $V$ differences sum to zero because each center marginal column is a permutation of the corresponding raw marginal column (with relabeled symbols for the marker). The same holds for flags. Thus every composition check sums to zero by $P_u=P_vP_w$, the color terms by $b_w=P_wc_w$, and the squared differences vanish on marked fixed points. The remaining sum is just $n$ times the test defect $\alpha$.

Repeat the action to arbitrarily large multiples. For every raw word let each signal have an error pattern of a fixed type tending to $N_\ell(0)$, and the buffer a type tending to the tilt $2^{-b}/(NZ_b)$ relative to guess zero, with arbitrary tags. In rounding each type, choose one designated zero-cost symbol $x_0$; assign **every** symbol $x\ne x_0$ the count $\lfloor n p_x\rfloor$, including the other zero-cost symbols. Assign the remainder to $x_0$. This preserves convergence as well as the cost bound; concentrating the entire zero-cost mass at $x_0$ would generally lose a nonvanishing entropy term. Thus the total extra loss is at most $n(d_s+d_b)$ and the family exponent tends to $H_*$. In this paragraph $n$ can denote the repeated length. Equation (3.1) and the one-label criterion give budget $D_0+\epsilon\alpha$. Add $\lceil n\epsilon\alpha/D_0\rceil$ fixed coordinates and take the repetition limit. Transitive covering gives
\[
 R_J\le \log M-\frac{H_*}{1+\epsilon\alpha/D_0}.
\]
For $v=1$ take finite actions with $\alpha\to0$. This uses one table and exact budgets throughout, not a change of alphabet as $n$ grows. $\square$

---

<a id="s4"></a>

## 4. Converse I: forcing the entropy optimum

We work at the unscaled budget $D_0$. Every assertion below concerns an arbitrary **single** feasible family $\mathcal B$ of length $n$. Equip it with the uniform law solely for counting. Let $R,A_{\rm sig},Z,Y$ denote the raw, signal, tag and buffer words, and $X=(R,A_{\rm sig},Z)$. Define
\[
 g_* = H_*-\tfrac1n\log|\mathcal B|.
\]
This is a cardinality deficit, not a distortion. We first prove $g_*\ge0$, then show that $g_*\le u^2$ ($0<u\le1$) forces a genuine finite action of defect at most an explicit constant times $u$.

### 4.1 Two elementary entropy bounds

If $N$ is a law proportional to $2^{-c}$, then
\[
 H(p)-E_p c=\log\sum_x 2^{-c(x)}-D_{\rm KL}(p\Vert N).
\]
We use $D_{\rm KL}\ge2\|p-N\|_{\rm TV}^2$ in bits. For completeness, summing over the set of positive differences and its complement can only decrease divergence by convexity of $x\ln x$; the resulting binary divergence as a function of the first probability has second derivative at least $4/\ln 2$ and vanishes to first order at equality. Endpoints follow by limits. In particular
\[
 g_b(p)\ge H(p)-\log(N Z_b).
\]
Here $N$ in the latter formula is the buffer size. For **any ensemble of posteriors on main words with mean the law of $X$**, lift each by the original conditional buffer law given $X$. The label criterion applies to each lift. Within each lifted law $\lambda$, $\sum_i H_\lambda(Y_i)\ge H_\lambda(Y)\ge H_\lambda(Y\mid X)$ by nonnegative divergence. **Because the kernel is the same**, the ensemble mean of the last term equals $H(Y\mid X)$ by linearity in the main-word marginal. Consequently
\[
 E_{\rm ensemble}\sum_i g_{\rm main}(p_i)
 \le nD_0-H(Y\mid X)+n\log(NZ_b). \tag{4.1}
\]
This is why the buffer can have arbitrary correlations with the signal; we cannot charge its equilibrium loss separately to every word.

### 4.2 A causal coupling used only in the proof

Draw one raw word. Conditional on it draw two copies of the signals, then the tags, in the same fixed scalar order. At each step the two required marginals $p,p'$ are the conditional laws given the respective single-copy past. Couple them as follows, using only the two pasts. This procedure preserves both full laws by the chain rule.

* For a signal of weight $a=a_\ell$, if a symbol $c$ has probabilities at least $3/4$ on **both** sides, give all non-$c$ symbols their prescribed probabilities opposite $c$, with the residual mass on $(c,c)$. Then the probability of disagreement is $(1-p_c)+(1-p'_c)$. The nonnegative slack
\[
 L=\log Z_\ell-\frac{H(p)+H(p')}{2}+
                   \frac a2\Pr[\text{disagree}]
\]
is the average of the divergences to $N_\ell(c)$. Otherwise use independence. In this case the scalar product of the two laws is at most $3/4$: either a maximum is that small, or the two larger maxima are at different symbols, giving at most $1/2$. Hence $L\ge a/8-\log q\ge1$. Call such a step exceptional.
* For a tag, if both maxima are at most $1/4$, couple off the diagonal. For example the transportation constraints hold because a singleton has all columns except its own as neighbors, of total mass at least the demand, and any larger set has all columns. For a direct proof, start from a coupling minimizing diagonal mass. Any positive mass at $(j,j)$ can be reduced by swapping with a positive entry outside row and column $j$ (which must exist if $p_j+p'_j<1$), reducing rather than increasing diagonal mass. Otherwise use independence and call the step exceptional. The slack
\[
 L=\log T-B-\frac{H(p)+H(p')}{2}+ B\Pr[\text{disagree}]
\]
is the average divergence to uniform in the first case. In the exceptional case a distribution with largest atom $>1/4$ has entropy at most $1+\tfrac34\log T$ (separate this atom), so $L\ge(\log T)/8-1/2-B\ge1$.

Take as posterior the equal mixture of the two main words in a realization of this process. At a position with unequal tags the pair contact charges $B$ plus the weighted half-disagreements. At equal tags the pair contact still applies when the signals differ. For identical main letters the signal term is zero. Thus we may always charge
\[
 B[Z_i\ne Z'_i]+\tfrac12\sum_\ell a_\ell[A_{\ell i}\ne A'_{\ell i}].
\]
The ensemble has the required mean. Sum the slacks in expectation and use (4.1) and the entropy chain rule. This gives the finite, nonasymptotic inequality
\[
 n g_*\ \ge\ 4nk-H(R)+\sum_{\rm steps} E L\ \ge\ 0. \tag{4.2}
\]
In particular the two-sided dependence in the coupling is not a restriction on the operational decoder. The model is still J.

### 4.3 Why a center cannot depend substantially on the signal history

Condition on each raw word for now. In the preceding signal coupling, past functions on the two sides have absolute correlation at most $1/3$. Here and below this means $|\mathrm{Cov}(f,g)|\le\tfrac13\sqrt{\mathrm{Var}(f)\mathrm{Var}(g)}$, including zero variances. Indeed in the common-center case, the events of deviating from $c$ are disjoint, with probabilities $\alpha,\beta\le1/4$. Conditional means on those events determine the covariance; explicitly, it is minus $\alpha\beta$ times the product of the changes of mean from the center values. The variances dominate $\alpha(1-\alpha)$ and $\beta(1-\beta)$ times the squared changes, respectively. The ratio is at most $\sqrt{\alpha\beta/((1-\alpha)(1-\beta))}\le1/3$. Independence gives zero. To pass to the whole past, expand the two functions in differences of successive conditional means in their own histories. The conditional marginals given the joint past depend on their own past only. Cross terms from different times therefore vanish. On an equal-time term apply the conditional inequality just proved and then Cauchy–Schwarz over histories and steps; the sums of the squared differences have expectations equal to the variances. This proof needs no such property of the later tag coupling.

For a signal step choose its conditional modal letter with fixed tie breaking. In the two copies these modes agree whenever the step is not exceptional. If their common conditional-on-raw marginal distribution is $p$, summing the correlation inequality over symbol indicators gives
\[
 \Pr[\text{modes differ}\mid R]\ \ge\
 \tfrac23(1-\sum p_c^2)\ \ge\ \tfrac23(1-\max p_c).
\]
Choose the most frequent such mode as $C_{\ell i}(R)$, a **deterministic** function of the raw word. In expectation the number of changes needed from the history modes to these centers is at most $2ng_*$. This rules out a hidden sequential choice of an exponentially rich family of centers.

Suppose $g_*\le u^2$, $0<u\le1$. On ordinary signal steps the expected TV distance of the first conditional law from the noise law at its own mode is bounded on summing by $n\sqrt{l}\,u$ by (4.2), the divergence inequality and Cauchy–Schwarz. Indeed the sum of first-side divergences on these histories is at most $2nu^2$. Exceptional steps contribute at most $nu^2$; changing centers adds at most $2nu^2$. Thus the sum of expected distances to $N_\ell(C_{\ell i}(R))$ is at most $n(l+3)u$. For tags the analogous sum to uniform is at most $2nu$. The divergence of $R$ from the uniform $4n$-letter product law is at most $nu^2$, so sequentially coupling its conditional marginals to uniforms costs at most $2nu$ expected unequal raw letters.

In particular there is a coupling of a true main word and the following ideal one, differing in at most $n(l+7)u$ positions in expectation:

1. Draw $X^0$ uniform on the $4n$ raw coordinates. Draw $R$ from the conditional kernel of the raw coupling given $X^0$, using an independent finite random seed. Such a seed exists by taking a product of the finitely many kernel laws, choosing the entry indexed by $X^0$. Use $X^0$ as the ideal raw word.
2. Use $C_{\ell i}(R)$ as centers. Given the centers, apply the product noise laws and take independent uniform tags. At each step one can maximally couple the actual conditional law and the prescribed ideal law, keeping both marginal laws correct given the respective pasts and raw data. The union bound gives the preceding estimate.

Keep the seed in this description; replacing the raw word by a nearby uniform word **inside an arbitrary function** without it would not be valid. Also, by the Gibbs bound applied to each conditional law with its frozen center,
\[
 H(X)\le n(4k+\log T+\log Z_s+d_s)+ n S_a(l+3)u.
\]
Substitute $H(Y\mid X)=\log|\mathcal B|-H(X)$ in (4.1). For every permitted ensemble its left side is at most
\[
 n(B+d_s)+n\{1+S_a(l+3)\}u. \tag{4.3}
\]

### 4.4 All directions may be tested with the same maps

Select any joint law of $q$ ideal uniform raw words with each slot (one raw field, one position) either pure or Latin across the roles. Each word must separately have the uniform product law. Use independent seeds for the roles. At each position and signal field arrange the errors so that **at most one role errs**: choose each role with probability $\delta_\ell$, none with probability $1-q\delta_\ell$, and if chosen replace its symbol uniformly among all other symbols. This gives each role the required independent scalar noises by independent choices across slots. Use a uniformly random ordered list of $q$ distinct tags per position independently. Lift by the conditional law of the true main word given all ideal data (including the raw draw and seed) from the one-role coupling above; apply this kernel separately to each role. The uniform posterior on these $q$ true words has mean the true main law, so (4.3) holds for this ensemble. An ideal probe affected by some discrepancy loses at most $2B$; the expected number affected is at most $qn(l+7)u$.

Write $p_{D,i}$ for empirical distributions across the ideal roles and $\psi_i$ for the price flags of §3.2. We have proved, for **every** such joint raw law,
\[
 \frac1n E\sum_i\left[
  \sum_\ell a_\ell\{V(p_{A_\ell,i})-V(p_{r(\ell),i})-\delta_\ell\}
   +\epsilon\psi_i\right]\ \le\ e,\qquad
 e=[1+S_a(l+3)+2Bq(l+7)]u. \tag{4.4}
\]
If the center tuple in a field is pure or Latin, one error raises $V$ by exactly $1/q$ and does not change the flag. Its expected $V$ after noise is its original $V$ plus $\delta_\ell$. If the center tuple is not Latin, its empirical distribution before noise has $V\ge0$ by the $1/q$ grid. Its expected $V$ is at least $-\delta_\ell$, even if it is neither prototype.

Finally, replacing the center maps on a total of $nD'$ expected scalar rows under the uniform **one-role** law increases the usable right side of (4.4) by at most $2BqD'$. Couple unchanged rows with identical noise, apply the union bound across the $q$ roles, and compare the two heights in $[0,2B]$. This observation applies even when the directions are chosen after examining the maps. $\square$

---

<a id="s5"></a>

## 5. Converse II: recovering a finite action

In this chapter a row is a signal field and a position. Distances between permutations are fractions of points on which they disagree. Every error below is per original position, not per bit of the table description.

### 5.1 A finite, dimension-free coloring lemma

**Lemma.** Let $X$ be uniform on $[q]^d$, $q\ge32$, $d\ge1$. Conditional on $X$, choose $X'$ by replacing each symbol independently by a uniform different one. Let $\xi,\xi'$ be independent copies of a seed, independent of the two words. For a $q$-valued function $f$ put
\[
 \eta=\Pr[f(X,\xi)=f(X',\xi')].
\]
There is a coordinate $i$ and a permutation $\sigma$ of the symbols with
$\Pr[f(X,\xi)\ne \sigma(X_i)]\le C_d\eta$ where **$C_d=10^5q^2$ is independent of the dimension**.

**Proof.** Use the unit vector of the output, denoted by $Y$. Its squared norm is one. Take an orthonormal basis consisting of the constant and zero-mean functions in each input coordinate and seed, and their tensor products. The conditional expectation operator for the pair has eigenvalues $1$ on constants, $(-1/(q-1))^j$ on products involving $j$ nonconstant coordinates but not the seed, and zero for any term nonconstant on the seed. This follows by averaging a mean-zero function over all symbols other than the current one. Set $\lambda=1/(q-1)$. Let $\mu=EY$, let $W_i$ be the squared $L^2$ norm of the one-coordinate projection $g_i$, and put $W=\sum W_i$. For the residual squared norm $e_0$ after projection to $L=\mu+\sum g_i$,
\[
 \eta\ge(1+\lambda)\|\mu-U_q\|_2^2+(\lambda-\lambda^3)e_0 .
\]
Indeed expand $E\langle Y,Y'\rangle$, use the lower eigenvalue $-\lambda^3$ on the residual and $\|\mu\|^2=1/q+\|\mu-U_q\|^2$. Thus $e_0\le2q\eta$. We may suppose $\eta<1/C_d$, else there is nothing to prove. In particular $W>3/4$.

Split the coordinates into two blocks $S,T$ and take two independent draws of each block to form a rectangle. Attach fresh seeds at the four corners. The alternating sum of $L$ vanishes. The probability that the alternating sum of $Y$ is nonzero is at most $16e_0$: a nonzero integer vector has squared norm at least one, and the expected squared norm of the four residual terms combined is at most $16e_0$. If both edges out of the first corner change its categorical value, the alternating sum cannot be zero. On the edge resampling $S$, the probability of a value change is at least $W_S=\sum_{i\in S} W_i$ by expanding the conditional variance (resample also the seed). The edge difference of $L$ is within $1/4$ of that of $Y$ except with probability at most $64e_0$, by the second moment bound. Therefore it has norm $>1/2$ with probability at least $W_S-64e_0$. The two edge differences of $L$ are independent because they depend on disjoint block pairs. If both have norm $>1/2$, both $Y$ edges change except on the union of the two approximation failures. Combining these bounds gives $W_S W_T\le272e_0$ (truncate negative lower bounds at zero).

Under a fair random split $E W_S W_T=(W^2-\sum W_i^2)/4\ge W(W-\max W_i)/4$. Hence $W-\max W_i\le1500e_0$. Choose a maximizing coordinate. The modal prediction from it errs with probability at most $1501e_0$, since $1-\max p\le1-\sum p^2$ and the remaining conditional variance is at most this much. This predictor cannot miss a symbol: each true symbol has mass at least $1/q-\sqrt\eta>1/(2q)$, whereas $1501e_0<1/(2q)$. A surjection on $q$ symbols is a permutation. The asserted constant covers this error. $\square$

### 5.2 All-Latin test and the assignment to coordinates

In (4.4) use independent uniformly random Latin lists in **all** raw slots. Each pair of roles has the law in the lemma. Conditional on the center tuples, a Latin output field has zero expected main difference after the subtraction of $\delta_\ell$. A non-Latin one contributes at least
$a_\ell(1/q-2\delta_\ell)\ge a_\ell/(2q)$ in expectation. With all fields Latin at a position, $\psi_i$ is nonnegative: all flags are one and only potential rejection or the invalid-marker charge remains. Otherwise it is at least $-K$. Therefore the sum of non-Latin probabilities over rows divided by $n$ is at most $4qe/A$. A collision of the first two roles implies non-Latin. Apply the lemma and (4.4)'s replacement rule. We may now take each center row to be a symbol permutation of **one** raw slot, at right side
\[
 e_1=e+2Bq C_d\,4qe/A. \tag{5.1}
\]

Fix arbitrary masks of raw slots, taking a uniform Latin list on each selected slot and a common uniform symbol elsewhere, independently across slots. Denote the bits by $z_{ri}$ for raw field $r$ at position $i$, including the fourth (marker source) field. Now every center is pure or Latin. Its post-noise flag equals the selected bit of the raw slot it reads. At each raw slot let $L_{ri}$ be the total weights $w_\ell$ of the reading rows; put $T_r=\sum_{\ell:r(\ell)=r}w_\ell$. Equation (4.4) becomes
\[
 \frac A q\sum_{ri}(T_r-L_{ri})z_{ri}
       +\epsilon E\sum_i\psi_i\ \le\ n e_1. \tag{5.2}
\]
Let $P_+=\sum(L_{ri}-T_r)_+=\sum(T_r-L_{ri})_+$ by equal total weights.

**Repair lemma.** At most $lG P_+$ row reassignments suffice to make each field read its designated raw column by a permutation of the $n$ positions. Process weights from largest down. Remove each already corrected layer from both actual and target loads. The remaining target in a wrong column is at most $w-1$, in the designated column at most $2w-1$. Thus $h$ copies of the current weight $w$ in a wrong slot force positive excess at least $h$, and $h\ge2$ in a correct slot force at least $h-1$. Reassign just these extra copies to omitted slots. They are equal in number since the field has $n$ rows. Total positive excess increases by at most a factor $1+w$ (one move can add at most $w$), and removing the corrected weights does not change it. This proves the bound. Symbol permutations can be retained.

To bound the cost **before** actually repairing, activate in turn only one raw column, selecting its positive-deficit slots. At a position where no row needs to change, all cross terms vanish because every product uses two distinct designated raw columns. Rejection and fixed-point terms are nonnegative. The marker can also give $K$, never a negative exceptional charge: every field is near. Hence each such test has $E\sum\psi_i\ge-KlG P_+$. Summing the four tests and absorbing $4\epsilon KlG P_+$ gives
\[
 P_+/n\le8q e_1/A,\qquad
 e_2=e_1+2Bq lG\,8q e_1/A. \tag{5.3}
\]
This is the new bound after repair. The coefficient was chosen **before** seeing the maps. Merely fixing a small constant perturbation without the absorption would lose the equality theorem.

### 5.3 Reading the color datum rather than presupposing it

Now the main differences cancel after summation **in conditional expectation over the noise** for every mask. Denote by $P_{u,r}$ the positional permutations in transport notation and by $P_m$ the marker one. Output symbol permutations do not change the flags. Vary only the fourth raw mask $z_t$. Cross terms vanish and the remaining scores are nonnegative. Where $P_m z_t\ne z_t$, the marker is Latin at a pure source or pure at a Latin source, up to one error. In the latter case no affine map can agree on $q-1$ roles since $q\ge32$. Both cases cost $K$. Randomizing the selected subset by fair independent bits detects each moved position with probability $1/2$. Hence we may reset $P_m$ to identity, at bound
\[
 e_3=e_2+2Bq\,2e_2/(\epsilon K). \tag{5.4}
\]
Use all-Latin again. A marker symbol permutation which is not one of the allowed affine maps differs from each such map in at least two symbols. When the marker incurs no error, of probability $1-q\delta_m\ge1/2$, it pays $K$. With a single error it still pays nonnegative cost. A valid affine datum failing the predicate pays one regardless of that error. Thus the fraction of invalid or rejecting positions is at most $2 e_3/\epsilon$. Replace invalid symbol permutations by an arbitrary allowed one. At most this same fraction can now reject. The new bound is
\[
 e_4=e_3+2Bq\,2e_3/\epsilon,\qquad \nu=e_4/\epsilon. \tag{5.5}
\]
Keep the fourth raw column Latin in all subsequent masks. Although the tag, the order of the roles and the raw symbols may vary, every position now exposes a **fixed** $j_i$, unchanged by any allowed single error. In particular the bits used for the acceptance predicate cannot be chosen anew for different masks.

### 5.4 Composition, inverse and fixed points

Use $P_{1,r}$ equal to the identity. Let $z_1,z_2,z_3$ be any bit columns of length $n$ and put $z_{u,r}=P_{u,r}z_r$. With the now-fixed color data write $C(z)$ for the **sum**, not average, of all weighted cross terms at all positions. Let $Z(z_1)$ be the sum of the fixed-point squares and $D_{\rm fail}$ the count failing the color predicate. The probe inequalities say
\[
 D_{\rm fail}+Z(z_1)+C(z)\le n\nu .
\]
Complement **both** $z_2,z_3$. Each composition term changes sign after summation because a positional permutation preserves a column sum. The color differences change sign pointwise. Thus $D_{\rm fail}+Z\le n\nu$ and $|C|\le n\nu$. In particular an $I_w=1$ position where $P_{w,1}$ reads a different index is detected with probability $1/2$ under fair $z_1$, so the fraction of such false positives for each word is at most $2\nu$.

Set $z_3=0$. Then $C=z_1^\top H z_2$ for the weighted sum of the matrices
\[
 P_{u,1}^{\top}P_{v,2}-P_{w,1}^{\top},
 \qquad
 P_{w,1}^{\top}\operatorname{diag}([b_w=d])P_{w,2}
             -\operatorname{diag}([c_w=d]).
\]
Zeroing $z_2$ instead gives the column-three comparisons with the opposite color sign. Each individual entry in a summand is $0,\pm1$, so zero in the weighted sum forces zero in every summand there, by the largest nonzero power of two. For each $z_2$, test positive and negative row indicators as $z_1$ to get $\|Hz_2\|_1\le2n\nu$. Each nonzero integer row gives a nonzero value with probability at least $1/2$ on a uniform bit vector, by conditioning on all but one nonzero coefficient. There are at most $4n\nu$ nonzero rows. The same calculation applies to column three.

Rows of a product of permutation matrices disagree on exactly the normalized Hamming distance times $n$, invariant under multiplication and inversion. We obtain
\[
 d(\pi_{u,1},\pi_{v,2}\pi_{w,1})\le4\nu,\quad
 d(\pi_{u,1},\pi_{u,2})\le4\nu,\quad
 d(\pi_{u,1},\pi_{u,3})\le4\nu .
\]
The second uses $u=u\,1$. Write $\pi_u=\pi_{u,1}$. Then $d(\pi_u,\pi_v\pi_w)\le8\nu$. From the inverse relations and then induction over literal prefixes, for the actual word $\sigma_w$ evaluated from the recovered generator permutations we have $d(\pi_w,\sigma_w)\le16|w|\nu$.

For each color, multiply the color matrix by the all-ones vector: outside its at most $4n\nu$ exceptional rows, $P_{w,1}^\top[b_w=d]=[c_w=d]$. Thus among the fixed points of $\pi_w$, at most $12n\nu$ have $I_w=0$. This is the needed **no missed fixed points** direction. Passing to $\sigma_w$ changes at most $16|w|\nu$ of the positions in fraction. Taking the union over words and adding the direct rejection fraction proves that the finite action has defect at most
\[
 \left[2+\sum_{w\in\mathcal W}(14+16|w|)\right]\nu . \tag{5.6}
\]
One unit in the first constant would suffice.

### 5.5 Effective uniform modulus and conclusion

Define $L_*$ to be the maximum of one and the right side of (5.6) evaluated via (4.4), (5.1), (5.3)–(5.5) with $u=1$. These are rational operations. The unmaximized expression is linear in $u$. Taking $u=\sqrt{g_*}$ when $0<g_*\le1$, and arbitrarily small positive $u$ when $g_*=0$, proves $1-v\le L_*\sqrt{g_*}$; for $g_*>1$ it is trivial. Consequently **every** feasible label satisfies
\[
 \tfrac1n\log|\mathcal B|\le H_*-\big((1-v)/L_*\big)^2 .
\]
A union of $K_n$ such labels covers $M^n$ inputs. Division by $n$ and the infimum over lengths give the lower bound in Theorem P. The other direction was §3.5. No code can evade this argument by using a vanishing fraction of exceptional positions, by correlating labels across nominal blocks or by a specially chosen subsequence. $\square$

---

<a id="s6"></a>

## 6. Keeping the comparison threshold fixed

The gap in Theorem P is measured at an input-dependent rational $r$. Even an arbitrarily small **fixed** error in either direction in compressing the rate would not preserve equality. We give an exact scaling argument instead.

**Theorem F (fixed rational section).** Fix **any** rational $r_0>0$. The test can be mapped to a rational table with budget $1/4$ and $R_J\ge r_0$, attaining $r_0$ exactly when $v=1$. The input is transitive, with unrestricted numbers of questions and actions. As in P, the source is the full test, not a finite sample of its models.

### 6.1 A passive action and a new buffer

Keep the main letters and questions of §3, of input size $M_0=q^{4+l}T$, and replace only the buffer and normalization. Use
\[
 h=2^{14}qB+\lceil4r_0\rceil,\quad
 Z_b=2^{1-h}/Z_s,\quad p_0=(Z_b-2^{-2h})/(1-2^{-2h}).
\]
Use the cyclic construction of §3.3 with zero fraction $p_0$ (with $N$ any multiple of its reduced denominator), positive cost **$2h$**, and let $d_b=2h(1-p_0)2^{-2h}/Z_b$. Here $0<p_0<Z_b$, $2^{-h}<Z_b<2^{1-h}$, and $d_b<1$. Put
\[
 C_s=lk-\log Z_s,\quad C=B+C_s,\quad C_b=-\log Z_b,\quad
 P_0=C+C_b=B+lk+h-1,\quad
 r_a=C_s-d_s,\qquad r_f=P_0-B-d_s-d_b.
\]
Note $0<r_a< B$ and $r_f=r_a+C_b-d_b>r_0$. $C_s,C_b$ need not be rational separately, but $P_0,r_f$ are rational.

Allow the active action (main response and buffer guess, prices added) or one extra passive action costing $P_0$ on every input. This is not an arbitrarily powerful refusal: its exact price is part of the table. Divide all prices by $4(P_0-r_0)$, thus specifying budget $1/4$. Indeed $2qB+2h\le 4(P_0-r_0)$ and the row minimum is zero. In unscaled units the Bayes loss is
\[
 \min(P_0,\ g_{\rm main}+g_b).
\]
For $v=1$ the proof of §3.5 on active coordinates achieves rate at most $r_f$ at budget $B+d_s+d_b=P_0-r_f$. On a rational fraction $r_0/r_f$ use these codes, elsewhere the passive action, repeating to clear denominators. This yields $R_J\le r_0$. No limit of approximate-budget codes is needed.

### 6.2 A penalty for disagreeing on when to be active

Consider any feasible family with the uniform counting law. Denote its main and buffer words by $X,Y$, and set
\[
 s=\log(M_0N)-\tfrac1n\log|\mathcal B|-r_0 .
\]
For each main word $x$ in the projection and coordinate $i$, let $p$ be the law of $Y_i$ given the **entire** $x$. Put
\[
 b_p=g_b(p),\quad l_p=H(p)-\log(NZ_b),\quad
 \theta_i(x)=[b_p\le h],\quad H_0=h/8 .
\]
The Gibbs bound gives $l_p\le b_p$ and $l_p\le C_b$. Some translate of the zero set has mass $1-b_p/(2h)$ (an optimal guess). Separating it from the rest gives
\[
 C_b-l_p=\log N-H(p)
 \ \ge\ (1-b_p/(2h))\log(1/p_0)-1
 \ \ge\ (1-b_p/(2h))C_b-1 .
\]
Thus when active $C_b-l_p\ge(h-1)/2-1$, and when passive $b_p-l_p\ge b_p(1-C_b/(2h))-1\ge h/2-1$. In the latter case also $b_p-l_p\ge C_b-l_p$ since $b_p>h>C_b$. For every $0\le g\le2B$, writing $\theta=\theta_i(x)$ and $J_p=(1-\theta)(C_b-l_p)/4$, it follows that
\[
 \begin{split}
 g+b_p &\ge l_p+C+\theta(g-C)+(1-\theta)H_0+J_p,\\
 P_0 &\ge l_p+C+\theta(g-C)+\theta H_0+J_p .
 \end{split}
\]
For the first inequality in the passive case average the two lower bounds on $b_p-l_p$; $h/4-1/2\ge C+H_0$. In an ensemble of posteriors on main words with mean the law of $X$, lift each by the actual conditional law of $Y$. Inside a posterior, use $g=g_{\rm main}$ of its current marginal and $\bar\theta_i=E[\theta_i(x)]$ under that posterior. Concavity of $g_b$, then the two estimates, then the minimum over branches give
\[
 E\sum_i\{\bar\theta_i(g_i-C)+H_0\min(\bar\theta_i,1-\bar\theta_i)\}
       +\Gamma\ \le\ H(X)-n\log M_0+ns, \tag{6.1}
\]
where
\[
 \Gamma=\sum_i H(Y_i\mid X)-H(Y\mid X)+
          \tfrac14 E\sum_i(1-\theta_i(X))(\log N-H(p_i(X)))\ge0 .
\]
Indeed the expected sum of $l_p$ is $\sum_i H(Y_i\mid X)-n\log(NZ_b)$. This is a per-label bound for the actual minimum. It does **not** assume that a decoder's choice of mode is independent of the question string.

### 6.3 From arbitrary masks to a raw-dependent mask

For each raw word $R$ let $S_i(R)$ be the more probable bit of $\theta_i(X)$ conditional on $R$, with ties fixed. Use the two-copy construction of §4.2 conditional on that $R$. At positions with $S_i=1$ use its signal and tag couplings; at the other positions take conditional independence at each step. For the ordinary tag steps we now specify a low-correlation coupling. With both maxima $\le1/4$, reserve $p_j p'_k/2$ on $j\ne k$. The residual row and column masses at a common symbol sum to at most $5/16$, below the remaining total of at least $1/2$; the off-diagonal argument of §4.2 completes the coupling. For standardized real functions $f,g$ the expected squared difference under this coupling is at least half of its off-diagonal expectation under independence. The independent total is two and its diagonal part is at most
$2\sum_j p_j p'_j(f_j^2+g_j^2)\le1$.
Thus the correlation is at most $3/4$; replacing $g$ by $-g$ bounds the opposite sign. The history argument of §4.3 now applies to **all** main fields conditional on $R$, with bound $3/4$.

Let $p_i^{\rm diff}$ be the conditional probability of disagreement of the two copies of $\theta_i$. If the less probable bit has conditional probability $m_i$, then
$p_i^{\rm diff}\ge 2(1-3/4)m_i(1-m_i)\ge m_i/4$.
In (6.1) under the pair ensemble the penalty contributes $(H_0/2)p_i^{\rm diff}$ and replacing $\bar\theta_i$ by $S_i$ in its other term costs at most $2B m_i\le8B p_i^{\rm diff}$. Since $H_0/2-8B\ge1$, the inequality still holds with the replacement and penalty $p_i^{\rm diff}$. At active positions bound $g_i$ from below by the tag and signal charges of §4.2, while at passive ones it drops out. At an active position the identity
\[
 \log T-B+\sum_\ell\log Z_\ell+C=\log T+lk
\]
is exact. At inactive positions simply bound each scalar entropy by its log alphabet size. Rearranging (6.1) gives
\[
 ns\ge \Gamma+4nk-H(R)+\sum_{\rm active} E L+
       \sum_{\rm passive} E(\log|\text{alphabet}|-H(p))+
       \sum_i E p_i^{\rm diff}. \tag{6.2}
\]
The active and passive sums include the corresponding indicators inside expectation, and the passive conditional entropy is that of one side, equivalently the average of the two in expectation. This proves $s\ge0$ and hence $R_J\ge r_0$.

### 6.4 Near equality forces common active positions

We make the estimates effective. In the construction one may choose **any** rational $r_t\in[r_0/2,r_0]$, leaving $h$ and the raw table fixed. The newly emitted table divides all costs by $4(P_0-r_t)$; the normalized budget is still $1/4$, its raw equivalent is $P_0-r_t$, and the time-sharing fraction becomes $r_t/r_f$. These are different tables, not competing equalities for a single table. In the preceding formulas then use $s=\log(M_0N)-\log|\mathcal B|/n-r_t$. Write $D_1$ for any integer upper bound on the bit length of $M_0N$, so $\log(M_0N)\le D_1$. Suppose $s\le u^2$, $0<u\le1$.

By (6.2), $E\sum_i|\theta_i(X)-S_i(R)|\le4ns$. The total entropy deficit of the main law from uniform is at most $ns+(lk+\log T) E\sum_i S_i$ by charging active steps their full log alphabet sizes. The buffer deficit $n\log N-H(Y\mid X)$ is at most $4ns+\log N(E\sum_i S_i+4ns)$ by $\Gamma$ and this mask disagreement bound. Adding the two deficits gives $n(r_t+s)$. Hence
\[
 n^{-1} E\sum_i S_i\ \ge\ (r_0/2-(5+4D_1)u)/D_1. \tag{6.3}
\]
This is the use of a **positive** target rate.

Repeat §4.3 with correlation $3/4$ (the factor $2$ for the mode estimate becomes $4$). We obtain, at expected Hamming cost at most $n(l+9)u$, an ideal main word with:

* uniform independent raw slots and an independent seed determining a coupled true raw word $R$, thus also $S_i(R)$;
* conditional on this raw data and seed, independent noise around deterministic centers on active positions, independent uniform signals on passive ones, and independent uniform tags everywhere.

Indeed the signal TV sum is bounded by $n(\sqrt l+1+4)u$: the three contributions are pooled ordinary active and passive divergences, at most $nu^2$ for exceptional steps, and $4nu^2$ for mode changes. Tags cost at most $2nu$ and raw at most $2nu$. The conditional entropy bound as in §4.3 gives
\[
 H(X)\le n\log M_0-r_a E\sum_i S_i+nS_a(l+5)u .
\]

Use the all-Latin coupling on the uniform raw slots and independent seeds. Couple ideal errors across roles on active fields by the disjoint-error rule (draw the role index among all $q$, ignore its error if passive, and use independent uniforms for passive fields). Use distinct uniform tags. Lift to the true main law. Replacing the averages of $\theta_i$ in (6.1) by the corresponding $\bar S_i$ costs at most $4ns(2B+H_0)$. Replacing the remaining main prices by the ideal probe lower bounds costs at most $2Bqn(l+9)u$. Therefore
\[
 E\sum_i[\bar S_i(H_i-B-d_s)+H_0\min(\bar S_i,1-\bar S_i)]\le n E_0u,
 \quad E_0=1+S_a(l+5)+4(2B+H_0)+2Bq(l+9).
\]
Here $H_i$ is the probe height. Where all roles are active the expected first term conditional on the raw and seed tuples is nonnegative by §5.2. Where none is active the terms vanish. At a mixed coordinate the penalty is at least $H_0/q$ and the first term is at least $-2B$. Since $H_0/q>2B+1$, there are at most $n E_0 u$ mixed coordinates in expectation.

For the first two roles, each mask bit is the same Boolean function of a uniform raw word and a seed. The largest nonconstant eigenvalue in §5.1 is at most $(q-1)^{-2}$. Thus their disagreement probability is at least $2(1-(q-1)^{-2})p_i(1-p_i)$ with $p_i=\Pr(S_i=1)$. The sum is at most $n E_0 u$. Rounding the $p_i$ to the nearer endpoint gives a **single deterministic subset** $S$ with $E|S\triangle S(R)|\le2n E_0 u$. By (6.3), for
\[
 u\le u_0=\min\left(1,\frac{r_0}{4(5+4D_1)},\frac{r_0}{16D_1 E_0}\right)
 \quad\text{we have}\quad |S|/n\ge c=r_0/(8D_1)>0 .
\]

### 6.5 Extraction on the active subset

For arbitrary probe couplings of the uniform raw slots on $S$, take all other raw slots independently across roles and absorb them into each role's independent seed. Use the ideal signal noises on $S$ and uniform signals elsewhere, with the usual disjoint errors and distinct tags on $S$. Compared with the raw-dependent model this costs at most $2nE_0u$ more edits per role as follows. Extend the center functions on $S_i(R)=0$ by the fixed symbol zero **before** testing any directions. In each role separately, conditional on its full raw and seed data, couple this forced model back to the earlier ideal one, preserving all unchanged positions and tags, redrawing all signals at a changed site by the earlier rule. This works by the conditional product law and costs at most one unequal main letter, **not** one edit per scalar, at each changed site. Finally lift by the earlier kernel to the true main law, retaining the same seed and hence the same true raw word. Cross-role disjointness need hold only for the forced words being tested. In (6.1) first discard the penalty. Move $r_a E\sum S_i$ from the entropy bound to the left, replacing it by $r_a|S|$ at cost $\le 2BnE_0u$. Replace the weights in the other term by the deterministic mask at cost $\le 2Bn(4s+2E_0u)$. On $S$ use the probe heights, at total cost $\le 2Bqn(l+9+2E_0)u$. Combining, with room to spare, gives
\[
 E\sum_{i\in S}(H_i-B-d_s)\le n E_2u,\qquad
 E_2=E_0(1+8B+4Bq).
\]
All constants use only one-role expected edits, hence apply to every direction. This is (4.4) on the shorter length with right side $(E_2/c)u$. By linearity of §5 in that right side (the coefficient of $u$ in (4.4) was at least one), we obtain
\[
 1-v\le L_F\sqrt{s}, \qquad
 L_F=\max(1/u_0,\ L_* E_2/c).
\]
For zero deficit take $u\downarrow0$; for larger deficit use $1-v\le1$. Counting all labels proves, simultaneously for $r_t\in[r_0/2,r_0]$,
\[
 R_J\ge r_t+((1-v)/L_F)^2,\qquad
 v=1\ \Longrightarrow\ R_J=r_t.
\]
This proves Theorem F with an effective, generally very small, gap. $\square$

### 6.6 A finite-length trap

In fact $(\log K_n)/n>r_t$ for **every finite** $n$ in F, even if the source has a perfect finite model. If a nonempty feasible label had $s=0$, (6.2) would give $\Gamma=0$ and $\theta_i(X)=S_i(R)$ almost surely; by (6.3) some active coordinate has positive probability. Zero conditional total correlation means that each conditional buffer law given $x$ is a product (expand its divergence to that product). Since it is uniform on its fiber, each marginal is uniform on its support, by fixing any positive choices of the other coordinates. No such marginal is the strictly positive, nonuniform Gibbs law for an optimal guess. Thus $l_p<b_p$. In the pair ensemble at an active site both types are active, so the first branch in §6.2 is strictly above the lower bound with zero disagreement penalty by this strict Gibbs inequality; the passive branch exceeds it by at least $H_0$. The minimum is strict on a positive mass of sites, making (6.1) and then (6.2) strict, a contradiction. Counting the finitely many labels proves the assertion. This does not assert a uniform positive gap or strictness for an information relaxation.

---

<a id="s7"></a>

## 7. Which problem is complete for which class?

We use ordinary effective encodings of finite rational tables and rationals, with correctness required on valid instances. “Complete” means many-one complete for languages. A promise problem does not specify outcomes off its promise. $\Sigma^0_1$ means an existential natural-number quantifier over a recursive predicate (c.e.); $\Pi^0_1$ is its dual. $\Pi^0_2$ uses $\forall\exists$ and $\Sigma^0_2$ uses $\exists\forall$. The halting set is c.e.-complete: to realize any existential predicate just search for its witness. Its undecidability follows by running a supposed halting decider on a program that loops exactly when predicted to halt on its own code.

### 7.1 Exact input and fixed comparison

**Theorem A (classification).** For the whole-query model, on variable-size rational tables, the following classifications hold at **every fixed rational $0<D<1$**, in particular $D=1/4$. They hold both for comparison to an input rational and for comparison to **each fixed positive rational** $r_0$.

| Language | Classification | Lower bound |
|---|---|---|
| $R_J<r$ | $\Sigma^0_1$-complete | halting gap, oriented downward |
| $R_J\ge r$ | $\Pi^0_1$-complete | complement |
| $R_J\le r$ | $\Pi^0_2$-complete | $v=1$ in H, exact contact |
| $R_J=r$ | $\Pi^0_2$-complete | same reduction; no cases below the target |
| $R_J>r$ or, separately, $R_J\ne r$ | each $\Sigma^0_2$-complete | complements |

**Proof.** Put $a_n=(\log K_n)/n$. For $r=p/b$ with $b>0$, $a_n<r$ is an integer comparison $K_n^b<2^{np}$ (clear any negative power). Hence $R_J<r$ iff such an $n$ exists. Also $R_J\le r$ iff $\forall j\ge1\ \exists n:\ a_n<r+2^{-j}$. Conjoin the first comparison's complement for equality. This proves all upper bounds. First fix $D=1/4$ (the general normalization is §7.5). Theorems H and F at $r_t=r_0$ give the $\Pi^0_2$ lower bounds. For the strict language, take S with gap $\lambda$; in F choose
\[
 \Delta=\min(r_0/2,\ (\lambda/L_F)^2/2),\qquad r_t=r_0-\Delta .
\]
The constants of F use $r_0$, not the subsequently chosen $r_t$. Halting gives $R_J=r_t$; nonhalting gives $R_J\ge r_0+\Delta$. Thus the strict language is c.e.-hard, and complementation gives the rest. The variable-threshold versions contain these sections. $\square$

For $r<0$ all comparisons are trivial by nonnegativity; at $r=0$ see §8 for the finite LP. Similarly a threshold above $\log|X|$ on one instance is trivial. The fixed-$r_0$ statements let the alphabet grow; they are not assertions about one fixed table. The words “for each fixed rational” refer to that number being held fixed **across a family**.

### 7.2 Numerical approximation and gaps

Given a table, form its $b$-fold parallel alphabet, query and action, with the mean of its $b$ losses. The row minimum is zero. Flattening a sequence of $n$ new positions into $bn$ old ones is an exact bijection for J strategies up to irrelevant action correlations: the entire query is available, and the allowed expected sum is unchanged. Thus $K^{[b]}_n(D)=K_{bn}(D)$ and $R^{[b]}=bR$. This is not the false assertion that an optimal length-$b$ code tensorizes.

**Theorem B (fixed precision).** For every prescribed constant $e>0$ there is no total algorithm computing a rational answer within $e$ bits of $R_J$ on all such tables. Even a comparison promised $R_J<r-e$ or $R_J>r+e$ is undecidable when the rational threshold is part of the input. Indeed use Theorem P (or F at one), take $b$ with $b(\lambda/L_*)^2>2e$ (use $L_F$ with F) and center the threshold at $b(r+(\lambda/L_*)^2/2)$. Replace a nonrational constant $e$ by any larger fixed integer for the reduction. The low side is semidecidable and the high side co-semidecidable **on the promise** for rational margins, via $R_J<r$. A comparison algorithm correct only on promised inputs would still decide halting. This argument does not establish a constant gap when **both** threshold and tolerance are fixed. For example a promise with $r-e\le0$ has no low side. §18.8 separately treats fixed thresholds with shrinking margins.

More precisely the two-sided gap problem just described is complete for promise pairs $(Y,N)$ admitting a c.e. separator $S'$ ($Y\subseteq S'$, $N\cap S'=\varnothing$, with inclusion not necessarily strict). Membership was just shown. For hardness take the machine semideciding $S'$ and apply the reduction; it lands on the correct promised side on each of $Y,N$. Equivalently the gap oracle has degree $0'$ in the sense that any total extension returning the correct bit on the promise solves halting, and one such extension can be computed in $0'$. The same reasoning applies to the supplied-margin version of §18.8.

The real-valued map is uniformly upper semicomputable: compute running minima of $a_n$ with certified upper rounding. To approximate it in the presence of a halting oracle, bisect $[0,\lceil\log |X|\rceil]$ using $R_J<r$, never needing to decide equality. Conversely even fixed-error approximations solve halting by the gap. Thus the oracle strength for approximating the **function** is exactly $0'$, not $0''$; an equality oracle for the full family is strictly stronger. A uniform enumeration of converging lower bounds would meet the upper bounds, a contradiction. The stronger exact classification also implies, for instance, that no uniform algorithm can decide equality even given a standard halting oracle. For the strict separation of oracle levels, consider halting on one's own index by machines with oracle $0'$. This problem belongs to $\Sigma^0_2$: guess a finite halting transcript and finite witnesses for all positive oracle answers, then require universally that no negative answer has a halting witness at any time. Conversely a predicate $\exists j\forall k\,P(j,k)$ is solved by halting relative to $0'$: search for a $j$ for which the oracle denies that the search for a counterexample halts. No $0'$-machine decides its own relative halting problem, by the same opposite-behavior diagonalization as above. Thus completeness for the second level cannot be reduced to deciding with $0'$. None of this alone exhibits a single numerically noncomputable table value; that separate question is settled in §16.

There cannot be a computable selection of a blocklength with $a_b\le R_J+e$ for every table, even with a preassigned constant positive $e$. Evaluating this block to one more bit of slack would violate Theorem B. The same holds for the regularized $R_b/b$ of §8. A common tail bound is stronger than a first-good-block guarantee. Conversely with an approximation algorithm search for the strict comparison $a_b<R_J+e/2$ by dovetailing approximations; concatenate and use $a_n\le a_b+b\log|X|/n$ for the remainder. The same tail works for $R_n/n$. A lucky early block need not be the start of that tail.

### 7.3 Binary loss at the cost of an unbounded action alphabet

We first audit the approximate argument. A **different** lift using (19.1)–(19.3) below preserves equality as well.

Here is a proof in the style of U §19 with the error exposed. Clear the original denominator $K$, writing loss $k_{xqa}/K$. Add an input tag $s\in[T]$. Questions specify $q$ and **any** function $f:X\times[T]\to\mathbb Z/K$; actions specify an original action $a$ and a shift $j\in\mathbb Z/K$. Charge
\[
 [(f(x,s)+j)\bmod K < k_{xqa}].
\]
The row minimum stays zero. Ignoring tags and using uniform $j$ simulates the old table. Conversely, for each tagged posterior $p$, at each $x$ lay the conditional tag probabilities consecutively around the unit interval; assign $f(x,s)$ by the grid cell containing the left endpoint, modulo $K$ (zero-mass tags arbitrary). For any initial segment of grid cells the discrepancy in mass is between zero and the largest conditional atom. By subtraction the absolute discrepancy for any cyclic interval is at most this largest atom. Choose an old worst question. Hence
$g'(p)\ge g(p_X)-\sum_x\max_s p(x,s)$.

An optimal tagged code has at most $m^n$ labels, $m=|X|$, by sending the untagged word exactly. Select, for each untagged word, its most frequent label across tag words. At least $T^n/m^n$ choices remain. For an arbitrary posterior on words choosing the same label, draw tags uniformly from their retained sets. Given the entire word, the sum of the tag entropy deficits is at most $n\log m$. The bound $H(p)\le1+(1-\max p)\log T$ gives an average best-guess probability at most $\delta=(1+\log m)/\log T$. Conditioning only on the current untagged letter cannot improve guessing. By the one-label test the original words therefore share a label at budget $D+\delta$. Time sharing with exact transmission for a relative extra length $\delta/D$ (round upward) gives, for $D>0$,
\[
 R(D)-(\delta/D)\log m\le R'(D)\le R(D).
\]
One may choose $T$ by integer logarithm bounds to preserve either gap above. This gives strict c.e.-completeness and fixed-absolute-error impossibility also with binary losses, with growing action counts. The operation need not preserve equality. Transitivity of the earlier tables is preserved by relabeling the functions. A constant loss-one refusal may be added without effect. The positive result for **two** nontrivial binary actions in §9 is therefore a real restriction.

### 7.4 A finite chart for running the compiler on small instances

The general compiler's role list is finite but even its smallest instances have impractical dense sizes. A useful exact specialization of the **same source decision problem** makes full materialization possible on a syntactically recognizable chart. It does not infer undecidability within that chart.

If each tested word involves at most one generator, let $e$ be its signed exponent. For generator $i$ try all cycle lengths from one to one more than the maximum absolute exponent queried on that generator. At a vertex, the tested power fixes exactly when its length divides $e$ (zero is always divisible). Larger lengths behave like the last representative. Conversely any tuple of lengths is realized everywhere by shifts on the Cartesian product of the cycles. Thus $v=1$ iff at least one of these fix vectors is accepted, and otherwise $v=0$.

The compiler emits columns for **all** such length tuples, all accepting bit patterns, and all six cyclic shifts, without branching on existence of a winning tuple. Write $d$ for the Hamming mismatch fraction between the tuple's computed bits and the pattern (zero for empty lists). The single question on six inputs uses raw loss offsets
\[
 (0,\ 2+2d,\ 4,\ 4,\ 4,\ 4),
\]
rotated by the shift, then divided by four. Include all six rotations with $d=1$ as fallback. This table also has budget $1/4$ and threshold $1$. Its one-column exponential average at raw slope one is at most
\[
 (1+2^{-2-2d}+4/16)/6\le 1/4-d/32
\]
by the chord on $[0,1]$. Randomized columns satisfy the same worst bound by convexity. With one question, uniform independent inputs and multiplication across positions give $R_J\ge1$ by exponential Markov and counting. If there is no match, $d\ge1/\max(1,|\mathcal W|)$ in every column, so the lower bound improves by at least $1/(8\max(1,|\mathcal W|))$, since $-\log(1-z)\ge z$. A match gives six shifts of a column whose tilted law $(16,4,1,1,1,1)/24$ has raw mean one and entropy $\log(3/2)+1$. The type and translation argument gives $R_J\le\log 6-\log(3/2)-1=1$.

For $s,s^2$ the patterns $(0,1)$ and $(1,0)$ thus yield actual $6\times1\times24$ matrices on opposite sides. The distinction is checked by integer and rational arithmetic, not by simulating a bounded number of machine steps. 
**A noncommuting dense chart.** Suppose there are two generators $a,b$, the words $a^2,b^3,abab$ are explicitly tested, and the predicate requires all three to fix the root. Other bits can be arbitrary mixed words. Enumerate *all* labeled transitive actions on one through six vertices in which those three relations hold everywhere. They form a nonempty list, including the trivial action. For each such action take $d$ equal to its fraction of rejecting vertices and emit the six columns just used with this $d$, with no other fallback. This list does not depend on which actions pass.

To see why this suffices even for a supremum, suppose all vertices reached from $z$ by positive words of length at most three pass. The set $\{b^j a^i z:0\le j<3,\ 0\le i<2\}$ is closed. Closure under $b$ uses the cube relation at $a^i z$. For $a$, at a passing $y$ we have $ab y=b^{-1}a^{-1} y=b^{-1}a y$ using $abab$ and $a^2$ there. Apply this at $a^i z$ and, for the second power, at $b a^i z$. Thus the set is invariant under the permutations and their inverses and is a perfect orbit of size at most six. If a finite model has defect less than $1/15$, such a $z$ exists by the union bound over $1+2+4+8$ words. Therefore $v=1$ if and only if some listed orbit passes perfectly. Otherwise every column has $d\ge1/6$, giving a rate gap at least $1/48$ by the same moment argument.

In the concrete YES test also require $aba^{-1}b^{-1}$ to move the root; NO additionally requires $a$ to fix it. A transposition and a three-cycle give a perfect YES action and pass NO on **one third** of the vertices. But no NO action can be perfect: $a$ would be identity and the commutator would fix every vertex. This distinguishes local acceptance from simultaneous global acceptance. The checker independently compares the enumeration with relabelings of the four coset actions: the group has at most six elements by the normal forms above, and the displayed three-point action generates six distinct permutations. Its subgroups have orders $1,2,3,6$ by partition into cosets, the order-two subgroups are conjugate transpositions, and the order-three one is the alternating subgroup. Every transitive action is identified with the cosets of a point stabilizer by the orbit map. The enumeration finds $1+1+6+120=128$ labeled actions, producing two literal $6\times1\times768$ tables. Neither dense chart claims undecidability in its decidable guard.

**From actual finite games to dense tables.** The implementation also accepts explicit finite games at the input of §2.1. Form one clause for each rule 1 equality, cancelling adjacent inverse letters, one negative literal for $J$, and one disjunction of positive fix literals for each prohibited assignment in rule 2. Loop answers use the same variables twice. A positive empty-word literal makes its clause redundant. This compact Boolean description can always be expanded to a truth table and passed to the previous compiler.

Here is a third dense chart, using a purely syntactic guard: every pair of letters, including repeats, occurs together in at least one $D_e$. This need **not** mean one edge contains all the letters. Write $m$ for the letter count including $J$. If $v=1$, a finite action has a root passing everywhere in its positive walk ball of radius $m+1$: use the union bound over all those walks with a small enough defect. At every site of this ball every letter squares to identity and every pair commutes there by rule 1 on its covering edge. Consider the images of the root by all $2^m$ ordered subset products. They are closed under each letter: move the new letter through the product to its designated location and cancel any double occurrence. The suffix to its right always has length at most $m$, so each individual equality is valid at the required site. Hence on this whole orbit the action factors through an elementary abelian group, and $J$ is free. Its antisymmetric subspace is nonzero. A simultaneous sign pattern there, obtained by the character argument of §2.1, satisfies **every** edge by rule 2. So a consistent deterministic answer assignment exists. Conversely such an assignment is realized by $J$ interchanging two points and each answer bit acting by the appropriate identity or flip.

Enumerate all answer assignments, using $d$ equal to the fraction of violated edges **by count**. Emit six rotated columns per assignment as above. Thus $v=1$ gives rate one, whereas $v<1$ gives rate at least $1+1/(8|E|)$, regardless of edge weights. There is no branch on solvability. For input not satisfying the guard, use the Boolean test compiler. This proves a total reduction on explicit games at the perfect-versus-small-value promise of §2.1.

A small genuine promise pair has three binary-answer questions arranged in a directed triangle, uniform on its three edges. The YES instance requests answer pair $11$ on every edge. The NO instance requests $10$ on each; every individual edge is satisfiable. For the NO game let $P_i$ be the answer-one projections of any synchronous strategy and $T=\sum_iP_i$. With normalized trace, cyclicity gives
\[
 \sum_i\operatorname{tr}(P_i(1-P_{i+1}))
 =\operatorname{tr}\big(\tfrac32 T-\tfrac12 T^2\big)
 =\tfrac98-\tfrac12\operatorname{tr}\big((T-\tfrac32 I)^2\big)\le\tfrac98 .
\]
Thus the NO value is at most $3/8$ even without cross-question commutativity. The all-one assignment is a perfect signed strategy for YES. The alphabet has six inputs, one question and $8\cdot6=48$ actions **on both sides**. For NO each assignment violates at least two edges, so even $1/12$ is a valid rate gap. These dense examples are inside a decidable subclass of the source promise, not claimed to be outputs of an executed machine compression.

**General output.** For all remaining mixed words, or on explicit request for the general chart, the implementation uses §6. Its buffer need not be reduced: with $Z_{\rm num}=\prod_\ell(2^{a_\ell}+q-1)$ the integer counts are
\[
 N=Z_{\rm num}(2^{2h}-1),\qquad Np_0=2^{1+S_a+h}-Z_{\rm num}.
\]
These counts are positive and the latter is smaller than the former. A valid $D_1$ is $(4+l)k+16(B+1)+S_a+2h+2$. The formal enumerator uses every main letter, buffer index, ordered question and action. Its normalized entries depend on the buffer indices only through membership of their difference in the zero set. The mixed-word certificates evaluate exact strata, **not** all entries of this matrix. The specializations and the general construction all map $v=1$ to equality at one and $v<1$ to a larger rate.

### 7.5 A sharp budget boundary: every interior rational budget

The denominator $4(P_0-r_t)$ was a convenience. Scaling the whole table by $4D$ works immediately for smaller positive budgets but may put some entries above one for larger budgets. Here is the extension without that defect.

Fix rational $0<D<1$ and $r_0>0$. In §6 choose integers
\[
 s_0\ge2^{14}qB+\lceil4r_0\rceil,\quad h\ge s_0,\quad
 (1-D)h\ge 2qB+s_0+r_0+5,\quad 2(h+s_0)<2^{s_0}.
\]
Increase $s_0$ from its lower bound, taking the least $h$ satisfying the two lower bounds on $h$ until the last test passes. This terminates since $h$ grows at most linearly in $s_0$ for the fixed data. Use the same $Z_b=2^{1-h}/Z_s$ and $P_0=B+lk+h-1$, but positive buffer price $H=h+s_0$,
\[
 p_0=(Z_b-2^{-H})/(1-2^{-H}),\qquad
 d_b=H(1-p_0)2^{-H}/Z_b<1 .
\]
These are rational, $0<p_0<Z_b$, and the same cyclic realization works. For $r_t\in[r_0/2,r_0]$ divide all prices by $(P_0-r_t)/D$. Indeed $D(2qB+H)\le P_0-r_0$ and $DP_0\le P_0-r_0$. Thus every entry is in $[0,1]$ and the raw budget remains $P_0-r_t$. The signal and buffer entropy formulas are unchanged with the new $d_b$, so the same time sharing is feasible.

Use $\theta=[b_p\le h]$ and $H_0=s_0/8$. In §6.2 the entropy estimate now has $1-b_p/H$. In the active case $C_b-l_p\ge(s_0/H)(h-1)-1\ge s_0/2-2$; in the passive case $b_p-l_p\ge h(1-h/H)-1\ge s_0/2-1$ and still $b_p>C_b$. These inequalities suffice verbatim for the two branch estimates since $s_0\ge2^{14}qB$. The rest of §6 uses only those estimates and the size of $H_0$; choose $D_1=(4+l)k+16(B+1)+S_a+H+2$ by the unreduced counts $N=Z_{\rm num}(2^H-1)$, $Np_0=2^{1+S_a+s_0}-Z_{\rm num}$. This yields the same computable gap coefficient rule independently of $r_t$. Equations (6.1)–(6.3), extraction, strict finite-length inequality and the lower bounds for Theorems A and B follow. The binary conversion uses only positivity of $D$, not its value.

The same change works in §10 with $r_0=1$, keeping $\sigma=\zeta/(4h)$ since $H\le2h$ and normalizing there by $(P_0+1)/D$. The extra four units fit by the displayed slack. The external six-letter component still uses raw costs and raw slope one. Thus (10.1) also holds at each interior budget. At $D=0$ the entire problem reduces to a finite fractional cover (§8.1), while at $D=1$ every normalized table has zero rate. This is an exact budget dichotomy for the **unrestricted variable-size** class.

---

<a id="s8"></a>

## 8. Positive results and the limit responsible for the obstruction

### 8.1 Zero rate, zero loss, and per-coordinate loss

**Theorem C.** Write $d_*=\max_p g(p)=\max_q\max_p h_q(p)$ in the units of the table. It is a rational LP value, and
\[
 R_J=0\ \Longleftrightarrow\ D\ge d_*\ \Longleftrightarrow\
 K_L(1,D)=1 .
\]
Here and below replace $D$ by $d$ when displaying raw costs. The equivalence with the last condition is one-letter minimax. If $D<d_*$ take an attaining $p,q$, and use product inputs and the constant question string. For each label the resulting coordinate losses as functions of the input letter have mean at least $d_*$ and are independent under that product law. There is a common $s>0$ such that
\[
 \max_a E_p 2^{-s\rho(X,q,a)} < 2^{-s D} .
\]
Indeed all finitely many derivatives at zero are strictly smaller than the right derivative. The same holds for mixed actions by convexity of the exponential. Markov's inequality applied to the negative exponential gives probability at most $\gamma^n$ for a label's feasible words with some $\gamma<1$. Counting probabilities proves a strictly positive rate. This uses no independence assumption on decoder randomness, only a product test law.

Let $\mathcal F_D$ be all one-letter sets having a common strategy of loss at most $D$ on every member, including the empty set. This is a finite rational LP test. Define
\[
 t(\mathcal F)=\min\left\{\sum_F z_F:z_F\ge0,\ \sum_{F\ni x}z_F\ge1\ \ (\forall x)\right\}.
\]
Its reciprocal is the greatest minimum inclusion probability of a random feasible set by rescaling. By finite minimax it is also $\min_w\max_F w(F)$ over letter laws. A label meeting a bound separately at every position must have each projection in $\mathcal F_D$: fix arbitrary other questions, using the decoder marginal at that position for all its possible current letters. Conversely products of these sets work even in L. A minimizing law $w$ to its $n$th power gives every rectangle probability at most $t^{-n}$. Sampling product rectangles and using the union bound of §1 gives an upper bound $\lceil t^n(1+n\ln m)\rceil$. Therefore
\[
 R_{\rm per\ position}(D)=\log t(\mathcal F_D),\qquad
 R_J(0)=R_C(0)=R_L(0)=\log t(\mathcal F_0).
\]
Nonnegativity is essential for the second conclusion. At zero a mixed law must be supported on actions of common zero loss, so the formula remains true with deterministic decoding. At positive per-coordinate loss the same rectangle argument applies if one changes $\mathcal F_D$ to deterministic feasibility. At positive **average** loss this is not a rectangle argument.

Minimal forbidden one-letter sets have size at most the number of actions $k$. For one offending question consider the halfspace cuts of the simplex, of affine dimension at most $k-1$. In a minimal empty subfamily choose for each cut a point satisfying all the others. If there are more than $k$ points there is an affine dependence. Its positive and negative parts give two convex combinations of disjoint sublists with the same value, hence a point in every cut, impossible. Minimality then gives the bound. It is sharp: take $X=A=[k]$, $k\ge2$, one question, loss $[x=a]$. Proper subsets have zero cost, the full set costs $1/k$ by averaging, with uniform randomization, and costs one deterministically. These LPs handle arbitrary hypergraphs; no perfection or treewidth assumption is needed here. They do not classify positive **average** J from the hypergraph.

### 8.2 Every fixed visibility block is exactly decidable

For finite $b$ let $\mathcal L_b\subset[0,bM]^{X^b}$ be the polytope of upper vectors in (1.3), with raw price bound $M$. It is rational by elimination of the finitely many marginal variables, one simplex for every position and question string. Write $Y_b$ for its vertices and $l(u,y)$ for the coordinate of vertex $y$. Each has an implementing decoder with no larger costs. Any strategy vector can in turn be decomposed into vertices; drawing the vertex conditional on that vector keeps the mean and cannot increase information. A zero on any prescribed word is attainable, hence is attained at a vertex. Define, in bits per block,
\[
 R_b(d)=\max_{P\in\Delta(X^b)}\min_{W:E_{PW}l\le bd} I_{PW}(U;Y),\qquad
 V_b(s)=\min_P\max_{y\in Y_b} \sum_u P(u)2^{-s l(u,y)},\quad C_b(s)=-\log V_b(s).
\]
$W$ is a channel from words to vertices, **not** an extra form of randomized operational encoding. By convexity of the exponential, taking the worst expectation over the full polytope instead of its vertices gives the same answer. By minimax $V_b$ is the maximum over distributions on vertices of the minimum row expectation. In particular $m^{-b}\le V_b\le1$ by mixing the exact strategies.

For $d>0$ we have
\[
 R_b(d)=\max_{s\ge0}\{C_b(s)-sbd\},\qquad
 0\le s\le(\log m)/d\ \text{suffices}. \tag{8.1}
\]
Here is a derivation avoiding a hidden concavity assumption on $C_b$. For fixed $P$ the minimum information as a function of allowed mean loss is finite, convex by channel mixing and nonincreasing on $[0,\infty)$. At the positive point $bd$ choose a supporting slope $-s\le0$ between the left and right secant limits. Then the constrained optimum is the supremum over $s\ge0$ of $\min_W(I+sE l)-sbd$: the support inequality gives one direction and any feasible channel the other. Write $I=\min_\pi E_P\mathrm{KL}(W(\cdot|U)\Vert\pi)$, since the difference is the divergence of the output marginal to $\pi$. Minimizing row by row gives
\[
 \min_W(I+sE l)=\min_\pi \sum_uP(u)\big[-\log\sum_y\pi_y2^{-s l(u,y)}\big]
\]
by the Gibbs identity, also on a support face. Now maximize over $P$ and $s$ in either order. For fixed $s$ the row functions in brackets are continuous convex in $\pi$. The set of vectors dominating such a row-function vector, clipped above at $sbM$, is compact convex. Apply §1.2 to this set: maximizing over $P$ then minimizing over $\pi$ equals minimizing over $\pi$ the maximum row. Moving the decreasing $-\log$ outside gives $C_b(s)$. The earlier bound on $V_b$ and the option $s=0$ give the cutoff. All optima used here exist by compactness after the cutoff; in particular the maximized expression is continuous in $P,s$ before maximizing in $P$. At zero budget take the supremum over finite $s$: for fixed $P$, compactness of channels shows the optimum converges to the zero-budget optimum as budgets decrease, and the same interchange of suprema applies. The finite zero-cost game at $s=\infty$ is obtained by replacing the entries by $[l=0]$.

**Operational bridge.**
\[
 R_C=R_L=R_1,\qquad R_J=\lim_{b\to\infty}R_b/b=\inf_b R_b/b,\qquad R_n\le\log K_n . \tag{8.2}
\]
A code on $n$ letters gives a channel through its labels under every input law. Vertex decomposition and data processing give the last inequality. For the converse achievability at fixed $b$, take $k$ blocks and separate input types $P$. Choose an optimal channel for each such type and round the joint counts $kP(u)W(y|u)$ down. In each row restore the integer deficit by putting ones in distinct positive-remainder cells of smallest cost. The fractional remainders were an allowed allocation with individual caps one, so the greedy integral choice costs no more (exchange mass from higher to lower costs). All joint frequencies change by at most $1/k$, hence information by $o(1)$ uniformly for this fixed $b$. In particular this is an exact-budget construction even if every inequality was tight.

Draw output words uniformly in their resulting type. For each input word of the input type, the chance of the rounded joint type is the ratio of a conditional type size to the output type size, at least
$(k+1)^{-m^b|Y_b|}2^{-k(R_b+o(1))}$
by §1.3. Taking the reciprocal times $1+kb\ln m$ and rounding up suffices for a deterministic cover by the union bound. Only polynomially many input types are needed. Select a compatible list index deterministically and implement its block strategies, with a short tail sent exactly. Thus $R_J\le R_b/b$ for each $b$, and $R_L\le R_1$. Together with $R_n/n\le(\log K_n)/n\to R_J$ this proves the limit and infimum, without monotonicity in $b$.

For a causal code, draw independent inputs from **any** one-letter law $P$. With label $Z$, recursively choose at time $i$ the worst current question for the actual $X_i$ given the table of current marginals at the already chosen prefix (break ties deterministically). This is a legitimate string for (1.1); no sampled action is observed. The table before this choice is a function of $(Z,X^{i-1})$. Its worst loss vector can be decomposed locally into vertices $Y_i$ given that data. Then $\sum_i E l(X_i,Y_i)\le nd$, and
\[
 \log K_C(n)\ \ge\ I(X^n;Z)
   =\sum_i I(X_i;Z,X^{i-1})
   \ge\sum_i I(X_i;Y_i)\ge n I(X_T;Y_T)
\]
for an independent uniform index $T$, by the chain rule, independence and data processing (first include $T$ in the output). The last joint law is a feasible one-letter channel for $P$. Maximizing over $P$ proves (8.2). In particular aligned visibility groups of **exactly** $b$ letters (apart from a possibly shorter last group), with unrestricted joint storage and optionally the past groups' questions, give rate exactly $R_b/b$: apply the causal argument on the block alphabet with entire within-group marginals as its strategy. This is an all-alphabets decidable family.

### 8.3 Exact arithmetic, not just numerical optimization

Choose an integer $L$ clearing the denominators of all $l(u,y)$ and $bd$. With $z=2^{-s/L}$ the finite game has polynomial entries $z^{L l(u,y)}$. Define the value at $z=0$ by continuity with $0^0=1$. Then
\[
 2^{R_b}=\max_{0\le z\le1}\frac{z^{Lbd}}{V_b(z)} \tag{8.3}
\]
where on the right we use the game in variable $z$. Its value is bounded below by $m^{-b}$. It is continuous since the maximum entrywise change bounds a value change. Here is an elementary exact algorithm for all order and equality comparisons.

* Enumerate square LP bases for the prior/value game, including the simplex equality and bounds on the value. On each nonsingular basis the candidate value and all slacks are rational functions of $z$ by determinants. An optimum has a vertex at every parameter (including degeneracy).
* Partition the interval at zeros of nonzero determinant, feasibility and comparison numerators, and of the derivatives' numerators for the quotient in (8.3). Use both endpoints. Inside each remaining interval one feasible minimizing basis is fixed; the quotient is monotone or constant. At the finitely many cut points evaluate by any optimal nonsingular basis there. The candidate maximum thus has an exact real algebraic representation. A rational comparison $R_b/b\bowtie p/q$ amounts to comparing its $q$th power with $2^{bp}$.
* For clarity, the univariate decisions require no analytic oracle. Take a square-free product (divide out the gcd with its derivative). Isolate real roots recursively by first isolating the derivative roots. The polynomial does not vanish at them, so shrinking rational enclosures eventually decides each sign by interval arithmetic. Between consecutive critical points the function is strictly monotone; bracket any zero there by rational bisection, recording exact rational hits. Work on a closed rational interval containing all roots, e.g. radius two plus the largest absolute ratio of any lower coefficient to the leading one by the geometric series estimate. Handle endpoint roots directly. To test another polynomial's zero at an isolated root, isolate roots of the gcd as well, matching by refinement within disjoint isolating intervals; when nonzero, refinement decides the sign. A rational function of an isolated algebraic number has a computable defining polynomial: first remove any factors of the defining polynomial sharing a root with its denominator by gcd, then use polynomial division and the Euclidean inverse in this finite-dimensional rational quotient. The powers of its residue are linearly dependent. Isolate the roots of the resulting relation and identify the desired one by refinement. This gives comparison of candidates at different arguments, including exact ties.

This proves exact decidability for each finite $R_b$, uniformly also when the finite $b$ is supplied. The finite game with zero-cost indicators in §8.2 has value $t(\mathcal F_0)^{-b}$, by the same rectangle and product-law argument. This agrees with §8.1 and verifies (8.3) at $d=0$.

**Implemented decision variant (`repro/finite_cuts.py`).** To obtain the one-label polytope without a projection library, partition the word-posterior simplex by every equality between two actions' expected losses for one site and one question. For each fixed question string its Bayes sum is affine on every cell, so the vertices suffice in (1.3); using the sum of the separate maxima there implements **all** strings. Enumerate intersections with the simplex facets, then vertices of the resulting clipped polytope by rational Gaussian elimination. Larger componentwise-dominated loss columns may be discarded for exponential means. With one question string, pure output words suffice instead by convexity.

For a rational cut $r=p/q$, it suffices to ask whether some $z$ and some feasible prior/value pair of the minimizing game give $z^{Lbdq}\ge 2^{bp} V^q$, and separately test strict inequality. At an optimum on a support of size $k$ choose $k$ independent binding columns in addition to the probability normalization in the $k+1$ unknowns. Such a choice exists at a vertex of the epigraph with its zero probabilities removed: the active normals span, or small motion in both directions is possible. The scalar $V$ here is positive, and every feasible candidate has $V\ge V_b(z)$, so this existential test loses neither direction. Cramer's rule gives polynomial sign conditions, including a check of the denominator sign.

To include isolated equality points, the implementation uses a sign-variation version of the preceding root algorithm. For a nonconstant polynomial list its derivative after it, then successive negative remainders until the next remainder is zero. Positive rescalings do not affect signs or the opposite-neighbor property at an internal zero. Dividing the chain by its last nonzero member removes the common gcd up to units. No two consecutive entries now vanish together; a zero of an intermediate member has opposite neighbors, giving no net variation change. At a zero of multiplicity $m$ of the original polynomial, the reduced first member has a simple zero and the reduced second has its derivative's sign there (their leading local coefficients have ratio $m$); one variation is lost as the argument increases. A common factor has no effect on variation off its zeros. Thus the difference in variations using signs just inside each endpoint counts the distinct open-interval zeros; the first nonvanishing Taylor term gives each one-sided sign. Bisect on the product of the nonconstant polynomials until each open subinterval has at most one distinct zero. Record endpoints separately. At a single such root each polynomial vanishes precisely if it has a root there (the identically zero case is separate); otherwise use either adjacent sign. Termination follows from the positive separation of a finite set. This yields exact decisions using integer and rational arithmetic alone.

### 8.4 The precise role of non-additivity

A strict advantage $R_J<R_C$ is **equivalent** to $R_b<bR_1$ for some finite $b$, by (8.2). The latter witness can be verified by §8.3. Thus strict advantage is c.e., and equality of the two rates is co-c.e.; these are upper bounds, with matching hardness proved in §10. A strict finite-label saving over $(K_1)^b$ is not that witness. Neither is a failure of a proposed converse method.

* If $g$ is concave, then every length is already exact by (1.2), (8.2) and the same argument on an aligned code: $R_b=bR_1$. Concavity is decidable by the finite graph hull in §1.2, comparing affine pieces on their common refinement. A single question, a universally hardest question, and a table whose $g$ is a minimum of affine forms are examples. Deterministic decoding with one question is also decidable by the same type proof using the finitely many pure columns instead of the polytope. In this last case no joint observation is gained. Indeed randomization cannot improve its asymptotic rate: the exponential maximum of a mixture occurs at a pure action.
* For arbitrary rational tables, §7 rules out a computable uniform choice even of an approximately sufficient blocklength at fixed absolute error. This excludes any uniform exact finite cutoff and any uniform effective tail modulus on the full class. It does **not** imply that every table with a separation is hard, that one fixed table has a noncomputable value, or that a different algorithm must literally search over blocks.
* The distinction is quantitative. The full language tests an infimum of effective finite values. Strict improvement has one finite witness; touching the infimum may require witnesses at **every** precision. The constructions in §§2–7 force exactly this distinction, while explicit small separations below require no undecidable subproblem.

There is also an exact structural **effective** criterion for any explicitly encoded subfamily on which the finite games are uniformly available. On that subfamily uniform rational approximation of $R_J$ to requested positive precision is equivalent to a computable choice of one good finite block for each requested precision, and to a computable tail modulus for (8.2) and for $(\log K_n)/n$. For one direction evaluate the finite game or finite count with certified slack. For the other search for a strict upper approximation by a finite count, then use the quotient-and-remainder estimate of §7.2. A good block for (8.2) alone gives approximation and hence the same search. This is an equivalence about uniform effectiveness, not a syntactic recognition algorithm for arbitrary families.

---

<a id="s9"></a>

## 9. A sharp price boundary, independent of graph size

We give complete derivations of two positive frontiers from M (§§39, 43, 48–50), with the tensor steps written out. They concern *all* finite lengths in the exponential games, not just asymptotic upper constructions.

### 9.1 One nonzero price, two ordinary actions, every conflict graph

**Theorem G.** Suppose each question has two ordinary actions, each row has an ordinary zero, and every positive ordinary loss is the **same** $h>0$. A dominated refusal is optional. Join two different inputs if some question forces opposite ordinary actions for zero loss. If the graph has no edge, there is a common zero action per question. Otherwise, writing $t$ for the fractional chromatic number (the LP $t(\mathcal F)$ on independent sets) and $\delta=d/h$,
\[
 R_J=R_C=R_L=R_b/b=
 F_t(\delta)=
 \begin{cases}
 \log t-h_2(\delta)-\delta\log(t-1),&0\le\delta\le 1/t,\\
 (1-2\delta)\log(t-1),&1/t\le\delta\le 1/2,\\
 0,&\delta\ge1/2 .
 \end{cases} \tag{9.1}
\]
Here $h_2$ is binary entropy. Thus arbitrary graphs, including perfect, chordal or bounded-treewidth graphs, need no further assumption. Fractional coloring need not be efficient; decidability is not a polynomial time assertion.

Work in units $h=1$. Put $\alpha=1/t$ and $r=t-1\ge1$ (two adjacent vertices give $t\ge2$). A random independent set covers each point with probability at least $\alpha$, and an optimal dual probability $w$ gives each independent set mass at most $\alpha$. By averaging, the random set $J$ has $w(J)=\alpha$ almost surely and covers each point of positive $w$-mass with probability exactly $\alpha$. Write $N(S)$ for the union of the neighbors of vertices of $S$, possibly intersecting $S$. For an independent $I$, the set $(J\setminus(I\cup N(I)))\cup I$ is independent. Taking expectations gives
\[
 w(N(I))\ge r w(I). \tag{9.2}
\]

Fix $T=2^{s/2}\ge1$ and put $V=\max(T^{-1},(1+r/T^2)/(1+r))$. For any nonnegative vectors $a,b$ and adjacency indicator $E$ define
\[
 A_y=\max_i a_i T^{E(i,y)},\qquad B_y=\max_j b_j T^{-[j\ne y]} .
\]
We claim
\[
 \sum_i w_i a_i b_i\le V \sum_y w_y A_y B_y. \tag{9.3}
\]
For $T=1$ or a zero vector this is immediate. Normalize both maxima to one. Since $A_y\ge1$, raising all $a_i$ below $1/T$ to $1/T$ does not change $A$ and only increases the left side. Choose a **common** uniform threshold in $[1/T,1]$, replacing $a_i$ by one above threshold and $1/T$ otherwise. Both $a_i$ and $A_y=\max(1,T\max_{i\sim y}a_i)$ are preserved in expectation (empty maximum zero). It remains to check the two-valued case with high set $S$. Now $A=T$ on $N(S)$ and one elsewhere. On $I=S\setminus N(S)$ the difference $V A_y B_y-a_y b_y$ is at least $-(1-V)$ since $B_y\ge b_y$; on $S\cap N(S)$ it is nonnegative since $VT\ge1$. On $N(S)\setminus S$ it is at least $(VT-1/T)B_y\ge V-1/T^2$, as $B_y\ge1/T$. Elsewhere it is nonnegative. Use (9.2) on $I$ and $N(I)\subset N(S)\setminus S$, and $r(V-1/T^2)\ge1-V$. This proves (9.3).

For words of length $b$ use product weights and replace each factor inside the maxima by the product of its coordinate factors. The inequality holds with $V^b$. To see this, first apply (9.3) in the last variable for each fixed common prefix. For each last auxiliary letter use induction on the two resulting functions of prefix (their last-coordinate maxima). The nested maxima over prefixes and last letters are precisely the two separate whole-word maxima. No product assumption on either function was used.

For any upper vector $l$ of a $b$-strategy, (1.3) with equal mass on two words gives
$l(u)+l(v)\ge\sum_i E(u_i,v_i)$: at any conflicting pair the equal posterior costs at least $1/2$. Insert $a(u)=b(u)=T^{-l(u)}$ in the word inequality (the function $b(\cdot)$ here is unrelated to length). Each right-hand product is at most one because
$E(u_i,y_i)-[v_i\ne y_i]\le E(u_i,v_i)$.
This proves $V_b(s)\le V^b$. Conversely the uniform action mixture on each question costs at most $1/2$, or one can choose the random independent set and protect **all** its members with common zero actions per question, paying at most one outside. The latter is a mixture of columns of the exponential game, not a substitution of expected loss for the average of exponentials. Independent repetition gives $V_b(s)\ge V^b$, so equality holds. This proof also works for $w$ with zeros.

For $1\le T\le r$ the larger branch of $V$ is $1/T$, and for $T\ge r$ it is $(1+r/T^2)/(1+r)$. The first objective $-\log V-s\delta$ is linear with slope $1/2-\delta$. The derivative on the second branch is $r2^{-s}/(1+r2^{-s})-\delta$, decreasing from $1/t-\delta$. Maximizing gives (9.1) via (8.1), with the limit at $\delta=0$; for $t=2$ the middle interval collapses. Comparisons at rational budgets and rates are integer power comparisons after clearing exponents.

Two useful strengthenings follow directly.

* For any table and any rational $h>0$, join $i,j$ when $\Delta_{ij}=\max_q\min_a(\rho(i,q,a)+\rho(j,q,a))\ge h$. If the graph has an edge, $F_t(d/h)$ is a lower bound even for $(\log K_n)/n$ and $R_b/b$: only the pair test was used in the converse. Try all distinct positive entries of $\Delta$. If every independent set admits simultaneous zero loss and a uniform strategy costs at most $h/2$ on all letters and all losses are at most $h$ after deleting dominated actions, the preceding upper bound also applies.
* In the graph class, for $\delta<1/2$ use $k=n,x=\delta$ if $\delta\le1/t$, else $k=\lceil n(1-2\delta)/(1-2/t)\rceil,x=1/t$. In the first $k$ slots use independent random independent sets and elsewhere the fair action mixture. A word with at most $\lfloor kx\rfloor$ misses is served, since $\lfloor kx\rfloor+(n-k)/2\le n\delta$. Its probability of service is at least $P=t^{-k}\sum_{j=0}^{\lfloor kx\rfloor}\binom{k}{j}(t-1)^j$ by coupling with independent uniforms. Thus $\lceil2^{nF_t}\rceil\le K_n\le\lceil(1+n\ln m)/P\rceil$. This statement concerns actual labels.

### 9.2 A nonconstant-price decidable certificate

Let $\mathcal D=\{l\ge0:l_i+l_j\ge\Delta_{ij}\}$ and $\mathcal R$ be the upward closure of attainable one-letter losses. Always $\mathcal R\subseteq\mathcal D$. Test $\mathcal D\subseteq\mathcal R$ by clipping at $2M$ (preserves all pair constraints), testing the finitely many resulting vertices by LP and using upward closure. Suppose this test passes and
\[
 \Delta_{ij}\le\max(\Delta_{ik},\Delta_{jk})\quad(\text{all }i,j,k).
\]
Then every $V_b(s)=V_1(s)^b$ and $R_J=R_1$ for all budgets. In particular this applies to **any ultrametric**, allowing zero distances between distinct letters, charged on its two endpoints by two alternative actions per pair. In that family the one-question mixing interval is nonempty precisely when the two allowed losses sum to at least the edge price.

To prove the assertion fix $s>0$ and any prior $w$; let $Z=\max_{l\in\mathcal R}E_w 2^{-s l}$. If $a_i b_j\le2^{-s\Delta_{ij}}$ for all $i,j$ with $a,b$ nonnegative, then
\[
 (E_w a)(E_w b)\le Z^2 . \tag{9.4}
\]
Exclude zero vectors and rescale reciprocally to common maximum $t\le1$. If $b_k=t$, then $a_i a_j\le\min(a_i t,a_j t)\le2^{-s\max(\Delta_{ik},\Delta_{jk})}\le2^{-s\Delta_{ij}}$. The $b,b$ products satisfy the same inequalities. Thus $c_i=\max(a_i,b_i)$ satisfies $c_i c_j\le2^{-s\Delta_{ij}}$. The vector $-\log(c_i)/s$, clipped at $2M$ including infinities, belongs to $\mathcal D=\mathcal R$ and its exponential dominates both vectors, proving (9.4).

The assertion with product bounds $a(u)b(v)\le2^{-s\sum_i\Delta_{u_iv_i}}$ tensorizes to $Z^{2b}$ by induction: fix the two possibly different first letters, apply the shorter inequality to the remaining slices after dividing out the first bound, then divide each slice mean by $Z^{b-1}$ and apply (9.4). For a joint upper vector use $a=b=2^{-s l}$; the pair constraints follow from (1.3). Choose an optimal one-letter prior. Independent repetition in the reverse direction proves the claim (at $s=0$ it is immediate). This certificate, unlike Theorem G, does not demand binary prices. Neither is asserted necessary for additivity.

### 9.3 Symmetry: what can be quotiented?

If a group acts on input letters preserving $g$, it preserves the entire upper region by (1.3), and its bounded vertex set. Average a prior over the action: the maximum column expectation is convex and invariant, so the minimum is unchanged by restricting to invariant priors. Or average an optimal covering mixture in the dual game. The same holds for the independent action on $b$ coordinates, including coordinate permutations. Thus the LP at each slope can use orbit averages of its entries. For a transitive letter group the uniform prior already works at **every** fixed length. This is not a proof that one block suffices.

An actual alphabet reduction is possible if letters are clones: suppose $g(p)=g_0(\pi_*p)$ for a surjection $\pi:X\to X_0$ and the function of a smaller table. Lifting a posterior on the projected family by choosing one representative word per projected word, or pushing the original posterior down, proves equivalence of J feasibility by (1.2). Pull back a cover or project one to obtain **identical** $K_n$. The criterion can be tested on a common subdivision of the piecewise linear graphs. In particular if the quotient has a single hardest question or belongs to §9.1 or §9.2, it certifies decidability. Orbit membership alone does not imply clone equivalence: the two binary Hamming letters are interchanged by symmetry but cannot be merged at zero loss.

For a finite cyclic phase group $C_M$, a loss list depending only on phase differences has this averaging symmetry when the questions and actions transform correspondingly. One commuting product of cyclic translation groups is already transitive on the hard alphabets of §§3–6 (tags also allow cyclic translation). The independently audited **additional** cyclic restriction from E is recorded in the source audit, not needed to prove Theorems A–B. A continuous action of $U(1)$ on a finite discrete alphabet is trivial: a path from the identity to any group element projects to a continuous path in a discrete finite set, hence is constant. Finite phase bins, an invariant orbit statistic and a continuous-valued channel are three different constructions. No claim about a particular electromagnetic implementation follows from the finite-table theorem.

### 9.4 Stronger, simultaneous relabeling conventions

The word “symmetry” can hide an avoidable issue. Suppose each element $g$ of a finite transitive input group preserves the table by a question permutation $\sigma_g$ and a possibly question-dependent relabeling $\tau_{g,q}$ of its answer columns:
$\rho(gx,\sigma_g q,\tau_{g,q}a)=\rho(x,q,a)$.
The given choices need not respect multiplication. Make a new question $(g,q)$ for every group element and old question, with price $\rho(g^{-1}x,q,a)$. The identity slice is the old table, and every other new question is an old question with permuted actions. Conversion uses just the current question in either direction, so even the finite label counts for J, C and L are unchanged. For the information rates this follows from (1.3), since the posterior function is unchanged. Now $h$ acts by $(g,q)\mapsto(hg,q)$ with **no relabeling of actions at all**. No extra input or answer is required. There can be repeated or reordered questions.

In particular if repeated questions are allowed, the cyclic metric obstruction of §12 persists for literal simultaneous cyclic symmetry with two fixed answer names. One may instead use just the two orderings of each unordered pair and let the cyclic group translate the two ordered endpoints. This is distinct from the unique unordered-pair convention, whose obstruction at even orders divisible by four is explained in Appendix B. Conversely in a one-price graph class even arbitrary question duplication and such global symmetry do not disturb the positive formula. These are statements about finite actions and phase relabeling, not about learning a representation of continuous phase.

---

<a id="s10"></a>

## 10. The additivity decision itself

The finite-witness observation in §8.4 gives an upper bound. Here we give a matching reduction. It uses **a localized estimate**; the square-root estimate of §6 with a fixed lower bound on the density of active sites would not suffice.

**Theorem N.** For each fixed integer $b\ge1$, it is $\Sigma^0_1$-complete to decide $R_J<R_b/b$, and $\Pi^0_1$-complete to decide equality. In particular strict advantage over causal decoding is c.e.-complete. More strongly, given any $N_0\ge1$, one can compute from a machine a transitive rational table at $D=1/4$ for which
\[
 R_b/b=1\quad(1\le b\le N_0),\qquad
 R_J=\begin{cases}1&\text{nonhalting},\\ <1&\text{halting}.\end{cases} \tag{10.1}
\]
The strict side has an effective instance-dependent margin. A finite list of exact short information rates therefore cannot even distinguish equality from strict improvement on this family.

Take S and append a fresh permutation letter $u$ with the added demand that none of $u,u^2,\ldots,u^{N_0}$ fixes the root. Perfection extends by a product with a cycle of length $N_0+1$; soundness cannot worsen. On any set of size at most $N_0$ no root can pass. Let $v_{\le n}$ denote the greatest acceptance among nonempty models of size at most $n$ for this enlarged test. Write $\lambda$ for the positive soundness gap in S.

### 10.1 A discounted active branch

Use §6 with $r_0=1$, still in raw units, **before** normalization. Write $M_h=M_0N$ for the alphabet size of these main and buffer letters. Change every active price by the factor $1-\sigma$, leaving the passive price $P_0$ alone. Choose constants
\[
 \begin{split}
 H'&=H_0-1,\qquad J_0=l+9+2q,\\
 E_3&=1+S_a(l+5)+4(2B+H_0)+2BqJ_0,\\
 E_4&=E_3(1+8B+4Bq),\\
 u_*&=\min(1,1/(4E_3),\lambda/(4 L_* E_4)),\\
 \zeta&=u_*^2/8,\qquad \sigma=\zeta/(4h).
 \end{split}
\]
$H'/2-8B\ge1$ and $H'/q-2B\ge1$. We will prove that if $v_{\le n}\le1-\lambda$, then for every upper vector $l'$ of this discounted $n$-strategy game,
\[
 E_{\rm unif} 2^{-l'}\ \le\ 2^{-nP_0}. \tag{10.2}
\]
Only a single slope is needed. All symbols of §§3–6 not explicitly changed retain their values.

Suppose not. Take $\mu$ proportional to $2^{-l'}$ on words of main and buffer letters $(X,Y)$. Then
\[
 n s=n\log M_h-H(X,Y)+E_\mu l'-nP_0<0.
\]
By (1.3) for each posterior, **every** ensemble with this barycenter has expected total Bayes loss at most $E_\mu l'$. Use exactly the conditional buffer laws, indicators $\theta_i$, majority masks $S_i(R)$ and $\Gamma$ of §6 (using the *undiscounted* $g_b$ for $\theta_i$). Set $a=n^{-1}E\sum_i S_i(R)$ and $a'=n^{-1}E\sum_i\theta_i(X)$.

The discounted minimum is $\min(P_0,(1-\sigma)(g_{\rm main}+g_b))$. At any posterior the active branch drops by at most $\sigma(2B+2h)\le\zeta$. The two lower estimates of §6.2 therefore give (6.1) with $H'$ instead of $H_0$ and $s'=s+\zeta a'$ instead of $s$. In detail, for an individual conditional type, subtract $\zeta\theta$ from the common lower bound; at $\theta=0$ the remaining active drop is paid for by reducing the penalty from $H_0$ to $H'$. Concavity of $g_b$ justifies averaging the conditional bounds, as before. The right side is $H(X)-n\log M_0+ns'$ by the definition of $s$. This reasoning needs no uniform-on-a-label assumption.

The pair proof of (6.2) gives the same inequality with $s'$ because the modified penalty still absorbs the mask cost. In particular $s'\ge0$, $|a-a'|\le4s'$, and
\[
 0\le s'<\zeta(a+4s'),\qquad a>0,\qquad s'\le 2\zeta a\le u_*^2 a . \tag{10.3}
\]
We cannot replace the right side merely by $u_*^2$.

### 10.2 Localizing every error to active sites

Write $u=u_*$. In the one-role coupling to the ideal main word count mismatches **only where that role has $S_i(R)=1$**. We claim expected count at most $n a J_0 u$ and
\[
 H(X)\le n\log M_0-r_a n a+na S_a(l+5)u . \tag{10.4}
\]
For active signals only, the sum of expected ordinary first-side divergences is at most $2ns'$ from (6.2), the expected number of active scalar sites is $nla$, and hence the TV sum is at most $n\sqrt{la s'}\le na\sqrt l\,u$. Exceptional steps and mode changes cost at most $5ns'$. Use the same argument on active tags at cost $\le2nau$. All these estimates condition on the full raw word first. The entropy estimate uses the active signal Gibbs bound of §6.4 and full log sizes everywhere else.

For the raw slots take the ordinary sequential maximal coupling to independent uniforms, generating the next true raw symbol from its own history alone. Given the entire true raw word the probability of a mismatch at a step of true conditional law $p$ and actual symbol $x$ is
$(p_x-1/q)_+/p_x\le q\|p-U_q\|_{\rm TV}$.
Indeed one may generate the true word first and apply the stepwise maximal-coupling kernels given its symbols; equivalently the true continuation is independent of past ideal draws given the true history. Thus conditioning on a mask chosen using *future* true raw symbols costs at most this explicit factor $q$. There are $4na$ expected active raw slots and the sum of unconditional expected squared TV distances is at most $ns'/2$ by the entropy deficit of $R$. Weighted Cauchy–Schwarz gives at most $2qnau$ mismatches there. Reverse the joint kernel as in §4.3, preserving the seed when evaluating the mask and centers. The three costs prove the claim.

Use the all-Latin coupling of §6.4. On **all-active** coordinates the loss from replacing true letters by ideal ones is charged to the active mismatches, at most $2Bqn a J_0 u$ in expectation. At mixed coordinates simply use $g_{\rm main}\ge0$, so after subtracting $B+d_s$ the possible negative term is at worst $-2B$ and the penalty pays at least $H'/q$. At all-passive sites the weight is zero. Replacing $\bar\theta_i$ by $\bar S_i$ throughout costs at most $4ns'(2B+H_0)$. On all-active sites the conditional expected ideal probe surplus is nonnegative by §5.2; this conditioning uses just the raw words and seeds, **not** the noise or the event of no mismatches. With (10.4) the expected number of mixed coordinates is at most $naE_3u$. The spectral rounding in §6.4 gives a deterministic subset $S$ with
\[
 E|S\triangle S(R)|\le2naE_3u,\qquad m'=|S|\ge na/2>0 .
\]

For arbitrary probes on $S$ follow the exact forced-mask construction of §6.5. The expected number of changed **positions in $S$** is at most $na(J_0+2E_3)u$ per role: charge originally active mismatches there to (10.4)'s coupling, and every site of $S$ originally passive to the symmetric difference, regardless of all its fields. No estimate on edits outside $S$ is needed. Drop nonnegative penalties and $\Gamma$ and move $r_a n a$ to the left. Replacing this by $r_a|S|$ costs at most $2Bna E_3u$, and replacing the weights costs at most $2B(4ns'+2naE_3u)$. With (10.4) this gives
\[
 E\sum_{i\in S}(H_i-B-d_s)\le na E_4 u.
\]
Indeed the summed coefficient is bounded by $1+S_a(l+5)+2BE_3+2B(4+2E_3)+2Bq(J_0+2E_3)\le E_4$. Divide by $m'$ and apply §5. The actual extracted model has size **$m'\le n$** and defect at most $2L_* E_4u\le\lambda/2$, a contradiction. This proves (10.2). The localization is what rules out arbitrarily dilute active sets even when the boundary is reached on a completely passive scheme.

### 10.3 Adding an independent one-question component at tangency

Take the independent sum with the single-question six-letter table of cyclic shifts of $(0,2,4,4,4,4)$. The new action chooses both an old action and a shift; prices add. The budget is $P_0+1$; divide all prices by $4(P_0+1)$ to obtain $D=1/4$. The maximum is at most $2qB+2h+4\le4(P_0+1)$ and every row has a zero. The table is transitive.

If (10.2) holds, each joint $n$-strategy on the combined table has exponential mean under uniform product inputs at most $2^{-n(P_0+2)}$. Indeed the extra guesses may depend on the entire old query, but for each old word $w$ choose the string $Q_w$ maximizing the **old** loss alone for the projected strategy, giving an old worst vector $l'(w)$. It is common to all extra words $z$. A combined upper vector obeys
\[
 l(w,z)\ge l'(w)+\sum_i E c(z_i,D_i(Q_w)).
\]
For every pure shift the exponential mean over a uniform extra symbol is $1/4$; Jensen for the action and independence of the extra inputs give $E_z 2^{-l(w,z)}\le 2^{-l'(w)}4^{-n}$. Average over $w$ and use (10.2). Thus $C_n(1)\ge n(P_0+2)$ and $R_n/n\ge1$. Conversely use the passive action and, under any input law, shifts $D_i=z_i-e_i$ modulo six with independent offsets $e_i$ of law $p=(16,4,1,1,1,1)/24$ independent of the inputs. This channel has cost $n(P_0+1)$ and information at most $n(\log6-H(p))=n$; vertex decomposition preserves the upper bound. This proves all equalities required in (10.1).

If the machine halts the enlarged test has a perfect finite model. Write $d_f=P_0-r_f=B+d_s+d_b>0$. The active construction of §6.1 reaches rate at most $r_f$ at discounted cost $(1-\sigma)d_f$ per active site; the passive cost is $P_0$. Put $g=r_f+\sigma d_f$ and $\beta=\sigma d_f/g>0$. Use the active scheme on a rational fraction $f=2t/g$ for any positive rational $t\le\min(1/2,g/4,\beta/100)$. The saved budget is $2t$. In the extra component mix the tilted law $p=(16,4,1,1,1,1)/24$ with the uniform law $U$ to type target $p_t=(1-t)p+tU$, costing $1+2t$. Rounding to the zero-cost symbol and translating gives rate at most $\log6-H(p_t)$. Its entropy obeys
\[
 H(p_t)=H(p)+2t-\mathrm{KL}(p_t\Vert p)\ \ge\ H(p)+2t-48t^2 .
\]
For the last step use $\ln x\le x-1$, $1/\ln2<2$, and $\sum(U_i-p_i)^2/p_i=\sum U_i^2/p_i-1\le24$. Matching rational lengths by repetition and taking limits, the combined rate is at most
\[
 f r_f+1-2t+48t^2\ \le\ 1-\beta t <1 .
\]
The saving is positive no matter how small the chosen discount. The construction does not fix a uniform positive gap independent of the instance.

Finally $R_J<R_b/b$ iff some finite $k$ has $R_k/k<R_b/b$ by (8.2), a c.e. test by §8.3. The reduction with $N_0=b$ gives hardness and the equality assertion follows by complementation. The same proof handles any nonempty finite list of lengths via its maximum. This completes Theorem N. $\square$

---

<a id="s11"></a>

## 11. Witnesses at the boundary

### 11.1 What is minimal?

There is no undecidable **individual finite yes/no instance**: undecidability is a statement about one algorithm on an unbounded family. Here are precise size statements instead of an unsupported smallest-undecidable-matrix claim.

* Two different inputs and at least two action choices are necessary for positive memory in our row-normalized model. With one action or one input there is a common zero strategy. The $2\times1\times2$ Hamming table $[x\ne a]$ is minimal in these counts. At $D=1/4$, $K_1=2$ and $K_2=2$: store the first bit, guess the other fairly, and one label is impossible by testing uniform inputs. Yet $R_J=R_C=1-h_2(1/4)$ by (9.1). Thus strict **finite-label** submultiplicativity is not a timing advantage. At $D=1/2$ one randomized label suffices; a deterministic one does not even at length one.
* One question cannot separate J from C. Two **actions** already suffice for strict asymptotic separation (§11.3), with no refusal. This is minimal in action count. The three-input example is also deletion-minimal in its input set; this does not rely on or claim a global binary-input theorem.
* Two **questions** already suffice for strict advantage (§11.5), again with just three inputs. These two separate minima are not asserted to be simultaneously attainable.
* With two ordinary actions and no additional undominated option, **one** positive price is universally additive, whereas **two** distinct positive prices suffice for strict failure even within an arbitrarily small open interval about $1/2$ (§11.4). That cardinality is exact. This is not an assertion of undecidability with just two price levels.
* A pair conflict graph alone cannot identify additivity. When no pair of distinct letters has a common zero strategy the zero-loss graph can be a clique on both sides of the boundary. Even the same fixed input set and the same pattern of ordinary zero entries can be used in §11.4. In the positive case replace every positive price by $1/2$; in the negative case change just prices.

### 11.2 The archived six-observation separation, rederived

In A §§8–11 the alphabet is $(i,u)\in\mathbb Z/3\times\{1,2\}$, with actions 1, 2 and refusal. Use raw units of twelfths. On $E_j$ the loss triples are $(0,6,4)$ at group $j$, $(12,0,4)$ at $j+1$, and zero elsewhere. On $U_j$ only group $j$ pays: correct mark zero, wrong mark 12, refusal 3. Set $d=7/2$, i.e. $D=7/24$. One position needs three labels: a group is protected for 3, and on two consecutive groups the $2:1$ law costs 4 against every action on their edge. Per-position risk has rate $\log3$, not the rate below.

For one-letter upper losses $l$ let $a_i=\max_u (4-l_{iu})$. Since twice the first group loss plus the second on $E_i$ is 12 for every action,
$2a_i+a_{i+1}\le0$. Thus at most one advantage is positive; call it $a\le4$. The next and previous advantages are at most $-2a,-a/2$. For $a>1$ and a maximizing mark, write $\alpha$ for nonrefusal probability and $p$ for the probability of guessing that mark on its micro-question. Then $12p\ge a-1+9\alpha$, so $\alpha\ge(a-1)/3$ and the other mark costs at least $3(1-\alpha)+12p\ge3a$. Consequently for $z\ge1$ the uniform-input mean of $z^{4-l}$ is bounded by
\[
 \max\{1,(z+z^{-2}+z^{-1/2})/3,
                  (z^4/2+3z^{-8}/2+z^{-2})/3\}.
\]
Indeed on $[0,1]$ bound the good group by $z^a$, and on $[1,4]$ by $(z^a+z^{4-3a})/2$; the sums are convex on each interval. For $z=149/100$ and $747/500$ the maximum is one (test $3-z-z^{-2}>0$ before squaring). Hence $R_C\ge(\log z)/2$ and $K_C(n)\ge z^{n/2}$.

On two positions use a center $h\in\mathbb Z/3$. Put $t=(i+i'-h)\bmod3$ and $s=(j+k-h)\bmod3$ for the two input groups and the question indices respectively. Always refuse on $U$. When both are $E$, use action 1 on each with probabilities indexed by $s$ of $(1/2,1/4,0)$; when just one is $E$ use $(1/2,1/3,1/4)$ on it. Use action 2 otherwise on $E$. For each $s,t$ maximize the sum of the components of the vectors $(6(1-p),12p,0)$ or $(3,0,0)$ at indices $a$ and $(t-s-a)\bmod3$ over $a$. The worst totals for the three $t$ are at most $(6,9,12)$ for all nine question-pattern and $s$ choices up to exchanging the two positions (twelve ordered cases). This is a legal J strategy even though the first marginal uses the other question.

For $N$ pairs a label is a center word. Cover the ternary group sums by translates of the discrepancy type $(11,3,1)/15$ at lengths divisible by 15. It costs exactly seven units per pair in the upper bound. By the type estimate, translations and aligned-block coding in §8.2,
\[
 R_J\le R_2/2\le(\log3-H((11,3,1)/15))/2
      <(\log(149/100))/2\le R_C.
\]
The strict comparison is $149^{15}15^{15}>100^{15}3^{15}11^{11}3^3$. There is a finite certificate at $N=240$: use every discrepancy word with sum at most 80, of volume
$V'=\sum_{j+2k\le80}\binom{240}{j}\binom{240-j}{k}$
over nonnegative $j,k$. For a regular translate cover of a universe of size $U$ by sets of size $V'$, greedily take the set covering most new points and charge each new point the reciprocal of their number. The total charge on any candidate set is at most $\sum_{i=1}^{V'}1/i\le1+\ln V'$, since when $i$ points of that set remain at least $i$ can be covered. Weight all translates equally to give each point coverage one. This yields $K\le(1+\ln V')U/V'$. Here $V'<2^{250}$ and $\ln2<0.7$ by the first four exponential series terms. The integer checks yield
\[
 K_J(480)\le\lfloor176\cdot3^{240}/V'\rfloor<2^{139}
       <(747/500)^{240}\le K_C(480).
\]
Thus 139 bits suffice for J and at least 140 are needed for C at that length. No $3^{240}$-entry list is claimed to have been materialized. Nor do these inequalities specify the exact limit for that table.

### 11.3 Three inputs, four questions, two actions, no refusal

This separate construction has a small alphabet but deliberately large denominators. The raw columns, ordered by inputs $0,1,2$, are
\[
\begin{array}{c|cc}
 &0&1\\ \hline
 E&(48,0,0)&(0,8,0)\\
 F&(0,15,0)&(0,0,15)\\
 U&(6,0,0)&(0,H,H)\\
 V&(0,6,6)&(H,0,0)
\end{array}
\qquad H=10^{50},\quad d=3749/500 .
\]
Normalize prices and budget by $H$. We prove $R_J\le R_2/2<R_1$ exactly. There is no numerical optimizer or floating point strict test in the proof.

The one-letter upper vectors $A=(12,6,9),B=(6,7,8),C=(6,9,6)$ are feasible: allow losses at least 6 and impose $l_0+6l_1\ge48,\ l_1+l_2\ge15$. The two edge mixing intervals are then feasible and the first actions on $U,V$ work. Every vector meeting these three conditions dominates a convex combination of $A,B,C$: vary $l_1$ from 6 to 7 to 9 for the minimal first and last components, and clip larger $l_1$ at 9. The following **joint**, not necessarily decomposed, upper vector also works:
\[
 L=\begin{pmatrix}18&12&15\\12&18&15\\15&15&12\end{pmatrix}.
\]
On $U,V$ always take the first action. On $E$ choose the loss vector $(12,6,0)$ if paired with $U$, otherwise $(0,8,0)$. On $F$ choose $(0,6,9)$ if paired with $U$, otherwise $(0,9,6)$. Each is an allowed mixture. The two component sums are bounded by $L$ entrywise for all 16 ordered query pairs. This is the only special decoder needed.

For $t=2^s>1$ set $z=1/t$, and let $W$ be the matrix of entrywise $t^{-l_i}$ for the three columns $A,B,C$. Write $w$ for the normalization to sum one of
$((t-1)/(1+z^3),t,1)$.
The three column means under $w$ are equal to
\[
 v=z^6(1-w_1(1-z^3)).
\]
The column distribution $\theta$ proportional to
$(1,z^3(1+z+z^2)/(1+z),1+z^4/(1+z))$
gives $W\theta=v\mathbf1$, by substitution. In particular $V_1(s)\ge v$ and $V_2(s)\ge v^2$. Endpoints at one use limits.

**Effect of the finite guards.** For $1<t\le t_+=1003/1000$ we have
\[
 V_1(s)\le v+6036/H . \tag{11.1}
\]
Test on $w$. If every loss is at most 1006, the $U,V$ constraints imply each is at least $6-6036/H$ (the chance of the expensive action is at most $1006/H$). Raise each deficient loss to 6. The edge inequalities were already necessary; the raised vector is in the stated upper region. Convexity bounds its moment by $v$. The change costs at most $6036/H$ since $\ln t<1$. If a loss at 1 or 2 exceeds 1006, use $w_1,w_2\ge1/3$ and
\[
 1-z^{1000}\ge1000(t-1)/(1+1000(t-1))\ge250(t-1)
\]
to bound the moment by $1-(250/3)(t-1)\le v$, since $v\ge z^9\ge1-9(t-1)$. If $l_0>1006$, convexity with $l_1+l_2\ge15$ and $w_1\ge w_2$ gives at most $w_0 z^{1006}+w_1+w_2 z^{15}$. This is at most $v$ because
\[
 (1-z^9)(t-z^6)\le63(t-1)^2
 \le \frac{t-1}{1+z^3}\,z^6(1-z^{1000}).
\]
Here $z^6>9/10$. This proves (11.1) in all cases, including potentially near-free rare letters.

**Strict joint improvement in the game.** Work on $t_-=20001/20000\le t\le t_+$. The vector $U'$ with nine entries $t^{-L_{ij}}$ has
\[
 (w\otimes w)^\top U'-v^2
  =z^{12}w_0^2(1-z^6)>10^{-16}. \tag{11.2}
\]
Subtract the product column $C,C$; the only changed entries are in row or column zero. The off-diagonal gain twice uses equality of the $A,C$ column means. The bound uses $w_0\ge(t-1)/6$, $1-z^6\ge(t-1)/2$ and $z^{12}>1/2$.

One prior alone does not give the required game inequality. Put $\gamma=(W^{-1}\otimes W^{-1})U'$. Direct expansion gives
\[
 |\det W|=z^{18}(1-z^2)\{(1-z^6)(z+z^3)+(1-z^3)(1-z)\}>10^{-10}.
\]
Indeed $1-z^2,1-z^6\ge(t-1)/2$ and $z^{18}>1/2,\ z+z^3>1$. Thus $|\gamma_j|<10^{22}$ by the two-by-two cofactors. Every $\theta_i\ge1/5$ on this interval. Set $\eta=10^{-26}$. Use joint column weights $\theta\otimes\theta-\eta\gamma$ and additional weight $\eta$ on $U'$. They are nonnegative. The row sum before normalization is $v^2$ for **every row**. Total weight is $1-\eta(\sum\gamma_j-1)$, since $(w\otimes w)^\top U'=v^2\sum\gamma_j$. By (11.2) the total is below $1-10^{-42}$. Therefore on this interval
\[
 V_2\ \ge\ v^2/(1-10^{-42})\ >\ (v+6036/H)^2\ \ge\ V_1^2 .
\]
The middle comparison uses $v\ge z^9>1/2$.

**Optimizing the slope.** For $t\ge t_+$ take the one-letter mix at $t_+$ and apply convexity of the power $\log t/\log t_+\ge1$ to each row. Since $v(t_+)^{500}t_+^{3749}>1$, its moment is at least $t^{-d}$. Thus $C_2/2-sd\le0$ by independent repetition. For $1\le t\le t_-$ use the feasible vector $(6,15/2,15/2)$ to get $C_2/2-sd\le (\log t_-)/500$. At $t_m=1001/1000$,
\[
 (v(t_m)+6036/H)^{500} t_m^{3749} t_- <1
\]
by integer powers, hence $R_1>(\log t_-)/500$. On the intervening compact interval the joint objective is pointwise strictly below the one-letter objective by (11.1)–(11.2). The maximum is attained, so (8.1) proves the required strict comparison. A moment improvement at one slope alone would not have proved this conclusion.

Remove input zero: both guards and $E$ now have a common zero action, leaving only $F$. Remove input one or two instead: only edges of height at most $48/7$ and guards costing at most 6 remain, so $d>d_*$ and the rate is zero. All proper input restrictions are additive. The first restriction has **positive** rate since $d<15/2$.

### 11.4 Two prices, arbitrary proximity, same zero pattern

We sharpen the three-price five-cycle construction of M §73 by using *oppositely oriented* questions within a group. Fix $b=2$ and any integer $C\ge128$, $T=2^C+1$, and write
\[
 H=2(C+b),\quad L=2(C-b),\qquad m_*=HL/(H+L)=C-b^2/C .
\]
Use inputs $(i,u)\in\mathbb Z/5\times[T]$. Each question on a pair has exactly two ordinary actions, respectively charging only its first and second endpoint. On different groups the price at both ends is $H$ for neighbors on the five-cycle and $L$ for nonneighbors. Within the same group, on distinct marks include **both** orientations of prices $(H,L)$. Divide by $4C$ and use $D=1/4$. Hence there are just two nonzero prices, and both can be made arbitrarily close to $1/2$. Translations in either factor act transitively.

A pair of positions needs at most five labels: send $i_2-2i_1\bmod5$. For any posterior in one fiber the group masses correspond by the permutation $i\mapsto2i+\mathrm{label}$ swapping edges and nonedges. Sort these masses as $p_1\ge p_2\ge p_3\ge\cdots$. Each high cross-group question costs at most $Hp_2$; if both maxima are of this kind the two group pairs differ, so the sum is at most $H(p_2+p_3)\le 2H/3\le2C$. A high and a low cross-group pair cost at most $(H+L)p_2\le2C$. A within-group question costs at most $m_*p_1$ by balancing its two charged masses. Together with a high pair this gives at most $Hp_2+Cp_1\le C+(H-C)/2\le2C$. Without high cross-group maxima both costs are at most $C$. Apply (1.2) without restrictions on correlations inside the fiber. Thus $R_J\le R_2/2\le(\log5)/2$ by repeating as aligned blocks (§8.2).

For the other direction take an arbitrary one-letter upper vector $l$ and let $u_i=\min_v l(i,v)$, $a_i=(u_i-C)_+$. On each cycle edge $a_i+a_j\ge2b$. If $u_i=m_*-y<m_*$, the orientation charging **$L$** at a minimizing mark forces every other mark to have loss at least $H(1-u_i/L)=m_*+(H/L)y\ge m_*+y$. Since $0\le y\le C$,
$2^y+(T-1)2^{-y}\le T$ (multiply by $2^y$ and factor). If $u_i\ge m_*$ simply use $u_i$. In all cases
\[
 T^{-1}\sum_v 2^{C-l(i,v)}\le 2^{b^2/C}\,2^{-a_i}.
\]
The five-cycle fractional chromatic number is $5/2$: maximum independent sets have size two and their rotations cover uniformly. The vector $a_i/(2b)$ is an admissible one-letter upper vector for its unit-price edge questions (each pair can be mixed independently). Formula (9.3) with $T$ there replaced by $2^b$ bounds the uniform mean of $2^{-a_i}$ by $\max(2^{-b},(2+3\cdot2^{-2b})/5)=7/16$; uniform dual weights follow by symmetry. Taking raw slope one gives
\[
 R_C=R_1\ge \log(16/7)-4/C
      >(\log5)/2 .
\]
The final comparison at $C=128$ reduces to $2\cdot245^{16}<256^{16}$. With all positive prices replaced by $1/2$ the graph is complete and (9.1) gives zero rate at $1/4$, with no advantage. The zero pattern is identical. In particular even treewidth of the **zero-loss** graph is not an explanation for the contrast (the two graphs coincide). This example establishes a sharp cardinality transition for universal additivity; its growing mark count is not advertised as minimal.

### 11.5 Two questions suffice; a doubly deletion-minimal witness

Here is a different strict separation. It attains the **minimum number of questions** and has just three inputs and three actions. It uses no refusal. Set $H=10^{16}$, $d=991/100$; divide both the entries and $d$ by $H$. List the columns in input order $0,1,2$:
\[
\begin{array}{c|ccc}
 &0&1&2\\ \hline
 U&(9,0,0)&(0,H,H)&(0,H,H)\\
 W&(18,0,15)&(0,12,9)&(0,H,0)
\end{array}
\]
On $U$ take action zero. On $W$ take action zero with probability $a$, otherwise action one. At $a=1,1/2,0$ the resulting one-letter upper vectors are, respectively,
\[
 A=(18,0,15),\qquad B=(9,6,12),\qquad C=(9,12,9).
\]
At intermediate $a$ the upper vector $(\max(9,18a),12-12a,9+6a)$ interpolates linearly on each half. At $a=1/6$ the worst cost is 10.

For a pair, again use the first column on $U$. Use column one (index 1) on $W$ against another $W$. Against $U$ use column zero with probability $2/3$, otherwise column one. This gives the upper vector
\[
 L=\begin{pmatrix}21&13&22\\13&24&21\\22&21&18\end{pmatrix}.
\]
Indeed take entrywise maxima of the sums from $(9,0,0)$ paired with itself, $(0,12,9)$ paired with itself, and $(9,0,0)$ paired with $(12,4,13)$ in both orders. Only dependence on the other question and this one mixture are required.

**One-letter bounds.** Put $t=2^s$, $z=1/t$, $p=z^3$ and let $M$ have columns $z^A,z^B,z^C$ entrywise. Define
\[
 w\ \propto\ ((1-p)/p^2,\ p/(1+p),\ 1),\qquad
 b=\frac{p^3}{(1+p+p^2)(1+2p^3)},\qquad
 \theta=(b,p^2 b,1-b-p^2b).
\]
Normalize $w$ to sum one. Direct multiplication gives
\[
 w^\top M=v{\bf1}^\top,\qquad M\theta=v{\bf1},\qquad
 v=p^3-\frac{p^6(1-p)}{1+2p^3}.
\]
For $1\le t\le t_+=41/40$ these are distributions with $\min_i\theta_i>3/40$ and $3/10\le w_1\le1/3,\ w_2\ge w_1$: for the first two mixture entries use $z^{15}/9$ as a lower bound, for the third use $b\le1/3$, and for the prior use $(40/41)^3\le p\le1$. By Jensen on column $C$, $v\ge z^{9+3w_1}\ge z^{10}$. We claim
\[
                 v\le V_1(s)\le v+90/H. \tag{11.3}
\]
The lower bound is the mix above. For the upper bound test any attainable upper vector $l$ on $w$. If $l_1$ or $l_2$ exceeds 200 the mean is at most
\[
 1-\tfrac3{10}(1-z^{200})
 \le 1-\tfrac3{10}\frac{200(t-1)}{1+200(t-1)}
 \le 1-10(t-1)\le v .
\]
Otherwise both the total probability of expensive actions on $U$ and that of action two on $W$ are at most $200/H$. Replace the former by action zero and the latter by action one. The increase per component of the worst loss is at most $18\cdot200/H$ (take a maximum over questions, not a sum). The new vector of worst losses interpolates between $A,B,C$. By convexity its moment is at most $v$, and the original mean exceeds this bound by at most $(\ln t)18\cdot200/H\le90/H$. No bound on $l_0$ was assumed.

**Strict inequality on a whole interval.** Write $T_{ij}=z^{L_{ij}}$, $t_-=251/250$. For $t_-\le t\le t_+$, expanding and factoring gives
\[
 \begin{split}
 w^\top T w-v^2 &=
 \frac{z^{18}(1-z)^3(1+z)^2(z^2-z+1)(z^2+z+1)}{(2z^9+1)^2}\,P(z),\\
 P(z)&=2z^{10}+2z^8+2z^7+z^6+z^5-z^3-2z^2-z-1.
 \end{split}
\]
This is $>1/(2\cdot10^7)$: in positive increasing factors use $z=40/41$, use $1-z\ge1/251$, denominator at most 9, and replace the negative terms of $P$ by $-5$ in total. Also
\[
 |\det M|=z^{18}(1-z)^2(z^2+z+1)^2(z^6+z^3+1)(z^{12}+z^9+1)>35(1-z)^2 .
\]
Each cofactor is a difference of powers with exponents differing by at most 21. Thus $|(M^{-1})_{ij}|\le(3/5)/(1-z)$. Set $\gamma=M^{-1}T M^{-\top}$. Subtract the product $z^C(z^C)^\top$ from $T$: the sum of absolute entry changes is at most $(3+2\cdot8+2\cdot4)(1-z)$. Since the subtracted product is a single product column, $|\gamma_{ij}|\le1+(3/5)^2\cdot27\cdot251<2500$.

Take weights $\theta_i\theta_j-\gamma_{ij}/500000$ on product columns and $1/500000$ on $T$. All are nonnegative since $(3/40)^2>2500/500000$. Every row has unnormalized moment $v^2$, while total weight is
\[
 1-\frac{w^\top T w-v^2}{500000v^2}<1-10^{-13}.
\]
Therefore $V_2(s)\ge v^2/(1-10^{-13})>(v+90/H)^2\ge V_1(s)^2$: use $v^2\ge (40/41)^{20}>1/2$. This step tests all priors, not only $w\otimes w$.

**The optimum.** At $1\le t\le t_-$ use $a=1/6$ to bound the joint objective per symbol by $(9/100)\log t_-$. At $t\ge t_+$ it is at most zero by repeating the mix at $t_+$ and applying convexity of the power $\log t/\log t_+$ as in §11.3. The two exact comparisons needed here, with $t_m=253/250$, are
\[
 v(t_+)^{100}t_+^{991}>1,\qquad
 (v(t_m)+90/H)^{100}t_m^{991}t_-^{9}<1 .
\]
They are rational integer-power inequalities. The second gives $R_1>(9/100)\log t_-$. On the intervening compact interval the strict joint improvement applies at the maximizing slope. Hence $R_J\le R_2/2<R_1=R_C$.

**Minimality and controls.** Deleting either question leaves an additive table. Deleting input zero leaves just one effective question: on inputs 1 and 2 use the posterior $(1/3,2/3)$ to force at least 10 on $W$, so this restriction has positive rate. Deleting 1 leaves a common zero on $W$; deleting 2 lets us balance $18a=12(1-a)$ at $36/5$. In either case $U$ costs at most 9, so the rate is zero. Thus all proper nonempty input or question restrictions are additive. Finally set every positive entry to $H$ **without** changing $d$ or the zero pattern. Action two on $W$ then dominates action one, and $U$ already has only two distinct columns. This is a two-action, one-price complete conflict graph: the rate is positive and additive by §9. We have not proved minimality of the total number of entries or excluded a two-input separation for arbitrary rational losses.

One may even require additivity after deleting any one **common action index**, with a particular naming. Interchange indices zero and one on $U$ only (per-question relabeling preserves every timing), and perform row subtraction again after deletion. Removing 1 now makes $U$ free. Removing 0 gives a remaining $W$ column of cost $(0,0,9)$, and $U$ costs at most 9. Removing 2 leaves on $W$ the columns $(18,0,6),(0,12,0)$, balanced at most $36/5$ by probabilities $2/5,3/5$; again $U$ costs at most 9. A single retained action is free. This assertion is labeling-dependent; it does not forbid deleting redundant actions **locally**.

---

<a id="s12"></a>

## 12. Why even a cyclic metric with two actions can be hard

This chapter is an independent derivation of the sparse **gap** results of E, not a new proof of exact contact in that restricted class. It also explains why replacing “all prices equal” by “the two prices of **each question** equal” changes the answer. The letter $D$ is reserved for the normalized budget; several other parameters below are local to this chapter.

**Theorem E′ (audited sparse boundary).** Use the cyclic group of order $2^t$, $t$ a positive integer, as alphabet. For each unordered pair have just one question, its two actions charging only their respective endpoints, at the **same** rational translation-invariant distance. An optional dominated refusal changes nothing. Require a metric with every off-diagonal distance in $(1/2-\eta(t),1/2+\eta(t))$, where $\eta(t)$ is a specified total computable rational function, $0<\eta(t)\le1/8$. At $D=1/4$:

1. Some fixed finite absolute error is uniformly achievable if and only if $\sup_t t\eta(t)<\infty$.
2. If this product is unbounded, no prescribed constant error is uniformly achievable and the strict cut at **any** fixed positive rational is c.e.-complete on this decidably presented class. The reduction can additionally promise the output rate lies in any prescribed positive neighborhood of that rational. Both sides have strict slack, which may shrink with the instance. This is a promise on the reduction, not a claim of c.e. membership for an intersection with a lower open cut.
3. The symmetry used is invariance of the posterior function, or equivariance with a choice of column permutation **per question**. The claimed price restriction is not a single finite list of allowed prices for all instances.

In the bounded case, send exactly a fraction $2\eta/(1+2\eta)$ of the positions (round up) and mix fairly on the rest. This bounds $R_J$ between zero and $2t\eta/(1+2\eta)$, whose midpoint suffices. We prove the negative side in full below.

### 12.1 A single signed score

For a symmetric rational zero-diagonal function $W$ on letters define
\[
 \Psi(F)=\max_{u,v\in F}\sum_i W(u_i,v_i),\quad
 P_W=\sup_{n,\varnothing\ne F\subseteq X^n}(\log|F|-\Psi(F))/n,\quad
 A_W=\sup_{n,F:\Psi(F)=0}(\log|F|)/n.
\]
Only nonempty families are used. Pairs may coincide, so $\Psi\ge0$ and $0\le A_W\le P_W\le\log|X|$. We will construct from a Boolean permutation test a score with
\[
 3M+A v\ \le A_W\ \le P_W\ \le 3M+A v+A e_A,\quad
 A=2^a,\quad M=A^8,\qquad e_A\longrightarrow0\ \text{effectively}. \tag{12.1}
\]
Letters $A,M$ here are parameters, not the action set and normalization of §1.

Keep the formal names, relations, datum $(c_w,b_w)_w$ and $I_w$ of §3. Add an unused generator and ignored word if necessary so there is at least one output and at least one test word. A letter contains three $M$-bit strings per name, the datum $J$ among $q=9^{|\mathcal W|}$ possibilities, and exactly $A P((I_w)_w)$ unconstrained bits, with $P$ the Boolean acceptance predicate. In $n$ positions these give columns $F_{u,r}$ of length $N=Mn$; the three identity columns are raw and the other $s$ columns are outputs, indexed by $\nu=(u,r)$. Repeat each datum on its group of $M$ bits. For two records use the XOR differences $f_{u,r}$, $x_r=f_{1,r}$ and the within-group fractions $t_{u,r,i}$ of ones. All inner products on columns are divided by $N$.

Use distinct powers $a_\nu=1,2,4,\ldots$ on output columns, $C=\sum a_\nu$. Put
\[
 D_*(t)=t-20(t-9/10)_+,\qquad
 U=\sum_\nu a_\nu\, n^{-1}\sum_i[D_*(t_{u,r,i})-D_*(t_{1,r,i})].
\]
$D_*$ is 20-Lipschitz, $D_*(1)=-1$, $D_*(t)+1\ge1-t$ and $0\le t-D_*(t)\le2[t>9/10]$. Define $V$ by summing with **new** distinct powers of two, of total weight $B$:

* $\langle f_{u,1}, f_{v,2}\rangle-\langle f_{w,1},x_2\rangle$ for $u=vw$, and $\langle f_{u,1},f_{u,3}\rangle-\langle x_1,x_3\rangle$ for every $u$;
* for each tested $w$ and each color $j$,
$\langle[b_w=j] f_{w,1},f_{w,2}-f_{w,3}\rangle-\langle[c_w=j] x_1,x_2-x_3\rangle$.

Let $Z=\sum_w\langle I_w,f_{w,1}\oplus x_1\rangle$. At sites with unequal data set the color and $Z$ terms to zero. With $G=\prod_\nu(1+a_\nu)$, $K_0=200000G$, $\xi=1/(48K_0B)$, $\tau=M^{-2}$, define the average score
\[
 \Omega=(3C+2)d(J,J')/\tau+U+Z+\xi V
\]
using normalized Hamming distance. Multiply the one-site summand by an integer clearing denominators and large enough that the multiplier times $\tau$ is at least the log letter count, giving a symmetric integer $W$ of zero diagonal. Everything is fixed before choosing $n$.

Any finite model gives a family: raw columns free, each output a permutation of **whole groups** by the corresponding name, data as in §3.5, unconstrained bits arbitrary. The terms all vanish on any pair, including $U$ because complete groups move. This proves the lower half of (12.1). For the upper half only consider $\log|F|\ge3N$ and $\Psi(F)\le n\log|\text{alphabet}|$. All record pairs then have $\Omega\le\tau$. As $U\ge-2C$ and $|V|\le2B$, the datum words have diameter at most $n\tau$. A radius-$nt$ ball on $m$ symbols has size at most $2^{n f_m(t)}$ for $0\le t\le1/2$ with $f_m(t)=h_2(t)+t\log(m-1)$: change each center symbol independently with probability $t$, uniformly among alternatives, and each word in the ball gets at least the reciprocal probability. Take $a$ with $f_q(\tau)\le1$. Fix a most common datum at cost at most $n$ log units. For uniform records on this subfamily, with raw columns $R$, output columns $Y$ and indicated acceptance $r_0$,
\[
 \log|F|\le n+H(R)+H(Y\mid R)+nA r_0 . \tag{12.2}
\]

### 12.2 Conditioning twice, for two different purposes

In a conditional cell write an output group as a vector $Y$ of signs divided by $\sqrt M$, with mean $m$ and covariance $\Sigma$. Define $\rho=\mathrm{Tr}(\Sigma^2)$; let $p$ be the chance that independent copies have mismatch fraction $t>9/10$. The squared norm of the conditional mean can be increased **in expectation** by at least $\rho$ by recording one bit: reveal a sign, bound the resulting variance of each predicted sign below by squared covariance by Cauchy–Schwarz, then average over the revealed coordinate. A one-bit increase of at least $p/48$ is also possible. Expand $Y^\top Y'$ into $\|m\|^2$, the centered product and the two centered products with $m$. If it is below $-4/5$, one of the last three is below $-1/4$. The centered product has second moment $\rho$; if $v_0=\Pr((Y-m)^\top m<-1/4)$, this gives $p\le16\rho+2v_0$. Revealing the indicated event increases squared mean by at least $v_0/16$. Choose the better option. Simultaneous revelations for all groups cannot reduce the expected increases, by conditional Jensen. The choice can depend on already known data.

**First conditioning.** Start with $R$, reveal the $p/48$ bits for all groups each round. For conditional independent draws let $T_j,Q_j$ be the expected mismatch and probability of $t>9/10$, averaged over positions and summed over outputs with weights $a_\nu$ after round $j$. Raw differences are zero, so $EU\ge T_j-2Q_j$, and $E|V|\le12B T_j$ by charging a nonzero product to an output bit difference. Thus $T_j/2\le\tau+2Q_j$. Since conditional mean squared norm is one minus twice expected mismatch,
\[
 T_{j+1}\le T_j-Q_j/96\le(1-1/384)T_j+\tau/192.
\]
After $k=384\lceil\log(C/\tau)\rceil$ rounds $T_k\le3\tau$. Each output column has average conditional modal error at most $3\tau$ (two-draw mismatch bounds modal error). By binary entropy concavity,
\[
 H(Y\mid R)\le nL_0,\quad L_0=sk+sM h_2(3\tau),\qquad
 H(R)\ge 3N-n(A+1+L_0).
\]

**Second conditioning.** Restart from the fixed-datum law, **not** from $R$ or the revealed bits. Reveal the $\rho$ bits for $K=A^4$ rounds. Hereafter averages use weights $a_\nu/(nC)$ over groups, and expectation over conditions. The squared means are bounded by one. At some pre-round condition variable $D'$ the average $\rho$ is at most $1/K$ and
\[
 H(R\mid D')\ge3N-N\delta,\quad \delta=(A+1+L_0+sK)/M.
\]
The $sK$ is **not** part of $L_0$. Conditional on each $D'$ couple three independent uniform binary columns $X$ to the true $R$, continuing to a full record. The sum of expected normalized raw edit distances, averaged over $D'$, is at most $e=\sqrt{3\delta/2}$ by sequential maximal couplings and §4.1. Fix these kernels. For any coupling of two uniform inputs conditional on the same $D'$, use independent kernel randomness on the two sides. The records always satisfy the score inequality, including for directions chosen after examining the kernels.

### 12.3 Rigidity despite the negative near-complement price

First take complementary uniform inputs. Let $S$ be the weighted expected **equal** fraction of output bits (weights sum to $C$). The $D_*$ bounds give $EU\ge S-40Ce$. With all differences one the cross terms vanish, so by at most six occurrences per summand $E|V|\le12B(S+2e)$. It follows that $S\le h_0=2(\tau+(40C+1)e)$. Two signs of the same law agree with probability at least the absolute mean, hence at least its square. The average squared mean $w_0$ is at most $h_0/C$. Now use **independent** uniform inputs. For the inner product $\Lambda$ of two group vectors the conditional second moment is $\mathrm{Tr}((\Sigma+mm^\top)^2)\le\rho+2\sqrt\rho+\|m\|^2$. Thus the average second moment is at most $q_0=1/K+2/\sqrt K+h_0/C$.

Next couple the uniform inputs with independent pairs across coordinates, each pair having sign correlation $1/3$. For $[0,1]$-valued functions $f,g$ on a fair cube,
$E f(X)g(X')\le(E f)^{3/4}(E g)^{3/4}$.
Here is the needed proof. Expand in the orthonormal products $\chi_S$ of signs. The inequality $\|f\|_4^2\le\sum_S 3^{|S|}\widehat f(S)^2$ follows by induction: write $f=u+xv$ in the last sign, average $u^4+6u^2v^2+v^4$ and use Cauchy–Schwarz for a bound $(\|u\|_4^2+3\|v\|_4^2)^2$. The self-adjoint multiplier $3^{-|S|/2}$ thus contracts $2$ to $4$, and by moving it to the test function in the inner product, $4/3$ to $2$. Apply it on both sides to obtain exactly the correlation $1/3$ bilinear form. Use Cauchy–Schwarz and $f^{4/3}\le f$.

Sample $j=a$ indices in each group with replacement, using the same indices on both sides. Given indices and condition, let $p_\alpha$ be the one-side sign pattern law. Under independent inputs the averaged collision probability is the average of $((1+\Lambda)/2)^j$, at most $2^{-j}+(j/2)\sqrt{q_0}$ by the derivative bound. Under correlated inputs the probability of opposite patterns is at most $\sum_\alpha(p_\alpha p_{-\alpha})^{3/4}\le\sum_\alpha p_\alpha^{3/2}\le(\sum_\alpha p_\alpha^2)^{1/2}$ by the cube estimate applied to conditional pattern probabilities. If the group mismatch is above $9/10$, the sampling success is at least $(9/10)^j$. By averaging and Jensen, the average probability of that exception is at most
\[
 b=(10/9)^a\sqrt{2^{-a}+(a/2)\sqrt{q_0}} .
\]

For each condition take the **best** system of signed coordinate permutations, one per output on its designated column, raw identities, minimizing the maximum expected bit error among individual columns, including the three raw identity columns; let $\beta$ be this minimum averaged over the conditions. This is a well-defined unknown, not yet assumed small. Replacing differences by these permuted input differences changes $EV$ by at most $12B\beta$ for any coupling, since signs cancel. On the last correlated coupling the resulting $EV$ is zero: factors come from different columns with independent differences of common mean. The weighted output mismatch is then at most $C/3+\theta$, since the raw $D_*$ costs at most the ordinary distance with edits, and the output nonlinear correction is at most $2Cb$. We allow slack:
\[
 \theta_0=h_0+\tau+2Ce+2Cb+4Cq_0,\qquad \theta=\theta_0+12\xi B\beta.
\]
For the conditional means of the output signs as functions on the fair cube let $w_1$ be the averaged degree-one energy. Because the two kernels are independently sampled and the remaining eigenvalues are at most $1/9$,
\[
 1/3-2\theta/C\le w_0+w_1/3+(1-w_0-w_1)/9,\qquad
 1-w_1\le13\theta/C .
\]

For one actual sign $f$ with linear projection $Z_1=\sum a_i X_i$, write $A_1=\sum a_i^2$, $e_1=1-A_1$ and $Q=Z_1^2-1$. The actual sign may use a seed. Since $f^2=1$ and the degree-two and degree-one fourth norms have the bounds just proved,
\[
 \|Q\|_2^2=E[(Z_1-f)(Z_1+f)Q]
 \le\sqrt{e_1}(\sqrt3+1)\,3\|Q\|_2 .
\]
Also $E Q^2=e_1^2+2(A_1^2-\sum a_i^4)$. As $\sum a_i^4\le\max_i a_i^2$, the best signed coordinate errs with probability $(1-\max|a_i|)/2\le22e_1$. This **linear**, not square-root, estimate gives weighted sum of column errors $\alpha\le308\theta$ for choices still allowed to repeat and cross columns.

Write $L_i$ for total weight reading bit $i$ and $T_i$ for total weight designated to its column. For each condition flip a chosen subset of one column independently with probability $1/2$. In one output group let $p_i$ be the proportion of reading rows selecting input bit $i$. Under independent uniform inputs, squared inner product after selection has expectation $\sum p_i^2$. Each changed output bit alters the squared product by at most $4/M$, so the average $\sum p_i^2$ is at most $q_0+8\alpha/C$. Under the flips the selected mismatch fraction has mean at most $1/2$ and variance at most $\sum p_i^2/4$. The chance of exceeding $9/10$ is at most $2\sum p_i^2$. Replacing the output scores by the selections costs at most $40\alpha$, then linearizing them costs at most $4Cq_0+32\alpha$. Raw terms cost at most $2Ce$ extra; estimate the cross terms using the **best permutations** instead, for which the one-column flips give zero there. Therefore every such subset $J$ satisfies
\[
 E\sum_{i\in J}(L_i-T_i)/(2N)\le\theta+72\alpha\le22177\theta.
\]
Choose the positive excess in each of three columns; their total is at most $140000N\theta$ in expectation. The descending-weight repair of §5.2 (here $N$ rows per column) moves at most the original excess times $G$ in **each** layer. Thus $\beta\le e+308\theta+140000G\theta\le K_0\theta$. Since $12\xi B K_0=1/4$, we get $\beta\le\beta_0=2K_0\theta_0$. No fixed error proportional to the small coefficient survives division by it.

### 12.4 Restoring all test directions

The recovered permutations need not preserve the $M$-bit groups. For arbitrary three masks $z_r$ of length $N$ depending on the condition, retain their ones independently with probability $1/2$ to give $y_r$, and use $X'=X\oplus y$. After replacement by the best permutations, each output group has independent mismatch bits of mean at most $1/2$ and its mismatch fraction has variance at most $1/(4M)$. The exception probability is at most $2/M$. Global **linear** distance cancels; nonlinear loss and true-record edits give $EU\ge-4C/M-80C\beta$. In the replaced cross products the two columns are thinned independently. If $V_*(z)$ denotes the value on the permuted masks,
\[
 EZ+(\xi/4)E V_*(z)\le\omega=\tau+4C/M+(80C+12\xi B)\beta_0 .
\]
Choose the maximizing masks per condition, $\kappa_*=\max_z V_*(z)\ge0$, obtaining $E\kappa_*\le\kappa=4\omega/\xi$. Separately take only the first mask all ones, obtaining $EZ\le\omega$.

With column three zero, or column two zero, the cross products give the two integer matrices of §5.4, divided by $N$. Complementing **both** columns two and three reverses the summed cross terms (composition terms use column sums and permutation invariance, color terms use differences). Thus even a one-sided bound gives the two-sided one. The row-indicator and binary-weight argument of §5.4 shows at most $4N\kappa_*$ nonzero rows in each matrix; use the weaker $8N\kappa_*$ for comparison with E. Outside these rows **all** summands vanish entrywise. Consequently each composition relation on column one misses on at most $16\kappa_*$ in fraction, and a true word evaluation differs from its named permutation on at most $32|w|\kappa_*$. A fixed point missed by $I_w$ violates a color row sum, hence contributes at most $8\kappa_*$ in fraction. In the separate first-column test a false positive is detected with probability $1/2$; replacing its two difference columns changes the corresponding expected $Z$ summand by at most $4\beta$. Its average false-positive fraction is thus at most $2(\omega+4\beta)\le4\kappa$. Each condition generates a genuine action on $[N]$. The repeated data have the same acceptance rate as before repetition. Taking the union over tested words gives
\[
 r_0\le v+D_1\kappa,\qquad D_1=\sum_{w\in\mathcal W}(12+32|w|).
\]
This proves (12.1) with $e_A=(1+L_0)/A+D_1\kappa$. For fixed test $k,L_0=O(a)$, $\delta=O(2^{-4a})$, $e,h_0,q_0=O(2^{-2a})$, $b=O(\sqrt a(10/(9\sqrt2))^a)$. Hence $e_A\to0$; dyadic upper bounds on square roots, $h_2(x)\le x(\log(1/x)+2)$ for small $x$, and strict stopping tests suffice. All coefficients and group sizes are fixed prior to the coding problem. This is a finite effective transfer, not a feasible enumeration claim.

### 12.5 Cyclic realization; constant absolute error

For any symmetric score on $m_0\ge2$ letters of absolute bound $B_0\ge1$, place its letters at $8^i$, $0\le i<m_0$, in $\mathbb Z/(8^{m_0})$. Write $2^h=m=8^{m_0}$. Set $W'$ on nonzero differences of these powers to the old value, elsewhere off-diagonal to a large positive integer $D_0\ge B_0$, and keep diagonal zero. Triple sums with repetitions are unique up to order by base eight without wrap-around. Thus each nonzero good difference has a unique ordered representation and any set without bad pairs sits in a translate of the powers or their reflection: translate one point to zero, write the others as ordered differences $(i,j)$, and compare two whose difference is good. Triple-sum uniqueness forces common first or common last index. Two sharing a first but having different last indices force every other pair to share that first, and conversely. The reflected copy has the same score by symmetry.

Consequently $A_{W'}\ge A_W$ and we can ensure $P_{W'}\le P_W+1$. Indeed in a family with $\Psi'\le n\log m$, independent uniform draws give bad-pair probabilities of average at most $(\log m+B_0)/D_0$. At site $i$ the letters of mass greater than the square root of this site's probability have no bad pair. Pick one copy per site containing them. Average omitted mass is at most $u=m\sqrt{(\log m+B_0)/D_0}$. At least half the words have at most $2nu$ omissions. Project to the old alphabet, filling omissions arbitrarily. Every fiber has size at most $2^{n f_m(2u)}$ by the ball bound and scores increase by at most $8n B_0u$ (each pair has at most $4nu$ affected sites). Choose $2u<1/2$ and $f_m(2u)+8B_0u<1$. The loss for discarding half disappears by repeating the original family independently before this argument: the log count and maximum score both multiply. This proves the claimed pressure control.

Reset $W$ to the cyclic score, absolute bound $B\ge1$. Introduce $2^J$ free tags. Between distinct extended letters charge both endpoints the price $2(J+W(x,x'))$ in raw units with $J\ge5B$ an integer; divide by $4J$ with raw budget $J$. The ratio of largest to smallest positive price is less than two, so this is a metric. Writing $x$ in the low $h$ bits and the tag in the high $J$ makes distance translation invariant on the cyclic group of order $2^{h+J}$, including all carries.

For any zero-score family append all tags. Given **any** posterior, at a site independently draw two base letters $X,X'$. For a queried pair let $t$ be the smaller extended mass. The two endpoint portions of mass $t$ each give $EW\ge2t^2 W(x,x')-(1-4t^2)B$ by separating the other events. Therefore $J+2EW-2t(J+W(x,x'))\ge(1-2t)(J-5B)\ge0$. The last term subtracted is that question's Bayes cost. Sum using independent draws of **complete words**; the score sum is nonpositive. Equation (1.2) and transitive covering give $R_J\le h-A_W$.

Conversely in any feasible family let the fiber above $u$ have tag deficit $d_u=nJ-\log|F_u|$. Uniform independent draws from two fibers, possibly the same, give by the pair constraint
\[
 \sum_i W(u_i,v_i)\le (d_u+d_v)/2+n .
\]
Indeed a coincident extended letter waives $J$, and its probability is at most the average of the two largest tag atoms. The sum of these maxima for one fiber is at most $(d_u+n)/J$ by $H(p)\le1+(1-\max p)J$ and entropy subadditivity. In the bucket $k=\lceil d_u/n\rceil$, the number of base words is at most $2^{n(P_W+k+1)}$, each carrying at most $2^{n(J-k+1)}$ tags. The $J+1$ buckets cost no rate. Thus $R_J\ge h-P_W-2$. This deduction uses a necessary pair test, not its false converse for arbitrary families.

Combining with (12.1) and the cyclic step, with $H=h-3M$,
\[
 H-Av-A e_A-3\le R_J\le H-Av . \tag{12.3}
\]
Given a fixed error $e_0$ choose $a$ so $e_A+(e_0+3)/A<\lambda/2$ using S. The threshold $H-A+A\lambda/2$ separates both outputs by more than $e_0$. If $t\eta(t)$ is unbounded, search for $t$ with $J=t-h\ge5B$ and $2J\eta(t)>B$ after everything else. Such a $t$ exists and all positive normalized prices obey the prescribed interval. This proves the first assertion, including the unbounded direction.

### 12.6 Fixed thresholds: a proportionate loss bound

Fixed threshold requires controlling a **relative** error when only a small proportion of sites is constrained. Keep the cyclic $W,h,B$ above, enlarging $B$ to an integer. Choose
\[
 D_0=1024(B+1)^2,\quad L\ge2^{16}(h+2)(D_0+h+1),\quad
 \delta=(h+2)/L,
\]
with $16\mid L$. For rational $L^{-2}\le p\le1$, integer $J\ge5D_0$ and $U\ge4(J+1)L^4$, use the cyclic group of order $2^t$, $t=L+h+U$. Write its digits as $(z,x,y)$ of bit lengths $L,h,U$ from low to high. On distinct letters set $S=W(x,x')$ if $z=z'$ and $S=D_0$ otherwise. Both endpoints cost $2(J+S)$, divided by $4(J+(1-p)D_0)$, raw budget $J+(1-p)D_0$. Translation preserves equality of the low digits and when equal produces the same carry into $x$. This is a metric by the previous ratio bound; deviations from $1/2$ are at most $D_0/J$. We claim
\[
 p(L+h-P_W-4)\le R_J\le p(L+h-A_W). \tag{12.4}
\]
For the upper bound use a proportion $p$ of coordinates with fixed $z$, a zero-score base family and all $y$ free; repeat to clear the denominator. They cost at most $J$ on average by §12.5. On the rest all inputs are free with cost at most $J+D_0$. Apply (1.2) and translations.

For the converse first note a sharp entropy bound for a law $P$ on $2^L$ symbols. Write $q=\sum P_i^2$, $m=\max P_i$, $s=[m>3/4]$, $\theta=2^{-L/8}$. When $s=1$ let $b=1-m$, otherwise let $b$ be mass in atoms above $\theta$. Then
\[
 L-H(P)\ge Lq+(L/16)b-L^{-4},\quad
 |s-q|\le2b+\theta,\quad P\cdot P'\le s+b+\theta \tag{12.5}
\]
for every other law $P'$. In the first case $q\le(1-b)^2+b^2$ and $H\le h_2(b)+Lb$, giving $L-H-Lq\ge Lb/2-h_2(b)$. In the second, $q\le3b/4+\theta$ and $H\le h_2(b)+L(1-7b/8)$ by the number of heavy atoms. Use $h_2(b)-(L/16)b\le\log(1+2^{-L/16})\le2\cdot2^{-L/16}$ by Gibbs, and $(L+2)2^{-L/16}\le L^{-4}$ at 2048 and thereafter by steps of 16. The two additional bounds follow by separating the largest atom or the heavy set.

Take any feasible family, even any family satisfying just its equal-pair tests. Over each base word $u$ use its $(z,y)$ fiber with deficit $d_u=L+U-\log|F_u|/n$. Fibers of deficit above $p(L+h)$ together cost at most $2^{n(t-p(L+h))}$ words. On remaining large fibers apply (12.5) to each low-digit marginal $P_i^u$ of the uniform law. Write bars and $\ell^1$ norms for averages over the $n$ coordinates. Put $c_i^{uv}=P_i^u\cdot P_i^v$, $w_i=W(u_i,v_i)$. Then
\[
 \bar q^u+\bar b^u/16\le(d_u+L^{-4})/L\le p(1+\delta),\qquad
 \overline{(D_0-w)c^{uv}}\ge pD_0-p/L . \tag{12.6}
\]
The first follows by entropy subadditivity. For the second, draw independently from the two fibers. Unless the entire letters coincide, half the raw distance is $J+D_0-(D_0-w_i)[z_i=z'_i]$. The omitted $J$ on coincident letters costs on average at most $J(1+d_u)/U\le p/L$ by the high-digit atom bound and $d_u\le2L$. This also works with $u=v$.

In that diagonal case $w=0$, so $\bar q^u\ge p(1-1/(D_0 L))$. Hence $\bar b^u\le32p\delta$, $d_u\ge p(L-2)$. For two arbitrary large fibers,
\[
 p(1-B/D_0-\delta)\le\bar c^{uv}\le p(1+\delta)
\]
by (12.6) and $2c^{uv}\le q^u+q^v$. Using $\theta\le p\delta$ gives $\|s^u-q^u\|_1\le65p\delta$ and $|\bar s^u-p|\le66p\delta$. Moreover
\[
 \|s^u-c^{uv}\|_1\le\bar s^u-\bar c^{uv}+2(\bar b^u+\theta)
       \le p(B/D_0+133\delta).
\]
Choose a **single** large fiber $o$ (if absent there is nothing to prove). For every $u,v$ insert $c^{ou},s^u$ to obtain $\|s^o-c^{uv}\|_1\le3p(B/D_0+133\delta)$. Thus on the same subset $S=\{i:s_i^o=1\}$ for every pair,
\[
 n^{-1}\sum_{i\in S} w_i
 \le p(D_0\delta+1/L+3B^2/D_0+399B\delta)\le p .
\]
Here (12.6) bounds $\overline{wc^{uv}}$ and the last inequality is immediate from $L,D_0$. The projected base family has at most $2^{|S|P_W+np}$ words. Outside $S$ use the full base alphabet. Using the fiber deficit bound, large fibers together have log count divided by $n$ at most
\[
 t-p(L-2)-(|S|/n)(h-P_W)+p
 \le t-p(L+h-P_W-4)
\]
since $0\le P_W\le h$ and $66h\delta\le1$. Adding the small fibers costs at most a factor two, disappearing in the limit. This proves (12.4).

Given the fixed threshold $r>0$, choose $A$ with $e_A+7/A<\lambda/4$. After cyclic embedding,
$3M+Av\le A_W\le P_W\le3M+Av+Ae_A+1$. Set
\[
 F=L+h-3M-A+A\lambda/2,\qquad p=r/F.
\]
Increasing $L$ gives $F>0$, $L^{-2}\le p\le1$ and $p(2A+Ae_A+6)$ as small as prescribed. Search for $t$ with $J=\lfloor(t-h-L)/(8L^4)\rfloor-1\ge5D_0$ and $J\eta(t)>D_0$, setting $U=t-h-L$. Unboundedness guarantees termination. Now (12.4) places the halting output at most $r-pA\lambda/2$, and the nonhalting output above $r+pA\lambda/4$; both are in the prescribed neighborhood. The c.e. upper bound was §7. This proves Theorem E′. $\square$

This also rules out every prescribed **computably vanishing** absolute tolerance as a function of the size exponent $t$ on that restricted neighborhood: impose additionally that the tolerance at the final $t$ be below $pA\lambda/8$. It does not give a uniform constant margin around every fixed $r$.

---

<a id="s13"></a>

## 13. One finite score can have noncomputable value

We now separate two questions that are easily conflated. A family of rational numbers could have no uniform approximation algorithm even though each member, taken alone, is computable. §§13–16 prove a **single-instance** result. They are independent of the proofs of the classifications in §§7 and 12; in particular, no extrapolation from shrinking gaps in E is involved.

Allow the output of a permutation test to be a rational number in $[0,1]$ depending on finitely many word-fix bits. Its value is again the supremum of the **mean** over nonempty finite actions. This small change of interface allows us to pay rewards and charge a fixed penalty for violations of local constraints.

**Theorem W.** For every computably enumerable set $A\subseteq\mathbb N$ there is one finite rational test with value of exactly the Turing degree of $A$. A description is effective from a program enumerating $A$. In particular there is one such test whose value computes the halting problem.

Here an oracle for a real supplies rational estimates to any requested precision; the reductions below work with **any** such answers. The proof has three ingredients: simultaneous finite realizations with just three common letters, a contracting time coordinate with bounded losses, and a late reward for a choice made before a test. An unchecked choice at the end would allow cherry-picking successful vertices even for a NO test.

### 13.1 Three letters, without conditioning the sampled root

Use the explicit $\lambda=1/2$ version of S in §2.1 on the machine waiting for $i$ to appear, for $i=0,1,\ldots$. Write $T_i$ for the resulting Boolean tests. We need new tests $Q_i$ on a common triple $s,a,b$ such that

* if $i\notin A$ then every finite triple scores at most $1/2$ on $Q_i$;
* for any finite subset of $A$, one finite triple passes every indicated $Q_i$ at every point.

We require the second statement on **all** points, not on a subpopulation. Take the number $m_i$ of letters of $T_i$ positive by padding. Choose $d_i$ strictly larger than all previous periods and all previous offsets, divisible by all previous periods (start at 1). Use positions
\[
 p_j=d_i j,\qquad r_j=d_i(m_i+1)(j+1),\qquad
 h_j=r_j-p_j,\quad 0\le j<m_i.
\]
Take period $L_i>\max_j r_j+d_i$. All positive cross differences $r_t-p_j$ are distinct by reduction modulo $m_i+1$ after dividing by $d_i$, and they exceed or equal $d_i$. Replace letter $j$ of $T_i$ by the word
\[
 \prod_{v=0}^{L_i-1} s^{-v}\,[a,s^{-h_j}bs^{h_j}]\,s^v ,
 \qquad [u,w]=uwu^{-1}w^{-1}.
\]
Take the factors in the displayed index order, and invert the whole word for an inverse. This gives $Q_i$. Arbitrary substituted words act by permutations, proving the NO assertion.

For a perfect action $(g_j)$ of $T_i$ on $\Omega$, take the product of a cyclic slot of order $L_i$, the set $\Omega$, and two layers. Let $s$ advance the slot. At $p_j$ use $a$ equal to $g_j$ in layer zero, identity in layer one. At $r_j$ use $b$ swapping layers and applying on both a reversing involution for $g_j$ (negate the index within each cycle). Elsewhere these letters are identity. The commutator above is supported at the single slot $p_j$, where it acts by $g_j$ on **both** layers: conjugating the inverse of the layer-zero action by the swap gives the forward layer-one action. The product acts by $g_j$ throughout. For another test's word this commutator is trivial on our factor: a later offset is divisible by $L_i$, and an earlier one is smaller than $d_i$; all cross differences are positive and below $L_i$. Thus the product of any finitely many desired factors realizes exactly their respective actions, with all foreign factors untouched. Use a singleton for the empty product.

### 13.2 A finite clockwork

Fix $k=32$ **locally in this chapter**. The common letters are $s,a,b$, the clock letter is $S$, and the time letters are $h_1,\ldots,h_k$ (the offsets of §13.1 are no longer in use). Each is a permutation. Use finitely many additional register permutations and colors, the latter implemented by fix bits as in §2.4. Use total binary encodings of colors; illegal states can be assigned a default interpretation and counted as a failed rule. The child index $c$ takes exactly the $k$ possible values. Write $L$ for the leaf set and $p(x)=h_{c(x)}x$. Require locally:

1. $[c(x)=u]=[h_ux\notin L]$ for each $u$. Every $h_u$ commutes at the root with each of the eight signed letters $s^{\pm1},a^{\pm1},b^{\pm1},S^{\pm1}$. The three common letters and their inverses preserve $c$, membership in $L$, and an activation bit $D$.
2. Run a fixed deterministic counter program, starting in its initial state at every leaf. It uses finitely many nonnegative integer counters initially zero. A step branches only on state and zero tests, changes counters by $-1,0,1$ without underflow, and may emit a command. For a counter use a permutation $R$, with zero read as $Rx=x$. Initialize $Rx=x$ on $L$, and for update $\Delta$ require
\[
 R(p x)=h_{c(x)}S^\Delta R(x).
\]
Require the corresponding next state at $p x$. Use one more permutation $V$ initially identity at leaves with the same update $+1$ at every step; require $Vx\ne x$ off $L$. This second check prevents a short clock cycle from faking a zero.
3. The program computes $Q_i$ successively, expanding a finite truth table to a conjunction of clauses. It never queries $A$; it uses the effective construction of S on the waiting program. An instruction stream with finite states and counters suffices: simulate a tape by two stacks of digits in a fixed base larger than the tape alphabet, using positive digits and zero for an empty stack. Keep the current symbol in the state. Push multiplies by the base and adds the digit; pop divides with remainder, returning blank for an empty stack. Transfer to a zero scratch counter by unit steps, counting up to the base in the finite control for multiplication or division, and transfer the result back. Thus each tape step takes finite time using only the stated updates. Extra arithmetic or output steps emit idle commands where necessary. In particular all output times below are computable from $i$ without deciding $i\in A$.
4. For each $i$ emit BEGIN at time $t_i$, setting a conjunction bit to one. Then for each clause clear an OR bit, evaluate its literals and update that bit, and AND the completed bit into the conjunction. For each literal first RESET a permutation accumulator $U$, then emit one LEFT command per signed common letter in the walk, then OR-FIX or OR-MOVE. The update is
\[
 U(p x)=h_{c(x)}W(x)
\]
where $W$ is identity on RESET, $gU$ on LEFT-$g$, and $U$ otherwise. Initialize $U$ to identity on leaves. OR uses $[Ux=x]$ or its negation. Use initial zero work bits at leaves; all changes of bits or registers take effect at the next time, holding unchanged bits otherwise. At time $j_i$ emit REWARD using the completed conjunction $P$. Require $D(px)=D(x)$ from BEGIN through the transition just **before** REWARD, not at REWARD. This uses only an in-progress flag in the state. Initial $D$ and the value for a new computation are free. Pad with idle commands so
\[
 0\le t_i<j_i<t_{i+1},\qquad j_i-t_i\ge i+1+\ell_i
\]
where $\ell_i$ is the total number of signed common letters over all occurrences of literals of the expanded $Q_i$. Empty clauses and empty conjunctions obey the same rules.

Let $B$ be the set of roots failing any of these checks. Set the local reward $G=[\mathrm{REWARD}]D(2P-1)$; it can be negative. All checks and the reward are functions of finitely many word-fix bits. In particular there are no unbounded integers in the local alphabet, and $p$ is used by finite case distinctions only. State, work and color checks concern the root and specified neighbors. The clock comparisons do not presuppose that registers commute with time letters.

### 13.3 Why bad time histories have bounded total effect

Write $\mu$ for uniform probability and $\beta=\mu(B)$. Summing the index rule gives
\[
 \left|\mu(L)-(1-1/k)\right|\le\beta .
\]
For nonnegative measures let $T\nu=k^{-1}p_*(\nu|_{B^c})$. Its total mass is at most $\|\nu\|/k$, and $T\mu\le \mu|_{L^c}$: each good source goes to a nonleaf, and each time permutation has at most one source there. Put $d_0=\mu|_L$ and $d_j=T^j d_0$. By induction $\sum_{j\ge0}d_j\le\mu$. The nonnegative residual $\mu-\sum d_j$ has mass at most $\beta/(1-1/k)$. Indeed it is the sum of all iterates under $T$ of $\mu-d_0-T\mu$, whose mass is at most $\beta$ by summing the individual index equalities on good vertices ($\mu(L^c)-(1-\beta)/k$ is at most $\beta$, since failed vertices contribute at most $k$ each to the count). Thus we sample paths from leaves, discounting by $k^{-j}$ for a path of length $j$. Even if we start with **all** leaf paths of all lengths, the total discounted mass of paths with a first bad source before their endpoint is at most $\beta/(k-1)$: sum over the preceding good segments $d_l$, then over positive extensions.

There is a stronger estimate because verifying an accumulator can require commuting a long word. Let $\mathcal R$ consist of identity and the register letters, including $U,V$, and put $r=|\mathcal R|$. Define $B_m$ to contain roots $x$ from which one can reach $B$ by first applying some $R\in\mathcal R$, then a word of at most $m$ of the eight signed letters. It has mass at most $r9^m\beta$, by padding with idle letters. For a path $x_l=p^l x$, $x\in L$, of length $j$, discard it if some $x_l$ belongs to $B_{j-l}$, $0\le l\le j$. Counting the **first** obstruction, and using $\sum d_l\le\mu$, the sum of discounted discarded masses over all lengths is at most
\[
 E_0\beta,\qquad E_0=\frac{r}{1-9/k}.
 \tag{13.1}
\]
Indeed with $m=j-l$ the contribution is at most $k^{-m}\sum_l d_l(B_m)$. The number of different time-letter sequences does not multiply this bound. There is just one path from each starting point.

On a retained path freeze its chosen time letters. A register updated by left multiplication by one signed letter or identity at each step, starting at the beginning or at its last RESET, has value at time $u\le j$ equal to the frozen product of the first $u$ time steps applied to the corresponding accumulated word at **the leaf**. To verify this formula, expand the register updates backwards. At step $l<u$ move the already expanded future suffix, of length at most $u-l-1$, past $h_{c(x_l)}$ at the new letter applied to $R x_l$ (or at $x_l$ on reset). The required commutations are at distance at most $u-l$ from a permitted starting register image. Before a reset, carry just the word past the earlier time steps at $x_l$ with the same radius bound. This argument uses the actual instructions, even before confirming they are correct. The frozen product is bijective, so equality to the current vertex is exactly fixation of the leaf by the accumulated word.

Every point of the path past time zero is a nonleaf. Thus the clock test forces $S^u x\ne x$ for $1\le u\le j$. Induction now makes all zero tests correct, as counters at time $u$ are between 0 and $u$. Hence the emitted commands are the intended ones and each literal in the computation is evaluated at $x$. The conjunction is correct, and the activation at REWARD is the one at BEGIN. This proves
\[
 \int G\,d\mu\ \le\
 \sum_i k^{-j_i}\!\int_L D(p^{t_i}x)(2Q_i(x)-1)\,d\mu(x)
 +\left(2E_0+\frac1{1-1/k}\right)\beta .
 \tag{13.2}
\]
For clarity, replace $\mu$ by $\sum d_j$, at the stated residual cost; on retained paths the integrands agree and on discarded paths either term has magnitude at most one. This also accounts for paths dropped by $T$.

### 13.4 Charging the possible selection bias, then attaining the bound

For $i\notin A$ put $W=L\cap\{x:D(p^{t_i}x)=1\}$. For a common letter $g$ or its inverse, the implication $x\in W\Rightarrow gx\in W$ holds except on a set of $\mu$-mass at most
\[
 \sum_{l=0}^{t_i} k^l\beta\le 2 k^{t_i}\beta .
\]
Indeed, if all the roots $p^l x$ through that time are good, invariance of $c$ and commutation propagate $p^l gx=g p^l x$, and the leaf and activation checks give the assertion. The bound uses indegree at most $k$, with **no** assumption about correctness of the program. Complete the internal arrows of each letter on $W$ to a permutation. Forward and inverse differ from the original arrows there on at most the displayed mass. For nonempty $W$ the modified $Q_i$ accepts at most half of $W$; the measure of starting points in $W$ with a changed walk is at most $2\ell_i k^{t_i}\beta$ by measure preservation of each modified prefix within $W$. The integral in (13.2) is therefore at most $4\ell_i k^{t_i}\beta$, also true for empty $W$. Its discounted bound summed over NO indices is at most $4\beta$, using $\ell k^{-\ell}\le1$ and the padding. For YES indices use the upper bound $\mu(L)$. Because the $j_i$ are distinct positive integers, their weights sum to at most $1/(k-1)$.

Choose the integer
\[
 K=\lceil 2E_0+1/(1-1/k)+6\rceil,\qquad
 \tau_A=(1-1/k)\sum_{i\in A} k^{-j_i}.
\]
Then the mean of $G-K[B]$ is at most $\tau_A$. Conversely, truncate a full $k$-ary tree at depth $N$, pointing from the leaves toward the top; there are $k^{N-j}$ vertices at time $j$. Give siblings distinct indices. For each index the designated arrows are a bijection onto the nonleaves; extend to a permutation by any bijection of the complements. Use arbitrary top index. Take the product with a common model from §13.1 for the finitely many completed YES tests, a cyclic clock of length $>N$, and a spare bit for the colors. Time letters act on the tree only. At each level give each counter and the clock register their actual powers of the clock shift, and $U$ its accumulated common word within that level. The control and work colors are the true generated values at every point. Put $D=1$ on the intervals for YES tests, zero on the others, constant over each level. No decision procedure for $A$ is needed to show existence of these finite witnesses. All checks succeed off the top. The top's mass tends to zero, and the weights of all other levels converge in sum to the geometric weights $(1-1/k)k^{-j}$ (the omitted geometric tail vanishes). Thus the supremum is $\tau_A$.

Normalize the local score to
\[
 h=\frac{G-K[B]+K+1}{K+2}.
\]
Its values are rational in $[0,1]$; its value is $(\tau_A+K+1)/(K+2)$. Given $A$ as an oracle the sum is computable by its geometric tail. In the other direction, subtract earlier contributions in order and divide by $(1-1/k)k^{-j_i}$. The remaining NO case is at most $1/(k-1)$ and the YES case is at least one. Fixed accuracy $1/4$ at this rescaled step suffices to decide each bit. This proves Theorem W. $\square$

### 13.5 Nonattainment and a sharp boundary for the test alphabet

In fact on **every** $n$-point action,
\[
 v(h)-E h\ge\frac{6-5/(k-1)}{(K+2)n}.
\]
The discounted NO loss term in the upper estimate was at most $4\beta/(k-1)$ before rounding up, and the YES bias at most $\beta/(k-1)$. Also $\beta\ne0$: otherwise there is a leaf, all lengths of its path are retained and the clock at that leaf could have no finite period. Thus $\beta\ge1/n$. Conversely the raw witness mean at depth $N$, activating only completed YES tests, is exactly
\[
 \left(\sum_{i\in A,\ j_i\le N} k^{-j_i}-Kk^{-N}\right)
        \bigg/\sum_{j=0}^N k^{-j},
\]
since each top vertex violates the index rule and all lower vertices pass. Its deficit is at most $(K+1/k)k^{-N}$ by the geometric tail. This is **not** an effective size bound; the completed YES indices and their witnessing models need not be computably selectable.

A rational test with common denominator $d$ can be changed to a Boolean test without changing its supremum. Add a permutation $z$ and colors $0,\ldots,d-1$. Check that the root belongs to a cycle of length exactly $d$, the colors advance by one modulo $d$ throughout that cycle, and the old scores are constant there. Reject on failure, otherwise accept if the root color is less than $d h$. These are fixed finite walk checks. Each whole cycle contributes at most its old mean. Conversely lift any old action by a $d$-cycle and a spare bit for the color readers; the means agree.

For any finite list of $m$ generators (pad to $m\ge1$), just **two** new permutation letters suffice to preserve the supremum. Use slots of period $L=2^{2m+1}$ with shift $s$ and put the two local operations of §13.1 for generator $j$ into a **single** letter $c$, at $p_j=2^{2j}$ and $r_j=2^{2j+1}$ respectively. Their difference $h_j=2^{2j}$ occurs only once among the directed differences of active slots: factor a positive difference as $2^b(2^{a-b}-1)$, and negative differences modulo $L$ are too large. Hence replace that generator by
$\prod_{v=0}^{L-1}s^{-v}[c,s^{-h_j}c s^{h_j}]s^v$.
As in §13.1 this realizes any given old action on every slot and both layers. Arbitrary pairs evaluate to permutations in the other direction. Both conversions preserve the nonattainment lower bound above since the comparison from an arbitrary new model uses its same $n$ points. They need **not** preserve the optimum at each fixed size in the reverse direction.

With only one permutation letter all mean scores are mixtures over cycles; the bit for exponent $e$ on a cycle of length $l$ is $[l\mid e]$. The maximum is attained among lengths up to $1+\max |e|$ (empty maximum zero). Thus one letter is decidable while two already suffice for all the degrees in W, even with Boolean output. This generator boundary concerns the **source** model, not the number of answer columns of the compiled table.

---

<a id="s14"></a>

## 14. Embedding scores, not just perfect completeness

**Theorem V (value and finite-block embedding).** Let $h_{\rm test}$ be an arbitrary finite rational test of §13, $v_n$ its **maximum on exactly $n$ vertices**, and $v=\sup_n v_n$. At any given rational $0<D<1$ one can construct a finite transitive rational table and rationals $P_0,\alpha>0$ such that simultaneously
\[
             R_n/n=P_0-\alpha v_n\quad(n\ge1),\qquad
             R_J=P_0-\alpha v .
 \tag{14.1}
\]
Here $R_n$ means the information quantity of §8.2, **not** $\log K_n$. This is stronger than a quantitative stability estimate at $v=1$. Theorems P and F are retained because of their simpler proofs and F's ability to prescribe a small rational cut.

We give the construction and the first part of the proof in this chapter. §15 proves the probabilistic lemma; §16 completes the proof. The large constants below are just rational choices to make all absorptions effective.

### 14.1 Main table with paired markers

Use the names, relations, cross weights, data, $q=2^k$, flags and heights framework in §3. Write $h_{\rm test}(I)=d^{-1}\sum_{b=1}^d P_b(I)$ for Boolean predicates $P_b$: take a common denominator and test $d h_{\rm test}\ge b$. For mode vector $\theta\in\{0,1\}^d$ use the following polynomial $\Psi_j^\theta$ of the base flags:
\[
 \sum_b|\theta_b-P_b(I)|+\sum_{w\in\mathcal W} I_w(z_{w,1}-z_1)^2
       +\text{all the weighted cross terms of §3.1}.
\]
Use $K=1+d+|\mathcal W|+2\sum b'$ with $b'$ running over the cross weights. This bounds the sum of absolute terms even when checking a wrong datum. The number of raw fields is now **three**, $R_1,R_2,R_3$. The bases are $(u,r)$ for all names and $1\le r\le3$, with $(1,r)$ the raw letter, the rest signals. Add a marker signal for **each base**, raw or not. It has the same designation $r$ as that base. There are $l=6|\mathcal O|-3$ signals. Use $w_\ell=2^\ell$ starting at zero, $a_\ell=A w_\ell$, and
\[
 A=256q(l+1),\quad S_a=\sum a_\ell,\quad G=\prod(1+w_\ell),\quad
 B=100(S_a+K+1),\quad T=2^{16q(B+1)} .
\]
A main letter $X$ has all raw and signal symbols and the tag in $[T]$. Put
\[
 \begin{split}
 L&=1+\sum_{w\in\mathcal W}(1+|w|),\\
 M&=10^6 (q+1)^4(l+1)^4(K+1)^4(G+1)^2(B+1)^2(L+1)^2,\\
 u_0&=(10^5 q^4)^{-64q},\qquad b_0=u_0/(10^8 q^3),\qquad c=b_0/4,\\
 \tau&=\eta=c/(10^4 M^4),\quad \epsilon=A\eta/q,\quad
 \omega=1/(100q(l+1)),\qquad \Omega=10^4q^3/(\tau^2\omega^2),\\
 C_V&=10^4 M^6\Omega/(\eta c),\qquad \alpha=1/(2 C_V).
 \end{split}
\]
Here $M$ is an error bound constant, **not** the size of the input. We have $\epsilon K<1$ and $\alpha<1$.

Use exactly the pairs of §3.2. Use probes of §3.2 with the three raw fields pure or Latin, different tags, and replace $\psi$ in the height by $\psi^\theta$:

1. If any signal is not near a prototype, take $-K$.
2. Otherwise, if any marker flag differs from its base flag, take $K$. If all match and **no** base has flag one, take zero.
3. In all other cases seek **one common datum** $j$ such that for every base with flag one, its marker equals $(2j+1)$ times the base plus an intercept on at least $q-2$ roles. Allow separate intercepts for different pairs. If no such datum exists take $K$; otherwise take $\Psi_j^\theta$.

The datum read in rule 3 is unique. The argument list of a near-Latin base has at least $q-1$ distinct symbols, so two different slopes can agree on at most $q/2+1$ roles, whereas two successful maps must agree on at least $q-4$. For each mode and each question use the same supported actions as in §3.2 at that mode's height, which lies in $(0,2B)$. All independent translations still preserve the rule.

**Upper certificate.** Formula (3.1) holds for the maximum Bayes loss at each fixed mode, with $\Psi_j^\theta$ evaluated on the center flags, if the centers of **every** marker and its base are related almost surely by a fixed affine map of datum $j$ (raw centers are the raw symbols). Indeed, pair contacts, non-near signals and discrepancies between center and observed flags have exactly the slack proof in §3.4. If all flags match, marker and base flags agree by the affine relation. When none is Latin the polynomial is nonnegative. If a required true affine relation fails on at least three observed roles, the sum of the error probabilities in the pair is at least $3/q$. Both observed $V$ values are nonpositive, both center values at least $-1/q$, so the combined excess is at least $1/q$. A raw base has zero excess and needs no charge. This pays $2\epsilon K$ after weighting. Otherwise the datum is correct. The TV extension of §3.4 is unchanged since the mode terms are constant for fixed $j,\theta$.

### 14.2 Separate buffers for the bits of the score

Use the noise distributions and constants $N_\ell,\delta_\ell,Z_\ell,Z_s,d_s$ of §3.3 with the new weights. In particular $1<Z_s<2$ and $\delta_\ell<\omega/2$. Set $H=64q(B+1)$ and append a word of buffers $Y$ to $X$, as follows per position.

* For each bit $b$ use an alphabet of size $N=2^H+1$. In mode $\theta_b=0$ guess its symbol at cost $2H$ if incorrect, zero otherwise. The uniform exponential mean at slope one is $Z_b=(1+2^H 2^{-2H})/N=2^{-H}$. Mode $\theta_b=1$ costs **$H-\alpha/d$** constantly.
* Add one always-guessed tuning buffer. Use a cyclic zero set as in §3.3 with positive price $2H$, uniform exponential mean $Z_t=2^{-H}/Z_s$, hence zero fraction $(Z_t-2^{-2H})/(1-2^{-2H})\in(0,1)$. Use its denominator $N_t$ as alphabet size.

A question reads the main fields only. An action chooses the modes, the corresponding main answer and the permitted guesses. Prices add. This is the **core** table; the final one-question component and normalization will be in §16. The size of the core input and its reference price are
\[
 m=q^{3+l}T N^d N_t,\qquad
 P_0=B+lk-\log Z_s-\sum_b\log Z_b-\log Z_t=B+lk+(d+1)H.
\]
The core prices are at most $J_0=2qB+2H(d+1)$, have row minimum zero and are transitive. The tuning alphabet makes $P_0$ rational without changing the score gain.

Let $l'$ be **any** upper vector (1.3) of the length-$n$ core. For this converse take any law of the words $(X,Y)$; notation for a letter is reused for the whole word where unambiguous. For the conditional distribution $p$ of buffer $ib$ given the whole $X=x$, write $b_p=2H(1-\max p)$, $l_p=H(p)-\log(N Z_b)$ (entropy is always written with an argument), and
\[
 \theta_{ib}(x)=[b_p>H],\quad
 \bar p=(nd)^{-1}E\sum_{ib}\theta_{ib}(X),\qquad
 ns=n\log m-H(X,Y)+E l'-n P_0+n\alpha\bar p .
 \tag{14.2}
\]
This $\theta$ is a function of the law, **not** an assumed common mode of an optimal strategy. We prove $s\ge0$ and $\bar p\le v_n+C_V s$.

For each fixed main question $Q$ let $g_Q^\theta$ denote the Bayes price on a main posterior at fixed mode. As before $0\le g_Q^\theta\le2B$. At a conditional buffer type we have $b_p\ge l_p$ by Gibbs, $H\ge l_p$, and
\[
 H-l_p=\log N-H(p)\ge (1-b_p/(2H))H-1
\]
by separating a largest atom. If $\theta=0$ the passive choice thus pays at least $l_p+H/2-2$, while if $\theta=1$ the active choice pays at least $l_p+H/2-1$. Consequently for any fixed mode vector chosen by the decoder, its buffer prices after optimal guessing dominate $\sum_b(l_p-\alpha\theta_{ib}(x)/d)$, with more than $2B$ extra on any mode disagreement. This extra pays the **entire** possible change of main Bayes price. The tuning buffer supplies its usual Gibbs lower bound.

Take any ensemble of posteriors $\lambda$ on main words with mean the law of $X$. Lift each by the true conditional kernel of the buffers given $X$. For each coordinate use any question $Q_i$ chosen for that posterior. Concavity of the guessing minima, or simply allowing the guesses additionally to know $x$, gives the preceding lower bounds averaged over $x$ even before taking the minimum over mode vectors. The main Bayes price uses the **marginal of $\lambda$**, not a point mass at $x$, because at a fixed mode the guesses and the main action are separate decisions. Applying (1.3), adding the conditional entropies and using their subadditivity as in §4.1 gives
\[
 E_{\lambda} E_{x\sim\lambda}\sum_i g_{Q_i}^{\theta_i(x)}(\lambda_i)
 \le H(X)-n(3k+\log T+\log Z_s-B)+ns .
 \tag{14.3}
\]
Indeed the lower bound from buffers alone before the main term is $H(Y|X)-n\sum_b\log(N Z_b)-n\log(N_t Z_t)-n\alpha\bar p$. This step permits fully joint decoder choices, depending even on the other questions.

### 14.3 Linear entropy slack

Apply the two-role coupling of §4.2 to (14.3), using its pair questions wherever applicable, any question with nonnegative loss otherwise. The pair prices are mode independent. Precisely the same summation yields
\[
 ns\ge 3nk-H(R)+\sum_{\rm steps}E L_{\rm step}\ge0 .
 \tag{14.4}
\]
As in §4.3 freeze deterministic centers $C_{\ell i}(R)$ for every signal; the expected number of discrepancies from the history modes in one word is at most $2ns$. Use the **true** error cost, not a comparison to the cost $d_s$ of the equilibrium noises. The Gibbs bound with these centers gives
\[
 H(X)\le n(3k+\log T+\log Z_s)+\sum_{\ell i} a_\ell\Pr(A_{\ell i}\ne C_{\ell i}(R)).
 \tag{14.5}
\]
No square-root estimate has been used. For a single role, summed over its scalar histories:

* The probabilities that a signal's conditional probability of missing its frozen center exceeds $\omega$ sum to at most $(3+4/\omega^2)ns$. Indeed exceptional pair steps cost at most $ns$, changed modes at most $2ns$, and on remaining steps a violation requires TV from the ideal noise at least $\omega/2$, while first-side ordinary divergences sum to at most $2ns$.
* The probabilities of tag conditional maximum $>1/q$ sum to at most $(1+4q^2)ns$ by the same ordinary divergence bound, since $1/T<1/(2q)$.
* For scalar raw letters in any fixed order the sum of the probabilities that their conditional distributions are more than $\tau/(8q)$ from uniform is at most $32 q^2 ns/\tau^2$ by the entropy deficit in (14.4).

Here a probability of a violation is over the corresponding history, not over an additional sampled symbol.

### 14.4 Coupling the actual words and probing them

Fix **any** requested pure/Latin mask $z$ of the $3n$ raw slots. Build $q$ roles, each with the law of $X$, sequentially, raw first, then signals, then tags, in the fixed scalar orders. At each step preserve the requested one-role marginals given the whole past, namely the conditional laws given their respective own pasts. The conditional law of a role's entire future given the joint past is then its own ordinary continuation by backward induction.

**Raw slots.** If any history is bad by the last test of §14.3, draw independently and call the slot exceptional. Otherwise, with probability $1-\tau$ use a fresh uniform Latin list or common uniform symbol according to the request. The remaining weight $\tau$ has marginal matrix $P$ with row sums one and all entries within $1/(8q)$ of $1/q$. This residual can **always** be filled by pure and Latin lists. At each symbol $x$ spend probability $\overline P_x-1/(2q)$ on its pure list, where the bar averages the column. The remaining matrix is nonnegative with row and column sums $1/2$, hence a mixture of permutation matrices of total weight $1/2$. For completeness, a square nonnegative matrix of equal positive line sums has a positive permutation: every row subset has at least as many neighboring columns by summing entries; for that matching criterion, split off a proper nonempty tight subset and induct on it and its complement, or if none exists choose any edge, remove its endpoints and induct. Subtract the least weight on the permutation and iterate, removing a positive entry each time. We will also use this result for rectangular matrices of row sums one and column sums at most one, by filling extra rows from the deficits up to one.

Put $\tilde z=z$ at exceptional slots, otherwise let $\tilde z$ denote the actual Latin bit. At every slot $\Pr(\tilde z\ne z)\le\tau$; even **given any one full role** the switch probability is at most $2\tau$. Indeed, given its sampled symbol and the joint past, the residual branch has probability at most $\tau(9/8)/(1-\tau/8)$ on ordinary slots. The future of the given role, including its signals and tags, adds no information about the branch once its own past and symbol are fixed. On exceptional slots no switch is counted. One may presample the primary uniform lists independently for every slot and only then use or ignore them according to the sequential procedure.

**Signals and tags.** Whenever every role meets the signal condition of §14.3 choose errors disjointly: select at most one role with its respective error probability and, if selected, draw its conditional wrong symbol. This is possible since $q\omega<1$. If all tag maxima are $\le1/q$, use the rectangular version of the matrix decomposition to ensure distinct tags. Use independent draws on violations. Call a position discarded if it includes any exceptional raw slot or any of these signal or tag violations. By the estimates of §14.3 and union bounds across roles the expected number of discarded positions is at most
\[
 W_*=\Omega ns .
\]
The expected number of individual exceptional raw slots is also at most $W_*$. Discarding is for the probe comparison only; the original law and its entropy are not conditioned away.

Use the equal mixture of these $q$ words as posterior. At each nondiscarded position choose their probe question. Let $\psi_i$ be the average of its $\psi^{\theta_i(x)}$ over the roles, set to zero at discarded positions. At a nondiscarded site all main letters are distinct by tags, so each fixed mode charges exactly its own height. Write $Y_{\ell i}$ **in the next display only** for the list of frozen centers in this signal row, and use $\phi$ of §15. Then
\[
 E\sum_{\ell i} w_\ell\{\phi(Y_{\ell i})-(1-\tilde z_{r(\ell),i})\}
        +\eta E\sum_i\psi_i\ \le\ M^{1/2} W_* .
 \tag{14.6}
\]
To verify the error budget, put (14.5) into (14.3) and multiply by $q/A$. The true error price for a row becomes $w_\ell N_e$, where $N_e$ counts wrong roles. At a nondiscarded position the row expression is therefore
\[
 w_\ell\{qV(p_{A_{\ell i}})-N_e+1-(1-\tilde z_{r(\ell),i})\}.
\]
Extend this expression to all positions for the comparison. Charging the missing main heights by nonnegativity and the bounded extended formula adds at most $10q(B+1)$ per discarded position after scaling. Now take conditional expectations, **not** conditioning on later successes. Given the past, on an ordinary signal step $qV-N_e+1$ is identically zero for Latin centers, one for pure centers. On other center tuples the grid gives $V\ge0$ before noise; the quantity is at least one without an error and at least $-1$ with one, giving expectation $\ge1-2q\omega\ge1/2$. On a violating signal step the loss in this estimate is at most $3q$ before weighting. The sum of all such extra charges is bounded by $3q S_a W_*$. Together with $qns/A$ these costs fit $M^{1/2}W_*$. This establishes (14.6) for the **same** center functions and conditional mode bits across all masks.

---

<a id="s15"></a>

## 15. A rigidity estimate for sequential, nonproduct raw laws

This is the part that permits a **linear** rather than a square-root error in the score. The raw word can have any law on $[q]^d$, $d\ge1$ (here the dimension is $3n$, unrelated to the number of score predicates). We repeat the following choices to isolate the probabilistic lemma. At slot $t$ let each role ask for its own conditional distribution given its own history. A history is good if this law is within $\tau/(8q)$ in TV of uniform. If all $q$ histories are good, use the coupling of §14: with probability $1-\tau$ take the requested uniform pure or Latin list, otherwise a residual mixture of pure and Latin lists. If **any** history is bad, draw independently from the required marginals and call the slot exceptional. Fix the decomposition and tie-breaking choices for each mask and supported history in advance, using fresh draws at each step. In particular the same all-Latin experiment is used to select the read slots for **all** rows. The effective bit $\tilde z_t$ is the actual Latin indicator on ordinary slots and the requested bit on exceptional slots. Put
\[
 \phi(y)=\begin{cases}0& y\text{ is Latin},\\1&y\text{ is pure},\\1/2&\text{otherwise}.\end{cases}
\]
Define rational constants
\[
 \xi=1/(32q),\quad p=2-\xi,\quad
 u_0=(10^5 q^4)^{-64q},\qquad
 b_0=\frac{u_0}{10^8 q^3},\qquad c=b_0/4.
\]
Use $0<\tau\le b_0/4$, $q\ge32$.

**Lemma D.** For any deterministic function $f$ of the raw word with values in $[q]$, one can choose a slot $j$, a symbol permutation $\sigma$, and a number $u\in[0,1]$ such that, writing $Y^a=f(R^a)$ for the outputs in the $q$ roles and $Y$ for their list,

1. on requesting Latin at every slot, $E[\phi(Y)-(1-\tilde z_j)]\ge c u$;
2. for **every** requested mask, $E[\phi(Y)-(1-\tilde z_j)]\ge -q u$. Except with probability at most $q u$ the slot $j$ is ordinary and $Y^a=\sigma(R_j^a)$ for all roles.

The same choices work for all masks. The constants are independent of dimension. Distinguish the *requested* list from the *effective* list; charging for all departures from a uniformly random ideal word would give the wrong order of error.

### 15.1 Two properties of the all-Latin experiment

We first work only with all slots requesting Latin. All conditional statements are given the **joint** past. Let $\lambda=1/(q-1)$. On an ordinary slot, for two distinct roles and vector functions $D,D'$ of their respective next letters centered under their requested marginals,
\[
 \left| E\langle D(x),D'(x')\rangle+
             \lambda\langle D,D'\rangle_U \right|
 \le 5\tau\sqrt{E\|D(x)\|^2 E\|D'(x')\|^2}.
 \tag{15.1}
\]
Here the array inner product uses a **single** uniform argument. Indeed the distinct uniform pair contributes $(1+\lambda)\langle E_U D,E_U D'\rangle-\lambda\langle D,D'\rangle_U$. Each uniform mean has norm at most $(\tau/8)\|D\|_U$ (and likewise for $D'$), by centering and the relative error of the law. The residual marginals are bounded by $9/8$ times uniform. Also the squared uniform norm is at most $1+\tau$ times the requested squared norm. The triangle inequality and Cauchy–Schwarz give (15.1). At an exceptional slot the conditional covariance is zero. Hence conditional absolute correlation is at most $1/2$, and this also holds for functions of the two entire histories by the martingale argument in §4.3. In that argument the joint past may include **all** the roles.

We will also need a rare-event bound. For events $F,G$ each in just one of two distinct roles,
\[
 \Pr(F\cap G)\le(\Pr F\Pr G)^{1/p}.
 \tag{15.2}
\]
For a single ordinary step let $f\ge0$ have second moment one under its marginal. It is bounded by $\sqrt{2q}$. Then
\[
 1-E f^p\le \xi E f^2\ln f
  =\xi E\!\left(f^2\ln f-(f^2-1)/2\right)\le4q\xi\,\operatorname{Var} f .
\]
For the last inequality the parenthesis, as a function of the argument, vanishes to first order at 1 and has second derivative at most $2+\ln(2q)$, with continuity at zero for the function itself. Use $E(f-1)^2=2(1-E f)\le2\operatorname{Var} f$. Since $2/p<2$, $\|f\|_p^2\ge1-8q\xi\operatorname{Var} f\ge(E f)^2+\tfrac12\operatorname{Var} f$. By homogeneity, the correlation bound and two-dimensional Cauchy–Schwarz, $E fg\le\|f\|_p\|g\|_p$ for nonnegative functions of the two next symbols. Independence gives it also on exceptional steps, with no support bound. Iterate backwards: each conditional $p$-norm is a function of its own role's past only, and repeated $p$-norms give the full $p$-norm. Taking indicators proves (15.2).

### 15.2 A coarse structural conclusion

Put $b=\Pr(Y\text{ not Latin})$. Suppose $b<b_0$. Encode the first role's categorical output as a unit vector $F$ and set $\mu=EF$. Write $D_t(H,x)$ for its difference of conditional expectations on revealing slot $t$ after its own history $H$. Write $A_t(H)$ for the array $D_t(H,\cdot)$ on own good histories, zero otherwise, with uniform array inner product. Set
\[
 W=1-\|\mu\|^2,\quad W_b=\sum_t E[\|D_t(H,R_t)\|^2\,1_{\mathrm{own\ bad}}],
 \qquad Z=100q(b+\tau).
\]
The energies of the differences sum to $W$. Moreover,
\[
 \|\mu-U_q\|^2\le Z,\qquad W_b\le Z,\qquad
 \sum_t E\|A_t-EA_t\|_U^2\le Z .
 \tag{15.3}
\]
To see this, expand the collision probability of the first two roles in these differences. Cross-times vanish, and the mean term is $\|\mu\|^2$. At equal times (15.1) applies when all histories are good, and otherwise the contribution is zero. Crucially one may drop even those terms lost because of a **third** bad history, using the pointwise upper bound
\[
 1_{\rm all\ good}\langle A,A'\rangle_U
 \le \tfrac12(\|A\|_U^2+\|A'\|_U^2)-\tfrac14\|A-A'\|_U^2 .
\]
This holds also when the indicator is zero. By the whole-history correlation bound $E\|A_t-A_t'\|_U^2\ge E\|A_t-EA_t\|_U^2$. The sum of the expected squared array norms is at most $(1+\tau)(W-W_b)$. Cauchy–Schwarz sums the (15.1) errors to at most $5\tau W$. Since any collision implies non-Latin, this gives
\[
 b\ \ge\ (1+\lambda)\|\mu-U_q\|^2+\lambda W_b+
  (\lambda/4)\sum_t E\|A_t-EA_t\|_U^2-6\tau,
\]
which proves (15.3).

For a **single role** couple to a new independent-uniform sequence $(U_t)$, slot by slot by maximal coupling to the true conditional law. The joint history here is just of these two words. Let $d_t=EA_t-E_U(EA_t)$, subtracting the array's uniform mean. Then
\[
 E\left\|F-\mu-\sum_t d_t(U_t)\right\|^2\le8 Z .
 \tag{15.4}
\]
Indeed both differences are centered given the joint past. For the error at a time step, using $EA_t$ uncentered can only increase the unconditional mean square. Replace $D_t(H,R_t)$ by $A_t(H)(R_t)$, change the argument to $U_t$, then replace the random array by its mean. The first costs $W_b$ in summed mean square, the second at most $4q\cdot\tau/(8q)$ times the summed array energy by maximal coupling on good histories (zero array on bad), and the third at most $Z$. Multiply their sum by three and use orthogonality across steps. This proves (15.4); it makes no assertion that changing a few raw letters preserves $f$.

View $F$ as a function of the independent uniforms and an independent seed using the conditional kernel, as in §4.3. The orthogonal projection onto the constant and the one-uniform-coordinate spaces has squared residual $e_0\le8Z$ by (15.4). The rectangle argument of §5.1, starting at the split into two blocks, applies without any pair-law hypothesis: the sum of the projection weights is $1-\|\mu\|^2-e_0>3/4$. Thus there is a slot $j$ of weight at least $1-\|\mu\|^2-1501e_0>3/4$ and a modal predictor from $U_j$ with error $\le1501e_0$. It is a permutation $\sigma$, since every output has mass at least $1/q-\sqrt Z>1501e_0$. The norm of $d_j$ is at least $\sqrt{3/4}-\sqrt{8Z}>1/2$ by projecting (15.4). In particular $\|EA_j\|_U^2\ge1/4$; on own bad histories $A_j=0$, so their probability $w$ is at most $4Z$ by (15.3). Transferring the predictor to $R_j$ costs at most $w+\tau/(8q)$. Consequently, with
\[
 e=\Pr(f(R)\ne\sigma(R_j)),\qquad u=e+w ,
\]
we have $u\le13000 Z\le u_0$ by the chosen constants. These are one-role probabilities, the same for any mask. A union bound proves both assertions of part 2 of the lemma.

### 15.3 From closeness to a linear charge

For $b<b_0$, at slot $j$ let $E_a$ be the predictor error and $W_a$ the own bad history of role $a$. For two distinct roles, the intersection of their respective $E_a\cup W_a$ events has probability at most $u^{1+\kappa}$ by (15.2), where $\kappa=2/p-1=1/(64q-1)$. In particular $u^\kappa\le1/(10^5q^4)$.

* On ordinary slots with effective bit zero, $\phi-(1-\tilde z_j)$ is zero unless some predictor errs, and is bounded below by $-1$. The negative part costs at most $2q\tau e$: by §14 the ordinary switch away from the requested list has conditional probability at most $2\tau$ given **a full single role**, including that role's error.
* On ordinary Latin lists, exactly one predictor error prevents Latin output and gives at least $1/2$. Just using error in role one, the expected contribution is at least $\tfrac12(e-w-2\tau e-q u^{1+\kappa})$. Indeed exclude its bad history, a switch, and any error or bad history of another role.
* At an exceptional slot the subtracted term is zero. The probability that role one alone has a bad history is at least $w-q u^{1+\kappa}$. Conditional on such pasts roles two and three draw independently and their symbols coincide with probability at least $1/(2q)$. Their output symbols also coincide unless one of them errs, losing probability at most $2u^{1+\kappa}$ by intersection with $W_1$. Hence this contribution is at least $w/(4q)-2u^{1+\kappa}$.

Use just $1/(4q)$ of the second bound (the contribution there is nonnegative), and all of the first and third. The total is at least
\[
 \frac{u}{8q}-(2q+1)\tau u-3u^{1+\kappa}\ \ge\ u/(16q).
\]
This deals even with errors chosen to occur only on a role's own bad histories. For $b\ge b_0$ choose any slot and permutation and set $u=1$. The all-Latin experiment gives $E\phi\ge b_0/2$ and $E(1-\tilde z_j)\le\tau$; both other estimates are trivial. This concludes Lemma D. $\square$

---

<a id="s16"></a>

## 16. Simultaneous extraction and the degree spectrum

We complete Theorem V. The main danger is a loss of order $\sqrt s$ from small biases of the raw marginals, or an additive constant from occasional mask switches. We charge switches against **defects**, not against the entire word length.

### 16.1 Bookkeeping for the read slots

Apply Lemma D to every center row $(\ell,i)$ and put $E_*=\sum_{\ell i}u_{\ell i}$. Assign that row to its chosen read slot with its chosen symbol permutation. Let $P=\sum(L_{ri}-T_r)_+$ be the load excess of §5.2, using the unscaled weights $w_\ell$ and three raw columns. Repair as there, moving at most $lG P$ rows, and retain the symbol permutations. This gives positional permutations for every base and marker. Write $P_{u,r}$ for the base permutations, with the raw identity as in §5.4. Use the repaired maps in the flag analysis only.

The main sum on the left in (14.6) before the term with coefficient $\eta$ is at least
\[
 \begin{cases}
 c E_*-2\tau P &\text{on the all-Latin request},\\
 \sum_{ri}(T_r-L_{ri})z_{ri}-2\tau P-q S_a E_* &\text{on any request}.
 \end{cases} \tag{16.1}
\]
Indeed subtract the complement of the **read** bit in each row and apply Lemma D. What remains sums exactly to the load discrepancy applied to $\tilde z$; the $\ell^1$ norm of the load discrepancy is $2P$. This uses the original loads. The **unweighted** expected number of positions where a repaired reading may not describe the actual center lists by the intended symbol permutations, or uses exceptional slots, or which were discarded, is at most
\[
 U_*=q E_*+lG P+W_* .
\]
This follows by part 2 of Lemma D, counting every changed row as a possible failure, and counting discarded positions for the raw bases themselves. At other positions the observed signal lists have at most one error each. Thus all observed fields are near prototypes and their flags are the actual effective bits at the repaired reading slots, also for markers.

Call a position **defective** if at least one marker and its base do not read the same raw slot, or if, on matching slots, the resulting symbol permutations do not have one common datum fitting every pair on at least $q-2$ of the $q$ symbols (separate intercepts). Write $m_*$ for their count. For the others fix that datum $j_i$, unique by §3.1; on defective positions put any datum. Define
\[
 D_*=\sum_{i\ {\rm not\ defective}}\sum_b E|\theta_{ib}(X)-P_b(I(j_i))|.
\]
In particular $D_*$ is not conditioned on any chosen masks. Define $C(z)$ to be the **sum** of weighted cross terms of §5.4 with the repaired bases and these data. Put $F(z_1)$ equal to the sum of the fixed-point squares on nondefective positions only. Let $Z_*$ be the sum of the numbers of nonzero rows of the two integer matrices $H_2,H_3$ with $C(z)=z_1^\top H_2 z_2+z_1^\top H_3 z_3$. On each row of each matrix the sum of absolute entries is at most $2K$ (each summand has at most two unit contributions before applying its coefficient). Thus
\[
 |E C(\tilde z)-C(z)|\le 4K\tau Z_*.
 \tag{16.2}
\]
Here the probability that either endpoint of a given product switches is at most $2\tau$. There is **no** such estimate of order $\tau Z_*$ if one first bounds each uncombined term separately by its absolute value.

### 16.2 What the marker probes can and cannot hide

Put $J=9^{|\mathcal W|}$ as before and $a=2(l+3)$, an upper bound on the number of relevant field readings at a position, including markers and raw bases. Write $S=E\sum_i\psi_i$ for the probe contribution. We justify the following three inequalities:
\[
\begin{array}{ll}
 S\ \ge\ C(z)+E F(\tilde z_1)-4K\tau Z_*-4K(U_*+m_*) &\text{always},\\[2pt]
 S\ \ge\ -4K\tau Z_*-4K(U_*+a\tau m_*) &\text{one requested column},\\[2pt]
 S\ \ge\ (m_*+D_*)/2-4K\tau Z_*
                -8K(U_*+a\tau m_*+a W_*) &\text{all Latin}.
\end{array}
 \tag{16.3}
\]
“One requested column” means all other columns are pure, with arbitrary bits in that one.

At a nondefective position outside the failures counted by $U_*$, a base with flag one has all symbols at its center before a possible one-role error. Its paired marker has at most one error too. Thus a true fitting map agrees on at least $q-4$ observed roles. Any map passing the $q-2$ check must have the same slope, since $q-6>q/2+1$. The price therefore either uses that datum or gives $K$, which is no smaller than its polynomial. If all bases are pure then cross terms and squares are zero; the score penalty may go undetected there. This proves domination of the cross terms and squares, plus the mismatch penalty whenever any base has flag one. Failures counted by $U_*$ can cost at most $2K$ each in comparing the actual price with these bounded terms. On defective positions we may always lose at most $2K$ relative to the cross terms. This proves the first inequality using (16.2).

If just one column is requested, the cross terms vanish pointwise on the request by the designations, and on the effective mask except where relevant slots switch. At a defective but otherwise correctly read site, with no relevant switch, even a **different** datum therefore gives nonnegative price. This costs at most $2Ka\tau m_*$ in expectation compared with the effective cross terms. The second inequality follows.

On all-Latin requests the cross terms again vanish pointwise on the request. The same nonnegativity holds irrespective of datum when all relevant slots stay Latin. On nondefective sites we can count at least $(1-2\tau)D_*$ for the mismatches, up to the failures in $U_*$: it suffices that even the first raw slot stays Latin, and the probability of its switch **given an entire role** is at most $2\tau$. This applies to each summand of the role average even though the bit $\theta_{ib}$ can depend on that role's whole main word.

We still need a **positive charge** for defective sites in the all-Latin test. Use the fresh independent primary Latin lists of §14.4. If all slots match pairwise but no datum fits simultaneously, these lists without noise force charge $K$. If some pair reads distinct slots, the relative symbol permutation on their two independent lists is uniform even after the fixed output symbol permutations. The chance it is within two disagreements of some permitted affine map is at most
\[
       Jq(1+q(q-1)/2)/q! <1/8 .
\]
This counts the identity adjustment or one transposition per affine map, and uses $J\le q/2$, $q\ge32$. Thus in either case charge $K$ is forced on a set of probability at least $7/8$ before accounting for departures from the primary experiment. Do **not** condition the primary lists on later successes. Subtract the failures counted by $U_*$, exceptions at relevant slots (at most $a W_*$ in expected total by the repaired positional permutations), residual draws (at most $a\tau$ per site), and any ordinary signal error (at most $l q\omega$ per site). The remaining lower bound for the positive part is at least $K(m_*/2-U_*-a W_*)$ since $a\tau+lq\omega<1/4$. On the rest the adverse comparison with the actual cross terms is still bounded as for the one-column case: if all relevant flags are one there is no negative price, otherwise count switches or failures. These estimates and (16.2) imply the third bound of (16.3). This step is why a single marker, isolated from all the other bases, would be inadequate for this proof.

### 16.3 The simultaneous inequalities

Combine (14.6), (16.1) and (16.3). For clarity we give the bounds with room in $M$:
\[
\begin{split}
 c E_*+\eta(m_*+D_*)/2
  &\le M[W_*+\tau P+\eta(E_*+P+\tau (Z_*+m_*))],\\
 P&\le M[W_*+E_*+\tau P+\eta(E_*+P+\tau(Z_*+m_*))],\\
 \eta Z_*&\le M[W_*+E_*+P+\eta m_*+\eta\tau Z_*] .
\end{split} \tag{16.4}
\]
The first uses all Latin. For the second sum three one-column tests activating just the positive deficits of the respective columns. For the third use an arbitrary mask and the first bound of (16.3), with the read-load contribution bounded below by $-P-2\tau P-q S_a E_*$. Thus in particular
\[
 \eta(C(z)+E F(\tilde z_1))\le
 (M/8)[W_*+E_*+P+\eta m_*+\eta\tau Z_*] .
 \tag{16.5}
\]
Complementing both other columns reverses $C$ as in §5.4. $F$ is always nonnegative. Hence (16.5) with $F$ omitted bounds $\eta |C(z)|$. The positive/negative row tests of §5.4, applied with the unused column zero, bound the total number of nonzero rows by **eight times** this uniform cross bound divided by $\eta$. This proves the third line. To check the coarse constants directly, before any row-count factor each one-mask right-hand coefficient is bounded by
$M^{1/2}+4+qS_a+20K(1+q+lG+a)$,
which is below $M/8$ by §14.1; that also leaves room for the three-column sum.

Write $A_*=E_*+\eta(m_*+D_*)$, $H_*=A_*+P+\eta Z_*$. Since $\tau=\eta$ and $c<1/2$, the first line gives $A_*\le(M/c)(W_*+3\eta H_*)$, the next $P\le M(W_*+3\eta H_*+A_*)$, and the last $\eta Z_*\le M(W_*+3\eta H_*+A_*+P)$. Substitution gives
\[
 H_*\le (10 M^3/c)(W_*+3\eta H_*),\qquad
 H_*\le (20 M^3/c) W_* .
\]
In particular the choice of $\eta$ was made before seeing the word length. There is no additive term proportional to $\tau n$.

Put $Y_*=M(W_*+H_*)/\eta$. Each of $m_*,D_*,Z_*$ is at most $Y_*$. From (16.5) and its complement the expected fixed-point squares are bounded by $Y_*$ for each request. With independent fair requests in the first column, a false positive $I_w=1$ at a nonfixed position of $\pi_{w,1}$ in a nondefective site contributes with probability at least $1/2-2\tau\ge1/3$; only two raw bits can switch in this check. Thus there are at most $3Y_*$ such errors in total. False negatives for word $w$ occur on at most $3Z_*$ fixed points by the three individual color row sums of §5.4. Recall why this step uses integer weights: a zero row of the combined matrix is a zero row of every distinct-power summand, because each unweighted entry is $0,\pm1$. The composition matrices then give at most $Z_*$ disagreements per relation with its middle permutation in column two. The relation $u=u\,1$ identifies columns one and two up to $Z_*$ disagreements. Thus each product relation has at most $2Z_*$ errors in column one; inversion and successive literal prefixes give at most $4|w| Z_*$ differences from the word of the recovered generator action on the **same $n$ points** (including zero for the empty word).

Outside these errors and the defective sites, the recovered score equals $d^{-1}\sum_b P_b(I(j_i))$. Its total difference from the conditional mode count divided by $d$ is bounded there by $D_*$. In particular
\[
 n(\bar p-v_n)\le (10+4L)Y_*\le C_V n s .
 \tag{16.6}
\]
This proves the promised linear estimate for every law in (14.2). By $s\ge0$ and $\alpha C_V=1/2$ we obtain for every core upper vector
\[
 n\log m-H(X,Y)+E l'\ \ge\ n(P_0-\alpha v_n).
\]
Taking the law proportional to $2^{-l'}$ gives the finite moment inequality
\[
 E_{\rm unif}2^{-l'}\le 2^{-n(P_0-\alpha v_n)} . \tag{16.7}
\]

### 16.4 Exact attainment in the information problem

Choose a test action on exactly $n$ points with score $v_n$. Use the true fixed point data from cycle coloring in §3.5. Give each base center the corresponding positional permutation of its raw column. Give each marker center the prescribed affine image of its base with intercept zero. Use $\theta_{ib}=P_b(I(j_i))$. For every input word specify the total core bound
\[
 l_0=nB+\sum_{\ell i}a_\ell[A_{\ell i}\ne C_{\ell i}(R)]
               +\text{sum of the buffer prices at these modes and fixed guesses}.
\]
For every posterior the upper certificate in §14.1 applies with these modes and guesses. The $V$ differences telescope in column sums; marker permutations preserve the same sums as their bases. The cross terms cancel, fixed squares vanish and the mismatch penalties vanish, as in §3.5. Thus (1.3) gives an implementing strategy. The vector itself need not be clipped to the polytope box; one can always use the actual strategy vector of no greater losses for that purpose.

Take the input word law $\mu_0$ with uniform independent raw symbols and tags, independent signal noises $N_\ell$ at these centers given the raw data, independent active and tuning buffers tilted by $2^{-\text{price}}$, and uniform passive buffers. Write $d_0=E_{\mu_0}l_0/n$. This is rational and $0\le d_0\le J_0$ (the signal prices sum to at most $S_a<B$ per site). Gibbs equality gives
\[
 \log m-H(\mu_0)/n+d_0=P_0-\alpha v_n .
 \tag{16.8}
\]
Indeed the normalized contributions at slope one are $B$, $lk-\log Z_s$, $H+\log Z_s$ for tuning, $H$ per active buffer and $H-\alpha/d$ per passive buffer.

For **any** source distribution on the core words we can implement this entropy deficit as an information upper bound at mean cost $\le nd_0$. Use the regular additive group on the letters, taking translations also on the tags. Given word $x$, draw $U$ independently from $\mu_0$, output the shift $x-U$, and use the correspondingly translated strategy for $l_0$. Transitivity here is by actual additive translations, so the loss is bounded by $l_0(U)$. The information is at most $n\log m-H(\mu_0)$. Replacing the output by a vertex drawn from a decomposition of its clipped strategy vector preserves the expected upper loss bound and cannot increase information. This is an information channel in (8.1), not an assumption of randomized operational encoding.

Finally choose an integer $h$ so large that
\[
 h\ge2J_0+1,\qquad D(J_0+h+1)\le h.
\]
Take the independent additive sum with one question on $N'=2^{h+1}-1$ symbols, with guesses costing $h+1$ if wrong and zero otherwise, and a constant action of price $h$. The uniform exponential average at slope one is $2^{-h}$ for **every** action, since $(1+(N'-1)2^{-h-1})/N'=2^{-h}$. The final raw budget is $h$, the normalizing divisor $h/D$. Every entry is allowed; the row minima are zero.

For a joint strategy, maximize its projected core cost by a question string depending on the core word alone as in §10.3. Jensen and the uniform exponential average for the new coordinate give a factor at most $2^{-nh}$ in (16.7). Formula (8.1) at raw slope one gives $R_n/n\ge P_0-\alpha v_n$. In the other direction, the extra component has a uniform-translation channel with tilted error law as in (16.8), cost $d_1=(h+1)(N'-1)/(2N')\le(h+1)/2$ and information at most $h-d_1$ per symbol. At the constant action the information is zero. Mix the two by an input-independent coin disclosed at the output to obtain cost $h-d_0\in[d_1,h]$ and information at most $d_0$. Combine channels independently given their respective inputs. Even for correlated inputs their information is at most the sum, by subadditivity of output entropy and conditional independence. Vertex decomposition on the combined strategy can only help. Equation (16.8) supplies the matching upper bound in (14.1). Taking the infimum in (8.2) proves Theorem V. $\square$

**Strict finite operational overhead.** More generally $R_n<\log K_n$ whenever $D>0$ and $K_n>1$. If $R_n=0$ this is immediate. Otherwise use a finite maximizing slope in (8.1) and a minimizing prior in its exponential game. If a feasible family has prior mass $p$, the implementing strategy's moment is at least $p\,2^{-snD}$ and at most $2^{-R_n-snD}$ in normalized units. Thus $p\le2^{-R_n}<1$. The positive summands on the complement make the first inequality strict. Summing over the covering labels proves the assertion. In V the condition $K_n>1$ follows from (14.1).

### 16.5 A sharp single-number classification

**Corollary (degree spectrum).** At each fixed interior rational budget the Turing degrees of individual rates of finite rational tables are **exactly the c.e. degrees**, already among transitive tables. At either endpoint only the computable degree occurs.

Indeed every rate has a c.e. strict upper cut by §7.1. That cut computes estimates by bisection. For an irrational rate, estimates compute its cut by refining until the queried rational is separated; rational rates themselves are computable. This is a pointwise degree assertion, not a uniform test for rationality. Conversely Theorem W and the nonzero rational affine map (14.1) realize the degree of each c.e. set. The endpoints were handled in §8.

In particular, one fixed choice of all the alphabets, one fixed table of rationals and one fixed rational $D$ can have a numerically noncomputable $R_J$. No computable choice, as a function of precision alone, of even a first sufficiently good block for that table can exist for either sequence in (8.2), since each candidate number can be estimated by finite computation. Its $R_J$ is strictly below every $R_b/b$ and every $(\log K_b)/b$, because those numbers are computable. Thus no general precision algorithm follows merely from bounding alphabet sizes by some finite constants. This does **not** turn one fixed comparison of two fixed numbers into an undecidable language. Nor does it locate the least alphabet sizes at which this happens. It is a different conclusion from the uniform fixed-error and fixed-cut conclusions of §7.

The finite-block identity also identifies where the strict advantage in these examples comes from: $R_C-R_J=\alpha(v-v_1)$ exactly. Non-additivity can equally occur with computable rates, as in §11. Noncomputability requires more than a single improvement.

### 16.6 One table on a prescribed closed budget interval

In fact for any rational endpoints $0<D_-\le D_+<1$ one and the same completion of the core satisfies, for every rational $D$ in that interval,
\[
 R_n(D)/n=P_0-\alpha v_n+h-hD/D_+,\qquad
 R_J(D)=P_0-\alpha v+h-hD/D_+.
\]
The interval is prescribed before the table. In particular the gap to causal decoding and the c.e. degree can remain unchanged throughout it.

To see this let $\lambda=(1/D_+-1)/2>0$, choose an integer $h$ divisible by its denominator and put $b=(1+\lambda)h$. Take $h$ large enough that $J_0+b\le h/D_+$ and $J_0+b2^{-\lambda h}<hD_-/D_+$. Instead of the last Hamming component of §16.4 use a single question with the constant action $h$ and cyclic guessing of positive price $b$ and zero fraction $f=(2^{-h}-2^{-b})/(1-2^{-b})$, on a cyclic alphabet of size the denominator of $f$. Every action has exponential average $2^{-h}$; the tilted guess cost $e=b(1-f)2^{h-b}$ is at most $b2^{-\lambda h}$. Divide the full table by the single divisor $h/D_+$. At raw budget $d'=hD/D_+$ the range $0\le d_0\le J_0$ implies $e\le d'-d_0\le h$. Use tilted weight $(h-d'+d_0)/(h-e)$ in the auxiliary channel and the constant action otherwise. This costs $d'-d_0$ at information per symbol at most $h-d'+d_0$. Equation (16.8) gives the upper bound. The projected-core moment argument of §16.4 gives equality at slope one. This does not extend to either closed endpoint 0 or 1 of the full budget axis.

---

<a id="s17"></a>

## 17. Encoding an index in one rational parameter

An individual noncomputable real need not have a many-one complete strict cut. In fact no upper cut of rationals can be many-one complete for the c.e. sets. To see this enumerate partial computable maps to rationals; for map $i$, if its values on $2i,2i+1$ both appear, enumerate just the argument with smaller value (choose the first in a tie). Dovetailing gives a c.e. set not reducible by any total such map to an upper cut. Reverse the choice for a lower cut. We next obtain the full many-one classification while keeping **all three alphabet sizes fixed**. Only finitely many prices, varying rationally with a single parameter, will be needed. In particular strict undecidability itself admits a proof without the outside game theorem.

### 17.1 Two finite score templates

Fix an effective numbering of programs by positive integers. Let $k=32$ as in §13 and $x_e=k^{-e}$, $e\ge1$. We construct two fixed lists of word-fix bits with rational scores depending on $x=x_e$. Write $v(x)$ for the supremum of the mean and $t(x)$ for a rational target.

**Lemma S₁ (no game premise).** There is such a template with
\[
 v(x_e)>t(x_e)\ \text{if program }e\text{ halts on blank tape},\qquad
 v(x_e)=t(x_e)\ \text{otherwise}.
\]
**Lemma S₂ (using S).** Another template has
\[
 v(x_e)=t(x_e)\ \text{if program }e\text{ halts on every natural-number input},
 \qquad v(x_e)<t(x_e)\ \text{otherwise}.
\]
This second source is $\Pi^0_2$-complete: to compile any $\forall i\exists j\,R(a,i,j)$ with recursive $R$, specialize the program on input $i$ to search for $j$ with $R(a,i,j)$. Its number is effective from $a$. Conversely testing for a halt by a given finite time is recursive.

Use the finite geometry, leaf initialization, registers and clock of §§13.2–13.3, changing the program and the bit $D$. Keep invariance of $D,c,L$ under the common letters. There is **no** rule carrying $D$ in time. The program reads it only while waiting to select a positive index. It never reads $x$ and never branches on a clause evaluation. Use a total interpretation of state colors, defaulting on illegal cases and recording a failed rule. Each state emits at most one reward per step, with magnitude at most one.

At the leaf enter the waiting state for the next step with two counters set to one. At each time $t\ge1$ spent waiting both counters equal $t$. If $D=0$ increment both and wait. At the first $D=1$ select this $t$, emit $2x$ immediately and decrement the second counter. Keep the first counter and continue decrementing the second on successive steps; at time $2t$ its first zero emits $-1$. No selection is allowed thereafter. A path never selecting has no rewards. All tests at particular times mean a fixed state plus color and zero tests, not a word of length specified by the input. The power $x=k^{-e}$ occurs **only as a coefficient** of a reward.

The two programs then differ:

* For S₁ use the stored $t$ to run the universal simulation of program $t$ on blank tape. If it halts, emit one $+1$ at some time $u_t\ge2t+1$, then idle forever. No machine-to-game map occurs in S₁.
* For S₂ use one fixed computable list of tests indexed by **all pairs** $(t,j)$, $t\ge1,j\ge0$, in a computable order. Apply §2.1 with soundness $1/2$ to the machine running program $t$ on input $j$, and substitute the three common letters by §13.1. Denote the Boolean results by $Q_{t,j}$. For the selected $t$ compute and evaluate $Q_{t,0},Q_{t,1},\ldots$ in order by the finite clauses, accumulator and work bits of §13.2. Give a reward of $-1$ for each failed test, zero for success. The time $u_{t,j}$ of each check is deterministic given $t,j$, strictly increasing in $j$ and exceeds $2t$. Pad if necessary to have $u_{t,j}\ge t+1+\ell_{t,j}$, where $\ell_{t,j}$ counts signed letters in all literal evaluations for that test. The program merely generates tests, not solutions to the halting problems.

These are fixed finite programs, including their counter, tape-simulation and work registers. All constraints again have a finite word-fix description by §13.2. For S₁ the common letters may be unused apart from the geometry.

### 17.2 Upper bounds on arbitrary actions

Use $G$ for the emitted reward and the definitions of $B,\mu,\beta,p,L,E_0$ in §13 with the register list for the chosen program. Analyze a leaf $z$ by running an infinite **reference computation** with the successive bits $D(p^i z)$ in its waiting state and evaluating all word tests at the leaf. Write $F(z)$ for the sum of its rewards discounted by $k^{-i}$ at time $i$. On every retained path of §13.3 the reward at the end equals the reference reward there. This follows by the clock induction: the additional waiting decision uses exactly the same bit, and updates still change a counter by at most one. All tails converge absolutely. Thus the proof of (13.2), including all discarded paths, gives
\[
 \int G\,d\mu \le \int_L F(z)\,d\mu(z)+ C_0\beta,\qquad
 C_0=2E_0+1/(1-1/k).
 \tag{17.1}
\]
No distribution on the selected index has been prescribed.

For a selection at $t$ set $y=k^{-t}$. The two scheduled payments contribute exactly
\[
                   2xy-y^2=x^2-(x-y)^2 .
\]
In S₁ the bonus is at most $y^2/k$. If $t\ne e$, then $|x-y|\ge(1-1/k)y$, so even with that bonus $F(z)<x^2$. A path not selecting contributes zero. Thus if $e$ does not halt, $F\le x^2$ everywhere; if it halts, selecting $e$ attains reference reward $x^2+k^{-u_e}>x^2$.

For S₂ every additional reward is nonpositive. If a test $Q_{e,j}$ comes from a nonhalt, let $W\subset L$ be the leaves first selecting $e$. Its indicator uses just leaf membership and the first $e$ waiting bits along $p$. For each signed common letter $g$, the implication $z\in W\Rightarrow gz\in W$ holds except on mass at most $\sum_{i=0}^e k^i\beta\le 2k^e\beta$, exactly as in §13.4. Completing partial permutations within $W$ and following each word prefix bounds the mass of $Q_{e,j}$ failures in $W$ below by
$\mu(W)/2-2\ell_{e,j} k^e\beta$,
also true for empty $W$. On $L\setminus W$ the cost of a missed selection relative to $x^2$ is at least $(1-1/k)^2 x^2$, including no selection. With $u=u_{e,j}$ put
\[
 \delta_e=\min\{(1-1/k)^2x^2,\ k^{-u}/2\}>0 .
\]
By the padding $2\ell_{e,j} k^{e-u}\le2$. Hence
\[
                \int_L F\,d\mu\le \mu(L)(x^2-\delta_e)+2\beta.
\]
This is a finite uniform-in-model loss for **that** failed input, not a promised computable loss for an unspecified non-total program.

### 17.3 Matching constructions and fixed predicates

Take $K=\lceil C_0+10\rceil$ in each template. Since $|\mu(L)-(1-1/k)|\le\beta$, charging $K[B]$ gives an upper bound on the raw mean of $(1-1/k)x^2$ in the S₁ nonhalting case and in both S₂ cases. In the S₂ non-total case subtract at least $(1-1/k)\delta_e$. Use the finite trees, clocks and spare bits of §13.4, selecting $e$ uniformly across every branch at time $e$. Then S₁ realizes the geometric limiting average of precisely the two payments and its bonus if it exists. For S₂ in the total case the finitely many tests checked through any truncation depth have simultaneous perfect actions by §13.1. All those penalties vanish. The top mass tends to zero in every case. No infinite action or time-stationarity assumption is used.

Finally set the local score and target to
\[
 f_x=\frac{G-K[B]+K+1}{K+2},\qquad
 t(x)=\frac{(1-1/k)x^2+K+1}{K+2}.
\]
This proves the two lemmas. At a root the raw reward lies in $\{-1,0,2x,1\}$. For $0<x\le1/k$ the order of all possible normalized scores, including the failed-rule bit, is fixed. Use their sorted levels with endpoints zero and one adjoined. Assign to each threshold predicate “score at least this level” the weight given by the increment from the preceding level, starting from zero. These are **fixed Boolean predicates** on the local cases with nonnegative rational weights summing to one, affine in $x$. Zero increments or an impossible last level cause no problem. Neither the integer $e$ nor a denominator for $x$ is encoded in a growing number of words, actions or modes. $\square$

### 17.4 Executable direct halting interface

For clarity we give a second, **variable-size**, self-contained strict reduction with an especially simple compiler. Source programs have finitely many nonnegative counters initially zero, start at instruction zero, and use increment with jump, zero-test with jump on zero and decrement with jump otherwise, unconditional jump, halt and a nonhalting sink. Halt and sink are absorbing. These programs simulate any blank-tape machine by the two stacks and scratch counter of §13.2; finite control implements the division and multiplication loops. Conversely each step is computable. The ordinary diagonal argument of §7 therefore applies. No game, group-theoretic undecidability or approximation theorem is needed here.

**Unrestricted chart.** Use §13.2 with four children, no common letters, no $D$, no clauses and no accumulator. The two signed clock letters are the only letters commuted past a time step. Initialize the counter registers and clock at leaves and use the written program directly. Let $m$ be the number of counters, $r=m+2$ (identity, counters, clock), $K=8r+6$, $G$ the bit for the halt state, and $B$ the failed-rule set. Use the score
\[
                 f=(K+G-K[B])/(K+1).
\]
Read all state colors including the two-bit child index by the spare-letter convention. Check index equivalences for every child, the commutations, initialization, nonzero clock and next-state and register equalities at the selected parent, rejecting illegal state codes. All these are fixed Boolean tests of a literal finite word list; a word for $A(x)=B(x)$ is $B^{-1}A$.

If $j$ is the first halting time, put $z=4^{-j}$; for a nonhalt put $z=0$. The supremum of the mean of $f$ is **exactly** $(K+z)/(K+1)$. Indeed §13.3 applies with $k=4$, $3^u$ instead of $9^u$ for the radius bound, and $E_0=4r$. On each retained path at time $i$ the reward is the exact halt bit, and the sum of the discounted reference bits is $z/(1-1/4)$. Thus the mean of $G$ is at most
\[
 \mu(L)\frac{z}{1-1/4}+
     \left(8r+\frac1{1-1/4}\right)\beta
 \le z+K\beta .
\]
The finite four-ary tree of §13.4 with a clock longer than its depth and a spare bit realizes the reverse limiting bound, with no extra action factors. In particular the genuine core of this reduction reduces exact strict comparison, **not** an approximation gap: the value of $z$ alone is computable to precision $4^{-N}$ by bounded simulation.

Apply Theorem V at $D=1/4$, with strict rate cut $P_0-\alpha K/(K+1)$. This gives an unrestricted finite algorithm from counters to all entries of a rational risk table. The executable interface `counter_to_risk.py` uses a finite, evaluable fix-bit formula for this chart. `expand_score` and `expand_risk` specify the exhaustive truth table, cut and full cell expansion. These are finite enumeration rules on the unbounded-integer, unbounded-storage model, not promises that the full tables fit a particular Python runtime. Even the zero-register single jump-to-self example has 20 tested words and $q=2^{65}$: a full probe tuple cannot have that length in 64-bit CPython.

The program also produces an executable **factored** kernel without that expansion. For each cell, return a triple of exact rational coefficients for $a+b\epsilon+c\alpha$ with the same two positive rationals of §§14–16 defined once by a finite arithmetic circuit. Thus the computation need not store the digits of $(10^5q^4)^{64q}$. In addition to pairs and explicitly indexed lists there is a closed form for a useful class of probes: role $u$ has tag $u$, each base field is either zero or $u$ according to a flag, and the associated marker is the field times $2j+1$ modulo $q$ for datum $j$. Pure and Latin lists have $V=0,-1/q$ respectively. If $z_r$ denotes the raw flag, $b_\ell$ the signal flag and $r(\ell)$ its designation, the unperturbed height is $B+\sum_\ell a_\ell(z_{r(\ell)}-b_\ell)/q$. The perturbation is zero on all-pure probes, and otherwise given by the actual control polynomial evaluated at the flags and modes. In particular on an all-Latin probe with all modes zero all differences vanish and its coefficient is exactly the integer numerator of the local clock score. Computing this coefficient uses the letter and successor comparisons, not knowledge of the halting time. The two looping examples in Appendix C have $q=2^{138}$ and exercise this formula as well as the actual clock simulation. The small ranked chart below instead prints every single cell as an ordinary fraction.

**Ranked dense chart.** If every nonterminal jump points strictly forward, enumerate every binary assignment to the branch instructions. Trace the candidate path using those branch choices. Mark it invalid at a false zero/positive test or if it ends at the sink. The simulation is defined even for invalid choices by never decrementing a zero. Every valid assignment ending in halt follows the genuine path and a halting path has such an extension. There are no repetitions because of the guard. For each assignment output the six rotations of $(0,2+2d,4,4,4,4)/4$ with $d$ equal to the invalidity bit, plus six fallback columns with $d=1$. At $D=1/4$, §7.4 gives rate one if some candidate is valid, at least $1+1/8$ otherwise. Use the strict cut $17/16$. This is an exhaustive column generation rule, not a claim of hardness on acyclic programs. Together the two charts are a single total reduction to a rational **input** threshold. Both charts can be run on the ranked controls, and the unrestricted chart also tests actual loops.

In the two stored ranked examples start with an increment of counter 0. The next instruction tests a chosen counter and goes to a sink on zero, otherwise decrementing it. The following instruction halts on zero of counter 0 and otherwise decrements it and goes to the sink. Choosing counter 0 at the first test gives YES; choosing counter 1 gives NO. Each full table has six inputs, one question, thirty actions. These controls are deliberately small enough for every cell to be inspected.

---

<a id="s18"></a>

## 18. The fixed-dimension comparison theorem

**Theorem X.** For every fixed pair of rationals $0<D<1$, $r>0$, there are fixed positive integers $m_X,m_Q,m_A$ for which **all** the exact comparison classifications of §7.1 hold on tables of precisely these dimensions. One can even require transitive inputs and zero row minima. For each of the two lower-bound reductions all entries are rational functions of one positive parameter $x=32^{-e}$ with common positive denominator, of degrees at most two, and the zero pattern is fixed. No bound on the bit lengths of the rational entries is imposed.

For the strict comparison proof only S₁ is needed. In that case the construction and proof from the elementary halting problem use **no nonlocal-game theorem**. The second-level comparisons use S₂. Estimating to an input precision and estimating to a single preassigned precision need careful separation at fixed dimensions (§18.6).

### 18.1 Weighted scores and a second, outer, mode

First, in §§14–16 allow a fixed list of $d$ predicates with score $\sum_b\lambda_b P_b(I)$, where $\lambda_b\ge0$ are rational and $\sum_b\lambda_b=1$. Use $H-\alpha\lambda_b$ as the inner passive price. Allow $0<\alpha\le1/(2C_V)$. The polynomial mismatch is still the **unweighted count** and the alphabet sizes and all other parameters in §14 are unchanged. Equations (14.2)–(14.3) use $\sum_b\lambda_b\theta_{ib}$ in place of the average of the bits; the comparison on changing a mode used only $\alpha\lambda_b\le1$. In (16.6) each weighted discrepancy is bounded by the unweighted count. Gibbs equality uses the weighted average. This proves the weighted version of (14.1). To hit arbitrarily **small** fixed cuts we need a further argument. Merely choosing a new budget in (16.8) need not work.

Use the weighted **core** of §14.2, without the one-question component of §16.4. Keep $X$ for the main letter of size $M_0=q^{3+l}T$, $Y$ for all inner buffers, $m$ for the full core size. Put
\[
 C_s=lk-\log Z_s,\quad C=B+C_s,\quad C_Y=P_0-C,\quad
 P_c=P_0-\alpha t ,
\]
where $t\in[0,1]$ is the rational target for the score. Here $0<C_s<B$ and $0<C<2B$. Let $J_0$ be the core price bound. Choose integers $s_0,h$ with
\[
 H_0=s_0/8\ \ge\ \max\{4(P_0+B+J_0+r+10),160 A M^3\Omega\},\quad
 h\ge s_0,\quad
 (1-D)h\ge J_0+s_0+P_0+r+5,\quad h+s_0<2^{s_0}.
 \tag{18.1}
\]
Increase $s_0$ until its least admissible $h$ for the lower bounds passes the last test; existence follows from linear versus exponential growth. These choices use neither $t$ nor the weights nor $\alpha$. The final choice of $\alpha$ is in §18.4.

Add a cyclic buffer $U$ with positive guess cost $h+s_0$, zero fraction
\[
 p_0=(2^{-h}-2^{-h-s_0})/(1-2^{-h-s_0}),
\]
and size $N_o$ its reduced denominator. The normalized exponential mean is $2^{-h}$ and the Gibbs cost is $<1$ by (18.1). An active action uses the entire core and adds the cost of an outer guess. An outer passive action costs $h+P_c$ regardless of input. Use raw budget $h+P_c-r$, dividing by $(h+P_c-r)/D$ to specify normalized prices. The maximum is allowed by (18.1), the input is transitive, and row minima are zero. Put $M^+=mN_o$.

### 18.2 Entropy accounting for a mask chosen by the input law

For an arbitrary length-$n$ upper vector $l'$ of this table in raw units, consider any law of the words $(X,Y,U)$. Throughout, take scalar buffer types conditional on the **entire main word** $X=x$, not on a question. Let $b_o$ be the minimum expected outer guess cost and $l_o=H(U_i|X=x)-\log(N_o2^{-h})$. Write $\theta_i(x)=[b_o\le h]$ for the outer **active** bit, $\chi_{ib}(x)$ for the inner **passive** bits of (14.2), $z_i(x)=\sum_b\lambda_b\chi_{ib}(x)$, and
\[
 a=n^{-1}E\sum_i\theta_i,\quad b=n^{-1}E\sum_i\theta_i z_i,\quad
 ns=n\log M^+-H(X,Y,U)+E l'-n(h+P_c)+n\alpha(b-ta).
 \tag{18.2}
\]
The letter $b$ without a subscript in (18.2) denotes a weighted count, not a block size. We will prove
\[
 s\ge0,\qquad b\le a v_{\le n}+C_X s,\qquad v_{\le n}=\max_{1\le j\le n}v_j,
 \tag{18.3}
\]
where $C_X$ is independent of $\alpha,t,\lambda_b,n$. A mixture of two good strategies does not on its own imply a converse against mixtures chosen differently for each question.

For each coordinate and conditional type write $d_Y$ for the sum of $H(Y_{ij}|X=x)-\log|\mathcal Y_j|$ over scalar inner buffers (including tuning). It is nonpositive. Write $J=(1-\theta)(h-l_o)/4$. For a main posterior at the coordinate and a fixed question $Q$ let $g^\chi$ denote its main Bayes price at the indicated inner modes. The common conditional lower bound is
\[
 \mathcal L=l_o+d_Y+P_c+J+(1-\theta)(-d_Y)
           +\theta\big(g^\chi-C+\alpha(t-z_i)\big).
\]
The active branch pays at least $\mathcal L+(1-\theta)H_0$, the passive branch at least $\mathcal L+\theta H_0$, in the following sense. One may fix the main modes before averaging and let buffer guesses know $x$; the main Bayes price is evaluated on the unsplit main marginal. Indeed:

* If $\theta=1$, the active lower bound follows from $b_o\ge l_o$ and the §14.2 comparison against all inner modes, since $P_c-C+\alpha(t-z_i)=C_Y-\alpha z_i$. For the passive lower bound, separating the optimal outer zero set as in §6.2 gives $h-l_o\ge(1-b_o/(h+s_0))h-1\ge s_0/2-1$, enough for $2B+1+H_0$.
* If $\theta=0$, the passive bound uses $l_o+J\le h$. For the active one the outer guess alone suffices: $b_o-l_o\ge b_o(1-h/(h+s_0))-1\ge s_0/2-1$ and $b_o-l_o\ge h-l_o$. Averaging these two estimates pays $P_c+J+H_0$ by (18.1).

Lift each posterior $\nu$ of any ensemble of barycenter the law of $X$ by the actual conditional buffer kernel. At each position take any question, possibly chosen for that posterior. Minimize over the two outer branches **after** averaging the conditional bounds. Put $\bar\theta_i=E_\nu\theta_i(X)$ and let $\Gamma$ be the sum of the following nonnegative quantities:

1. the sum of scalar conditional buffer entropies given $X$, minus $H(Y,U|X)$;
2. $E\sum_i[J_i+(1-\theta_i)(-d_{Y,i})]$.

By (1.3) and (18.2) the result is
\[
 E_{\nu}\sum_i\left\{E_{x\sim\nu}\theta_i(x)(g_i^{\chi_i(x)}-C)
             +H_0\min(\bar\theta_i,1-\bar\theta_i)\right\}+\Gamma
       \le H(X)-n\log M_0+ns.
 \tag{18.4}
\]
In particular no approximation to the conditional weighted count was made in deriving this inequality.

Use the pair construction of §6.3. Let $S_i(R)$ be a conditional majority of $\theta_i(X)$ given the raw word. Couple signal and tag histories at $S_i=1$ as there, independently at the other sites. Each pair price is mode independent; at a position with no applicable pair use just nonnegativity of the price. The conditional correlation bound $3/4$ for histories gives a bit disagreement probability $p_i^{\rm diff}$ at least one quarter of the minority mass. Replacing the bit by $S_i$ in the price lower bound costs at most $8B p_i^{\rm diff}$, while the penalty contributes $H_0 p_i^{\rm diff}/2$. Sum the same slacks as in (6.2), with three raw columns:
\[
 ns\ge\Gamma+3nk-H(R)+\sum_{\rm active} E L_{\rm step}
   +\sum_{\rm inactive}E(\log|\text{alphabet}|-H(p))
   +\sum_i E p_i^{\rm diff}.
 \tag{18.5}
\]
As there, activity in these two scalar-step sums is determined by $S_i(R)$. The identity for the active signal and tag terms is $\log T-B+\log Z_s+C=\log T+lk$. In particular $s\ge0$ and $E\sum|\theta_i-S_i|\le4ns$.

### 18.3 Why a thin or random active set cannot defeat the linear estimate

Let $S\subseteq[n]$ be the deterministic set of positions where $S_i(R)$ is one with probability at least $1/2$, and put
\[
 p=\sum_i E|\theta_i-1_{i\in S}|.
\]
It is crucial **not** to round the mask in advance assuming $p$ small. Using Lemma D on all raw slots will charge this error in the same inequalities that recover the action.

Freeze centers on $S$ as in §14.3 where $S_i(R)=1$, assigning arbitrary deterministic centers otherwise. With correlation $3/4$ the count of changes from the conditional history modes on active histories is at most $4ns$ by the modal argument of §4.3. On $S$ the expected count of positions where $S_i(R)=0$ is at most $p+4ns$. At such histories charge every signal and tag condition as potentially bad. Thus the §14.3 raw estimate is unchanged; for the signals and tags on $S$ the total one-role violation bound is at most
\[
 (6+4/\omega^2+4q^2)ns+(l+1)(p+4ns).
\]
Here the ordinary divergence and exceptional step bounds follow from (18.5); the first term uses at most one $ns$ each for exceptional signal and tag steps and $4ns$ for changing modes. Use all $3n$ raw slots in the probe experiment of §14.4. Only signals and tags on $S$ require its special coupling, using independence on the rest. The expected discarded positions on $S$, and the number of exceptional raw slots anywhere in expectation, are each bounded by $2\Omega(ns+p)$.

In (18.4) replace $\theta_i$ by $1_{i\in S}$ in the price term at cost at most $2Bp$ in expectation; **do not replace** $\chi_i$. Use the Gibbs estimate
\[
 H(X)\le n\log M_0-|S|C_s+\sum_{i\in S,\ell}a_\ell
                            \Pr(A_{\ell i}\ne C_{\ell i}(R))
\]
by applying it only on $S$. This gives (14.6) restricted to $S$, with the role average using $\chi_i$, and with the additional nonnegative term
$(q/A)H_0 E_\nu\sum_i\min(\bar\theta_i,1-\bar\theta_i)$
on the left. The right side may use $M^{1/2}2\Omega(ns+p)$: the same charges in §14.4 plus $2qBp/A$ fit this allowance.

On the all-Latin request, in any two roles the raw histories have absolute correlation at most $1/2$ by §15.1. If $S_i$ has probability $x$ of being one then disagreement of the two $S_i$ bits has probability at least $x(1-x)\ge\min(x,1-x)/2$. Summing and reverting to the actual two $\theta_i$ bits loses at most $8ns$ after the first estimate, and $\sum \min(x,1-x)\ge p-4ns$ with each $x$ taken at its own position. A disagreement contributes at least $1/q$ to the minority fraction among all roles. Thus the extra term is at least
\[
                    (H_0/A)(p/2-10ns).
\]
For all other masks simply discard the penalty. This is the step preventing a fixed loss per changed position from overwhelming the estimate on rare masks.

### 18.4 Absorption and localization

Run §§16.1–16.3 on the rows at positions in $S$, allowing initially **all** $3n$ raw read slots. Target loads outside $S$ are zero. The load repair of §5.2 still holds: a weight outside $S$ has target zero and is charged just like a wrong column, and each layer now has $|S|$ rows. The result is a permutation of $S$ for each field. The three deficit-only requests inspect all slots; the cross matrices and datum tests after repair live just on $S$. Every prescribed mask there extends to the full slot set. These changes do not alter Lemma D, its exceptional-slot accounting or (16.2). All counts $E_*,m_*,D_*,P,Z_*$ are now on these rows, with $D_*$ computed using $\chi_i$.

Use
\[
 W'=2\Omega(ns+p)+10H_0ns/A,\quad
 H^+=E_*+\eta(m_*+D_*)+P+\eta Z_*+\frac{H_0p}{2Ac}.
\]
The three inequalities (16.4) hold with $W'$ in place of $W_*$ and the **additional** term $H_0p/(2A)$ on the first left side. Indeed all estimates of (16.3) charge exceptional or discarded positions at most as before, and the only price change is the role-dependent mismatch bit already allowed there. The extra $10H_0ns/A$ accommodates the negative part of the all-Latin penalty estimate. Hence the substitution after (16.5), with the new term carried on the left, gives
\[
 H^+\le (10 M^3/c)(W'+3\eta H^+),\qquad
 H^+\le(20 M^3/c)W'.
\]
The coefficient of $p$ on the last right side is $40M^3\Omega/c$, at most half its coefficient in $H^+$ by (18.1). Therefore
\[
 p\le H^+\le K'ns,\quad K'=(40M^3/c)(2\Omega+10H_0/A),\qquad
 W'\le K''ns,\quad K''=2\Omega(1+K')+10H_0/A .
\]
These inequalities also hold if $S$ is empty: all the field counts are then zero, and the penalty comparison alone gives the first inequality of (16.4) with the extra left term.

For nonempty $S$ the extraction proving (16.6) now bounds the sum of the expected weighted inner bits on $S$ by $|S|v_{|S|}+(10+4L)M(W'+H^+)/\eta$. For empty $S$ use just zero. Replacing $1_{i\in S}$ by $\theta_i$ costs at most $p$ and $||S|-na|\le p$. This proves (18.3) with
\[
 C_X=(10+4L)M(K'+K'')/\eta+2K'.
\]
Set $\alpha=1/(2\max(C_X,C_V))$, independent of $x$. The promised estimate follows from (18.2):
\[
 \log M^+-H(X,Y,U)/n+E l'/n
       \ \ge\ h+P_c+\alpha a(t-v_{\le n})+s/2 .
 \tag{18.6}
\]
Importantly, this lower bound used the **density** $a$, not a presumed positive minimum size of the recovered action.

### 18.5 Strict and weak comparisons

Put $D_{\rm ent}=\log M^+-H(X,Y,U)/n$. A second estimate is
\[
 D_{\rm ent}\le d_1 a+d_2s,\qquad
 d_1=\log M^+,\quad d_2=5+4d_1 .
\]
Indeed by (18.5) the entropy deficit of the main letters is at most $ns+\log M_0(na+4ns)$: use the raw and inactive deficits and charge the full main alphabet on active positions of $S_i(R)$. For the buffer deficit given $X$ use at most $4\Gamma+na\log(M^+/M_0)$, as $\Gamma$ covers conditional total correlation, inner deficits on $\theta=0$ and one quarter of the corresponding outer deficits.

Apply both estimates to each output vertex of any information channel of §8.2, taking the conditional input law given that output, with **uniform** overall input. Average; the mean $D_{\rm ent}$ is the information per letter. Denote averaged $a,s$ by $a',s'$. At raw budget $h+P_c-r$, (18.6) gives, whenever $v_{\le n}\le t$,
\[
 d_1 a'+d_2 s'\ \ge\ I/n\ \ge\
      r+\alpha(t-v_{\le n})a'+s'/2 .
\]
In particular $R_n/n\ge r$ there. If $v<t$, the lower bound on $R_n/n$ is at least
\[
 r+r\min\{\alpha(t-v)/d_1,\ 1/(2d_2)\}>r
\]
at **all** lengths. This proves strictness also for $R_J$. Using the averaged terms is legitimate since the target $v_{\le n}$ is independent of the channel output. No prior minimax swap or loss of a factor on thin active sets is needed.

For the reverse direction take a size-$n$ action of score $v_n$. The active construction of §16.4 through (16.8), with weighted scores and the additional outer tilt, has mean raw cost $d_A\le J_0+1$ and information per letter at most $h+P_0-\alpha v_n-d_A$ under **any** input. This uses the same translated channel on the full word. With probability
$r/(h+P_c-d_A)\in(0,1)$ use this channel, otherwise the outer passive action, disclosing the independent coin in the information channel. The expected raw cost is exactly the budget for the specified upper bounds. By vertex decomposition and data processing,
\[
 \frac{R_n}{n}\le r\left(1+\frac{\alpha(t-v_n)}{h+P_c-d_A}\right).
\]
One model with $v_n>t$ suffices for strict improvement. If $v=t$ take a sequence of model scores approaching $t$ and use (8.2); the denominator is bounded away from zero. We have proved
\[
 \boxed{\qquad \operatorname{sign}(R_J-r)=\operatorname{sign}(t-v).\qquad}
 \tag{18.7}
\]
This is a sign identity, not a claim of a uniform positive separation.

S₁ proves the strict c.e. hardness and S₂ proves the weak and equality second-level hardness as in §7.1. Their complements give the other languages. Each template has fixed sizes because all choices up to the prices depend just on its finite lists and $D,r$. The normalizer is affine in the quadratic $t(x)$; other than the passive price only the inner bit prices change in raw units, affinely in $x$. Every positive price stays positive. To use the same dimensions for both templates take common multiples of corresponding sizes and repeat input letters uniformly, questions uniformly and action columns uniformly. Projection and a section show the rates unchanged in both directions by (1.2) or by simulating the code with representatives; arbitrary permutations among identical input copies preserve transitivity. The strict lower bound alone uses only its own template. This proves Theorem X. $\square$

### 18.6 Exact decisions versus fixed precision

With a fixed input-size bound $m$ and fixed $D>0$, **for each fixed positive accuracy** there exists an ordinary algorithm obtaining it, even allowing arbitrary finite numbers of questions and answers. This is a nonuniform existence statement about the pair of constants, not an effective way to generate the algorithms. Indeed prices within $\delta$ in sup norm after excess normalization change either rate ($R_J$ or $R_C=R_L$) by at most $\delta\log(m)/(D+\delta)$: a $D$-code is a $(D+\delta)$-code in the other table, and adjoining exact letters in relative proportion $\delta/D$ suffices (round up). Apply in both directions. Round excess prices down on a fixed sufficiently fine rational grid, eliminate duplicate action vectors per question, then duplicate questions with the same sets of vectors. The remaining possibilities are finite: vectors are grid points in dimension at most $m$ and questions are subsets of those points. The actual values on that finite list admit a finite table of rational approximations within half the target accuracy, hence those constants can be hard-coded. This proves the assertion, and implies decidability of a **fixed positive margin** comparison on this bounded-input family, even with rational threshold supplied.

In contrast, one precision algorithm taking the accuracy as input would compute each individual real, contradicting §16 for a sufficiently large fixed input bound. Theorem X also rules out exact comparison in general at fixed dimensions despite the qualitative finite grids. Bounding *both* dimensions and rational encoding length would leave a finite domain and is a different constraint. The fixed-error impossibility of §7.2 and the bandwidth boundary of §12 concern growing input sizes. Neither this argument nor Theorem X settles a simultaneous fixed-threshold, fixed-positive-margin promise over unbounded alphabets in its full nontrivial range.

### 18.7 A self-contained fixed-dimension test for advantage over finite visibility

One can also strengthen Theorem N. Fix $0<D<1$, $r>0$ rational and a positive integer $N_0$. With **fixed dimensions** there is a family with $R_b/b=r$ for every $1\le b\le N_0$ and
\[
 R_J=r\quad\text{on nonhalting},\qquad R_J<r\quad\text{on halting}.
\]
This proof needs **no** S. Use the template S₁, multiplying every Boolean predicate by the condition that none of $u,u^2,\ldots,u^{N_0}$ fixes this point for a new permutation letter $u$. All scores are nonnegative. The added condition preserves the supremum by taking a product with a cycle of length $N_0+1$, but every model of size at most $N_0$ scores zero.

Use the table of §§18.1–4 in raw units with passive price $P=h+P_c$, **before** normalization. For $v_{\le n}\le t$ inequality (18.6) for the law proportional to $2^{-l'}$ gives
$E_{\rm unif}2^{-l'}\le2^{-nP}$.
Add the one-question component from §16.4 with constant action of cost $j$ and incorrect-guess cost $j+1$ on $2^{j+1}-1$ symbols. Take the integer $j$ so large that
\[
 (j-1)/2\ge r,\qquad
 D(J_0+h+s_0+j+1)\le h+P_0-1+j-r .
\]
This choice is independent of the machine index and covers all old prices by (18.1). Use raw budget $P+j-r$ and divide prices by $(P+j-r)/D$. The projected-strategy argument of §10.3 gives $R_n/n\ge r$ whenever $v_{\le n}\le t$. Conversely on **every** length use the passive action and supply the extra cost $j-r$ by the mixture of §16.4 at information at most $r$. This proves all the asserted equalities.

If some size-$n$ action has $v_n>t$, the active strategy in §18.5 has mean bound $d_A\le J_0+1$ and information per letter at most $g-\alpha(v_n-t)$ where $g=P-d_A>0$. Use it on fraction $f=\min(1/2,r/(2g))$ by an independent coin, with the old passive action otherwise. Use the new component at price $j-r+fg\in[j-r,j]$, information per letter at most $r-fg$. Combine the channels as in §16.4. The total rate bound is $r-f\alpha(v_n-t)<r$, which proves the assertion. Again the coin belongs to the information formula, not the operational encoder. This establishes the c.e. lower bounds of §10 even in a fixed shape. The effective input-dependent margin of (10.1) from S is an additional property of the earlier construction, not of this one.

### 18.8 Effective margins on a fixed parameter family

One can keep both a **fixed shape** and **computable two-sided margins that shrink**. This stronger strict reduction uses S. It makes precise why a promise of mere inequality, even with some certified separation, does not reproduce the positive fixed-precision statement of §18.6.

Use the S₂ selector but compute just one test after selection $t$: the test $Q_t$ from §13.1 for halting on blank tape. Pay $1/4-[Q_t\text{ fails}]$ once at the padded time $u_t>2t$, with $u_t\ge t+1+\ell_t$, and then idle. Times are computable from the selected index by generating tests, not perfect actions. Use the same penalty rule as §17.3, with $K$ chosen for this program. The levels $-1,-3/4,0,2x,1/4$ have fixed order. At $x=k^{-e}$ put
\[
 t_*= \frac{K+1+(1-1/k)x^2}{K+2},\qquad
 \delta_e=\frac{(1-1/k) k^{-u_e}}{4(K+2)} .
\]
We have
\[
 \begin{array}{ll}
 v=t_*+\delta_e&\text{on halting},\\
 t_*-3\delta_e\le v\le t_*-\delta_e&\text{on nonhalting}.
 \end{array}
\]
Indeed a wrong $y=k^{-t}$ gives at most $x^2-(x-y)^2+y^2/(4k)<x^2-x^2/(4k)$ before normalization, since $|x-y|\ge(1-1/k)\max(x,y)$. No selection is also strictly worse. For selection $e$ the test reward is at most $1/4$; in the nonhalting case its integral on the selecting leaves is at most minus one quarter of their mass plus $2\ell_e k^e\beta$ by completing the internal permutations as in §17.2. Discounting costs at most $2\beta$ extra. Equation (17.1), the leaf count and the stated penalty absorb both errors. Selecting $e$ uniformly on the truncated witnesses gives the lower bounds by using the perfect model when one exists, and just the minimum reward otherwise.

Apply Theorem X at $t=t_*$, and choose a computable integer $L\ge d_1=\log M^+$. The rational number
\[
 g_e=\tfrac r2\min\left\{\frac{\alpha\delta_e}{h+P_0},
                         \frac{\alpha\delta_e}{L},
                         \frac1{2(5+4L)}\right\}>0
\]
is a valid strict promised margin: $R_J<r-g_e$ or $R_J>r+g_e$, respectively. For halting use the upper bound of §18.5 as $v_n\to v$ along a subsequence, with denominator at most $h+P_0$. For nonhalting use its strict lower bound. Both outputs even satisfy $|R_J-r|\le3\alpha\delta_e$: (18.6) gives the lower estimate using $a\le1$, and the upper estimate uses $h+P_c-d_A>r$. Thus these instances may be restricted to any prescribed open neighborhood of $r$ by using sufficiently large padded program indices (or computing the finitely many excluded answers as fixed constants). They retain the single rational parameter and degree-two bounds of X.

Consequently comparison with a **supplied** positive margin is undecidable even at fixed dimensions and fixed $r,D$. The same holds for an arbitrary prescribed total computable positive rational margin $\epsilon(b)$ tending to zero with the encoded bit length $b$ of the table, if a redundant column is allowed. Add a single constant column $1-2^{-j}$, increasing $j$ until its price exceeds all old ones and $\epsilon(b)<g_e$. This works because the normalization in (18.1) has strict slack and ordinary reduced rational encoding makes $b$ unbounded. The column is dominated, so all the rates are unchanged. This padding argument is not a claim about the intrinsic bit complexity of a minimal representation or about a positive **constant** margin.

---

<a id="s19"></a>

## 19. Exact binary losses by splitting the tag law

The approximate transfer in §7.3 does not prove exact equality. Here we prove an exact result by using an **ensemble of partitions** instead of a single rounding of a tagged posterior. The construction enlarges the alphabets; the timing model and the budget do not change.

**Theorem Y.** Given any finite rational table and rational $d_0>0$, one can make a finite binary-loss table preserving $R_b(D)$ for **every** $b\ge1$ and every rational $d_0\le D\le1$. Consequently it preserves $R_C,R_L,R_J$ there. If the original table has transitive input symmetries by question and per-question action relabelings, so does the new table. For binary losses with growing alphabets all six classifications of §7.1, fixed-absolute-error impossibility, the individual degree spectrum, and c.e.-completeness of strict improvement over a fixed visibility length follow. For the impossibility at constant absolute error, amplify **before** the lift. With binary entries, dimensions, budget and threshold all fixed only a finite domain remains. The finiteness argument fails if either numerical input varies. Indeed a single noncomputable rate supplies an undecidable rational cut by bisection. Also the interval construction in §16.6 gives after one lift a line $A-BD$ on any prescribed nondegenerate closed interior interval with noncomputable $A$ and rational $B>0$. At a rational threshold strictly between the endpoint values, deciding the strict comparison for variable rational budget would locate $(A-r)/B$ by bisection.

### 19.1 A balanced partition coupling

Write $K$ for a common denominator of the **excess** losses, $S\ge1$ for an integer. Let $t=2^{(K+1)(S+2)}$, $L=t^2$, $N=K L$. A balanced map $f:[N]\to\mathbb Z/K$ has all fibers of size $L$. Given any law $p$ on $[N]$, one can draw a uniform balanced map $f$, an independent uniform residue $j$, and a tag $u$ of law $p$ such that
\[
                 \Pr(f(u)\ne j)\le \mathrm{KL}(p\Vert U_N)/S .
 \tag{19.1}
\]
Independence is asserted between $f$ and $j$, **not** between either one and $u$.

Take the bipartite coupling problem with left atoms the tags, right atoms the pairs $(f,j)$ of the prescribed uniform law, and an allowed edge when $f(u)=j$. The least possible mass on forbidden edges equals
\[
 \max_{C\subseteq[N]}
  \left(p(C)-1+\frac{\binom{N-|C|}{L}}{\binom NL}\right).
 \tag{19.2}
\]
Indeed the fraction in the formula is the probability that the uniformly sampled fiber misses $C$. For a direct proof maximize the mass of a partial transport along allowed edges, with both margins bounded by their demands. If unmet, start at unsaturated left atoms and follow all allowed forward edges and positive-flow reverse edges. No unsaturated right atom is reached, else augment along a finite simple path. For the reached left set all its neighbors are saturated, with no flow to them from outside that set. Its excess over the neighbor mass is therefore exactly the untransported mass. Complete the residual margins arbitrarily. Every coupling has at least that discrepancy on forbidden edges by summing over the set. This uses compactness, so also applies to irrational weights.

For a positive discrepancy write $x=|C|/N$, $y=1-x$, so $0<x<1$. The displayed fraction is at most $y^L$ by sampling without replacement. Write $D_p=\mathrm{KL}(p\Vert U_N)$. Grouping into $C$ and its complement gives both $D_p\ge p(C)\log(1/x)-1$ and $D_p\ge2(p(C)-x)^2$ by §4.1.
* If $x<1/t$, then $p(C)>1-y^L\ge Lx/(1+Lx)\ge1/(K+1)$. Thus $D_p>S$ and even a unit discrepancy is covered.
* If $x\ge1/t$, then $y^{L-2}\le2^{1-t}$ since $(1-1/t)^t\le1/2$ and $L-2\ge t(t-1)$. Hence $p(C)-x>y-y^L\ge y/2$ and the discrepancy is at most $y^L\le2^{2-t}D_p\le D_p/S$.

This proves (19.1). The case $K=1$ is also immediate. Any smaller balanced size satisfying (19.1) can replace this deliberately coarse choice.

**Sharp size test.** In fact for positive integers $K,L,S$ the estimate (19.1) holds for all $p$ **if and only if**
\[
                       (N+2^S-1)^K\le 2^S N^K,\qquad N=KL. \tag{19.2a}
\]
This is sharp for this coupling, not for all conceivable lifts. Let $\beta_m$ denote the neighbor mass of a set $C$ of $m$ tags. The supremum over $p$ of $S p(C)-\mathrm{KL}(p\Vert U_N)$ is $\log(1+(2^S-1)m/N)$, by subtracting the divergence to the law proportional to $2^{S1_C}$. Thus by (19.2) this logarithm must be at most $S\beta_m$ for each $m$. At $m=1$, $\beta_1=1/K$ gives (19.2a). This also suffices. Exclude the trivial case $K=1$ and the automatic inequalities for $N-m<L$. With $y=1-m/N$, $c=1-2^{-S}$ the condition is
\[
 \prod_{j=0}^{L-1}\frac{Ny-j}{N-j}\le \frac{-\ln(1-cy)}{S\ln2}.
\]
As a function of $u=\ln y$ on $Ne^u>L-1,\ u\le0$, the logarithm of the left side is concave: each numerator contributes second derivative $-jNe^u/(Ne^u-j)^2$. The logarithm of the right side is convex: with $v=ce^u$, $w=-\ln(1-v)$ its second derivative is $v(w-v)/((1-v)^2 w^2)\ge0$. Their difference (right minus left) is convex and zero at zero. Nonnegativity at $\ln(1-1/N)$ implies it everywhere further left by the secant inequality. This proves the test. One may always use $L=2^S$, since $K\ln(1+(1-2^{-S})/K)\le1-2^{-S}\le S\ln2$.

### 19.2 An upper vector can be pulled back exactly at finite slopes

Write the old normalized prices as $k_{xqa}/K$. The new input is $(x,u)$ with tag $u\in[N]$, a question is $(q,f)$ with a balanced map as above, and an action is $(a,z)$ with shift $z\in\mathbb Z/K$. Use binary price
\[
             [(f(u)+z)\bmod K< k_{xqa}].
\]
This time the map does not even need to depend on $x$. The row minima remain zero. Uniform shifting simulates every old action exactly and ignores the tag. Therefore every base upper vector lifts unchanged to the new alphabet. Symmetries also lift, with arbitrary tag permutations relabeling the maps.

Let $l'(x,u)$ be an upper vector for $b$ new letters, now using $x,u$ for **words**. Fix $0<s\le S$. We claim the vector
\[
         l_s(x)=-s^{-1}\log E_{u\sim U_N^{\,b}}2^{-s l'(x,u)}
 \tag{19.3}
\]
is an old upper vector. Take the kernel $p_x(u)$ proportional, for each $x$, to $2^{-s l'(x,u)}$. By Gibbs equality
\[
        l_s(x)=E_{p_x} l'(x,u)+s^{-1}\mathrm{KL}(p_x\Vert U_N^{\,b}).
\]
It suffices by (1.3) to test any old posterior $\nu$ on $x$. For each coordinate choose an old question $q_i$ attaining $g(\nu_i)$. Generate the following law:

1. Draw $x$ from $\nu$. At step $i$ use the actual conditional distribution of $u_i$ in $p_x$ given $u^{i-1}$, with the **entire** word $x$ fixed. Couple it by (19.1) to $(f_i,j_i)$. Use fresh draws with the conditional kernel chosen for that history.
2. Consequently given $x$ the tags have exactly law $p_x$. Also the whole list $(f_i,j_i)_{i=1}^b$ has the independent uniform product law given $x$, since this is its prescribed stepwise marginal for every history. In particular **given all the maps** the old posterior is still $\nu$, and each $j_i$ is uniform independent of $x$. The expected number of misses, averaged over all maps, is at most $E_\nu\mathrm{KL}(p_x\Vert U_N^{\,b})/S$ by the chain rule. No conditioning on absence of misses is used.

For each list of maps use the distorted posterior on tagged words conditioned on just that list, with question string $(q_i,f_i)_i$. Replacing $f_i(u_i)$ in the binary price by $j_i$ changes its expectation by at most the conditional miss probability **for every action**, regardless of how the action uses the list. After replacement its expectation is exactly the old expected price of $a$, by the independence just proved. Thus the conditional Bayes minimum is at least $g(\nu_i)$ minus that miss probability. Apply (1.3) to $l'$ for every conditional posterior and average. The result is
\[
             \sum_i g(\nu_i)
       \le E_\nu E_{p_x}l'+S^{-1}E_\nu\mathrm{KL}(p_x\Vert U_N^{\,b})
       \le E_\nu l_s .
\]
This proves the claim. Revealing the entire map list in this argument is essential: it permits the joint decoder to see **future** questions, without giving it the auxiliary residues or the original inputs.

For any old minimizing prior in $V_b(s)$ use that prior times independent uniform tags. Equation (19.3) bounds every new moment by the old optimum, so $V'_b(s)\le V_b(s)$. The reverse follows by pushing any new prior to the old one and using lifted old vectors. We have equality on $0\le s\le S$ including the trivial zero slope. At **all** slopes the lifting gives $V'_b(s)\ge V_b(s)$, hence $C'_b(s)\le C_b(s)$. Choose $S\ge (\log |X|)/d_0$ by an integer bit-length bound. The old optimum lies in the equality interval by (8.1); a possibly larger new slope range cannot help. Thus $R'_b(D)=R_b(D)$ throughout the claimed budget interval. This proves Theorem Y via (8.2). No analogous equality of finite label counts has been assumed. $\square$

Two cautions illustrate what is, and is not, preserved.

* In (19.3) it does not suffice to take just **one unsplit posterior** and claim $g'\ge g-\mathrm{KL}/S$. Consider two old inputs, one question charging $1/2$ just on the chosen endpoint, with uniform old law and conditional tag law $(35,31,31,31)/128$ on each input. Here $K=2,N=4,S=3$ passes (19.2a). All balanced cuts give masses $62/128,66/128$, so $g'=31/128$, versus $g=32/128$. Yet $\mathrm{KL}/3<1/128$ by $35^{35}31^{93}<2^3 32^{128}$. This law can even arise as a conditional tilt: $l'(x,u)=1/4+\log(p_0/p_u)/3$ for these tag probabilities dominates the uniform mixed strategy and is in the box.
* The **positive** lower cutoff matters. On that same old two-input table the zero-loss rate is one. In any finite shift lift all $N$ tags at input zero together with a single tag at input one have a common zero strategy: charge input one with a shift missing that tag. The transitive cover then gives rate at most $\log(2N/(N+1))<1$. By (9.1) the old rate tends to one as $D$ decreases to zero. No such fixed finite choice works at all arbitrarily small positive budgets.

### 19.3 A fully expanded finite example

For $K=2,N=8,L=4$ one can take $S=4$ in (19.1). For set sizes 1 through 4 the neighbor masses in (19.2) are $1/2,11/14,13/14,69/70$; each exceeds $|C|/8$ by at least $3/8$. Larger sets have all neighbors. If the positive discrepancy is $z$, the binary divergence estimate with its actual second derivative gives
\[
 D_p\ge(2/\ln 2)(z+3/8)^2\ge (3/\ln 2)z > 4z,
\]
using $\ln2<7/10$. Consider three letters and one pair question per unordered pair. Give both endpoints price one on $01,12$, and price $1/2$ on $02$, with the two alternative actions as in §11.4. Then $D=2/5$ is positive and below $d_*=1/2$. Since $3^5<2^8$, slope four suffices. The lift has 24 inputs and four actions; complementary maps are equivalent by a shift, so just $\binom84/2=35$ maps per pair are needed. The proof can still sample all 70 and translate the action on a removed question. The resulting $24\times105\times4$ binary table is supplied in full. The proof identifies its whole information sequence with the three-letter one; no unknown limiting value is used as certificate.

### 19.4 A sharp action boundary for universal additivity with binary loss

With one or two actions binary losses always give $R_J=R_C$ by §9.1 (one action has zero excess). **Three actions already suffice for strict inequality.** We give a finite construction, not an assertion of undecidability at three actions.

We need a **transitive** graph isomorphic to its complement and having small independent sets. Use the additive space $G=\mathbb F_5^{64}$, $n=5^{64}$, so $2^{148}<n<2^{149}$. Independently for each one-dimensional subspace choose one of its two antipodal pairs of nonzero elements uniformly, and join vertices whose difference is chosen. Translations preserve the graph, and multiplication by two interchanges edges and nonedges.

With positive probability the independence number is less than $2^{26}$. Indeed any set of at least that size contains $r=310$ points with all unordered pair differences in distinct one-dimensional subspaces. Select greedily. After $j<r$ choices exclude those points, the translates through each of them of all previous difference directions (four nonzero multiples each), and every affine line through two chosen points. The last exclusion prevents two new differences being parallel to each other. At most $j+(4j+5)\binom j2<2^{26}$ points are excluded. Each such $r$-tuple is independent with probability $2^{-\binom r2}$, and $n^r<2^{149r}<2^{\binom r2}$. The union bound proves existence. Use the first successful choice in lexicographic order; this is a finite recipe, not an efficient search. Consequently the fractional chromatic number $t$ is greater than $2^{122}$ by uniform vertex weights.

Take $b=114,C=3b,H=8b,L=4b,T=2^C+1$, and mark each vertex with $T$ copies. Use pair questions on each pair of distinct inputs:
* For adjacent groups use one question of prices $(H,H)$.
* For nonadjacent groups and for distinct marks within one group use questions of prices $(H,L)$ in both orientations.

Each of two actions charges just its own endpoint. Normalize by $H$, with budget $D=C/H=3/8$. Two positions require at most $n$ labels: send $i_2-2i_1$ in $G$, ignoring the marks. For any posterior in one fiber, corresponding group masses agree and adjacency flips. Write the sorted masses as $p_1\ge p_2\ge p_3\ge\cdots$. A high-high pair costs at most $Hp_2$. If both coordinate maximizers are high-high, the two group pairs are different, so the sum is bounded by $H(p_2+p_3)\le2H/3<2C$. An asymmetric cross-group question costs at most $\min(Hp_2,Lp_1)$, in particular at most $HL/(H+L)=8b/3<C$. Together with a high-high pair it costs at most $Hp_2+Lp_1\le (H+L)/2=2C$. A within-group question costs at most $(8b/3)p_1$ and the same joint bound follows. Thus $R_J\le(\log n)/2<149/2$ by (1.2).

For the causal lower bound apply the argument of §11.4 with these constants. To spell out the dependence, put $u_i$ equal to the least loss on a mark of group $i$ in a one-letter upper vector, $a_i=(u_i-C)_+$ and $m_*=8b/3$. An edge forces $a_i+a_j\ge2b$. If $u_i=m_*-y<m_*$ then every other mark has loss at least $m_*+2y$ by charging the minimizer $L$. Hence at raw slope one the within-group average of $2^{C-l}$ is at most $2^{b/3}2^{-a_i}$ by $2^y+(T-1)2^{-y}\le T$ for $0\le y\le C$. For $u_i\ge m_*$ the same bound is immediate. By (9.3) on the group graph with uniform weights, the mean of $2^{-a_i}$ is at most $2^{-b}$ because $t-1>2^b$. Consequently $R_C\ge b-b/3=76>149/2$.

The normalized prices are just $0,1/2,1$. Lift them by Theorem Y. A price-one support needs **only one** copy of its action; all shifts are identical there and elsewhere on that column. A price-$1/2$ support needs two shifts. No question has two low endpoints. Thus each question has at most three distinct actions, and may be padded to three by duplication. To duplicate equivariantly on a high-high question, orient the group difference by a fixed representative of its antipodal pair and duplicate the first endpoint action. The rule is invariant under translations. The lifted binary table retains the strict separation and transitivity. Together with Theorem G this is a sharp **number-of-actions** boundary for universal additivity in the binary class. The proof does not say three actions suffice for any of the undecidability reductions.

### 19.5 A direct $100\times30\times3$ binary witness with an exact causal value

There is a much smaller proof of the **action count** assertion independent of the lift. The two examples serve different purposes: §19.4 also restricts the old, pre-lift endpoint prices. Here every question has three distinct columns. Put $D=1/3$ and $X=(\mathbb Z/5)\times(\mathbb Z/20)$ with letters $(i,u)$, and take answers modulo three. For each edge $i,i+1$ there are six questions:

* $E_i$ charges one on group $i$, on group $i+1$, or on their union, respectively for actions $0,1,2$.
* For $r=0,2,4,6,8$ a mark question charges one only for answer $f(u-r)$ on group $i$ or $f(u-r-1)$ on group $i+1$. Here $f=0$ on $0,10$, $f=-1$ on $1,\ldots,9$ and $f=1$ on $11,\ldots,19$. All unspecified charges are zero.

The table is transitive. Translate groups, or translate marks by two with the same shift of $r$ and a sign change of the answer when reducing modulo ten. Reflection $(i,u)\mapsto(-i,1-u)$ takes edge $i$ to $-i-1$, interchanges the two endpoint columns and takes the mark center to $-r$ with answer negation (one more negation if reducing by ten). This uses $f(u+10)=f(-u)=-f(u)$. Reflection interchanges mark parities. Each group sees cuts centered at all residues modulo ten, outgoing even and incoming odd. Any three distinct marks are separated by one cut: for an antipodal pair center at the third, otherwise center at a mark whose two incident cyclic gaps are both below ten. Such a mark exists because at most one of the three gaps can exceed ten.

Write $z=2^{s/3}$ and $S_b(z)=z^b V_b(s)$, so (8.1) maximizes $-(\log S_b)/b$ per symbol. By symmetry the uniform prior minimizes the game. We first compute the one-letter answer. Two attainable upper vectors give lower bounds
\[
 S_1(z)\ge \max(A(z),B(z)),\qquad
 A(z)=(2+3/z)/5,\qquad B(z)=(4z+96/z^2)/100.
\]
Use losses $1/3$ on two nonadjacent groups and $2/3$ elsewhere, mixing edge actions according to the caps and using uniform mark answers. Alternatively protect two marks in each of these two groups for zero, paying at most one elsewhere: every question meets at most one chosen group and a mark answer can avoid two charges. Since $100z^2(B-A)=(z-1)(4z^2-36z-96)$, the lower envelope bound on $S_1$ is minimized at $z_*=(9+\sqrt{177})/2\in(111/10,45/4)$, where $A=B$. Indeed $A$ decreases and $B$ increases from $111/10$ onward.

Here is the matching upper bound at $z=z_*$. Let $u_i$ be the least entry of a clipped upper vector in group $i$. The edge questions force $u_i+u_{i+1}\ge1$, and in each group the three smallest entries sum to at least one by separation. For minimum $v$ the sum in the group of $z^{1-3l}$ is at most $20z^{1-3v}$ if $v\ge1/3$, and otherwise at most
\[
 \max\{2z^{1-3v}+18z^{-2+6v},\ z^{1-3v}+19z^{-1/2+3v/2}\}.
\]
In fact, for second smallest entry $w$, the others are at least $\max(w,1-v-w)$. The resulting bound is convex on $v\le w\le(1-v)/2$ and decreases thereafter. Hence the displayed endpoint bound. It is convex on each side of the breakpoint in $v$.

Split the boxed five-cycle polytope at the five planes $u_i=1/3$. At any vertex of any piece either all entries are halves, or all are from $0,1/3,2/3,1$: along tight edges propagate complements of coordinate bounds. A component without such a bound permits two opposite alternating perturbations unless it is the whole odd cycle. Convexity reduces the maximum to these vertices. All halves give $1/\sqrt z<2/5$. For the four indicated entries the upper sums in order are
\[
                2z+18/z^2,\quad20,\quad20/z,\quad20/z^2 .
\]
At zero the first option wins by $(z^{3/2}-1)(z^{3/2}-18)>0$, and the sums are decreasing since $2z>20$. The groups with minimum $0$ or $1/3$ form an independent set that can be extended to two by lowering more nonadjacent entries to $1/3$. For a bound on the sum put the remaining entries at their least allowed values, one next to a zero and $2/3$ otherwise. Equal cheap entries give $A$ or $B$ after averaging. One of each gives $C=(2z+20+20/z+58/z^2)/100$, with $100(A+B-2C)=20/z-20/z^2>0$. This proves $S_1(z_*)=A(z_*)$; no sufficiency assumption about the triple constraints was used.

Finally average the five exponential-game columns of §8.2 uniformly (equivalently, average the exponentials **after** evaluating each joint strategy's losses, as in §9.1, rather than averaging raw losses before exponentiating), each favoring one fiber $i_2=2i_1+k$. Pull back both pairs of groups to the first coordinate on the fiber. They intersect in at most one group because an edge pulls back to a nonedge for the second pair. Use uniform answers on mark questions. For an edge question put probability $1/3$ on the endpoint action charging the common group if present, $2/3$ on the other; in the disjoint case choose either ordering. The total expected charge is at most $2/3$ on the fiber and at most $4/3$ everywhere. Every word lies on one favored fiber, hence
\[
             S_2(z)\ge \max\{(1+4/z^2)/5,\ B(z)^2\}.
\]
Up to $45/4$ use the decreasing first term, subsequently the increasing second. At $45/4$ the first exceeds $(84/185)^2$ by $2161/13861125$ and $B$ exceeds $84/185$ by $8819/2497500$. Since $A(z_*)<A(111/10)=84/185$,
\[
       R_J\le R_2/2<\log(185/84)<R_C=\log\frac{5z_*}{2z_*+3}.
\]
Counting only five labels and ignoring the off-fiber charges would **not** prove this separation. We do not claim a smallest binary input alphabet or an exact joint limit for this example.

### 19.6 The same one-letter curve with fifty inputs and only two prices

This section sharpens the small-size and positive-control results. It needs no outside theorem, and can be checked without generating a large score. There is a $50\times18\times2$ table with **exactly** the same one-letter information curve as the $100\times30\times3$ table above. It has the same strict separation chain at $D=1/3$ (and across the verified widening interval $17/1000\le D<28/75$ below). Its two positive prices are $1/2$ and $1$. Replacing $1/2$ by $1$ makes it additive with **positive** rate at that very budget, without changing any zero.

Use the five groups of §19.5. In each group the ten marks are the two-element subsets of $\{0,1,2,3,4\}$. Keep the five edge questions, now with just the first two actions. Add thirteen **mark** questions, each specified by a list of one or two incidents $(i,j)$ on distinct groups. In group $i$ charge one on answer zero only if $j$ belongs to the mark; if $j$ does not belong, charge $1/2$ on answer one only. Unlisted groups are free. Use two questions across every edge $i,i+1$, pairing bit $j$ at $i$ with $j+2$ at $i+1$ for $j=0,1$. Pair the remaining bit 4 on groups $0,1$ and on $2,3$ and take it alone on group 4. Thus a question touches at most two adjacent groups. The directed incidences of two different marks separate in **both** directions, since they are different sets of equal size.

The edge inequalities on group minima $v_i$ are unchanged. Within a group, if the minimum is $v$ then any other entry $w$ has $v+2w\ge1$ and $2v+w\ge1$ by testing the two orientations of the charges. Indeed solving the mixing intervals gives $v+w/(1/2)\ge1$ when the minimizing mark is charged one, and the reverse condition for the opposite orientation. Hence for $0\le v\le1/3$ the group sum of $z^{1-3l}$ is at most
\[
                z^{1-3v}+9z^{-2+6v},
\]
and above $1/3$ it is at most $10 z^{1-3v}$. The first bound is convex, even though it need not be decreasing. At $v=0$ it gives $z+9/z^2$.

In fact **for both tables**, throughout $z\ge1$,
\[
                  S_1(z)=\max\{z^{-1/2},A(z),B(z)\}. \tag{19.4}
\]
For the lower bounds use the constant $1/2$ strategy and the two mixtures of §19.5, protecting just **one** mark in each chosen group for the zero-price branch in the new table. At a mark question a chosen mark can be protected because the two chosen groups are nonadjacent. An unprotected mark in the same chosen group pays at most one. For the $A$ branch use probabilities $1/3,2/3$ on the two mark answers; the cost is exactly $1/3$ in each incident group. Choose the nonadjacent pair uniformly, and protected marks uniformly. This equalizes the row bounds, whether or not the table is transitive. In the $B$ calculation the protected fraction is $2/50=4/100$.

For the upper bound use the uniform prior and the same split polytope as in §19.5. Splitting the boxed five-cycle polytope at $u_i=1/3$ produces **92 distinct split vertices** (the all-half vertex $(1/2)^5$ together with 91 vertices in $\{0,1/3,2/3,1\}^5$); in `check_two_prices.py`, enumerating the integral sixths/thirds-grid tuples $a\in\{0,1,2,3\}^5$ with $a_i+a_{i-1}\ge3$ and every compatible nonadjacent cheap-pair extension yields **197 feasible LP grid candidates** (distinct from the 92 polytope vertices). The group sum **divided by group size** at minima $1/3,2/3,1$ is bounded by $1,1/z,1/z^2$ in both cases. At zero the new bound is $b_0=(2z+18/z^2)/20$; in the binary case the other possible bound is $(z+19/\sqrt z)/20$. If this second number exceeds one then $z^{3/2}>18$: on $1\le z\le9$ convexity bounds it by its endpoint maximum one. For $z^{3/2}\ge18$ it is at most $b_0$ by §19.5. Thus $\max(1,b_0)$ works for both. If $b_0<1$, replace all zero minima in the bound by $1/3$, which relaxes the edge inequalities and does not decrease the assigned bound. Otherwise keep the zero option. As before the cheap groups can be extended to an independent pair: a newly cheap group is nonadjacent to the old cheap groups and its other neighbors have minima at least $2/3$. The remaining maxima are the all-half case, the two equal cheap choices, and the mixed choice bounded by $(A+B)/2$. This proves (19.4), hence equality of the whole one-letter curves $R_1(D)$ by (8.1)–(8.2), also in the zero-budget limit. It does **not** assert equality of the two different-dimensional feasible polytopes or of their *joint* limits.

For the two-site upper code in the new table follow the fiber decoder of §19.5. Use $1/3,2/3$ on mark questions. Their supports are subsets of edges, so the same intersection proof applies. Averaging the five exponential-game columns as in §19.5 and applying the same rational comparison at $45/4$ gives the full strict inequality at $D=1/3$. In fact both tables satisfy $R_J\le R_2/2<R_C$ across the verified widening interval $17/1000\le D<28/75$ (a sufficient interval, not a claimed maximal one). Indeed for $z\ge1$ the one-site objective $(1-3D)\log z-\log S_1(z)$ is concave in $\log z$, since each branch of $\log S_1$ is affine or a log-sum-exponential. At $z=11$ the active branch is $A$ and its $\log z$-derivative is $1-3D+3/25>0$ for $D<28/75$; at $u=279/25$ the active branch is $B$ and its $\log z$-derivative is $3(24/(u^3+24)-D)<0$ for $D\ge17/1000$. Thus every maximizer lies in $(11,279/25)$, where $A>z^{-1/2}$, $F>A^2$, and $F>B^2$ (since $F$ decreases and $B$ increases, with $F(u)>B(u)^2$), so $S_2>S_1^2$ at every one-site maximizer while $S_2\ge S_1^2$ everywhere, making the optimized (8.1) comparison strict. For the one-price control the conflict graph has complete groups joined on cycle edges. Its fractional chromatic number is 25: independent sets have size at most two, and uniformly choosing one mark in each of two nonadjacent groups attains coverage $1/25$. The control therefore has $R_J=R_C=\tfrac13\log 24$ by (9.1).

**Restricted minimality.** Here is an exact size statement about the two explicit moment bounds, not a global exclusion of smaller examples. In this five-group construction let $m$ be the number of marks, with one protected mark per chosen group; with the binary version take two. Put $p=1,2$, respectively. The protected branch is $B_{m,p}=(2pz+(5m-2p)/z^2)/(5m)$. The fiber bound $F=(1+4/z^2)/5$ exceeds $A^2$ only for $z>11$ by factoring $(z-1)(z-11)$. At 11, $B_{m,p}<A$ requires $27m>266p$, from
\[
       5m z^2(B_{m,p}-A)=(z-1)(2pz^2+(2p-2m)z+2p-5m).
\]
If $m\le9$ for $p=1$ or $m\le19$ for $p=2$, then $B_{m,p}$ is increasing for $z\ge11$ and $F$ decreases. Thus $F$ never exceeds both $A^2$ and $B_{m,p}^2$. The first possible integer sizes, 10 and 20, actually work. Finally, in the two-price scheme each mark question has one of two orientations on **every** mark of each incident group. To separate all ordered pairs, the ten incidence strings in that group must be pairwise incomparable in coordinate order. Four bits permit at most six: identify strings with subsets, choose a uniformly random ordering of the bits, and count the chance that a given set is an initial segment. For a set of size $d$ this is $1/\binom4d\ge1/6$, and at most one incomparable set can occur per ordering. Shorter strings can be padded. Five bits are therefore necessary per group. At most two groups share a mark question, so the thirteen additional questions are also minimal under these design constraints.

---

<a id="s20"></a>

## 20. Recognizing the decidable cases is itself hard

A finite-block witness and a way to approximate the answer are different kinds of positive structure. We classify the recognition problems as well. All the classifications here are many-one classifications for ordinary finite inputs. They apply at **each** fixed rational $0<D<1$.

**Theorem Z.**

1. The language $R_J=R_b/b$ **for some finite $b$** is $\Sigma^0_2$-complete. The lower bound holds even on a family with uniformly approximable rates, and needs **no** outside game theorem.
2. Each of “$R_J$ is a computable real”, “$R_J$ is rational”, and “$R_J$ is algebraic” is $\Sigma^0_3$-complete. The lower bounds use S. Moreover there is a single reduction with cofinite indices giving rational answers and all other indices in a specified hardness construction giving **noncomputable transcendental** answers.
3. In each case fixed dimensions suffice on rational tables, even with a fixed zero pattern, transitive inputs and entries affine in a single rational parameter. For binary losses the same classifications follow with growing dimensions. The complements have the dual classifications.

The statements about rational and algebraic numbers concern the **rate in bits**, not its exponential. These recognition problems do not assert that a positive answer automatically supplies an effective witness. We write $\Sigma^0_3$ for $\exists\forall\exists$ on a recursive predicate and $\Pi^0_3$ for its dual.

### 20.1 Upper bounds

By §8.3 and (8.2), the first condition is
\[
        \exists b\ge1\ \forall n\ge1:\quad R_b/b\le R_n/n .
\]
The inner comparison is decidable since the exponentials are algebraic; compare cross powers. In contrast at $D>0$ even one equality $R_J=(\log K_b)/b$ is equivalent to zero rate, by §16.4 and §8.1.

Let $u_i$ be a computable decreasing sequence (allowing ties) of rational upper bounds tending to $R_J$. It exists uniformly by §7.2. The rate is computable exactly when some program enumerates rationals $q$ satisfying both:
* every emitted $q$ is $\le u_i$ for all $i$;
* for every $k$ some emitted $q$ and some $i$ satisfy $q+2^{-k}>u_i$.

One direction follows by enumerating certified lower estimates, the other by dovetailing until the gap is small. With a program index existentially quantified these are $\Sigma^0_3$ conditions: use bounded-time enumeration records. For rationality or algebraicity instead existentially specify a rational or a real algebraic number. Equality with that computable target is $\Pi^0_2$ by using the two conditions above with its own lower estimates tending to the target. Algebraic targets are effectively listed by the root procedures of §8.3, including rational roots.

### 20.2 Two elementary index sets, with explicit reductions

Let $A_e$ be the set enumerated by program $e$ (ignore repetitions and ill-formed outputs). The predicate “$A_e$ finite” is $\Sigma^0_2$-complete. Boundedness of all outputs gives membership. For $\exists i\,\forall j\,P(e,i,j)$ enumerate at stage $s$ the least $i\le s$ passing all $j\le s$, or $s+1$ if none. A good index bounds the outputs eventually; otherwise they escape every bound.

We also need an effective map from
\[
                    \exists i\ \forall j\ \exists k\ P(a,i,j,k)
 \tag{20.1}
\]
to a c.e. set $A_e$ that is cofinite in the true case and **not computable** in the false case. For each $i\le s$ track the greatest $m\le s$ such that every $j<m$ has a witness $k\le s$. This nondecreasing length grows without bound exactly for a good $i$. Maintain markers indexed $0,\ldots,s$, each a distinct number currently outside the enumerated set. At stage $s$:
* for each length increase at $i$, cancel all existing markers of index at least $i$;
* for each new appearance $h$ in a fixed enumeration of the halting set do the same from index $h$ onward;
* enumerate every canceled marker, and refill missing indices through $s$ by successive fresh naturals in order, never reusing a number.

At least one new number is allocated per stage. Thus the complement consists precisely of the markers never canceled after allocation. A good $i$ leaves at most $i$ such markers. Without one, each marker index $j$ suffers only finitely many cancellations, from the finitely many lengths and halting indices at most $j$. With an oracle for the resulting set search stages $s\ge j$ for a current marker of index $j$ outside that **final** set. At the first such stage, no later appearance of $j$ in the halting enumeration is possible. This decides halting, proving the claim. All operations in the construction itself were effective. In particular this also proves $\Sigma^0_3$-hardness of cofiniteness (membership follows from a bound beyond which every number is eventually listed).

### 20.3 A clock that may stop, without rewarding short trees

We first prove part 1. This detail is necessary: simply cutting off the top of the trees in §13 changes the normalizing denominator. Let $k=4$, $x=k^{-e}$ for $e\ge1$. Use a fixed counter program with the two payments of S₁ at $t$ and $2t$ for a selection at time $t$. It then simulates enumerator $t$, emitting $+1$ at a separate later step for each **new** integer printed. Store previously printed numbers on the simulated tape. After a computation ends, idle. Write $J_t$ for the (possibly finite) list of emission times; all are distinct and exceed $2t$. If no selection is made, pay nothing. The reference total for choice $t$ is
\[
             2xy-y^2+\sum_{j\in J_t} k^{-j},\qquad y=k^{-t}.
\]
It is uniquely maximized at $t=e$: the tail is at most $y^2/(k-1)$, less than $(x-y)^2$ for $t\ne e$. Write $F_e=x^2+\sum_{j\in J_e}k^{-j}$, so $0<F_e<1$. This is **uniformly computable** from $e$: simulate the clock program through the desired time and use the geometric bound on the rest.

Use the register, state and clock rules of §17.4 with the waiting bit of §17.1, no common letters, and the following modified geometry. Partition the vertices into active vertices $A$ and dummies $Z$; leaves $L$ and terminals $T$ are subsets of $A$ (their intersection is allowed). Give every active vertex an index $c$ in $[k]$, and each terminal an extra color $b$ in $[k-1]$. Require at **every** vertex
\[
 [x'\in A\setminus T,\ c(x')=u]=[h_u x'\in A\setminus L],\quad u\in[k],
 \qquad
 [x'\in T,\ b(x')=v]=[f_v x'\in Z],\quad v\in[k-1],
\]
where the $f_v$ are extra permutation letters. Here $x'$ denotes a vertex, not the parameter. Use total bit encodings, with defaults and a rule failure on illegal codes. The time letters $h_u$ commute with the two signed clock steps at all vertices. Check initialization on leaves, nonzero elapsed time off the leaves in $A$, and the state and register updates **only from active nonterminals** to their selected parents. At a terminal require an idle waiting step without selection, the initial step, or a state at or after payment of the negative reward: it is forbidden to stop on the positive selection step or before paying back the scheduled $-1$ once selected. In particular a terminal at $2t$ still pays $-1$. Test the payment command itself (including its zero test), not just a countdown state. The reward $G$ is read on every active vertex including terminals, and zero on dummies. These are finite rules using a finite number of colors. Let $\beta$ be the failed fraction.

The first family of indicators gives
$|k\mu(A\setminus L)-\mu(A\setminus T)|\le k\beta$.
The second gives $|\mu(T)-(k-1)\mu(Z)|\le(k-1)\beta$. Combining,
\[
                   |\mu(L)-(1-1/k)|\le2\beta. \tag{20.2}
\]
Use the contraction of §13.3, now $T_0\nu=k^{-1}p_*(\nu|_{A\setminus(T\cup B)})$ where $B$ is the failed set and $p$ is the selected parent. We have $T_0\mu\le\mu|_{A\setminus L}$ by the index rule, and the residual $\mu|_A-\mu|_L-T_0\mu$ has mass at most $\beta$ by counting the right-hand index indicators with source in $B$. Thus $\mu|_A-\sum_{j\ge0}T_0^j(\mu|_L)$ is nonnegative with mass at most $\beta/(1-1/k)$, by the geometric series.

For each leaf follow the deterministic path **through** the first terminal if present, with discount $k^{-j}$ at depth $j$. In the last sum only paths with all earlier sources good occur. Discard a path of length $j$ if it meets an obstruction $B_{j-l}$ at level $l$ as in §13.3, now with just the two signed clock steps. For $r$ register images including identity, the total discarded mass is at most $E\beta$ with $E=r/(1-3/k)$ by the first-obstruction argument there. At a retained endpoint the actual state and payment equal their reference values on this path. **For a given leaf, retained lengths form an initial segment**: the forbidden radii only increase with the length and a terminal has no successor. At a genuine retained terminal the partial reference sum is $\le F_e$, since no negative payment remains if a choice was made. The same bound holds on an infinite retained path. A path truncated by an obstruction could be missing its negative payment. If $j$ is the first nonretained length after a nonterminal (including $j=0$ for a bad start), its prefix overshoots $F_e$ by at most $k^{-j}/(1-1/k)$ by extending the reference computation arbitrarily. Such a length $j$ is counted in the discarded mass: its earlier sources are good. Charging also the actual discarded endpoints and the residual proves
\[
 E_\mu G\le (1-1/k)F_e+
 \left(2+\frac1{1-1/k}+\left(1+\frac1{1-1/k}\right)E\right)\beta .
\]
Choose a fixed integer $K$ strictly larger than this coefficient and use $(K+1+G-K[B])/(K+2)$ as local score. An action with any failed point scores strictly less than the proposed value
\[
                 v_e=\frac{K+1+(1-1/k)F_e}{K+2}.
 \tag{20.3}
\]

For a matching model take $k-1$ full $k$-ary trees of equal depth $N\ge2e$ and **one dummy**. All top vertices are terminals, one of each extra color. Complete the child arrows to permutations as in §13.4 and the color arrows to permutations onto the dummy from each designated singleton, matching complements. Use the product with a cyclic clock of length $>N$ and a spare bit. Put the genuine computation selecting $e$ at every leaf, using the same program and waiting colors at a given level, **not** the same child indices or terminal colors. Assign the registers identically on the dummy fiber. All rules pass; the active leaves are exactly fraction $1-1/k$ and the higher active levels have fractions $(1-1/k)k^{-j}$ up to the top. The means tend to (20.3). If $A_e$ is finite this is an equality for every sufficiently large depth. Conversely in a **finite** error-free action every leaf path must stop, since otherwise the clock would have no finite period there. If $A_e$ is infinite, choosing $e$ loses some positive tail, and every other choice has strictly smaller total even with its full tail. Positive leaf mass then forces strictness.

This proves finite attainment of the permutation supremum exactly on finite enumerations. The local scores have fixed ordered levels with increments affine in $x$ as in §17.3. Apply the weighted identity (14.1) justified in §18.1 **without the outer selector buffer**. The resulting $R_n/n$ equals $P_0-\alpha v_n$ for the exact $n$-point optimum. Hence a finite block attains $R_J$ precisely on those finite enumerations. The price entries are affine in $x$, since the normalizer of §16.4 does not change. The approximation algorithm for this family also works given a promised table alone: search for a matching generating index by exact comparison. This proves part 1.

### 20.4 A single template coding the complement of each enumeration

For part 2 return to the ordinary, **nonstopping**, $k=32$ geometry of §§13 and 17. Set $x=k^{-e}$, $e\ge1$. Combine the selector and two payments in §17 with the optional activation rule of §13. Use §2.1 and §13.1 for **all** pairs $(t,i)$ in computable order: test $Q_{t,i}$ comes from the machine waiting for integer $i$ in enumeration $A_t$. The three common letters suffice. The bit $D$ used for selection may be reused for activation after the negative payment. It is invariant under each signed common letter as before, but outside actual test intervals is free in time.

After a selection at $t$ and the two payments, generate and evaluate the tests $Q_{t,0},Q_{t,1},\ldots$ in sequence. Use times $a_{t,i}$ for BEGIN, $j_{t,i}$ for REWARD, so that $2t<a_{t,0}<j_{t,0}<a_{t,1}<\cdots$. Check every update as in §13.2, including carrying $D$ unchanged from BEGIN through the step preceding REWARD. At REWARD the new payment, for conjunction result $P$, is
\[
                        -1+D(2P-1).
\]
It is always nonpositive. Require padding
\[
 j_{t,i}-a_{t,i}\ge i+1+\ell_{t,i},\qquad
 j_{t,i+1}\ge(i+2)j_{t,i},
\]
where $\ell_{t,i}$ counts common letters in all literal walks. These times are computable from $t,i$, as the generator never branches on the evaluated tests. The first bound follows by inserting idle steps. For the second one may use extra timers in the counter program. Count the first interval from time zero, subsequent intervals between consecutive rewards. Increment a fresh timer once at every step of the interval. During the next interval transfer the preceding count back and forth by unit steps between two registers at least $2(i+2)$ times before issuing reward $i+1$, then clear it. There are only two alternating timer banks, each cleared before reuse. Inductively the preceding interval has length at least half of $j_{t,i}$, so this suffices. Loop indices and any extra idle steps use the same counter model. This avoids an assumption that the simulated program can read its own absolute time for free.

We claim the mean-score supremum, normalizing by $f_x=(K+2+G-K[B])/(K+3)$ for a sufficiently large fixed integer $K$, is exactly
\[
 v(x)=\frac{K+2+(1-1/k)(x^2-T_e)}{K+3},\qquad
 T_e=\sum_{i\notin A_e} k^{-j_{e,i}} .                         \tag{20.4}
\]
Here $G$ is the payment at the current step (including waiting and selection). Since $|G|\le2$ and its maximum is at most one, $f_x$ is in $[0,1]$.

Indeed the leaf comparison (17.1) holds with coefficient $C_0=4E_0+2/(1-1/k)$ at this reward bound. On an arbitrary action the reference path is defined using the first positive waiting choice from $D(p^s z)$, then the activation bits $D(p^{a_{t,i}}z)$ and the tests $Q_{t,i}$ on the original permutations at the leaf $z$. These reproduce the actual payments at retained endpoints by the update checks. In the reference computation on a leaf not choosing $e$, the total is $\le x^2-(1-1/k)^2 x^2$, even with no further penalties. Since $T_e\le x^2/(k-1)$, this is strictly below $x^2-T_e$. On the set $W$ of leaves choosing $e$, ignore all later terms except those for $i\notin A_e$. Each such term before discount is $-1$ plus a potential benefit supported on
$W_i=W\cap\{z:D(p^{a_{e,i}}z)=1\}$.
For each signed common letter, points of $W_i$ leaving $W_i$ have mass at most $2k^{a_{e,i}}\beta$: membership is determined by leaf membership and the waiting and activation bits up through that depth, so the commutations, invariances and indegree bound of §13.4 apply. Completing arrows on $W_i$, the mean of $2Q_{e,i}-1$ there for the completed permutations is nonpositive. The undiscounted integral of the potential benefit on the original permutations is at most $4\ell_{e,i}k^{a_{e,i}}\beta$, also valid for empty $W_i$. Summed after discount this costs at most $4\beta$ by padding. Thus
\[
 E_\mu G\le\mu(L)(x^2-T_e)+(C_0+4)\beta
          \le(1-1/k)(x^2-T_e)+(C_0+5)\beta .
\]
Taking $K=\lceil C_0+8\rceil$ gives the claimed upper bound. Conversely choose $e$ on every branch of the truncated trees of §13.4. Use a common perfect action for the completed YES tests, activating exactly those intervals. All other completed tests pay $-1$ everywhere. The tops have vanishing mass, and the discounted sums converge absolutely. This proves (20.4). The list of raw payment levels $-2,-1,0,2x$ is fixed in order; with the rule penalty and endpoints adjoined, all threshold increments are nonnegative and affine in $x$. The weighted version of (14.1) therefore gives **one fixed-dimensional family** with
\[
                         R_J=P_0-\alpha v(x)
\]
and affine rational prices. The program, the indexed family of schedules and the local predicate list are fixed. The particular schedule executed depends on the selected time $t$, while the external index $e$ enters only through the coefficient $x$.

### 20.5 Reading the answer

The computable sequence of distinct positions $j_{e,i}$ is known even when membership in $A_e$ is not. The number $T_e$ computes the complement bits, by subtracting the earlier terms, multiplying by $k^{j_{e,i}}$ and separating a remainder at most $1/(k-1)$ from one at least 1. Conversely an oracle for the bits computes the sum by the geometric tail. Consequently the fixed-shape family just constructed realizes **all c.e. degrees** by varying only one rational parameter.

If the complement is finite, $T_e$ is rational. If it is infinite, $T_e$ is transcendental. To verify the latter take truncations ending at included positions $u=j_{e,i}$, so the truncation is $a/k^u$ and the error is positive and at most $k^{-(i+2)u}/(1-1/k)$. If an integer polynomial of degree $h$ vanished at $T_e$, at all but finitely many distinct truncations its absolute value would be at least $k^{-hu}$ by clearing denominators (take a nonzero polynomial). Yet its derivative is bounded on $[0,1]$, contradicting the error bound. Rational affine transformations of nonzero slope preserve these distinctions by substitution and preserve computability by inversion.

Apply the cofinite-or-noncomputable construction of §20.2. It gives simultaneously all three $\Sigma^0_3$ lower bounds. For both parts of the theorem the shape is fixed within the reduction; take common dimensions if desired as in §18.5. The zero pattern is constant because the only changing raw costs are strictly positive passive prices. The exact binary transfer of §19 applies to every information block at the given $D$, proving the remaining statements. $\square$

These lower bounds also distinguish two meanings of “a decidable subclass.” A structural restriction such as one price and two actions is recognizable from the input. In contrast, the class of tables **whose individual rate admits some approximation program** has no computable membership test. Existence of an individual program on every member is not itself provision of a single algorithm on that class.

### 20.6 The first optimal block can be unfindable, even under a promise

For finite $A_e$ set $m_e=\max(\{2e\}\cup J_e)$ in the stopped construction. The least attaining block $b_*$ obeys
\[
                   k^{m_e+1}\le b_*\le2(m_e+1)k^{m_e+1}.
\]
Indeed every leaf in an attaining action must choose $e$ and reach a terminal no earlier than $m_e$. There is a terminal, hence at least $k-1$ of them and at least one dummy, by the indicators. Each active nonleaf has exactly $k$ **distinct** active nonterminal children by the time permutations and the unique child index. Unroll backwards from every terminal to distance $m_e$. No earlier vertex can be a leaf. All these vertices are disjoint, including across distances, because a starting point has a unique first terminal and distance whenever one is reached. This gives at least $1+(k-1)\sum_{i=0}^{m_e}k^i$ vertices. The upper bound uses the explicit forest, a clock of length $m_e+1$ and the spare bit.

Even on the promise of an **empty or singleton enumeration**, no partial computable function is guaranteed to return any upper bound on $b_*$ on all promised inputs. Given a machine let the enumerator emit zero just once if that machine halts. A bound would let us simulate the selected clock through that many steps: any pulse must have happened by then. This would decide halting. This proof uses no S, and every promised rate here is rational. Conversely in the nonstopping construction (20.4) the absence of any clean finite model implies
\[
                   R_n/n-R_J\ge 3\alpha/((K+3)n)
\]
by $\beta\ge1/n$ and the penalty slack. Thus all three third-level hardness assertions persist on a family with this explicit quantitative failure of attainment. This is a **lower** bound on an approximation error, not a convergence modulus.

### 20.7 One affine line for all four recognition problems

The two separate families suffice for Theorem Z. They can even be combined into **one** line of tables. The combined template uses S. Use $k=32$ and the stopped geometry, now with the common letters, activation, accumulator, and all eight signed commutations. Extend $p=h_c$ as a total reference map even at dummies and terminals. Enforce the invariance of $c,L,D$ under the signed common letters everywhere, assigning default child indices where needed. Track parity of the waiting time in the state. At $t=2d-1$ take the pulse branch on enumeration $d$, and at $t=2d$ the test branch on $d$, computing $d$ after payback. Keep the respective schedules measured from time zero, with padding as before. Allow stopping initially, when waiting without selection, and after selection **only in the odd branch** at or after its negative payment.

At $x=k^{-e}$ let $M_e$ be $x^2$ plus the pulse series if $e$ is odd, minus the NO series if $e$ is even. For every wrong choice $y=k^{-t}$,
\[
          2xy-y^2+y^2/(k-1)<x^2-x^2/(k-1)\le M_e .
\]
Indeed $\min(x,y)\le\max(x,y)/k$ and $(k-1)^3>k^2+1$. This compares even the largest wrong-index bonus to the worst target penalty.

For each leaf $z$ take the whole reference path on the extended map, using the waiting and BEGIN bits, even past any terminal. Bound its sum from above by $H(z)=M_e$ except on leaves choosing the even target $e$, where we set
\[
 H(z)=M_e+\sum_{i\notin A_{e/2}}k^{-j_{e,i}}D(p^{a_{e,i}}z)(2Q_{e/2,i}(z)-1).
\]
This drops only nonpositive YES terms. In the exceptional case $H(z)\ge x^2-2x^2/(k-1)>0$. Thus even a terminal reached while still waiting scores at most $H(z)$, whatever the extended continuation. A retained terminal after selection has no pending negative payment and lies on the odd branch, so the same bound holds. The extra charge at a first discarded endpoint $j$ is at most $2k^{-j}/(1-1/k)$. Therefore the residual, discarded payments and overshoots as in §20.3 together cost at most
\[
 \left[2/(1-1/k)+(2+2/(1-1/k))r/(1-9/k)\right]\beta ,
\]
where $r$ counts register images including identity. The extended parent has indegree at most $k$ and carries the requisite commutations and invariances everywhere off $B$. The activation estimate of §20.4 costs at most $4\beta$, and the leaf mass replacement at most $2\beta$. Take a fixed integer $K$ strictly exceeding the sum of the error coefficients, and normalize as in (20.4), now with possible raw levels $-2,-1,0,2x,1$.

For odd targets use the stopped witnesses with common letters identity. For even targets take ordinary nonstopping approximants, $T=Z=\varnothing$, all vertices active. The second indicators are automatic, and top errors vanish. They realize the stated limits, with no clean finite model attaining an even target since a leaf in such a model must stop and cannot take the even branch. For a finite clean model with odd target the attainment argument of §20.3 applies unchanged. Thus the same weighted list and fixed risk family gives all four lower bounds on its odd and even subsequences. This last combination is not needed for the game-independent part of the theorem.

### 20.8 A single scaled question switches to a decidable table

Here is a general structural boundary in **the given loss coordinates**, not just an index-set classification. Even the full one-letter upper polytope, all positional label counts and all causal *rates* as functions of budget, plus the entire zero pattern, can be identical on the two sides.

Start from any normalized table $T$ of §1 with $q=|Q|$. Compute its clipped one-letter upper polytope $\mathcal L_1\subseteq[0,1]^X$. Use its vertices as the action columns of **one additional question** $G$, padding all questions to a common action count by repetitions. In $T_s$ multiply just the entries of $G$ by $s\in[0,1]$. This is an affine path of tables, rational for rational $s$. A zero at each letter is attained at some vertex, so no row subtraction changes the new question. Redundant vertices dominated by others may be discarded.

For all priors the penalty of the unscaled question is precisely $\widehat g$, by (1.2) in its one-letter weighted form. Explicitly the minimum of $p\cdot l$ on $\mathcal L_1$ is the least expected worst loss on that prior: by minimax the adversary chooses a kernel from the letter to the question, exactly the envelope split. Every vertex is implementable, and every one-letter strategy has a clipped worst vector in the polytope. Since $\sum_i h_i$ is a concave majorant of $g$ and each $h_i\le g$,
\[
          g_s=\max(g,s\widehat g),\qquad
          g\le\widehat g\le qg,\qquad
          \widehat{g_s}=\widehat g. \tag{20.5}
\]
All the following conclusions are simultaneous.

1. The clipped one-letter polytope is identical for every $s$, by (1.3) and linear majorization of the envelope. For every word length and every budget the L families and label counts are identical by (1.2); the C and L rates are unchanged. The entire ordered zero pattern of $T_s$ is fixed for $s>0$.
2. For $0\le s\le1/q$, $g_s=g$; all J upper regions, feasible families, label counts, information games and rates are those of the **arbitrary** original table, by (1.2)–(1.3). For $s=1$ the penalty is concave. Even the finite J label counts then equal the L counts. The resulting rate is exactly decidable by §8.
3. Fix $0<D<1$ rational. Write $R(s)=R_J(T_s,D)$ and $C=R_C(T,D)$. This nondecreasing function bounded by $C$ is continuous by the exact-letter padding bound of §18.6 (the same proof works for real $s$). Thus there is a critical $a\in[0,1]$ with
\[
                R(s)<C\ \Longleftrightarrow\ s<a,\qquad
                R(s)=C\ \Longleftrightarrow\ s\ge a .
\]
It is zero if the original table is additive at this budget, and **at least $1/q$** otherwise. This is a closed-endpoint statement, not necessarily strict monotonicity below $a$.

In particular the cut, approximation, individual-rate and recognition results for general tables are not removed by supplying an additive comparison table coinciding in all but **one question**, even with the identical one-letter data of item 1. Use $s=1/q$ and supply $T_1$. The change consists of one common factor on the entire question, not a claim about changing one cell. This transfer is for rational entries, not a binary-loss preservation assertion. For fixed original dimensions one may keep the new dimensions fixed: the extended LP before projection has a bounded number of variables and inequalities, hence a uniform computable vertex bound by enumerating candidate active bases. Projection cannot have more vertices. Pad by repetitions to that bound. On a family with fixed zero pattern even the new zero pattern can be held fixed across the family: for each feasible one-letter zero set $F$ (including the empty set) reserve a full complement of slots for vertices with exactly this zero set. Fill unused slots with the vector zero on $F$ and one elsewhere, which is in $\mathcal L_1$ and so preserves its linear minima. Feasibility of a zero set depends only on the old zeros. These dimension bounds need not be efficient.

The function $T\mapsto a$ is uniformly lower semicomputable. Dovetail the c.e. tests of $R(s)<C$ at rational $s$, using §8.4 and starting with lower estimate zero. A halting oracle therefore suffices for arbitrary approximations. Conversely take the fixed dimensions of §18.7 with $N_0=1$. On this family $q$ is constant and $a$ is zero on nonhalting and at least $1/q$ on halting. Even one prescribed absolute error $e<1/(2q)$ for this scalar on that family solves halting. Thus the critical parameter function has oracle strength $0'$ **without S**. There is no contradiction with §18.6: that statement is about estimating the numerical rate itself at fixed accuracy, not locating the onset of exact equality. The same pair can have **all** initial $R_b/b$ equal at the fixed budget through any prescribed $N_0$, by using the corresponding family in §18.7; monotonicity sandwiches every intermediate $s$ at these lengths.

**Concrete path.** Take the two-question table of §11.5. In original raw units put $H=10^{16}$ and raw budget $d=991/100$; after dividing by $H$, the normalized budget stored in `certificates/two_questions.json` and `certificates/guard_path.json` is $D=991/(100H)=991/1000000000000000000$ (not $991/100$). In raw units the clipped one-letter polytope has five needed non-box inequalities
\[
 H l_0+9 l_1\ge9H,\quad H l_0+9l_2\ge9H,\quad
 2l_0+3l_1\ge36,\quad l_1+2l_2\ge30,\quad
 9l_1+(H-12)l_2\ge9H,
\]
intersected with $[0,H]^3$, yielding 13 box-clipped vertices and precisely the following six undominated columns for the extra question:
\[
 \begin{array}{lll}
 (0,H,H),&
 (9(1-10/H),10,10),&
 (9(1-9/H),12,9),\\
 (9(H-12)/(H-6),\,6H/(H-6),\, (12H-90)/(H-6)),&
 (9,H,0),&
 (18,0,15).
 \end{array}
\]
Here the displayed list uses the same divisor $H$ as that table. For a direct finite way to verify the list, cut the posterior triangle at the action ties of both questions. On each cell every fixed-question Bayes loss is affine, so testing all its vertices in (1.3) suffices for both questions. Intersect those halfspaces with the box; solve all independent triples of boundary equations, test all remaining inequalities and discard dominated vertices. The exact enumeration and complete path endpoints are in `check_guard.py` and `certificates/guard_path.json`.

Three thresholds on this path must not be conflated:

1. **Penalty threshold $s=1/2$:** On the unnormalized prior $(H,9,2H-12)$, each original question pays $g=9H$ while splitting into $(H,0,9)$ on $U$ and $(0,9,2H-21)$ on $W$ gives $\widehat g=18H$; hence $g_s=\max(g,s\widehat g)$ changes the penalty immediately above $s=1/2$.
2. **Feasibility threshold $s_L$ of vector $L$:** The symmetric pair upper vector $L$ of §11.5 remains feasible **exactly through**
\[
 s_L=\frac{67H-252}{105H-810}>\frac{67}{105}.
\]
At $s=s_L$, put $t=31/30-s_L$; use $(12,4,13)$ on $G$ with $U$ column zero on $(G,U)$, $(9,6,12)$ on each guard on $(G,G)$, and mix $W$ columns zero and one to cost $(18t,12-12t,9+6t)$ against guard row caps $y=(1+12t,13-18t,9-6t)$ on $(G,W)$ (where $y/s_L$ lies in the upper polytope, and any dominated vertex in a decomposition can be replaced by a smaller undominated one; these bounds hold for all smaller $s$). Conversely, on $(G,W)$ with unnormalized masses $(5H,2H+18,4H-54)$ at $(0,1),(1,0),(2,2)$, the weighted allowance from $L$ is $163H-738$, whereas $W$ costs at least $96H-486$ and unscaled $G$ costs at least $105H-810$ (splitting the guard marginal into $(5H,45,0)$ on $U$ and $(0,2H-27,4H-54)$ on $W$), forcing $s\le s_L$. Since both the product strategies and $L$ required by §11.5 remain available at $s_L$, the strict separation gap persists at $s_L$.
3. **Additivity threshold $a > s_L$:** By continuity of $R(s)$, the additivity threshold satisfies $a>s_L$, with $R(s)=C$ for $s\ge a$. Failure of this single vector $L$ above $s_L$ does **not** prove additivity—additivity holds only for $s\ge a$.

---

<a id="s21"></a>

## 21. One price versus two, even for ordinary reconstruction metrics

Unlike §12, here **all** wrong answers cost money. Each question asks for a reconstruction of the same input; only the metric used to grade errors can change. We keep the entire sequence of aligned information rates.

**Theorem Metr.** Fix rational prices and budget
\[
             0<L<D<H\le1,\qquad H\le 2L .
\]
Let the answer alphabet equal the input alphabet. Require for each question a symmetric loss matrix, zero exactly on its diagonal and with all off-diagonal entries in $\{L,H\}$. These are metrics. Allow the alphabet and question list to grow.

* With just one common positive price, every question has the **same** Hamming loss, so the full curve is decidable and additive.
* With the two fixed prices above, all six exact comparison classifications of §7.1 hold. So do the impossibility of uniform approximation at any preassigned finite absolute error, the fixed-margin promise result with input cut, the c.e. degrees of individual rates, the strict-advantage results for any fixed visibility block, and the four recognition classifications of §20. One may require that **both** prices occur in every question. The premises of the preceding results are unchanged; the ordinary strict and finite-attainment lower bounds remain independent of the outside game theorem.

In particular, at **each** rational interior budget the two prices can be chosen arbitrarily close to that budget, then fixed for the entire reduction. All questions have the same unique correct answer on each input. The distinction has nothing to do with a special refusal option, missing graph edges, or determining whether a response can be correct. The number of **actions** now grows; this does not give hardness for two or three actions. An additional distinction outside that ordering is proved below.

### 21.1 The metric extension

Start with a normalized table $\rho$ on $X,Q,A$ with row minima zero. It need not yet be binary. Write $m=|X|$ and work in units of $H-L$. Set
\[
    P=L/(H-L),\qquad d=(D-L)/(H-L),\qquad D/(H-L)=P+d.
\]
Here $P\ge1$, $0<d<1$. Choose a positive integer $S\ge(\log m)/d$, for example using the bit length of $m$. Take $N\ge2$ so that
\[
          N^{-1}+(1-N^{-1})2^{-S(P+1)}\le 2^{-SP}.
          \tag{21.1}
\]
The integer $2^{\lceil S(P+1)\rceil}$ suffices since $2^S-1\ge1$.

Use the disjoint union
\[
            X^+=(X\times[N])\ \sqcup\ Y,\qquad |Y|\ge|A|+1 .
\]
Call the first letters live and the second auxiliary. Fix a surjection $\pi:Y\to A$. Each question is an old question and **every answer is a letter of $X^+$**. Put zero on the diagonal. Use the following raw distances on distinct letters in either order:
\[
 \begin{array}{c|c}
 \text{pair}&\text{distance at }q\\\hline
 \text{two live letters}&P+1\\
 \text{two auxiliary letters}&P\\
 (x,u)\text{ and }y\in Y&P+\rho(x,q,\pi y).
 \end{array} \tag{21.2}
\]
Multiply by $H-L$ for the requested units. All off-diagonal entries lie in $[L,H]$, and both endpoints occur. The triangle inequality follows from $H\le2L$ on triples of distinct letters. The only question-dependent rectangle, up to the transpose, is the old table with repetitions and an affine change of scale. No query consistency or promised relation between an input and a question is assumed.

**Claim.** Write $V^+_b$ for the exponential game in **raw units**. Then for every $b\ge1$
\[
    V^+_b(s)\ \ge\ 2^{-sbP}V_b(s)\quad (s\ge0),
    \qquad
    V^+_b(s)=2^{-sbP}V_b(s)\quad (0\le s\le S).
    \tag{21.3}
\]
Consequently $R_b^+(D)=R_b(d)$ in the respective normalized units. In fact this holds simultaneously for all budgets $D'=L+(H-L)d'$ for which $0<d'\le1$ and $S d'\ge\log m$. Neither a code on a prescribed length nor its number of labels is being asserted equal.

For the first inequality project each live input to $x$ and the other inputs to any fixed old letter. Use representatives in $Y$ for every old answer. Pointwise the extra cost is at most $P$, also on an auxiliary input. For any prior on the new words the old push-forward prior therefore gives the moment lower bound by maximizing over old strategies. Then minimize over new priors.

Conversely take an old minimizing prior at slope $s$ on $X^b$, lift it to live letters only, and add independent uniform tags. Project **any** joint decoder back to an old joint decoder as follows. At coordinate $i$ and question string $q^b$, an auxiliary answer $y$ projects to $\pi y$. A live guess $(x_0,u_0)$ projects to an old zero-loss answer at $(x_0,q_i)$, chosen without knowing the true input. This is one projected decoder for all old words.

Fix an old word and a question string, and write $\delta_z(u)$ for the raw loss of answer $z$ on the current tagged letter **minus $P$ and minus the cost of the projected answer**. For an auxiliary answer the difference is zero. For a live guess with $x_0\ne x$ the difference is nonnegative, since the old loss is at most one. For $x_0=x$ the difference is $-P$ on a tag hit and $1$ otherwise. Thus (21.1) gives $E_u 2^{-S\delta_z(u)}\le1$. Concavity of the power $s/S$ gives the same inequality for $0<s\le S$. For every randomized answer law $\lambda$,
\[
        E_u 2^{-s\sum_z\lambda_z\delta_z(u)}
          \le \sum_z\lambda_z E_u2^{-s\delta_z(u)}\le1.
          \tag{21.4}
\]
This Jensen step is on the **differences**. A bound on the moment of a randomly sampled old loss would not in general give the moment of its mean in the needed direction.

For each old word choose a string maximizing the projected decoder's **expected** total loss $l(x^b)$. It does not depend on the tags. The new decoder may use the entire chosen question string, but its marginal answer laws for that string are fixed. Its worst expected loss $l^+$ on each tagged word is at least the loss for this string. Multiplying (21.4) over the independent tags gives
\[
       E_{u^b} 2^{-s l^+(x^b,u^b)}
                \le 2^{-sbP}2^{-s l(x^b)} .
\]
This requires no independence of the answers. Average under the old minimizing prior and maximize over the new decoders. This proves the reverse inequality in (21.3), including slope zero trivially. By (8.1) the new objective at every slope is at most the old one after subtracting the respective budgets, and an old maximizing slope lies in the equality interval. This proves the claim.

For the two-price theorem first use §19 at budget $d$ to make the original table binary. Then (21.2) has precisely the stipulated entries. Apply (8.2) and the preceding classifications. In the one-price control, at price $p$, put $\delta=D/p$. For alphabet size $M\ge2$ the rate is zero for $\delta\ge1-1/M$ and otherwise
$\log M-h_2(\delta)-\delta\log(M-1)$. Indeed the uniform prior and uniform mixture of guesses give the one-letter value $(1+(M-1)2^{-sp})/M$ and ordinary differentiation gives this formula. At $M=1$ there is nothing to store. Replacing all positive entries in (21.2) by $H$ therefore gives a decidable control **on the very same zero pattern**.

**Boundary on the budget axis for a fixed price set.** If $D\ge H$ no memory is required. If $0\le D<L$ and the threshold $r>0$ **also** is fixed, then the six cut predicates for the two fixed prices are decidable in the nonuniform sense. Indeed with $\delta=D/L<1$ the one-price lower bound just proved gives
\[
              R_J\ge (1-\delta)\log |X^+|-1.
\]
For the zero branch of that formula use $1-\delta\le1/|X^+|$. Hence above the computable size cutoff $2^{(r+1)/(1-\delta)}$ the answer is forced. Below it only finitely many different questions are possible at the two given prices. Remove duplicates and order the questions canonically, an operation preserving $g$. A finite Boolean table of answers exists, so a decider exists. This does **not** give an effective generator of those Boolean tables in $r,L,H,D$, or settle arbitrary supplied thresholds below the low price. At the borderline $D=L$ neither this argument nor (21.3) supplies the full two-price classification. This qualification concerns fixing the **price pair** before varying $D$; it does not leave out any interior $D$ in the theorem allowing the pair to be chosen around it.

### 21.2 The exact bandwidth criterion for these metrics

Fix a rational $0<D<1$. Use alphabet size $2^t$, $t\ge1$, and any specified total computable rational $0<\eta(t)\le\min(D,1-D)/2$. Consider all the metrics in Theorem Metr with the two prices **prescribed** to be $D-\eta(t)/2,\ D+\eta(t)/2$. Allow any finite question list.

Some fixed finite absolute error is attainable uniformly **if and only if**
$\sup_t t\eta(t)<\infty$. In the unbounded case all the negative and completeness results of Theorem Metr persist, including at fixed positive cuts. In the bounded case the estimate does not assert exact decidability. In either case this is a statement for each specified function, not a decision procedure for an index of that function.

In fact one can always send exactly a fraction $\eta(t)/(2D+\eta(t))$ of the word (round up), with arbitrary guesses on the rest. This bounds the rate by $t\eta(t)/(2D+\eta(t))$. For the converse use a binary old table at $d=1/2$ and choose $S$ as above. Search over $t$ with $P=D/\eta(t)-1/2$ and $N=2^{\lceil S(P+1)\rceil}$ until
\[
                     mN+|A|+1\le 2^t .
\]
The search terminates: $\log(mN+|A|+1)\le\log(m+|A|+1)+S D/\eta(t)+S/2+1$, so the inequality follows for a sufficiently large product $t\eta(t)$. Fill the remaining size by taking $|Y|=2^t-mN$. Extra auxiliary letters give no leakage by (21.4). This procedure is effective on fully expanded inputs. The sparse cyclic model of §12 is different: its ordinary questions charge only their two endpoints.

### 21.3 Arbitrarily close to an additive table, in fixed dimensions

Allow **all** rational off-diagonal prices in a fixed interval $[L,H]$ as in Theorem Metr. Omit the binary lift. The construction (21.2) now has fixed dimensions when the source does. Apply §18 or §20 at the fixed interior budget $d$. This proves the fixed-dimension exact comparison, strict-advantage and recognition lower bounds for genuine metrics. For each of these reductions the prices in (21.2) depend on the same one parameter with the same respective degree bounds, and the fixed zero pattern is always diagonal. In particular one may take the interval inside an arbitrarily small prescribed neighborhood of $D$, choosing the dimensions accordingly. These claims require unbounded rational precision; a fixed finite price set **and** fixed dimensions at fixed $D,r$ would give only finitely many instances. The metric extension need not preserve input transitivity.

There is also a sharp quantitative consequence for the actual critical scale $a$ of §20.8. For any table of such metrics and any one-letter posterior $p$,
\[
       L(1-\max p)\ \le\ g(p)\ \le\widehat g(p)
                        \ \le H(1-\max p).
\]
The lower bound uses the least possible error probability. The last upper bound follows by guessing a most probable letter and using concavity of $1-\max p$. Thus the guard leaves the original penalty unchanged even through scale $L/H$. If there is a strict advantage then $a>L/H$ by continuity.

It follows that on the full class of input tables the critical scale itself has **sharp uniform absolute-error threshold $1/2$**. A constant answer $1/2$ always achieves this error. For any prescribed error $0\le e<1/2$, choose $L,H$ rational close enough to $D$ that $L/H>2e$. Apply the metric extension directly to the fixed-dimension family of §18.7 with $N_0=1$. Then $a=0$ on nonhalting, $a>L/H$ on halting. An answer within $e$ would decide halting by comparing with $L/(2H)$. This needs no S and works for suitable fixed dimensions of the **base** metrics for each tolerance. The added guard question defining $a$ need not itself be a metric. This is not the fixed-positive-margin problem for a rate cut: the magnitude of the strict **rate** advantage here need have no computable lower bound.

### 21.4 A fully expanded nontrivial example

Use the path graph on three letters and the two edge questions of §9.1 with unit price. Take $d=2/5$ and $S=4$, which suffices since $3^5<2^8$. With $L=1/2$, $H=1$, the new budget is $D=7/10$. Now $P=1$, and $N=17$ attains equality in (21.1) since $1/17+16/(17\cdot256)=1/16$. Three auxiliary letters suffice. The two $54\times54$ metric matrices (ordered in the file as input, question, action) have exact rates
\[
                R_J=R_C=R_b/b=1-h_2(2/5)>0 .
\]
Indeed the old graph has fractional chromatic number two: the edge forces two and the path is bipartite. The certificate `metrics_54.json` contains every cell; `check_metrics.py` verifies the projections, mixed-answer inequalities, tag cutoff and padding. This small instance is a transfer check, not the source of the hardness.

### 21.5 Fixed-cutpoint versus input-cutpoint below the low price

In §21.1, fixing $(L,H,D)$ with $0\le D<L$ and **also** fixing $r>0$ makes the cut comparisons decidable nonuniformly by alphabet truncation. What happens when $(L,H,D)$ are fixed below $L$ while the rational threshold $r>0$ is part of the input $(T,r)$? Write $\mathcal{M}_{L,H}^{\mathrm{metr}}$ for the class of finite rational risk tables with equal input and answer alphabets on which every question is a symmetric matrix, zero strictly on its diagonal and taking all off-diagonal entries in $\{L,H\}$.

**Theorem (Fixed- vs. input-cutpoint separation below $L$).** Fix rational prices and budget satisfying
\[
  0 < D < L < H < 2L .
\]
Then on $\mathcal{M}_{L,H}^{\mathrm{metr}}$ (with growing alphabet size and question list):

1. **(Fixed cutpoint.)** For every fixed rational $r>0$, each of the six comparison sets $\{T\in\mathcal{M}_{L,H}^{\mathrm{metr}}:R_J(T,D)\bowtie r\}$ ($\bowtie\in\{<,\ge,\le,=,\ne,>\}$) is decidable (nonuniformly in $(r,L,H,D)$).
2. **(Input cutpoint and constant-error unapproximability, conditional on S.)** Assuming the external game theorem S (§2.1, BCV II Theorem 2.31), with $r\in\mathbb{Q}_{>0}$ supplied as part of the input $(T,r)$:
   * The strict comparison language $\{(T,r)\in\mathcal{M}_{L,H}^{\mathrm{metr}}\times\mathbb{Q}_{>0}: R_J(T,D)<r\}$ is $\Sigma^0_1$-complete, and its complement $\{R_J(T,D)\ge r\}$ is $\Pi^0_1$-complete.
   * For every prescribed constant $e>0$, there is no total algorithm computing $R_J(T,D)$ within additive error $e$ bits on all $T\in\mathcal{M}_{L,H}^{\mathrm{metr}}$, nor even a total decider separating the promise $R_J(T,D)<r-e$ from $R_J(T,D)>r+e$ on inputs $(T,r)\in\mathcal{M}_{L,H}^{\mathrm{metr}}\times\mathbb{Q}_{>0}$. Thus computing $R_J(T,D)$ to any fixed additive tolerance has exact halting-oracle degree $0'$.
3. **(Boundaries and contrasts.)**
   * At $D=0$, even the input-cutpoint problem $\{(T,r):R_J(T,0)<r\}$ is uniformly decidable: every metric with zero strictly on the diagonal has $R_J(T,0)=\log |X|$ (and general $\{0,L,H\}$ tables have $R_J(T,0)=\log t(\mathcal{F}_0)$ by §8.1).
   * If off-diagonal zeros are allowed (general $\{0,L,H\}$ non-metric tables at $0<D<L$), even the **fixed**-cutpoint comparisons are already $\Sigma^0_1$/$\Pi^0_2$-complete: replacing $H$ by $L$ in a scaled §19 binary table gives budget $D/L\in(0,1)$.
   * At the endpoint $H=2L$, the asymmetric two-scale construction below sits on the strict boundary where the §19 tag-blowup factor $(1+1/d_0)$ forces $c_M<0$; input-cutpoint hardness at $H=2L$ is therefore not claimed by this reduction. Likewise, $\Pi^0_2$-completeness of $R_J\le r$ and $R_J=r$ below $L$ is not claimed here because the present construction leaves an $O(1)$ rounding slack between its Mode 1 and Mode 2 rates rather than exact rational equality on $v=1$.

**Why uniform cloning fails.** By §21.1, every $T\in\mathcal{M}_{L,H}^{\mathrm{metr}}$ satisfies $R_J(T,D)\ge(1-D/L)\log|X|-1$. Since $R_b(T,D)/b\le s^*(H-D)$ holds whenever $s^*$ is an optimizing slope at budget $D$ (from $R_b(D)=C_b(s^*)-s^* b D$ and $C_b(s^*)\le s^* b H$), every optimizing slope satisfies $s^*\ge \big((1-D/L)\log|X|-1\big)/(H-D)\to\infty$ as $|X|\to\infty$. Consequently $2^{-s^*(H-L)}\to 0$ unconditionally: any uniform-scale tag cloning collapses the $H$-cost hits relative to the $L$-cost hits and cannot transfer a fixed binary problem.

**Proof of the Theorem.** Write $L/H=p/q$ with $\gcd(p,q)=1$, $0<p<q<2p$, raw price unit $\Delta_0=L/p=H/q$, and raw budget $d=D/\Delta_0\in(0,p)$.

*Step 1 (Upper bounds).* For $(T,r)$ with $r=a/b$ ($b>0$), $R_J(T,D)<r$ holds iff $\exists n\ge 1:\; K_T(n,D)^b < 2^{na}$, which is $\Sigma^0_1$ as in §7.1; its complement is $\Pi^0_1$. On $0'$, certified upper approximations to $R_J(T,D)$ via $K_T(n,D)$ and $0'$ cuts give $0'$-computability within any $e>0$. Fixed-$r$ decidability is §21.1.

*Step 2 (Source convexity envelope from S, §6, §7.5, §7.2, and §19).* Fix $d_0=1/10$ and choose a small rational $\eta\in(0,1/4)$ satisfying $(1-\eta)\frac{p+(q-p)d_0}{(1+(1-\eta)d_0)(q-p)}>1$, which exists strictly because $2p>q$. Put $d_{19}=(1-\eta)d_0$. Given a halting-problem instance $M$ mapped via S (§2.1) to a Boolean test with constant gap $\lambda>0$ ($v=1$ on halting, $v\le 1-\lambda$ on nonhalting), apply §7.5 at budget $d_0$ with parameter $r_0=2$ and target $r_t=1$ (in $[r_0/2,r_0]$). Fix $s_0$ sufficiently large and $h=2^{\lfloor s_0/2\rfloor}$ (still satisfying $2(h+s_0)<2^{s_0}$ and $(1-d_0)h\ge 2q_{\mathrm{src}}B_{\mathrm{src}}+s_0+7$) **before** choosing $t$ below, so that $P_0=B_{\mathrm{src}}+lk_{\mathrm{src}}+h-1$ makes the ratio $\frac{P_0-1}{s_0+\log(M_0 Z_{\mathrm{num}})+\log K_{19}}$ arbitrarily large (specifically making $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ as close to $\frac{1-\eta}{1+(1-\eta)d_0}$ as desired, where $K_{19}$ is the raw excess denominator of $\rho_{\mathrm{src}}$). For any rational $x\in[d_0,x_1)$ where $x_1=d_0\frac{P_0}{P_0-1}$, the corresponding unscaled deficit in §6.4 is $r_t'(x)=1-\frac{P_0-1}{d_0}(x-d_0)\in(0,1]$. In §6.4–§6.5, using $c=r_t'(x)/(8D_1)$ yields $L_F(r_t')=C_F/r_t'$ for a positive computable rational $C_F$ depending only on $(M,s_0,h,d_0)$; hence on NO ($v\le 1-\lambda$), taking $c_0=\lambda^2/C_F^2\in(0,1]$ (independent of $x$ and $t$, since $(1-v)^2/C_F^2\ge c_0$):
\[
  R_1^{\rho_{\mathrm{src}}}(x)\ \ge\ R_J^{\rho_{\mathrm{src}}}(x)\ \ge\ r_t'(x)+c_0\big(r_t'(x)\big)^2\qquad\forall x\in[d_0,x_1).
\]
At $x=x_1$, the passive action of §6.1 costs $P_0$ on every input, giving $R_1^{\rho_{\mathrm{src}}}(x_1)=0$. On YES ($v=1$), §6 gives $R_J^{\rho_{\mathrm{src}}}(d_0)=1$.

Now take an integer scale $t\ge 1$ (chosen large in Step 6 after $(s_0,h)$ are fixed) and form the $t$-fold parallel product $\rho_{\mathrm{src}}^{[t]}$ (§7.2), for which $R_J^{[t]}(d_0)=t$ on YES ($v=1$), $R_1^{[t]}(x)=R_t^{\rho_{\mathrm{src}}}(x)\ge t\big(r_t'(x)+c_0 r_t'(x)^2\big)$ for all $x\in[d_0,x_1)$ on NO ($v\le 1-\lambda$), and $R_1^{[t]}(x_1)=0$. Apply Theorem Y (§19) to $\rho_{\mathrm{src}}^{[t]}$ at budget $d_{19}$ (so $[d_0,x_1]\subset[d_{19},1]$ for large $h$), using §19.1's sharp balanced fiber size $L_{19}=2^{S_{19}}$ from the sharp size test (19.2a) with $S_{19}=\lceil t\log(M_0 N_{\mathrm{buf}})/d_{19}\rceil$ and excess denominator $K_{19}^{(t)}\le t K_{19}$ polynomial in $t$ (rather than §19.1's coarse quadratic choice). This produces a finite transitive binary table $\rho_0=(X_{\mathrm{bin}},Q_{\mathrm{bin}},A_{\mathrm{bin}})$ with $m_t=|X_{\mathrm{bin}}|=(M_0 N_{\mathrm{buf}})^t K_{19}^{(t)} 2^{S_{19}}$ and $L_{\mathrm{scale}}:=\log m_t=\Theta(t)$. Put $\tilde{r}_1^{\mathrm{NO}}(x)=R_1^{\rho_0}(x)/L_{\mathrm{scale}}$ and $\tilde{r}_{\mathrm{YES}}(d_0)=t/L_{\mathrm{scale}}$. Because $R_1^{\rho_0}(x)=R_1^{[t]}(x)$ on $[d_0,x_1]\subset[d_{19},1]$ and $R_1^{\rho_0}$ is convex and non-increasing on $[0,1]$, compare $\tilde{r}_1^{\mathrm{NO}}$ with the line
\[
  M_{\mathrm{lin}}(x):=\tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-x),\qquad
  \tilde{r}_{\mathrm{eff}}:=\frac{t(1+\frac{7}{16}c_0)}{L_{\mathrm{scale}}},\quad
  \tilde{s}_{\mathrm{bit}}:=\frac{t(P_0-1)}{d_0 L_{\mathrm{scale}}}\Big(1+\frac{c_0}{2}\Big).
\]
At $x\in[d_0,x_1]$, substituting $r_t'(x)=1-\frac{P_0-1}{d_0}(x-d_0)\in[0,1]$ yields the exact square
\[
  \tilde{r}_1^{\mathrm{NO}}(x)-M_{\mathrm{lin}}(x)\ \ge\ \frac{t c_0}{L_{\mathrm{scale}}}\Big(r_t'(x)^2-\tfrac{1}{2}r_t'(x)+\tfrac{1}{16}\Big)
  =\frac{t c_0}{L_{\mathrm{scale}}}\big(r_t'(x)-\tfrac{1}{4}\big)^2\ \ge\ 0.
\]
For $x_*\in[0,d_0)$, notice $\tilde{r}_1^{\mathrm{NO}}(d_0)\ge M_{\mathrm{lin}}(d_0)+\frac{9}{16}\frac{t c_0}{L_{\mathrm{scale}}}$, $\tilde{r}_1^{\mathrm{NO}}(x_1)=0$, and $M_{\mathrm{lin}}(x_1)=-\frac{1}{16}\frac{t c_0}{L_{\mathrm{scale}}}$. If $\tilde{r}_1^{\mathrm{NO}}(x_*)<M_{\mathrm{lin}}(x_*)$ held, convexity across $x_*<d_0<x_1$ would force $\tilde{r}_1^{\mathrm{NO}}(d_0)<M_{\mathrm{lin}}(d_0)-\frac{d_0-x_*}{x_1-x_*}M_{\mathrm{lin}}(x_1)<M_{\mathrm{lin}}(d_0)+\frac{1}{16}\frac{t c_0}{L_{\mathrm{scale}}}$, contradiction. Since $\tilde{r}_1^{\mathrm{NO}}\ge 0$ everywhere and $M_{\mathrm{lin}}(x)<0$ for $x>x_1$, it follows that on NO:
\[
  \tilde{r}_1^{\mathrm{NO}}(\tilde{g})\ \ge\ \max\!\Big(0,\; \tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-\tilde{g})\Big)
  \qquad\text{for all }\tilde{g}\in[0,1].
  \tag{21.5}
\]

*Step 3 (Asymmetric two-scale metric embedding).* Put
\[
  S^*:=\frac{\tilde{s}_{\mathrm{bit}}}{q-p},\qquad
  c_M:=S^*\big(p+(q-p)d_0\big)-(1-\tilde{r}_{\mathrm{eff}}).
\]
By Step 2, with $(s_0,h)$ fixed large first (fixing $c_0>0$ and making $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ arbitrarily close to $\frac{1-\eta}{1+(1-\eta)d_0}$ and $\frac{1+c_0}{(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}$ arbitrarily small), as $t\to\infty$ the sharp size choice (19.2a) gives $L_{\mathrm{scale}}/t\to(1+\frac{1}{d_{19}})\log(M_0 N_{\mathrm{buf}})$ (since $\log(t K_{19})/t\to 0$), so $\tilde{s}_{\mathrm{bit}}$ approaches $\frac{P_0-1}{d_0(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}(1+\frac{c_0}{2})\approx\frac{1-\eta}{1+(1-\eta)d_0}(1+\frac{c_0}{2})$ and $\tilde{r}_{\mathrm{eff}}$ approaches $\frac{1+\frac{7}{16}c_0}{(1+1/d_{19})\log(M_0 N_{\mathrm{buf}})}\ll 1$; our choice of $\eta$ and $d_0=1/10<1/2$ therefore guarantees both $c_M>0$ and $S^*\frac{p+q}{2}-(c_M+1)=\tilde{s}_{\mathrm{bit}}(\frac{1}{2}-d_0)-\tilde{r}_{\mathrm{eff}}>0$ for all sufficiently large $t$. Pick a fixed positive rational $c_K<\frac{1}{2}\big(S^*\frac{p+q}{2}-c_M-1\big)$, and set integers $K=\lceil 2^{c_K L_{\mathrm{scale}}}\rceil$ and $M_1=\lceil 2^{c_M L_{\mathrm{scale}}}\rceil$.

Define the metric table $T^+$ over $X^+$ with questions $Q_{\mathrm{bin}}$ by
\[
  X^+=\underbrace{\big(X_{\mathrm{bin}}\times[K]\times[M_1]\big)}_{\mathcal{L}_{\mathrm{live}}}\ \sqcup\ \underbrace{\big(A_{\mathrm{bin}}\times[K]\big)}_{Y_{\mathrm{aux}}}.
  \tag{21.6}
\]
Put distance $0$ on the diagonal; on distinct letters at question $q\in Q_{\mathrm{bin}}$, assign raw distance (multiplied by $\Delta_0$ for normalized units): $q$ between two distinct live letters; $p$ between two distinct auxiliary letters; and between live $(x,u,v)$ and auxiliary $(a,u')$, distance $p$ if $u=u'$ and $\rho_0(x,q,a)=0$, else $q$. All off-diagonal entries lie in $\{p,q\}$; because $q<2p$, every triple of distinct letters automatically satisfies the triangle inequality. Let $N_{\mathrm{live}}=m_t K M_1$. Since $|A_{\mathrm{src}}|<|X_{\mathrm{src}}|$ in §6.1, $|A_{\mathrm{bin}}|<m_t$ and $\log|X^+|\le\log N_{\mathrm{live}}+1\le(c_K+c_M+1)L_{\mathrm{scale}}+3$.

*Step 4 (YES-side achievability).* Mode 1 transmits every letter of $X^+$ at zero loss using $\log|X^+|\le(c_K+c_M+1)L_{\mathrm{scale}}+3$ bits. For Mode 2 on blocklength $b$, take a feasible family $\mathcal{B}_0\subseteq X_{\mathrm{bin}}^b$ for $\rho_0$ at budget $d_0$ with rate $\frac{1}{b}\log(m_t^b/|\mathcal{B}_0|)\to R_J^{\rho_0}(d_0)=t$. Map every $w\in X^+$ to $\hat{w}=(\hat{x}(w),\hat{u}(w))\in X_{\mathrm{bin}}\times[K]$ by projecting live $(x,u,v)\mapsto(x,u)$ and auxiliary $(a,u)\mapsto(x_{\mathrm{fixed}},u)$ for one fixed $x_{\mathrm{fixed}}\in X_{\mathrm{bin}}$. A Mode 2 label specifies $u^b\in[K]^b$ and a translate of $\mathcal{B}_0$ containing $\hat{x}^b$ (covering all of $(X^+)^b$ by transitivity of $\rho_0$ without any live/auxiliary flag bit, at rate $\log K+t+o_b(1)\le (c_K+\tilde{r}_{\mathrm{YES}}(d_0))L_{\mathrm{scale}}+1+o_b(1)$). Given $(u^b,q^b)$, the Mode 2 decoder evaluates the $\rho_0$-decoder $(a_1,\dots,a_b)$ for $\hat{x}^b$ and outputs the auxiliary letters $((a_1,u_1),\dots,(a_b,u_b))$. On any posterior $\mu\in\Delta(\mathcal{B}_{\mathrm{Mode2}})$ with marginal live probability $\theta_i$, conditional live marginal $\tilde{\mu}_i$ on $X_{\mathrm{bin}}$, and $\hat{\mu}_i=\theta_i\tilde{\mu}_i+(1-\theta_i)\delta_{x_{\mathrm{fixed}}}$, auxiliary inputs cost at most $p\le p+(q-p)\rho_0(x_{\mathrm{fixed}},q_i,a)$, so $g_{T^+}(\mu_i)\le p+(q-p)g_{\rho_0}(\hat{\mu}_i)$. Summing over $i\in[b]$ via (1.2) on $\mathcal{B}_0$ gives raw cost at most $b(p+(q-p)d_0)$. Time-sharing Mode 1 ($\alpha$) and Mode 2 ($1-\alpha=\frac{d}{p+(q-p)d_0}\in(0,1)$) proves
\[
  \frac{1}{L_{\mathrm{scale}}}R_J^{\mathrm{YES}}(T^+,D)\ \le\ (c_K+c_M+1)-d\cdot\frac{c_M+1-\tilde{r}_{\mathrm{YES}}(d_0)}{p+(q-p)d_0}+\frac{3}{L_{\mathrm{scale}}}.
  \tag{21.7}
\]

*Step 5 (NO-side 1-letter Gibbs + entropy converse).* Fix any $b\ge 1$ and evaluate $V_b(T^+,s^*)$ on the uniform live product prior $\pi_0=U_{\mathcal{L}_{\mathrm{live}}}^b$ at raw slope $s^*=S^* L_{\mathrm{scale}}$. For every feasible $b$-letter upper vector $l$, Gibbs duality at $\pi_0$, the operational characterization (1.3) restricted to $\mu\in\Delta(\mathcal{L}_{\mathrm{live}}^b)$, and entropy subadditivity $H(\mu)\le\sum_{i=1}^b H(\mu_i)$ (with no independence assumptions and no conditioning on $Q_{\mathrm{bin}}^b$) give
\[
  \frac{1}{b}C_b(s^*)\ \ge\ \log N_{\mathrm{live}}+\frac{1}{b}\min_{\mu\in\Delta(\mathcal{L}_{\mathrm{live}}^b)}\!\big(s^* E_\mu l-H(\mu)\big)
  \ \ge\ \log N_{\mathrm{live}}+\min_{\nu\in\Delta(\mathcal{L}_{\mathrm{live}})}\!\big(s^* g_{T^+}(\nu)-H(\nu)\big),
\]
so (8.2) yields
\[
  \frac{1}{b}R_b^{\mathrm{NO}}(T^+,D)\ \ge\ \log N_{\mathrm{live}}+\min_{\nu\in\Delta(\mathcal{L}_{\mathrm{live}})}\!\big(s^* g_{T^+}(\nu)-H(\nu)\big)-s^* d.
  \tag{21.8}
\]
Fix any $\nu\in\Delta(\mathcal{L}_{\mathrm{live}})$ with $U$-marginal $p_u=\sum_{x,v}\nu(x,u,v)$, cluster peak $b_U=\max_u p_u=p_{u_0}$, overall peak $a_{\max}=\max_{x,u,v}\nu(x,u,v)$, and conditional law $\nu(\cdot\mid u_0)$ on $X_{\mathrm{bin}}\times[M_1]$ with peak $a_0=\max_{x,v}\nu(x,v\mid u_0)$. Since $\log K\ge c_K L_{\mathrm{scale}}$ and $\log M_1\ge c_M L_{\mathrm{scale}}$ both appear with nonnegative net coefficients in $\log N_{\mathrm{live}}-H(\nu)$, replacing them by $c_K L_{\mathrm{scale}},c_M L_{\mathrm{scale}}$ only lowers the bound.

*Case A ($b_U\le 1/2$).* Every live answer costs at least $q(1-a_{\max})$ and every auxiliary answer costs at least $q-b_U(q-p)\ge\frac{p+q}{2}$. Grouping into the peak atom vs. the rest gives $H(\nu)\le 1+(1-a_{\max})\log N_{\mathrm{live}}$. Retaining $\log N_{\mathrm{live}}\ge (c_K+c_M+1)L_{\mathrm{scale}}$ explicitly against the ceiling slacks $\log K-c_K L_{\mathrm{scale}}\ge 0$ and $\log M_1-c_M L_{\mathrm{scale}}\ge 0$, using $S^* q>S^*\frac{p+q}{2}>c_K+c_M+1$ yields
\[
  \log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-H(\nu)
  \ \ge\ a_{\max}\log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-1
  \ \ge\ (c_K+c_M+1)L_{\mathrm{scale}}-1.
\]

*Case B ($b_U>1/2$).* Every $u'\ne u_0$ has $p_{u'}\le 1-b_U$. Let $a_{\mathrm{out}}\in[0,1-b_U]$ be the largest single-atom mass outside $u_0$, so $a_{\max}=\max(a_0 b_U,a_{\mathrm{out}})$. Since $q(1-a_{\max})$ and $q-(1-b_U)(q-p)$ do not depend on $q\in Q_{\mathrm{bin}}$, maximizing over $q\in Q_{\mathrm{bin}}$ commutes inside the minimum:
\[
  g_{T^+}(\nu)\ \ge\ \min\!\Big\{q(1-a_0 b_U),\;q(1-a_{\mathrm{out}}),\;q-(1-b_U)(q-p),\;q-b_U(q-p)(1-\tilde{g})\Big\},
\]
where $\tilde{g}=g_{\rho_0}(\tilde{\nu}^{u_0})\in[0,1]$ and $\tilde{\nu}^{u_0}$ is the $X_{\mathrm{bin}}$-marginal of $\nu(\cdot\mid u_0)$. For the entropy, $H(\nu)=h_2(b_U)+b_U H(X_{\mathrm{bin}},V\mid U=u_0)+(1-b_U)H(X_{\mathrm{bin}},U,V\mid U\ne u_0)$, with $h_2(b_U)\le 1$ and $(1-b_U)H(\cdot\mid U\ne u_0)\le(1-b_U)+(1-b_U-a_{\mathrm{out}})\log N_{\mathrm{live}}$. Inside $u_0$, grouping gives $H(X_{\mathrm{bin}},V\mid U=u_0)\le 1+(1-a_0)\log(m_t M_1)$, while splitting $V$ by $a_x=\max_v P(v\mid x,u_0)$ (so $\sum_x P(x\mid u_0)a_x\ge a_0$) and applying transitivity of $\rho_0$ to $X_{\mathrm{bin}}\mid u_0$ gives $H(X_{\mathrm{bin}},V\mid U=u_0)\le 1+(1-a_0)\log M_1+L_{\mathrm{scale}}(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))$. Across both bounds, $\log N_{\mathrm{live}}-H(\nu)\ge (c_K+c_M+1)L_{\mathrm{scale}}-b_U h_{u_0}L_{\mathrm{scale}}-(1-b_U-a_{\mathrm{out}})(c_K+c_M+1)L_{\mathrm{scale}}-2$ where $h_{u_0}=\min\{(1-a_0)(c_M+1),\;(1-a_0)c_M+(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))_+\}$ (since $\log K$ and $\log M_1$ carry nonnegative net coefficients $b_U+a_{\mathrm{out}}\ge 0$ and $b_U a_0+a_{\mathrm{out}}\ge 0$ in $\log N_{\mathrm{live}}-H(\nu)$).

Define $\Phi(b_U,a_0,a_{\mathrm{out}},\tilde{g}):=S^* g_{\mathrm{lb}}-b_U h_{u_0}-(1-b_U-a_{\mathrm{out}})(c_K+c_M+1)$.
1. Whenever $q(1-a_0 b_U)=(1-b_U)q+b_U(1-a_0)q$ achieves $g_{\mathrm{lb}}$, dropping $(1-b_U-a_{\mathrm{out}})$ to $1-b_U$ and bounding $h_{u_0}\le(1-a_0)(c_M+1)$ yields $\Phi\ge (1-b_U)(S^* q-c_K-c_M-1)+b_U(1-a_0)(S^* q-c_M-1)\ge 0$. Whenever $q(1-a_{\mathrm{out}})$ achieves $g_{\mathrm{lb}}$, since $a_{\mathrm{out}}\le 1-b_U<b_U$, replacing $b_U h_{u_0}\le b_U(c_M+1)$ and $q(1-a_{\mathrm{out}})\ge (1-a_{\mathrm{out}})q$ gives $\Phi\ge b_U(S^* q-c_M-1)+(1-b_U-a_{\mathrm{out}})(S^* q-c_K-c_M-1)\ge 0$ (even after noting $q(1-a_{\mathrm{out}})=(1-b_U-a_{\mathrm{out}})q+b_U q$).
2. Otherwise one of the two auxiliary branches achieves $g_{\mathrm{lb}}$, which is independent of $(a_0,a_{\mathrm{out}})$, so $\Phi$ is minimized at $a_0=a_{\mathrm{out}}=0$ with $h_{u_0}=c_M+(1-\tilde{r}_1^{\mathrm{NO}}(\tilde{g}))_+$. If $q-(1-b_U)(q-p)$ wins, dropping $\tilde{r}_1^{\mathrm{NO}}\ge 0$ gives an affine function of $b_U\in[1/2,1]$ whose values at $b_U=1/2$ and $b_U=1$ are $S^*\frac{p+q}{2}-(c_M+1)-\frac{1}{2}c_K>0$ and $S^* q-(c_M+1)>0$. If $q-b_U(q-p)(1-\tilde{g})=(1-b_U)q+b_U(p+(q-p)\tilde{g})$ wins, $\Phi$ splits into $(1-b_U)(S^* q-c_K-c_M-1)+b_U\big(S^*(p+(q-p)\tilde{g})-c_M-1+\tilde{r}_1^{\mathrm{NO}}(\tilde{g})\big)$. By (21.5) and the definitions of $S^*$ and $c_M$, for every $\tilde{g}\in[0,1]$:
\[
  S^*\big(p+(q-p)\tilde{g}\big)-c_M-1+\tilde{r}_1^{\mathrm{NO}}(\tilde{g})
  \ \ge\ \tilde{r}_1^{\mathrm{NO}}(\tilde{g})-\big(\tilde{r}_{\mathrm{eff}}+\tilde{s}_{\mathrm{bit}}(d_0-\tilde{g})\big)\ \ge\ 0.
\]
Hence $\Phi\ge 0$ everywhere, so $\log N_{\mathrm{live}}+s^* g_{T^+}(\nu)-H(\nu)\ge (c_K+c_M+1)L_{\mathrm{scale}}+\Phi L_{\mathrm{scale}}-2\ge (c_K+c_M+1)L_{\mathrm{scale}}-2$ for every $\nu\in\Delta(\mathcal{L}_{\mathrm{live}})$, and taking $\inf_{b\ge 1}$ in (21.8) gives
\[
  \frac{1}{L_{\mathrm{scale}}}R_J^{\mathrm{NO}}(T^+,D)\ \ge\ (c_K+c_M+1)-d\cdot S^*-\frac{2}{L_{\mathrm{scale}}}.
  \tag{21.9}
\]

*Step 6 (Gap and completion).* Comparing (21.7) and (21.9), the bit separation between NO and YES is
\[
  R_J^{\mathrm{NO}}(T^+,D)-R_J^{\mathrm{YES}}(T^+,D)
  \ \ge\ d\cdot\frac{\tilde{r}_{\mathrm{eff}}-\tilde{r}_{\mathrm{YES}}(d_0)}{p+(q-p)d_0}L_{\mathrm{scale}}-5
  \ =\ t\cdot\frac{\frac{7}{16}c_0 d}{p+(q-p)d_0}-5.
\]
Given any prescribed tolerance $e>0$, choose $t$ large enough that $\frac{7}{16}\frac{t c_0 d}{p+(q-p)d_0}-5>2e$ (all constants $c_0,d,p,q,d_0$ are computable from $(M,L,H,D)$), and let $r$ be the rational midpoint between the two certified bounds in (21.7) and (21.9). Then $M$ halts iff $R_J(T^+,D)<r$ (and even $R_J(T^+,D)<r-e$ on halting versus $R_J(T^+,D)>r+e$ on nonhalting). This proves $\Sigma^0_1$-completeness of $R_J<r$, $\Pi^0_1$-completeness of $R_J\ge r$, and uniform $0'$-hardness of bounded-error approximation on $\mathcal{M}_{L,H}^{\mathrm{metr}}$ for every fixed $0<D<L<H<2L$. $\square$

The script `check_cutpoint_separation.py` independently verifies with exact rational arithmetic the fixed-cutpoint size cutoff, finite two-scale metric witnesses (including triangle inequalities), failure of uniform cloning at $0<D<L$, exact convexity bound (21.5) and YES/NO inequalities (21.7)–(21.9) across parameter regimes, and concrete small tables via `finite_cuts.py`.

---

<a id="appa"></a>

## Appendix A. Acquisition and replay record

This audit is pinned to ten immutable Git blobs of `20171806011/EM-FloatFormer`. No live checkout is a premise. Only the following branches supplied artifacts:

* `research/dec27-completed-math-results` at `6d16c16ed44dd0d370e15e6b01f50013b9d626d7`, the six U/E/M/J and repro files under `research/dec27-completed-math-results/theory-a/`.
* `research/theory-a-minimum-memory` at `55aa37bb23cc89b21564b813efc8e8e6d6e1a251`, four files under `research/theory-a-minimum-memory/`.

`repro/acquire_sources.py` uses `gh api` Git commit, recursive tree and blob GETs. It verifies a complete tree response, path, blob type, size and Git object ID, uses binary writes and refuses to replace different content. The full repository coordinates, tree and object IDs are in `source_archive/MANIFEST.json`. Its SHA-256 is `afa1fab37ef65ca1567f5373a8d40047ce98f45d7b857049474fc90a214821b9`. The offline checker pins that digest and reconstructs all ten Git blob hashes and SHA-256 values. This is reproducibility at a named revision, not an assertion of authorship, signature validation or identity with future branch tips.

| File | Bytes | SHA-256 |
|---|---:|---|
| `EMFA_A.typ` | 73230 | `00856cb028a4f536ce9d6d160394892f01f550bb25febda7ea92aff3ca375f7f` |
| `EMFA_E.typ` | 62533 | `d6dba9970d9073d4806468d44ccb13ae662ad5575f8df312a9f3be694ea31d6b` |
| `EMFA_J.typ` | 137795 | `e1256be800dec6ccce416c007b954556a1f1f8e225bbe65c4ab4a5d00634be57` |
| `EMFA_J_repro.zip` | 1041215 | `f6b067648939982cb1dbbcff98afc77c5d5576df5bf0218ad63f13c966463a83` |
| `EMFA_M.typ` | 179389 | `e4a69cd3fd9d54d653053a9267736650d4cd27d53daaf85224093af99e9c84df` |
| `EMFA_M_repro.zip` | 2477982 | `983710ecc871865442ee471a90b6f211ae6646d3e93f3e75fc3473d31f114cf1` |
| `EMFA_U.typ` | 80883 | `6ec057c65c1bc88f9ffcd9aabb812155fdbd1abf2db7d0f4d38b9a0dd4bad318` |
| `EMFA_exact.py` | 9128 | `135dbd7c2fde734c8dbd28c8fcfc876395cafba2a2a13d62685a0f5b8fb6d7a9` |
| `EMFA_verify.py` | 16248 | `efadf762923b29a17f4b55d557eccfaa1811e2e5722f6d154481447cab44a154` |
| `README_zh.md` | 4699 | `81c26b8a867dc394d319a83b9ebd95edab4de64ec224bad2fc5589a2b9fcfad6` |

**Windows replay.** Local execution used Windows CPython 3.12.7 with assertions, isolated imports, UTF-8 and bytecode writing disabled. The two zip files are flat and have no duplicate paths. CRC and all internal SHA-256 entries (41 in M and 24 in J) match. The three M-bundle Typst sources and the J-bundle J source are byte-identical to the separately fetched ones. The verifier extracts only the required files in a new temporary directory under the workspace for each mathematical program. It obtains the test plan by reading the immutable original wrappers and verifies coverage of all `verify_*.py` programs. The old A scripts are also run on their built-in cases, checking successful exit and nonempty output, **not** asserting equality to a nonexistent external receipt.

The original `check_bundle.py` wrappers do **not** pass unmodified on this Windows installation: the first regenerated M and J JSON files differ in LF/CRLF transport (`bounds_checks.json` and `verification.json`); `verify_structure.py` also uses the POSIX-only `resource` module. This is not a pass of the native wrappers. Run `python -IB -X utf8 repro/check_sources.py --native-diagnostic` to inspect this separately. The official offline replay here uses `repro/platform_io.py` in the isolated child: LF for text writes and stdout, including the matrix-certificate child, and an `os.times` adapter only for child timing. It does not edit the original code, expected JSON, predicates, thresholds or assertions. The timing/host receipts are not expected to be byte-reproducible.

All **15 mathematical results** (9 M and 6 J) were regenerated with this transport and matched the archived bytes, not merely the text “PASS”. `stages/M0_replay.json` gives the program names, output files, counts and hashes. The total **3,938,338** counts the supplier's check calls; these are neither independent samples nor a proof of an infinite reduction. The new audit and adversarial tests are separate.

**Graph and review coverage.** `stages/M0_dependency_graph.md` and `.json` cover 41 U, 32 E, 87 M and 58 J numbered sections, four front matters, all 4,138 nonblank physical lines and 123 printed statement and proof anchors. The DAG separates definitions, local proof units and completing sections. It is curated at proof-unit resolution; a line address inherits its scope, not a claim of automated inference of formula-level dependencies. Independent line-range referee notes and the correction register below supply the semantics. The graph checker tests coverage, acyclicity, numbering, source line digests and selected inclusions and exclusions of hard premises. It does not certify mathematical truth.

---

<a id="appb"></a>

## Appendix B. Adversarial audit of the proposed proofs

**Disposition: A, with explicit qualifications and local repairs.** The undecidability reduction is real in the model (1.1), conditional only on a genuine external undecidable source; it is not inferred from the failure of a short formula. The gapped source needed by the manuscripts is **S**, verified at the interface in §2.1. The new exact equalities and second-level lower bounds depend on §§2.2–6, **not** on passing the supplied experiments. No result about a different physical model, a numerical implementation, or any unfinished manuscript is a premise.

### B.1 Audit ledger and dependency boundaries

All source references below are to physical lines of the pinned raw Typst, not pages of an evolving PDF. The detailed line ledgers are part of this audit:

| Ledger in `stages/` | Scope | Where to look first |
|---|---|---|
| `M1_U_referee.md` | U §§01–41 | 115–335 multi-score action extraction; 339–513 sparse directed peaks; 550–739 uniqueness and two-score variant; 812 onward diagonal arguments |
| `M1_E_referee.md` | E §§01–32 | single signed score, two different regularizations, binary load repair, recovery, fixed cut, estimates |
| `M1_M_referee.md` | M §§01–87 | information bridge, pressure and entropy interfaces, positive classes, higher arity and short-block transfer; §81 imports U/E |
| `M1_J_referee.md` | J §§01–58 | exact finite games, compactness and uniformity, indistinguishable prefixes and curve examples, operational counts |
| `M0_dependency_graph.md`, `.json` | every numbered unit and named anchor | proof use versus dependence on a later completion; auxiliary external inputs separately typed |

The references in the ledgers to open problems or intermediate investigations describe the **source or review stage**, not the results of §§2–20. In particular an early provisional equality supplement discussed in one ledger is superseded by Theorems H and F. All sections are accounted for; the unit DAG is a coverage check, not a proof checker. Here is the independent route through the critical steps, including the estimates most likely to change the verdict.

* **J is not a proof of uniform undecidability.** Indistinguishable prefixes for two tables need not hide their different full rational descriptions. Even a single nonattained infimum can be computable. Uniform convergence on fixed input-size compacta need not have a computable modulus in the size. §8 gives the finite bridge without assuming such a modulus.
* **M is not a second independent proof of S.** Its aggregate pressure encodings are quantitative; its entropy-region implications have directions and, in some cases, independent hypotheses. M §§15,35,52 use separate outside results for ancillary claims; none enters this monograph's hardness or positive classification. In particular the constrained entropy-face assertion in §35 is treated conditionally, not as an independently reproduced formal proof. M §§81–82 import already-hard ingredients. Its all-graphs formula does have an independent direct proof, §9.
* **U and E are not independent empirical confirmations.** They share the action problem. U distinguishes score indices by unequal endpoint probabilities. E requires a different argument: just summing signed checks could destroy the very inequalities from which one recovers the action. §12 proves the one-score route including the proportionate estimate at a fixed cut. Neither of their gapped sandwiches places a hard instance **at** equality.
* **No circular proof of the source.** We do not reason from the difficulty of the rate to that of finite permutations and back. S starts at the game theorem. Arbitrary finite rational-valued challenge mixtures can be flattened by taking the joint list of words and their conditional mean score at one and the same vertex. Boolean conjunction suffices for perfect completeness and a one-sided gap, and is what the new exact construction uses.

### B.2 U: the multi-score route independently checked

Use unnormalized sums over sites, normalized Hamming distances, and log base two. Given symmetric zero-diagonal scores $W_j$, let
\[
 \Psi(F)=\max_{u,v\in F,j}\sum_i W_j(u_i,v_i),\quad
 P=\sup_{n,F\ne\emptyset}(\log|F|-\Psi(F))/n .
\]
The zero diagonal implies $\Psi\ge0$ even for signed scores. The index is common along the **whole** pair. Taking a maximum separately at each site would define a different pressure.

**U 159–335.** For a test with word set $\mathcal W$, form a finite set of formal words including $1$, generators, inverses and prefixes. Include relations for prefixes, formal inverses and $u=u\cdot1$. In each of $M$ groups use two raw bits and two copies per formal word ($1$ is raw). At each site store a common marker of two ternary colors per tested word; $I_w$ tests equality of these colors. Append $A h(I)$ free bits where $h$ is the test score and $A$ clears its denominators. Use the marker discrepancy, the two signs of each copied-minus-raw XOR difference, both signs of the difference of the composition mismatches, a fixed-point discrepancy masked by $I_w$, and both signs of the three color-transport differences. More explicitly, writing $D_{u,r}$ for the bit XOR between two records in copy $r$, the composition check compares
$[D_{u,1}\ne D_{v,2}]$ with $[D_{w,1}\ne D_{1,2}]$ for $u=vw$.
With agreeing markers the last two checks use $I_w[D_{w,1}\ne D_{1,1}]$ and $[b_w=j]D_{w,1}-[c_w=j]D_{1,1}$; mask marker-dependent terms to keep the score symmetric on unequal markers. All sums are multiplied by $L$. A genuine finite action copies raw strings by $P_{\pi}x(i)=x(\pi^{-1}i)$, transports the second color from the first, and colors each nontrivial cycle properly with three colors. Every sum is zero on any pair and there are $2^{n(2M+A v_0)}$ words for action score $v_0$.

Conversely only families of log size $\ge 2Mn$ and $\Psi\le n\log |Y|$ need attention, $Y$ the record alphabet. Take $L\tau\ge\log|Y|$. All tests then hold up to $\tau$ in mean. Fix the most common **whole marker word**, losing at most $nf_q(\tau)$ bits, $q$ the marker count and $f_s(x)=h_2(x)+x\log(s-1)$ (zero for a singleton). After fixing all raw bits, each other copy lies in a radius-$n\tau$ ball by the two-sided isometry test. Hence for raw projection $B$, average retained marker reward $r_0$ and $l$ formal words,
\[
 \log |F|/n\le (\log |B|)/n+A r_0+E_0,\qquad
 E_0=f_q(\tau)+2M(l-1)h_2(\tau)\le1.
\]
Some group's two raw columns have joint projection of log size at least $n(2-\delta)$, $\delta=(A+1)/M$. Select one complete representative per point, extend to the full cube by nearest point. Uniform on this projection has entropy deficit at most $n\delta$. Sequential maximal coupling to fresh fair bits costs normalized expected total distance at most $\sqrt\delta$ by $1-h_2(p)\ge2(p-1/2)^2$ and Cauchy–Schwarz. Nearest point does no worse. The resulting maps $F_{u,r}$ are **fixed before choosing a coupling**. For any coupling of two uniform cubes their expected output distance differs from the input distance on column $r$ by at most $\theta=\tau+2\sqrt\delta$.

For completeness, in the orthonormal sign-monomial basis let $W_0$ be mean squared constant coefficient and $W_1$ mean energy on singletons of the designated column. Independence gives $W_0\le2\theta$. With independent bit pairs of correlation $1/2$ on that column and $0$ elsewhere,
\[
 1/2-2\theta\le W_0+W_1/2+(1-W_0-W_1)/4,\qquad 1-W_1\le14\theta.
\]
For one output sign $f$ let $Z=\sum a_j X_j$ be this first projection, $e=1-\sum a_j^2$. Pairings give $E Z^6\le15$. Expanding fourth moments and using $Z^2-1=(Z-f)(Z+f)$ gives
\[
 e^2+2((1-e)^2-\textstyle\sum a_j^4)=E(Z^2-1)^2
 \le\sqrt{e E(|Z|+1)^6}\le\sqrt{512e}.
\]
Since $\max a_j^2\ge\sum a_j^4$, the nearest signed bit has error at most $7\sqrt e$, hence average at most $\alpha=7\sqrt{14\theta}$. Flip all unused bits. The rounded outputs do not change, so at most a fraction $\theta+2\alpha$ were unused; reassign the duplicate slots to them. This yields signed permutations with error at most $\beta=\theta+3\alpha$, using identity on raw inputs.

For fixed shifts $z_1,z_2$, uniform input and its translate remain uniform. Output XOR cancels signs and each replacement costs at most $2\beta$. With $\kappa=\tau+8\beta$ the composition distances of the two pairs of shifted permutations differ by at most $\kappa$. Choose $z_2=P_{w,1}z_1$ and average over uniform $z_1$: unequal read indices differ with probability $1/2$. This gives permutation distance $\le2\kappa$ to the formal product, then $\le4\kappa$ after aligning the copies. Bi-invariance and telescoping along prefixes give distance $\le8|w|\kappa$ to the true word, **including** inverse errors. False fixed points cost at most $2\kappa$ by a uniform shift. For a missed point put $p=\pi_w^{-1}$. In the color-$j$ test take the shift supported on $p\{b_w=j\}\setminus\{c_w=j\}$. This bounds incorrect transported color by $3\kappa$ over all colors. Thus
\[
 r_0\le v+\kappa\sum_w(5+8|w|),\qquad
 2M+Av\le P\le2M+Av+2 .
\]
Indeed take $M=(A+1)2^{4p}$, $2^p>1201A\sum_w(5+8|w|)$, $\tau=2^{-s},s\ge2p$, then increase $s$ for $E_0\le1$. The elementary bounds give $\kappa\le1201\,2^{-p}$; $L$ is chosen last. There is no selection using the unknown optimal family. A dummy test bit may avoid empty notation. The cyclic embedding of §12.5 works simultaneously on all tables: all use the same bad pairs, and the same projection costs at most one bit in pressure. Denote the cyclic $P$ by $P'$.

**U 339–513: why the tags do not leak.** Write $m$ for cyclic size, $B$ for an absolute score bound after embedding. Choose distinct $1/3<p_j<1/2$ near $1/2$; let $a$ be minimum spacing in $0,p_j,1/2,1-p_j,1$ over all indices, $b=a/100$. Choose successively
\[
 \begin{split}
 &0<\delta<1/2,\ f_m(\delta)<1,\qquad \gamma=2\xi/b^2<\min(\delta/4,1/(2B)),\\
 &\ell\xi>\log m+1,\quad T=2^\ell,\quad D_*\ge B,\quad
 t_0=(\log m+\ell+1)/D_*<1/2,\quad f_T(t_0)<1,\\
 &E=2D_*/\delta,\qquad (D_*+E)/C<b,\quad C>(\log m+1)(B+1).
 \end{split}
\]
Here $D_*$ is a penalty, **not** normalized distortion. The letters are $(x,t,z)$, $t\in[T],z\in[2^C]$. Ask ordered distinct pairs with prices $(C+W_j)/p_j,(C+W_j)/(1-p_j)$, each action charging its own endpoint only. Also ask same-$x$ pairs with both prices $2(C+D_*[t\ne t'])$. Use raw budget $C$, divisor $4C$. Refusal at $4C$ is dominated. By taking $p_j$ sufficiently close initially and $C$ sufficiently large last, all positive normalized prices lie in the desired open interval about $1/2$ and below one.

From a base family thin greedily at distance $\delta n$ (loss at most $n$ bits), then give distinct records tag words coinciding at most $\xi n$ times per pair. For each previously assigned record the forbidden fraction is at most $2^nT^{-n\xi}$, and there are at most $m^n$ trials to avoid. Append every $z^n$. For **any** posterior on the result let $\mu$ be its record marginal and $p_i$ its $(x,t)$ marginal. With $d_i=\sum p_i^2-\sum\mu^2$, the total $\sum_i d_i\le n\xi$ counts collisions of distinct records. At most $n\gamma$ sites are bad, $d_i>b^2/2$. A high site has Bayes cost $g_i\ge C-E$. At a maximizing question each endpoint must have mass at least its peak proportion times $(C-E)/(C+D_*)>1-b$. Thus the posterior on letters differs from the ideal peak by at most $b$ in total variation.

At a good high site project the ideal peak to $(x,t)$ (it may collapse), and lift each target point to the heaviest record projecting to it. If the heaviest mass within a group is $m_u$, then $\sum_u p_i(u)(p_i(u)-m_u)\le d_i$. Thus at most $\sqrt{2d_i}\le b$ of the mass inside the two groups fails to be represented, and at most $b$ lies outside. The lifted peak is within $3b$ of $\mu$. All such lifts agree because two different ideals differ on a singleton by at least $a$. There are two cases.

1. A pure or unequal ideal has **no** subset of mass strictly closer than $a$ to $1/2$. Even at bad sites an equal question cannot exceed $C$: doing so requires distinct tags and both endpoint masses $>C/(2(C+D_*))$, forcing one projected group within $b$ of $1/2$, impossible. At good high sites the common unequal ideal specifies one pair of records and one $j$, so $g_i\le C+W_j$ there. For a pure ideal the bound is $C$ because the endpoints project together. At low sites the same bounds hold. Bad high sites can exceed this bound by at most $2B$. Therefore the total is $\le nC+\Psi(F)+2n\gamma B$.
2. For a fair two-record ideal the records must have the same $x$ at each good high site, yet differ on more than $n\delta$ sites. Thus at least $n(\delta-\gamma)$ are low, also true if there are no good high sites. The total is at most $n(C+D_*)-n(\delta-\gamma)(D_*+E)\le nC$.

This deals with the potentially fatal $D_*$ charge **without** assuming $\gamma D_*$ small. Put $p=\Psi(F)/n,h=(\log |F|)/n$. Repeat the family $r$ times and append $\lceil rn(p+1)/C\rceil$ fully fixed positions, so every posterior now passes, including those correlated across blocks. Counting translates, the excess over $\log m+\ell-h+p$ is bounded in the limit by $2+(h-p-2)(p+1)/(C+p+1)\le3$.

Conversely, inside any feasible label group by projected words $u=(x^n,t^n)$ with fiber $Z_u$ and deficit $d_u=nC-\log|Z_u|$. Couple the uniform tag words of two fibers sequentially by minimizing coincidence conditional on each pair of histories. For single-site laws $p,q$ the least possible coincidence is $b'=(\max_i(p_i+q_i)-1)_+$. Indeed the off-diagonal transportation cut has no shortage for any subset of at least two rows, and the singleton shortages give precisely this value. Equivalently choose a maximum off-diagonal flow, which exists by compactness; if no augmenting path remains, its reachable set yields a cut of the same capacity. For $r=(p+q)/2$ use concavity and, if $b'>0$, $t=1-\max r$:
\[
 (H(p)+H(q))/2+Cb'\le H(r)+Cb'
 \le C+h_2(t)-Ct\le C+\log(1+2^{-C}).
\]
The zero case is immediate. Chain rule on each **own** history gives expected coincidence cost at most $(d_u+d_v)/2+n e_C$, $e_C=\log(1+2^{-C})<1$. Apply the posterior condition to the two full words in ratio $p_j:1-p_j$ first, then take the coupling expectation. Only identity of a full letter can waive the baseline $C$ and then $W_j=0$. Thus the score sum is bounded by this same expression. For $x^n=x'^n$ a fair test similarly bounds $D_*$ times the tag Hamming distance. In bucket $k=\lceil d_u/n\rceil\le\log m+\ell$ there are at most $2^{n(P'+k+e_C)}$ original words, at most $2^n$ first tags per original by the ball bound, and $2^{n(C-k+1)}$ second tags per fiber. For larger $k$ the trivial projected count suffices. Hence **each** label has size at most $(C+1)2^{n(P'+C+3)}$. Together,
\[
 H-Av-6\le R_J\le H-Av+3,\qquad H=\log m+\ell-2M .
\]
With S and $A\lambda>2(e_0+7)$ the threshold $H-A+A\lambda/2$ separates halting on the low side from nonhalting on the high side by strictly more than $e_0$. This proves U's central assertion. The extra error is fixed, not a vanishing all-purpose bridge to equality.

### B.3 E, M and the quantifiers

E removes the repeated-pair and unequal-price requirements. Our §12 supplies the full proof, rather than invoking E as a lemma. Four checks matter in this transition.

1. A small **one-sided** bound on a signed sum need not constrain each summand. Conditioning in §12.2 first bounds the variation of the large linear term, then suppresses large coordinate Fourier correlations after accounting for the entropy loss. These operations may not be interchanged for free.
2. The tiny cross term contributes an error proportional to the unknown mismatch of the best permutation maps. The linear rounding and decreasing-weight repair in §12.3 are necessary to absorb it. Simply using the square-root rounding from U at that point does not justify division by the tiny coefficient.
3. Use all shift directions **after** fixing the maps. Nonzero signed matrices have detectable rows; distinct binary weights prevent lower terms from hiding the largest nonzero coefficient. Missing as well as spurious fixed points are tested. No isometry theorem for maps defined only on a nearly full projection is assumed.
4. The lower bound at a fixed threshold requires losses proportional to the active fraction. A constant-bit additive error divided by a very large block scale is not by itself a proof at a prescribed small cut. §12.6 includes the fractional bound; §6 uses a different active/passive construction with exact contact.

M's maximal-label loss language and information regularization must be kept separate. In particular, in $R_b$ minimize over channels with an **average** constraint for a fixed prior; optimize over that prior; only then take long blocks. In $K_n$ the original constraint holds for each pair of strings, not in mean under that prior. The two limits agree by the two inequalities of §8, not equality of finite labels and information values. M's hardness transfer from short-block information gaps at a positive threshold does not decide the zero-gap predicate by substitution. §10 supplies a different argument at zero.

**Adversarial checklist.** These conclusions survive arbitrary lengths, nonstationarity, and deliberate sacrifice of $o(n)$ sites: every converse starts on an arbitrary feasible label, or an arbitrary attainable decoder loss, and charges such sites against an explicit average. On the constructive side the test is quantified over **every** posterior, not only uniform counting. In particular correlation of a decoder's private random coins across sites cannot lower a linear marginal risk, but replacing it by deterministic actions without proof would be wrong. Constant unit refusal can be deleted; a cheaper refusal is a genuine extra column. The cover may overlap. The action words are finite permutations, with no imposed cyclic temporal boundary: the cyclic embedding checks carries in the *alphabet*, not in the time index. Repetition is used only to obtain achievability or remove a subexponential prefactor. Neither a summable exception set nor exchanging a supremum and a limit is assumed. Padding pays a ceiling at finite length. Strict versus weak loss, a separate per-position guarantee, and strict versus weak rate cuts have three different answers (§§1, 7, 8).

### B.4 Corrections and explicit failed shortcuts

* **S and approximation of probabilities (U 153).** Perturbing a challenge law in total variation by $\epsilon$ changes each model score and its supremum by at most $\epsilon$. It does not on its own preserve exact completeness at one. For a gap use the adjusted endpoints $1-\epsilon$, $1-\lambda+\epsilon$ with $2\epsilon<\lambda$. For exact completeness take the Boolean construction of §2.1 instead; no support of a general computable distribution needs to be inferred.
* **Maxima at a weak budget (U 536–540 and parallels).** A minimum under a moving prior is not handled by compactness of the feasible graph alone if one needs upper semicontinuity of the value. At positive budget, mix the witness with an exact channel by arbitrarily small positive weight to obtain strict feasibility, then vary the prior. At zero use zero-loss rows for every input of zero prior as well. §8 avoids a discontinuity assumption. Row rounding for a type distributes the deficit to the cheapest *distinct* cells of positive fractional part; the fractional parts form a feasible point of the same capped simplex. This keeps the weak inequality, not just a nearby budget.
* **Global permutations of the action columns (U 550–606 and E cyclic variants).** The rate proof uses invariance of $g$ under a transitive input action. Equivalently for these realizations one can choose action relabelings per question. A stronger common permutation for all rows is impossible for an alphabet of order divisible by four with a unique endpoint question per unordered pair and exactly two nontrivial endpoint columns. Indeed an input automorphism determines the question permutation and then the common action permutation uniquely. Transitivity forces group order divisible by four. The kernel on the two columns has even order, hence contains a nonidentity involution by inverse pairing. A pair of inputs swapped by it has a fixed question, whose two column supports cannot both remain fixed. Already four letters with constant distance $1/2$ exhibit the obstruction. Odd cyclic embedding, odd first-tag count $2^\ell+1$ and odd field in U permit consistent orientation by opposite differences if global actions are desired; one uses the actual size logarithms with slack. This does **not** retain a power-of-two order. No stronger symmetry claim is needed.
* **M 412, numerical endpoint.** For the strengthened integral define $\beta=\beta(d)$. At $L\ge1$ the cap for $0\le t\le\beta$ becomes $\min(1,\beta+t(L-1))$, not always one beyond $1/\beta$. With one Hamming question on two equiprobable inputs, the lower hull through $(0,0),(1/2,0),(1,1/2)$ gives $\beta(1/4)=3/4$. At $t=1/8$ the cap at $4/3$ is $19/24$, reaching one only at $3$. Truncating here would give a weaker lower certificate. Repair: $t=\beta$ gives the candidate $\log(1/\beta)$ by integrating the cap $\min(1,\beta L)$. If $\beta=1$ this suffices. Otherwise choose dyadic $\tau<\beta$ with $\sqrt\tau<(1-\beta)/2$ and $(1-\beta)\log(1/\tau)/4>\log(1/\beta)$. For $t\le\tau$ the interval $[1,\tau^{-1/2}]$ alone exceeds that candidate, including the infinite case at zero. For the remaining slopes integrate to $L_{\max}=1+(1-\beta)/\tau$; omitting $(0,\eta)$ costs at most $\eta/\ln2$. Use a slope grid with Lipschitz bound $(1+L_{\max})^2/(\eta\ln2)$ on the retained interval. This repairs evaluation, not the valid inequality.
* **M's archived LP helper, not the graph theorem.** At `matrix_certificate.py` lines 39 and 80–88, `points` discards even a zero-normal inequality with a **positive** bound. With the six inputs $0,\dots,5$ use one unit-price pair question for each edge of $K_3\sqcup K_3$ on consecutive triples (the two actions cost one only at the respective endpoints). At threshold one the nine maximal independent sets are the cross pairs, all tight. The first six tried omit vertex 5. Dropping its constraint $0\ge1$ leaves spurious feasible points of total weight three; the later guard raises `ValueError: invalid cover`. The correct fractional number is three: use $(0,3),(1,4),(2,5)$ each of weight one, with dual weight one on the first triangle. First reject every system containing a zero-normal inequality of positive bound; only then may all remaining zero normals be discarded. `check_inherited_cover.py` reproduces the failure, applies this repair **in memory**, and independently verifies the resulting certificates. For this failure six vertices are necessary: a basic optimal cover uses at most $n$ tight sets by rank and complementary slackness. The first feasible trial exists at size $\min(n,\#\mathrm{tight})$ by adding zero weights. A too-early exception must therefore omit one vertex on a trial of $n$ distinct tight sets, still maximal independent on deleting that vertex. For $n=2,3,4,5$ the maxima of this count on $n-1$ vertices are $1,2,3,4$ by exhaustive enumeration. The archived five successful examples do not fail, nor is there a false affirmative here. No archived bytes were edited.
* **M 1257, endpoint of scales.** The midpoint prescription for a fixed set of edges is a minimum over nonnegative scales. If all its prices vanish, the value at zero may only be an infimum over strictly positive scales. Discard the degenerate graph or use arbitrarily small positive scales.
* **J 1258, local charge.** The inference of at most 42 per individual active B is unnecessary in the mismatch case. Allow 48 ($36+12$); for $j\ge2$ true B's and at most one reported B, the aggregate extra cost is bounded even by $12j+18<8191(j-1)$. For $j\le1$ allow $48+2\cdot36$ on a mismatch. This absorbs the issue without a change of thresholds.
* **J 1030 and the archived verifier.** `verify_full_curves.py` checks the right endpoint against $1/2$, weaker than the stated $1/16$. The additional check on the three actual decimal strings treated as exact rationals gives $0<l<s<r<1/16$ in each. The witnesses survive. This is distinct from the transport correction in Appendix A.
* **Testing only pairs is unsafe in general.** With two inputs and equal endpoint price $9/16$, take the four length-three even-parity words and $D=1/4$. Every distribution on at most two words costs at most $9/16$ in total, yet the uniform distribution costs $27/32>3/4$. The pair inequalities used in converses do not by themselves prove feasibility. Conversely, a test at just the uniform law on a family may miss a concentrated high-cost subfamily: for one Hamming question on a three-word binary family $00,01,10$, the uniform Bayes sum is $2/3$ but the fair posterior on $01,10$ costs one.

The finite checks in `repro/` include these counterchecks and independent arithmetic from the specialist reports. They are not substitutes for the uniform estimates. The two whole-manuscript reviews are separate from the topical reviews.

### B.5 What changes beyond the source snapshot

In particular, do not extrapolate the limitations of a particular encoding to the full model. The U/E fixed-error arguments are not proofs concerning the computability of **one** number; §§13–16 and 20 supply that missing distinction. A two-action metric family with shrinking margins is not by itself a zero-gap completeness theorem. Exact contacts in §§6–7 and 18 use different, nonmetric tables. The positive loss, fixed-rational-price and visibility results in §§8–11 and 19 distinguish finite witness size from the number of actions. In §20 the recognition levels refer to unrestricted tables and to the stated reductions, not to the task of diagnosing a particular finite cut by looking only at its graph. The strict decision, fixed-visibility separation and finite-attainment lower bounds also have elementary counter-program proofs independent of the outside gap theorem. These are additional results, not claims that the original proofs already established them.

---

<a id="appc"></a>

## Appendix C. Proof and code map

### C.1 Directions of dependence

* The model and elementary tools of §1 give finite covers and the all-posteriors criterion. The finite-test gap S uses the outside game theorem **only** in §2.1. H uses S, not P or F. Ordinary induction and an effective local rule compiler give both directions of H.
* P uses §§1, 3–5 for **arbitrary** test values $v$, without invoking their computability or hardness. The interface is two inequalities and a construction when $v=1$. F changes the buffer and adds a passive column, using the entropy arguments and the **linear** extraction estimates before substituting the square root. The exact lower bounds in §7 need H and F; the strict hardness and approximation proofs there need only S and a quantitative gap. The approximate binary transfer in §7.3 does not establish equality.
* §§8–9 are positive mathematics independent of S. §10 uses the price and entropy estimates of §§3–6, **localized** to a possibly very thin subset of positions, the gap S, and the finite bridge of §8. §11 needs §§1, 8–9 only. §12 is a second route to gap hardness from S with a price restriction not achieved by F; it reuses elementary permutation and rounding arguments, not the correctness of the F reduction.
* Appendix B gives the U route, not a hidden premise of P. The original E metric argument is rederived in §12. The ancillary outside hypotheses for M are not premises of these reductions. Inspect the four source ledgers for the other source statements, and the two full audit reports for the independent assessment of the assembled work.
* W uses S in its precise gap-$1/2$ form for a **single** test value with a specified degree. The discounted counter and finite-clock estimates in §§13.2–3 themselves require no S. V (§§14–16.4) uses §§1, 3–6, 8 and the projection argument of §10.3, and applies to **any** finite rational score. Combining W and V gives §16.5. The interval variant uses the same exact entropy contact.
* S₁ and the counter compiler (§17.4) are elementary. The fixed-shape proof X applies the weighted version of V and a further entropy estimate, using S₁ for the strict section and S₂ (which needs S) for second-level hardness. §18.7 uses S₁, not S; the stronger margin guarantee of §18.8 uses S. The exact binary transfer Y works at every block size, preserving the earlier hardness statements with growing dimensions. Its proof from §§1, 4 and 8 does not require any hardness result. The direct three-action example in §19.5 requires only §§1, 8–9.
* Z uses **exact size** in V. The stopped-tree argument, finite-block recognition hardness and least attaining block obstruction are independent of S. The mixed-index sparse-digit construction, the combined line of §20.7 and the third-level lower bounds use S. The proofs do not require empirical regularity in an unknown sequence of larger finite models. The scaled-guard construction in §20.8 is an exact rational extension of any finite table, using §18.7 (without S) for its $0'$ critical-scale lower bound.
* `Metr` (§21) embeds general normalized tables via §19 (for fixed two-price metrics) and §1 (independent tags) at $0<L<D<H\le 2L$, preserving the respective S-dependencies of the underlying §7, §18, §19 and §20 reductions; §21.2 uses §19 at $d=1/2$ and §7 (requiring S for fixed-error hardness when $\sup_t t\eta(t)=\infty$); §21.3 omits the binary lift to embed fixed-dimension reductions of §18 and §20 in $[L,H]$-metrics and derives the critical-scale $1/2$-error threshold from §18.7 without S. For the fixed-vs-input cutpoint separation below $L$ (§21.5, $0<D<L<H<2L$), fixed-$r$ decidability and $D=0$ use only §8.1/§21.1, while the input-cutpoint $\Sigma^0_1$/$\Pi^0_1$-completeness and constant-error unapproximability embed the §7.5 source curve (Theorem F, conditional on S via §2.1) through §19.1's sharp balanced fiber size `(19.2a)` and an asymmetric two-scale metric construction verified by §§1, 8.

### C.2 One command, offline

From the workspace root in Windows PowerShell, using CPython 3.12:

```powershell
python -IB -X utf8 repro/run_all_umt2.py
```

The runner requires assertions. The child processes use isolated imports, disabled bytecode and UTF-8. It runs all 40 verification stages: the release inventory, both deterministic monograph builders (`build_umt2_monograph.py --check` and `build_umt2_html.py --check`), the v2 dependency atlas (`729` nodes, `1,601` edges, `27` slices, `21` side sinks), the local certificates and promoted §19.6/§20.8/§21 checkers, and **regenerates** the supplier's fifteen mathematical outputs under the adapter documented in Appendix A. It does not call a network API. Temporary children use fresh directories inside the workspace. The validation is deterministic; timings, host names and paths are not proof data. The developer option `--review` runs the same numerical, proof-input and replay checks without requiring final release seals from the two reviewers; it is **not** the release command.

```powershell
python -IB -X utf8 repro/build_umt2_monograph.py --check
python -IB -X utf8 repro/build_umt2_html.py --check
python -IB -X utf8 repro/check_dependency_graph.py
python -IB -X utf8 repro/check_reduction_compiler.py
python -IB -X utf8 repro/check_game_bridge.py
python -IB -X utf8 repro/check_cutpoint_separation.py
```

The manuscript is built in numeric order from `stages/M2_*.md` and `M3_*.md` (through `M3_99_metric.md`, §§1–21), with the staged title and appendices explicitly listed in the builder; `build_umt2_html.py` deterministically renders `UMT2_DECIDABILITY_MONOGRAPH.md` into the self-contained offline reader `UMT2_DECIDABILITY_MONOGRAPH.html` with zero external URLs or scripts. Each builder's `--write` is a separate regeneration action. The offline certificate checks do not overwrite expected examples. The outer `UMT2_SHA256SUMS.txt` binds the delivered artifacts (not itself or launcher-owned files). Hashes check reproducibility, not authorship.

### C.3 Running examples

A finite test is JSON. Signed integers denote one-based generator names or their formal inverses. The first fix bit is the most significant bit of the truth-table index. Use literal multiplication, with the rightmost letter acting first. The following examples print to stdout and need no files.

```powershell
'{"generators":1,"words":[[1],[1,1]],"accept":[0,1,0,0]}' | python -IB -X utf8 repro/umt2_core.py
'{"generators":1,"words":[[1],[1,1]],"accept":[0,0,1,0]}' | python -IB -X utf8 repro/umt2_core.py
'{"generators":2,"words":[[1,2],[-2,-1]],"accept":[0,1,1,0]}' | python -IB -X utf8 repro/umt2_core.py --fixed 7/8 3/5
'{"bits":[1,1,1],"edges":[{"x":0,"y":1,"allowed":["10"]},{"x":1,"y":2,"allowed":["10"]},{"x":2,"y":0,"allowed":["10"]}]}' | python -IB -X utf8 repro/game_to_test.py --risk
'{"c":[[[0,1]],[[1,0]]],"D":"1/4"}' | python -IB -X utf8 repro/finite_cuts.py 1 1/5
```

The last line returns `<` since $1-h_2(1/4)<1/5$. It compares $R_b/b$, not an arbitrary $R_J$. The exact solver is exhaustive and intended only for small cases. Its table axes are input, question, action. If supplied, `divisor` divides prices but not the normalized budget. Prices may be exact rational strings. Subtracting the row minima is built in.

For a game list the answer length at each vertex and the positive-support edges, indexed from zero. An allowed string concatenates the two answers. On a loop the answer is used twice. The default output of `game_to_test.py` is a conjunctive normal form on the listed fixed-point bits; a negative literal negates the bit. `--test` expands the Boolean table (potentially exponential). `--risk` selects the dense chart of §7.4 if its coverage guard holds, otherwise the finite-test compiler. The finite games here are **explicit**, not an implementation of the outside Turing-machine-to-game theorem.

The default `umt2_core.py` selects the two finite-test dense charts when applicable and otherwise gives an indexed F table. `--general` forces F; `--fixed D r` forces the interior-budget chart at a positive rational comparison, using §6 for $1/4$. `CompilerF.expand_F()` is a finite nested enumeration rule for the full table, **not a practical command** at those sizes. In the general case the CLI returns an exact generator specification: the source, coding constants, buffer-count expressions and rational $L_F$. The code supplies the row-order and per-cell functions. A cell uses the buffer indices only through the comparison $(x-y)\bmod N\ge Np_0$. Its evaluation conditional on that bit does not approximate either price. Even writing the integer $N$ in binary can be impractical. The general case must not be confused with the small dense outputs, or an impractical finite code with a succinct-input hardness assumption. The reductions prove impossibility even for algorithms taking **expanded** matrices.

**Counter programs and rational scores.** The following are Windows PowerShell pipelines. The first two emit fully expanded rational risk matrices on a halting and a nonhalting program. The next two test a loop with and without termination, without a forward-jump guard. The final command returns only the small fields of a rational-score descriptor for $D=1/4$ (the fractions for the two tiny coefficients in the full JSON use hexadecimal numerators and denominators). Use the case-sensitive JSON reader below: Windows PowerShell 5's `ConvertFrom-Json` conflates the distinct parameters `H` and `h`.

```powershell
'{"registers":2,"program":[["inc",0,1],["dec",0,4,2],["dec",0,3,4],["halt"],["sink"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter
'{"registers":2,"program":[["inc",0,1],["dec",1,4,2],["dec",0,3,4],["halt"],["sink"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter
'{"registers":1,"program":[["inc",0,1],["dec",0,2,1],["halt"]]}' | python -IB -X utf8 repro/check_reduction_compiler.py --counter --clock
'{"registers":1,"program":[["inc",0,1],["dec",0,2,0],["halt"]]}' | python -IB -X utf8 repro/counter_to_risk.py --clock
'{"generators":1,"words":[[1]],"numerators":[3,1],"d":3}' | python -IB -X utf8 repro/value_embedding.py 1/4 | python -IB -X utf8 -c "import json,sys; d=json.load(sys.stdin); print({k:d[k] for k in ('chart','q','l','P0')})"
```

Counters start at zero. Use `["inc",j,dest]`, `["dec",j,zero,positive]` (decrement only on positive), `["go",dest]`, `["halt"]` or `["sink"]`; all indices are zero-based. The option `--clock` forces the general chart even on ranked examples. No unknown termination answer is supplied to it. In the paired loops counter zero progresses through $0,1,0$; the YES control branches at zero to halt at time 3, whereas the NO control alternates increments and decrements forever. Their score suprema differ by exactly $4^{-3}/(K+1)$ by §17.4.

In the general chart `FixClock.kernel()` builds a `FactoredV` object with the complete finite word predicate and rational arithmetic recipe. Both `cell_form` (full role list) and `prototype_cell` (§17.4, compressed family) specify normalized cells by triples. Buffer match bits, tuning zero-set membership and auxiliary mismatch class suffice; no comparison against a floating point threshold is made. These are executable **indexed** outputs, not a dense table. The unrestricted `expand_score`, `expand_risk`, `expand_F` and `expand_V` implement the mathematical enumeration rules; finite in the computability proof does not mean executable to completion in a bounded Windows process. Even an intermediate integer or tuple may exceed a machine's address or index space. Do not run these expansions at theorem sizes. Use the guarded dense charts for complete materialization. CLI modes that remove the decimal integer conversion limit are for trusted local input; when importing, the caller is responsible for any such conversion limit.

### C.4 Certificate inventory

| Program in `repro/` | Finite evidence |
|---|---|
| `check_sources.py`, `platform_io.py` | SHA-256 and Git IDs, archive CRC and checksums, replay in fresh trees; Appendix A |
| `check_dependency_graph.py`, `source_graph.py` | v2 proof-unit coverage and DAG (`729` nodes, `1,601` edges, `27` slices, `21` side sinks, `1,090` citations to `1,729` targets), continuation and external-dependence checks |
| `build_umt2_monograph.py`, `build_umt2_html.py` | deterministic UTF-8/LF assembly of `UMT2_DECIDABILITY_MONOGRAPH.md` and self-contained offline reader `UMT2_DECIDABILITY_MONOGRAPH.html` |
| `check_audit_repairs.py` | posterior and symmetry counterexamples; M/J corrections; Fourier, Hall and rounding tests |
| `check_game_bridge.py` | syntactic compilation vs walk calculations, loops and both triangular games |
| `check_reduction_compiler.py` | full dense columns and noncommuting cosets, mixed-word F strata, exact normalization and amplification |
| `check_rigidity.py` | all empirical profiles at $q=32$; 512 masks of a three-point noncommuting action; deliberate word, color, inverse and copy corruptions; weighted load repair |
| `check_exact_lp.py`, `finite_cuts.py` | rational vertices, algebraic comparisons, common roots and endpoint cases |
| `check_graph.py` | primal and dual fractional covers, tensor inequalities, ultrametric rescaling and a hypergraph obstruction |
| `check_boundary.py` | archived 3,888 two-site decoder checks, integer length-480 comparison, three-input rational joint mixtures and two-price inequalities |
| `check_inherited_cover.py` | reproduces the disjoint-triangles failure, verifies the in-memory repair and the smaller-size exclusion |
| `check_counter.py`, `counter_to_risk.py` | two dense ranked matrices, actual loops, 96,926 clock roots at finite depths, illegal wraps and fabricated halt states |
| `check_value_embedding.py`, `value_embedding.py` | exact reciprocal constants, score and mode checks, full masks on three sites and normalized cells |
| `check_factored.py` | direct loop-to-risk kernels, $2^{138}$-role compressed probes and a cross-check at 32 roles |
| `check_dimensions.py` | selector controls, outer absorption, normalized fixed-cut and finite-visibility inequalities, computable margins |
| `check_binary_lift.py` | coupling defects, balance and every price of the 24-input example |
| `check_binary_direct.py` | 5,700 triple separations, 4,500 joint responses and an exact rational cut in §19.5 |
| `check_two_prices.py` | $50\times 18\times 2$ two-price witness (`two_prices_50.json`), 450 ordered mark separations, 500 protecting sets, 1,620 joint strategies and 197 integral split candidates in §19.6 |
| `check_two_questions.py` | the §11.5 decoder, exact polynomial identities, interval bounds and price control |
| `check_recognition.py` | cancellation events, all 4,845 count partitions on 16 points, stopped trees, sparse dates and adverse stopping |
| `check_guard.py` | 6 upper columns, 104 posterior vertices, full $3\times 3\times 6$ scaled guard path (`guard_path.json`) and `--path s` extension in §20.8 |
| `check_metrics.py`, `metric_extension.py` | two $54\times 54$ distance matrices (`metrics_54.json`), 314,928 triangles, 2,970 quarter laws, 54 two-site comparisons, indexed two-price cells and bandwidth/guard thresholds in §21.1–§21.4 |
| `check_cutpoint_separation.py` | fixed-cutpoint cutoff, metric triangle axioms, (21.5)–(21.9) rational convexity and Gibbs bounds, uniform-cloning collapse and `finite_cuts` separation in §21.5 |
| `check_referee_copies.py` and `check_referee_*.py` | fourteen independent supplementary blocks, matched to the reports and run separately; E/J from the source ledgers, H/P/F/N/boundary/sparse/W/V/X/Y/Z/R from the topical reviews |

The codes on the referee files are identifiers, not a second theorem numbering. In particular Y and Z discuss the binary examples and Z also covers §11.5; R reviews recognition (Theorem Z). Those reports include background checks and exploratory refinements outside the main claims.

In `certificates/` the dense paired outputs are `game_yes/no.json` (each $6\times1\times48$), `power_yes/no.json` ($6\times1\times24$), `orbit_yes/no.json` ($6\times1\times768$) and `counter_yes/no.json` ($6\times1\times30$). Names with “yes/no” abbreviate two separate filenames. `mixed_yes/no.json` contains indexed F data and exact price slices, and `loop_yes/no.json` gives the general counter kernel descriptors and actual symbolic cell strata. `boundary_tables.json` includes the A example, §11.3 and a one-price control. For this control the zero pattern is unchanged but the budget is set to $1/4$; §§11.4–5 separately keep **both** zero pattern and budget fixed. `two_questions.json` includes §11.5 and its control, while `guard_path.json` stores the full $3\times3\times6$ scaled guard endpoints at $s\in\{1/2,1\}$ (`H=10**16`, normalized `D=991/(100H)`). `binary_24.json` and `binary_100.json` are the full $24\times105\times4$ and $100\times30\times3$ binary tensors, `two_prices_50.json` stores the $50\times18\times2$ two-price witness and its one-price control, and `metrics_54.json` stores the two $54\times54$ reconstruction metric matrices of §21.4.

The status of each claim and the limits on interpretation are in `UMT2_ACCEPTANCE_MATRIX.md` and `STATUS.json`. No sample size turns the checks in this appendix into proofs of all-length or undecidability statements. Those use the quantified arguments above.
