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
