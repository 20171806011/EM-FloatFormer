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
