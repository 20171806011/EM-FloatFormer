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
