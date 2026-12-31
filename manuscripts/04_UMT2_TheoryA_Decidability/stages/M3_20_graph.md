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
