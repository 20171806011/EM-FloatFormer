## Theorem II. A conservation identity and a general sharp rate theorem

### GE1. Six terms that cannot spend the same nat twice

For each $n$, take finite primary data $S$ and secondary truths $Z_1,\dots,Z_n$ with **arbitrary** joint law. An independent tape $R$, one label $M$ and $W=(M,R)$ are as in M1. The free record $V_i$ available just before the secondary experiment may depend on the primary read tree. Require
$$
 Z_i\;-\;(S,W)\;-\;V_i
$$
to be a Markov chain, meaning conditional independence of the ends given the middle. For example $V_i$ may be the primary transcript at a randomized side for index $i$. A new sensor informative about $Z_i$ beyond $(S,W)$ must be priced *after* this cut or included in $S$; it is not a free record. Use any finite list of normalized conditional primary reference laws $Q_{j,W}$ on the entire $S$, with weights $\omega_j\ge0$ summing to one and finite cross-entropies. Let
$$
 \begin{aligned}
 \mathcal A&=\sum_j\omega_j E[-\ln Q_{j,W}(S)],&
 \mathcal K&=\sum_j\omega_j E D(P_{S|W}\Vert Q_{j,W}),\\
 \mathcal D&=\sum_i H(Z_i)-H(Z^n|S),&
 \mathcal J&=\sum_i E D(P_{Z_i|V_i}\Vert P_{Z_i}).
 \end{aligned}
$$
Use $\operatorname{TC}(Z^n|S,W)=\sum H(Z_i|S,W)-H(Z^n|S,W)$. Then the following is an **identity**:
$$
\begin{aligned}
 \ln|\mathcal M|-H(S)+\mathcal A+\mathcal D
 &=\mathcal K+\mathcal J\\
 &\quad+\ln|\mathcal M|-H(M|R)+H(M|S,Z^n,R)\\
 &\quad+\operatorname{TC}(Z^n|S,W)+\sum_i I(Z_i;S,W|V_i).
\end{aligned} \tag{GE1}
$$
In particular the last four nonnegative terms describe exactly when the first two expenditures saturate the supply. No conditional independence of the targets given the archive is presumed.

**Proof.** By expansion $\mathcal A-\mathcal K=H(S|W)$ and $H(S)-H(S|W)=H(M|R)-H(M|S,R)$. Split $H(M|S,R)$ into $H(M|S,Z^n,R)$ and $H(Z^n|S)-H(Z^n|S,W)$. Insert $\sum_i H(Z_i|S,W)$ and use $I(Z_i;S,W)=I(Z_i;V_i)+I(Z_i;S,W|V_i)$ by the Markov hypothesis. Rearranging proves GE1. $\square$

One primary reference can generate the first bank from independent flips of its zero-read predictions using the common comparison crossover in AR1K and then generate the second from a product of flips about a **full-read** decoder evaluated on that first word. Reverse the order for the other reference, and average with equal weights. Both are genuine distributions, even when multiplying the two full conditionals together would not give a joint law. Then $\mathcal K$ is half the four-KL cost in AR1K. This is a place where a choice of normalized reference, rather than a heuristic sum of local errors, changes the proof.


At a secondary node with prior $x=P_{Z_i|V_i}$ define the feasible menu of cost vectors $v$ by evaluating the *same* conditional experiment, admissible information or risk stopping rule, original reports and protected edit table. For example $v$ may contain a paid classification loss, a premature-stop probability, and a revision residual in the units of ED2. Use a common prescription constraint if the law is ambiguous. For finite policies one can enumerate the BK1 choices, use DR4 to test soundness and ED3 to optimize linear responses. For identical marginal law $\pi$ of all $Z_i$ and a common menu $\mathcal A_{\rm loc}$ of pairs $(x,v)$, put
$$
 L(\lambda,u)=\inf_{(x,v)\in\mathcal A_{\rm loc}}
 \{D(x\Vert\pi)+\lambda\cdot v+u\cdot(x-\pi)\},\qquad \lambda\ge0 .
$$
Any implementation with average cost vector $\bar v$ obeys
$$
 r\ \ge\ \frac{H(S)-\mathcal A-\mathcal D+\mathcal K}{n}
          +L(\lambda,u)-\lambda\cdot\bar v,\qquad
 r=\ln|\mathcal M|/n . \tag{GE1a}
$$
Indeed the posterior means average to $\pi$; integrate and use GE1. This cut remains valid for a relaxation of the local menu. If the posterior belongs to a smaller polytope, or if one has an actual conditional dependence budget, restrict the menu using DR1–DR2 or the BK cuts. The decoder's value on one law and the editor's value on a different law cannot be used as though observed together. The term $\mathcal D$ is indispensable: if $Z_i$ is already part of the primary data, charging all its revealed information again would give a false universal redundancy theorem.

### GE2. Exact rate for local posterior constraints, beyond a binary panel

First take no primary data, and iid $Z_i\sim\pi$ with positive probabilities on a finite alphabet $\mathcal Z$ of size $m$. The archive sees the word. The queried index is uniform and independent of the word, tape, label and coins. Its reader sees the label, coordinate and public tape, then may run its own experiment. Suppose all its conditional requirements and costs $v\in[0,C]^j$ are described by a compact menu $\mathcal A_{\rm loc}$ of posterior-cost pairs: each listed pair has a realizable strategy at that posterior, independent across coordinate-label entries, with no communication between queries or additional shared norm bound. An upper cost bound may be used by closing the menu upwards within the box, including all attainable values. The cost target is $E v\le D$ componentwise. Define
$$
 \mathcal R(D)=\min_{\mu}
 \left\{E_\mu D(x\Vert\pi):
  (x,v)\in\mathcal A_{\rm loc},\quad E_\mu x=\pi,\quad E_\mu v\le D\right\}.
 \tag{GE2}
$$
A nonempty minimum needs at most $m+j$ atoms. For every $n$, $r\ge\mathcal R(D)$, and
$$
 \mathcal R(D)=\sup_{\lambda\ge0,u}[L(\lambda,u)-\lambda\cdot D].
$$
Here $D(\cdot\Vert\cdot)$ denotes divergence, not the target vector. These assertions follow from GE1 or the posterior chain rule, compactness, weight elimination keeping mass, $m-1$ means and $j$ costs, and separation of $(\pi,D,\mathcal R(D)-\epsilon)$ from the compact convex hull of $(x,v,D(x\Vert\pi))$ extended upwards in costs and rate. The rate coefficient must be strictly positive since the optimum is feasible. An empty feasible set gives $+\infty$: if the menu is nonempty separate $(\pi,D)$ strictly from the compact convex hull of $(x,v)$ extended upwards in cost. Its normal has nonnegative cost components. Scaling this strict gap in the dual gives $+\infty$ since divergence is nonnegative. An empty menu has empty infimum by convention.

For a matching assertion assume:

* every posterior has some admissible fallback policy with costs in the box;
* the optimum can be approached by **finite** mixtures with mean exactly $\pi$, strict mean slack in each retained constraint, and the following stability at each atom $(x,v)$: for every $\eta>0$, all sufficiently close posteriors supported on $\operatorname{supp}x$ have an admissible policy costing at most $v+\eta\mathbf1$.

Then the limit of minimum fixed-length rates is exactly $\mathcal R(D)$, attained asymptotically by deterministic encoders, even with a requirement of actual, not surrogate, posterior soundness at every record. Stability is a genuine hypothesis: a hard tie constraint on a vanishingly rare label is not automatically preserved by approximation.


**Proof of achievability.** Fix such a mixture $(w_a,x_a,v_a)$ on finitely many positive atoms. For every input type $P$ with $\|P-\pi\|_\infty\le n^{-1/4}$ choose integer counts $n_{za}$ with row sums $nP_z$ by rounding
$$
 nP_z w_a x_a(z)/\pi_z
$$
down and distributing the bounded remainder within the positive entries of that row. Set $n_a=\sum_z n_{za}$. Uniformly over those types, $n_a/n\to w_a$ and $n_{za}/n_a\to x_a(z)$ with no new positive entries. Write $N$ for the size of the input type. For each sequence of indices of counts $n_a$, the number of compatible input words with this joint type is
$$
 V=\prod_a n_a!/\prod_{z,a}n_{za}!.
$$
By the type bound of M4, $\ln(N/V)=n[H(\pi)-\sum_a w_a H(x_a)+o(1)]$ uniformly. The expression in brackets is $E D(x_a\Vert\pi)+o(1)$ by the mean constraint.

If $\sum_a w_a H(x_a)>0$, then $V$ is exponentially large. Draw $\lceil n^8 N/V\rceil$ independent index sequences of type $(n_a)$ uniformly. By permutation symmetry every word has incidence probability $V/N$. All word degrees concentrate to relative error $n^{-2}$ on some list: for a sum of independent indicators of mean $b$, the failure probability at relative error $u\in(0,1)$ is at most $2e^{-bu^2/3}$ (proved in FW6), so even the union over $m^n$ words has probability tending to zero. Assign each word independently to a uniformly chosen incident list entry. For a fixed entry all $V$ selection probabilities lie between the reciprocal extreme degrees. At a position with index $a$, precisely the fraction $n_{za}/n_a$ of its candidates have symbol $z$. For a nonzero fraction this is bounded away from zero for large $n$. Thus the expected cell sizes and all nonzero coordinate counts are exponentially large. The same concentration estimate with a union bound over entries, positions and symbols yields a deterministic assignment making all these counts accurate within relative error $n^{-2}$. Ratios of the counts differ uniformly from $n_{za}/n_a$ by $o(1)$. They are the **actual** posteriors because the type is part of the label and the source law is constant on a type. Zeros are preserved. If the average conditional entropy is zero, each $x_a$ is a point mass and sending each typical word exactly with one compatible index sequence prescribed for it has the asserted rate and posteriors.

Concatenate the polynomially many type lists, and give the atypical union one fallback label. Its probability tends to zero: each empirical proportion has variance at most $1/(4n)$, so a union bound after the second-moment inequality suffices. Apply stability at the finitely many atoms with $\eta$ strictly inside the mean slack. Costs from atypical words and rounding are absorbed for large $n$. The limiting rate is bounded by that of every approximating mixture, proving the claim. $\square$

**GE2a (why stability matters).** Let $Z_i$ be fair signs, $x$ the posterior probability of a plus, and $a=\sqrt2/4$. Permit cost zero only for $x=a,1-a$, and unit cost everywhere; include upward closure inside $[0,1]$. This compact menu has a fallback everywhere. The symmetric two-atom law at the special points gives strict slack for $D=1/4$, and mixing this law into an optimum approximates the value with strict slack. Nevertheless every deterministic encoder of the finite fair word, even conditionally on a public tape, has rational posterior at each reached label. The special values are irrational (squaring a reduced fraction for $\sqrt2$ would force both numerator and denominator even). Such a code pays one, for every length. Strict cost slack alone cannot replace posterior stability in the deterministic matching claim. This example does not preclude private randomization.

**Joint consequence.** With independent primary banks and this iid secondary word, no direct secondary sensor before the primary decision, and conditional menus implemented as above, the rate of GE2 adds to the primary entropy rate in FW5, with an *additional* lower charge $\mathscr L/(2n)$ from GE1. Indeed $\mathcal D=0$, and a primary reference in each order gives exactly this KL. GE2's code can be paired with the independent primary code, which does not change the secondary posteriors. Thus for growing depth and length the intercept is exact whenever FW5 applies. GE2 alone promises no finite convergence rate at constraint boundaries. FW6 below obtains the stronger finite order for a symmetric menu even without the fallback hypothesis. M3 and GE2 differ crucially: in M3 all rows must pass, while here typicality only controls averages; admissibility itself is still required on every record.



### GE3. Private randomization removes the posterior-stability hypothesis

Keep GE2's finite iid source, bounded menu and fallback at every posterior. Now allow the encoder private randomization, **not revealed** to the reader and not charged as an extra port. For each finite Bayes-plausible mixture $(w_a,x_a,v_a)$ of menu points write
$$
 I=\sum_a w_a D(x_a\Vert\pi),\qquad \bar v=\sum_a w_a v_a .
$$
Discard zero weights. For this fixed mixture there exist fixed-length codes, for all sufficiently large $n$, with
$$
 r\le I+O(\sqrt{\ln n/n}),\qquad E v\le\bar v+O(\sqrt{\ln n/n})\mathbf1.
 \tag{GE3}
$$
Outside **one** fallback label of probability $O(1/n)$, every true conditional marginal at every coordinate is **exactly** a prescribed $x_a$, not just close. Hence with mixtures approaching the optimum with strict mean slack as in GE2 the asymptotic rate is $\mathcal R(D)$ without any local stability assumption. In particular a strict feasible finite law suffices when the optimum is finite: mix a small proportion into an optimizer. At a boundary without strict slack (GE3) gives the limiting region with vanishing cost allowance, not necessarily exact feasibility at each $n$.

**Proof.** The two operations below have different purposes: first repair conditional moments after discarding high-density words, then control pointwise overshoot with a small list of repaired laws. Mere closeness in variation before the first operation would not suffice.

Draw a candidate sequence $a^n$ independently with law $w$. Call it good if its empirical frequencies are within $C\sqrt{\ln n/n}$ of $w$ in every entry, taking $C$ large and fixed. The probability of failure is at most $n^{-10}$ for large $n$. For such a candidate write $P=\prod_i x_{a_i}$ and $\Pi=\pi^{\otimes n}$. There is a constant $C'$ independent of the particular good sequence such that the set
$$
 B=\{z:P(z)\le e^{n(I+C'\sqrt{\ln n/n})}\Pi(z)\}
$$
has $P(B^c)\le n^{-10}$. Indeed under $P$ the log density ratio is a sum of independent variables bounded per site on the support of a fixed finite mixture, with mean at most $nI+O(\sqrt{n\ln n})$ by goodness. For both estimates the elementary upper tail bound for a sum of $n$ independent variables of range length at most $b>0$ is $\exp(-2t^2/(nb^2))$ above its mean by $t>0$, and likewise below. The log moment generating function of a centered summand starts with value and derivative zero and has second derivative the variance under exponential reweighting. It is at most $b^2/4$ by comparison with the squared distance to the midpoint. Integrate twice, multiply the bounds and test at $4t/(nb^2)$.

Let $F$ be a column vector consisting of one and, for each coordinate, the centered indicators of all but one of its positive-probability symbols. The Gram matrix $E_P FF^\top$ is block diagonal by independence. The constant block is one and the others are positive definite: a linear combination of the uncentered indicators constant on the support must vanish, by evaluation at the omitted symbol. A point mass needs no indicators. There are only finitely many different blocks, so their least eigenvalues have a common positive lower bound. Since $\|F\|^2=O(n)$, deleting $B^c$ changes this matrix in operator norm by $O(n^{-9})$. The inverse of $G=E_P[1_B FF^\top]$ therefore has bounded norm. Put
$$
 d=G^{-1}E_P[1_{B^c}F],\qquad \widetilde P(z)=1_B(z)(1+F(z)^\top d)P(z).
$$
The added factor differs from one on $B$ by $O(n^{-9})$ uniformly. This is a nonnegative distribution for large $n$, with $E_{\widetilde P}F=E_P F$ by substitution. The first entry ensures normalization and the others fix every required marginal, including the omitted symbols since zeros stay zero.

For a bad candidate take $\widetilde P=0$. At every $z$ the random variable $X=\widetilde P(z)/\Pi(z)$ lies in $[0,B_n]$ with $B_n=2\exp(nI+C'\sqrt{n\ln n})$, and $EX\le 1+O(n^{-9})$, since the unmodified mixture equals $\Pi$ exactly. Take $L=\lceil n^6 B_n\rceil$ independent candidates. With positive probability at least $1-1/n$ of them are good and, simultaneously for **every** input word,
$$
 L^{-1}\sum_{j=1}^L\widetilde P_j(z)\le(1+2/n)\Pi(z).
$$
Indeed Markov bounds the chance of too many bad candidates by $n^{-9}$. For the other test $E\exp(sX/B_n)\le\exp((e^s-1)EX/B_n)$ by the chord on $[0,1]$. Taking $s=1/(2n)$ and $e^s-1\le s+s^2$ for $0\le s\le1$ (by the exponential series), the upper failure probability for one word is at most $\exp(-L/(3n^2 B_n))$ for all large $n$. This dominates a union over $m^n$ words.

Fix a successful list. Give each good label weight $1/[L(1+2/n)]$ with row posterior $\widetilde P_j$. The nonnegative residual of $\Pi$ has total mass at most $3/n$; normalize it as a single fallback label unless zero. This is an exact M2 split: conditional on the input word, select label $j$ with probability its weight times $\widetilde P_j(z)/\Pi(z)$ and otherwise use fallback. On a good label the costs follow from the listed policies, the exact posterior repair and the empirical frequencies. On fallback use the promised policies at its actual marginals. At most $L+1$ labels are needed, proving (GE3). $\square$

This construction also pairs with the independent primary code of FW5, while GE1 pays for arbitrary joint encoders. It makes no claim for a protocol revealing the private seed: disclosure can destroy the very posterior being prescribed.


### GE4. Exact posterior coding without a fallback or distortion slack

If **every atom has full support**, there is a stronger fixed-length result. Fix any finite mixture as in GE3 with $x_a(z)>0$ for all $a,z$. No stability assumption, fallback policy or strict tolerance is required. For all large $n$ a private stochastic encoder of rate
$$
 r\le I+O(\sqrt{\ln n/n})
$$
gives, at every coordinate $i$, a posterior exactly equal to the prescribed $x_{a_i(M)}$ at each reached label, and moreover
$$
 \Pr\{a_i(M)=a\}=w_a\quad\text{for every }a,i . \tag{GE4}
$$
Thus each coordinate has the exact prescribed average costs (upper bounds if the menu entries were upper bounds). Together with GE1 this identifies the asymptotic rate even for hard tie policies and boundary tolerances when a finite full-support optimizing mixture exists, or when finite full-support feasible laws approximate the optimum with **no** cost relaxation. All operations are on probability kernels; unrestricted real weights do not imply a finite fair-bit sampler for arbitrary input parameters.

**Proof.** Set $\alpha=1/n$ and temporarily replace each posterior by
$$
 y_a=\frac{x_a-\alpha\pi}{1-\alpha}.
$$
Their mean under $w$ is still $\pi$; for large $n$ their coordinates stay uniformly positive. This expansion away from the prior takes place **inside the encoder design**, not at a real decision node. The information cost changes by $O(1/n)$ by bounded derivatives. Apply the first, moment-repair part of GE3 with these replacements. All its constants can be uniform: the log ratios are bounded on a common compact set, and the finitely many covariance blocks stay positive definite by continuity. Choose the tail exponents $20$ instead of $10$. For a good candidate sequence the resulting law $P_j$ has exact marginals $y_{a_i^j}$ and density ratio at most $B_n$ with $C'$ enlarged. Set $P_j=0$ otherwise. For every word the expected ratio is at most $1+O(n^{-19})$.

It remains to force the **label proportions** exactly, not only in expectation over the random list. Sample $L=\lceil n^{30} B_n\rceil$ independent candidate sequences as in GE3. The chord bound with $s=1/(4n^2)$ gives
$$
 L^{-1}\sum_j P_j(z)/\Pi(z)\le1+n^{-2}\quad\text{simultaneously for all }z
$$
with probability tending to one: each failure has probability at most $\exp[-L/(10n^4 B_n)]$ for large $n$. Define $F_A$ on sequences of candidate indices just like $F$ in GE3, with the constant and the centered single-site indicators under $w^{\otimes n}$. Its population mean $e$ has just the constant entry one. Its population Gram matrix has uniformly positive least eigenvalue. With the same high probability the empirical mean and Gram matrix, both **zeroing out bad candidates** but dividing by $L$, differ entrywise from the untruncated population versions by at most $2n^{-8}$. The expectation discrepancy is at most $n^{-20}$, and the bounded-summand estimate from GE3 controls the $O(n^2)$ empirical entries. Fix one list satisfying both tests.

Call the empirical pair $b_A,G_A$. The matrix perturbation has operator norm $O(n^{-7})$ and the mean perturbation has Euclidean norm $O(n^{-15/2})$. Hence the weights
$$
 \lambda_j=L^{-1}1_{\{j\ {\rm good}\}}
 \left(1+ F_A(a^j)^\top G_A^{-1}(e-b_A)\right)
$$
are nonnegative, with parenthesis $1+O(n^{-7})$. By substitution $\sum_j\lambda_jF_A(a^j)=e$. Thus the weights sum to one and the indices at **each** site have exactly law $w$ under these weights. In particular $Q=\sum_j\lambda_jP_j$ has all one-site marginals $\pi$, and
$$
 Q\le (1+O(n^{-7}))(1+n^{-2})\Pi\le\Pi/(1-\alpha).
$$
Define the probability law $R_*=(\Pi-(1-\alpha)Q)/\alpha$. All its marginals are also $\pi$. At each positive label take the row law
$$
 P_j^*=(1-\alpha)P_j+\alpha R_* .
$$
Its $i$-th marginal is $(1-\alpha)y_{a_i^j}+\alpha\pi=x_{a_i^j}$. The weighted mixture equals $\Pi$ pointwise. Implement this split by M2 with **no flag** disclosing which part of $P_j^*$ was used. This proves GE4, including the rate since $\ln L=nI+O(\sqrt{n\ln n})$. $\square$

**Limits of this strengthening.** With only point-mass posteriors permitted, zero symbol errors, and a nonuniform full-support iid source, each reached label specifies an entire word. Even with private randomness the fixed-length rate is at least $\ln m$, strictly larger than $H(\pi)$, which is the single-letter information charge. A zero face can therefore obstruct boundary achievability. In the irrational two-atom example GE2a, in contrast, the atoms have full support and GE4 works with no fallback. This distinguishes a stochastic archive from deterministic labels even at nonzero allowed cost.
