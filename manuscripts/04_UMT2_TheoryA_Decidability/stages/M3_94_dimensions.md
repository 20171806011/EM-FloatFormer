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
