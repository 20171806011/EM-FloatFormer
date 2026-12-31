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
