## Theorem I-C. Exact blind panels for arbitrary priors

Can the optimal channels in DR1 actually occur in a paid sequential problem whose **every strict subpanel** has zero information? Here the starting prior need not be uniform, the loss need not be symmetric, and the dependence budget may be microscopically close to the useful information. The answer depends on whether the ports are finite or continuous and on whether an attained boundary or just a supremum is intended.

### BL1. Lifting a posterior law, with exact dependence accounting

Fix $d\ge2$, a finite strictly positive prior $p$, and a finite list of distinct posterior vectors $x^j$ with positive weights $w_j$ summing to one and $\sum w_jx^j=p$. Let $J$ be the tag of the posterior, $P(T=\cdot\mid J=j)=x^j$, and $s=\sum_j w_j D(x^j\Vert p)$. Call a panel $Y=(Y_1,\ldots,Y_d)$ a lift if $J$ is a function of the full panel, the full observation gives exactly $P(T=\cdot\mid Y)=x^J$ almost surely, and every strict subpanel is independent of $T$. Set $\delta_Y=E_T D(P_{Y|T}\Vert\prod_i P_{Y_i|T})$. Then
$$
 \delta_Y=s+D(P_Y\Vert\textstyle\prod_i P_{Y_i})\ge s.
 \tag{BL1}
$$
This is the chain rule for the joint law relative to $p\prod_i P_{Y_i}$, since each column is independent of $T$ and $I(T;Y)=s$. It holds also with infinite costs. The following lifts have the stronger property that every strict subpanel is independent of the **pair** $(T,J)$.

* **Circle.** Draw the columns independently Haar on $\mathbb R/\mathbb Z$, partition their sum modulo one into half-open intervals of lengths $w_j$ to obtain $J$, and draw $T$ from $x^J$. The missing Haar summand makes the sum uniform after fixing any strict subpanel. Hence $\delta_Y=s$.
* **Finite.** For an integer $q$ partition the $q$ residues into sets of positive sizes $n_j$ summing to $q$. Draw a residue $S$ giving each member of group $j$ probability $w_j/n_j$. Take $Y_1,\ldots,Y_{d-1}$ independent uniform residues independent of $S$, and choose $Y_d=S-\sum_{i<d}Y_i$ modulo $q$. Use the group of $S$ as $J$ and generate $T$ as before. Given $S$, any $d-1$ entries are uniform independent by the bijection solving for the missing residue. Thus
$$
 \delta_Y=s+D(w\Vert (n_j/q)_j).
 \tag{BL1a}
$$
Indeed the unconditional panel mass $P_Y$ relative to the uniform product is $q w_j/n_j$ on that group. If the weights are rational, use a common denominator for exact equality. For sufficiently large $q$ round the desired group sizes down and distribute the remaining units to distinct groups. Each frequency error is at most $1/q$ and $n_j/q\ge w_j/2$. Therefore the extra charge is at most $2q^{-2}\sum_j 1/w_j$ by $\ln v\le v-1$. No posterior value or report is approximated here.

These are also channels in the direction target to observation, by conditioning on the positive prior. They may be implemented as relative phases in $C_q$ or $U(1)$ through pairs $(g,gY_i)$ in multiplicative notation, the first component independent Haar for each port. This has pathwise invariance, the same costs for one **pair** per probe and the same TC, by an invertible change of variables and independence of the added marks. In these lifts the likelihood diameter of every singleton is zero. If $x^j\in P_B$ in DR1, the diameter of the entire transcript and also of each conditional last-step experiment given a strict prefix are at most $B$: the likelihood ratios on a completed word are ratios of $x^j_t/p_t$, and the earlier prefix was target independent.

**Paid decisions.** In this paragraph require the stronger independence of every strict subpanel and $(T,J)$, no other information ports, independent reader coins, and fixed strictly positive prices per port. At any strict history the unused completion has the original tag distribution and posterior gains. For an adaptive history this follows by fixing the tape and using the corresponding cylinder, with regular conditional kernels almost surely in the continuous case. Let $C_I,C_D$ be the sums of the positive per-port prices over the remaining ports in their respective units. If completion fits, the optional values are exactly
$$
 [s-C_I]_+,\qquad [\Delta-C_D]_+,\qquad
 \Delta=L_\ell(p)-\sum_j w_j L_\ell(x^j).
$$
If completion cannot fit they are zero. Indeed a strict partial history alone has no gain. Backward induction compares immediate stop with completion: a first read costs its price and leaves the same gain with that price deleted. This argument uses the stronger independence, not just zero single-column information. An optimal test with an option to stop at the root and a forced answer before completion necessarily refuses to begin. The duration of this obstruction is arbitrary at a fixed dependence charge; to maintain profitability one can keep the total price fixed.

### BL2. An exact finite versus continuous distinction at the budget face

Suppose the $x^j$ are affinely independent. For **any** lift, the conditional weights of the tags given a strict subpanel must then equal $w$: conditional target independence fixes the barycenter at $p$, and the weights representing it on these points are unique. This conclusion holds without affine independence if independence of $J$ from each strict subpanel is imposed separately.

Under either condition, equality $\delta_Y=s$ is possible with finite ports **if and only if every $w_j$ is rational**. More quantitatively, let every port have at most $q$ values, let $\mathcal F_q$ be all fractions in $[0,1]$ of denominator at most $(q+1)!$, and let $D_q=\max_j\operatorname{dist}(w_j,\mathcal F_q)$. Then
$$
 \delta_Y-s\ \ge\ 2\big[D_q/(q+1)\big]^4 . \tag{BL2}
$$
The fourth power and factorial are explicit lower-bound devices, not claimed sharp moduli.

**Proof.** Choose two ports, say $U,V$, and write $R$ for all others. The right-hand KL in BL1 dominates $I(U;V|R)$ by the chain rule (the other terms are TC of $R$ and the two marginal informations with $R$). At some positive $R=r$ the joint law of $U,V$ is at KL at most $\delta_Y-s$ from its own product $u\otimes v$. Write $\tau$ for their total variation distance. For one fixed tag of weight $w$ let $A$ be its zero-one membership matrix in this slice, assigning arbitrary entries at joint nulls. At each positive row and each positive column the event has true conditional probability $w$. Hence
$$
 \sum_i u_i|(Av)_i-w|\le\tau,\qquad
 \sum_j v_j|(u^\top A)_j-w|\le\tau
$$
by summing the row and column conditional total variations with their actual weights.

If $q\sqrt\tau\ge1$ then $D_q\le(q+1)\sqrt\tau$ is automatic. Otherwise retain the positive rows and columns of marginal mass at least $\sqrt\tau$ and condition each marginal on retention. The loss from deleting and renormalizing the opposite marginal is at most $q\sqrt\tau$ in event probability. In the retained submatrix $A'$ with the two renormalized marginals $u',v'$ the row averages at $v'$ and the column averages at $u'$ are thus within $(q+1)\sqrt\tau$ of $w$. For $\tau=0$ use the exact original averages on the positive supports.

Maximize $b$ subject to $0\le b\le1$, $v''$ a probability vector and $A'v''\ge b\mathbf1$. Its optimum lies in that same interval: test $v'$ below and average against $u'$ above. The compact linear system has a vertex optimum by the full-rank argument of M4. A defining square subsystem has at most $q+1$ unknowns and integer coefficients of absolute value at most one. By the determinant expansion and Cramer's rule the optimum is rational with denominator at most $(q+1)!$. Repeat for every tag and use $\tau\le\sqrt{(\delta_Y-s)/2}$ by Pinsker. This proves BL2 and necessity. Sufficiency is BL1a. $\square$

For a binary prior with irrational first probability, require full information $s=H(p)$ and conditional TC at most $s$. The posterior vertices are forced and their weights are the prior. Every finite-panel lift is impossible regardless of how many outcomes per port are allowed, while the circle construction attains equality with two invariant input pairs. Every positive extra TC allowance restores a finite exact lift. This is a distinction in the **observation alphabet**, not an assertion that a finite label cannot represent the two posterior tags.

### BL3. Sharp sequential envelopes and stopping under blind summaries

Use any compact convex posterior domain containing $p$ (including $P_B$), and let $s_{\max}$ maximize information under the mean constraint. For a fixed $0\le s\le s_{\max}$ let the full posterior be required to lie in that domain, and fix $d\ge2$. Even imposing the stronger BL1 blindness and a TC cap $\delta\ge s$, the two DR1 bounds at $s$ are both **attained** by continuous ports, and by finite ports when $\delta>s$. For $\delta=s$ with finite ports and $0<s<s_{\max}$ they are still the exact infimum and supremum over unrestricted finite alphabet sizes. At $s=0$ the constant posterior suffices. At $s=s_{\max}$ attainment can fail, as in BL2.

**Proof.** Use the finite extremizers of DR1 and BL1. For the remaining exact-budget interior case, mix a proportion $\epsilon$ of a finite experiment of information strictly larger than $s$ into the extremizer. Represent the resulting law by a step function on the unit interval with these posterior values and interval lengths equal to the weights. Average this function over $q$ equal subintervals. The resulting $q$ equally likely posteriors have exact mean $p$, remain in the convex domain, and their information and risk gains converge to those of the mixture: only intervals containing one of finitely many breaks can change the averages. For each $\epsilon$ choose $q$ so the information $s'$ is above $s$ and the risk error is at most $\epsilon$. By convexity $s'$ is at most the mixture information. Contract each averaged posterior $y$ to $p+\lambda(y-p)$ with common $\lambda\in[0,1]$ chosen by continuity for exact information $s$. Convexity gives $s\le\lambda s'$, so $\lambda\to1$ as $\epsilon\downarrow0$. The risk change tends to zero by uniform continuity. The weights are rational even after merging identical points. BL1a now gives conditional TC exactly $s$, as required. $\square$

In a nonempty class of **strongly blind** lifts attaining both extrema, when completion fits, a triggered information STOP at $s\le C_I$ is sound for all such lifts **exactly if** $D_+(s)\le C_D$. A triggered strict CONTINUE at $s>C_I$ is sound for all of them **exactly if** $D_-(s)>C_D$. Both follow from the all-or-nothing values and attainment. If a finite-alphabet infimum alone is known, equality of that infimum with $C_D$ requires a separate attainment check for strict continuation. These are sharp **sequential** counterexamples to a purely marginal criterion, not just isolated one-shot channels. They complement the different optimization in BK8, which allows the conditional gain of completion to depend on an early branch.


### BL4. A quadratic alphabet obstruction and nonattainment at a stop threshold

We can strengthen BL2 and also give an example distinguishing the lower edge of a risk region from its attainment.

With the membership matrix, marginals and distance on the two-port slice in BL2, put
$$
 B_q=\max_{1\le r\le q}\left\lfloor\frac{\sqrt{r(r+1)^r}}{2^{r-1}}\right\rfloor,\qquad
 D'_q=\max_j\operatorname{dist}\big(w_j,\{i/k:i,k\in\mathbb Z,\ 0\le i\le k,\ 1\le k\le B_q\}\big).
$$
Then, under the hypotheses of BL2,
$$
                      \delta_Y-s\ \ge\ (D'_q)^2/2.\tag{BL4}
$$
One may instead use $D_q$ with the original factorial cutoff.

**Proof.** For each column choose the sign of $(u^\top A)_j-w$, either sign on equality. Intersect the polytope $a\in\Delta,\ 0\le b\le1$ with the closed half-spaces where $(a^\top A)_j-b$ has those respective signs. Express $(u,w)$ as a convex mixture of its vertices $(a,b)$, equivalently by moving in each available null direction to the two endpoints until active constraints have full rank. Because each absolute value stays on one linear piece,
$$
\begin{aligned}
 E|b-w|&\le E\sum_j v_j|(a^\top A)_j-b|
                    +E\sum_i a_i|(Av)_i-w|\\
        &=\sum_jv_j|(u^\top A)_j-w|+\sum_i u_i|(Av)_i-w|
          \le2\tau .
\end{aligned}
$$
At a vertex with $0<b<1$ and $r$ positive entries of $a$, retain the sum equation and $r$ independent active columns on this support. The matrix has first row $(1,\ldots,1,0)$ and remaining rows $(A_{\cdot j}^\top,-1)$. Its determinant has absolute value at most $(r+1)!$. For a sharper bound double every lower row and subtract the first, then halve the last column. The determinant scales by $2^{r-1}$, and its new magnitude is at most $\sqrt r(\sqrt{r+1})^r$: successive orthogonal projections of the rows off their predecessors preserve volume and can only decrease lengths. Cramer's rule proves the denominator bound. Endpoints are integers. Some vertex is within $2\tau$ of $w$; repeat for every tag. Finally $\delta_Y-s\ge2\tau^2$. $\square$

**Order and cardinality test.** For two ports take $u=v=(1,1,1,2)/5$. Mark the off-diagonal entries of the leading $3\times3$ block and the bottom-right corner. The mark has probability $w_0=2/5$ on every row and column under product. It is attainable with four symbols each but not three ($B_3=3$). To shift the probability to $w$, reweight product on the mark by $w/w_0$ and elsewhere by $(1-w)/(1-w_0)$. This preserves both marginals and the constant conditional mark probabilities. Take the target to be the mark. Then $\delta_Y-s=d(w\Vert w_0)\le(w-w_0)^2/[w_0(1-w_0)]$ by $\ln x\le x-1$, and $D'_4=|w-w_0|$ near $w_0$. Thus for fixed $q=4$ no smaller exponent than two can hold uniformly with a positive constant.

**A stopping boundary.** Let $\alpha=1/\sqrt2$, $D$ be Bernoulli with parameter $\alpha$, $U,V$ independent fair bits independent of $D$, and take columns $(D,U),V$. On $D=1$ let $T=U\oplus V$, otherwise let it be a fresh fair bit. Each column is independent of $T$, the columns are independent unconditionally, and $\delta_Y=s=\alpha\ln2$. Yet the posterior tags $0,1/2,1$ have weights $\alpha/2,1-\alpha,\alpha/2$, all irrational. With unit error and prices $1/8,1/4$ the all-or-nothing expression gives zero; buying the first column and completing only on activation earns $\alpha/4-1/8>0$. This proves that the stronger blindness hypothesis in the paid formulas cannot be dropped.

For that same prior, information and error loss, the entropy chord forces $\Delta\ge\alpha/2$, with equality only at the just-displayed law. Hence no finite **strongly** blind lift at exact TC attains the lower boundary. At total decision price $\alpha/2$ and total information price below $s$, every such finite lift strictly benefits from completion, though its infimum gain equals price. For an explicit approach take $\beta>\alpha$ rational decreasing to it, give total mass $\beta$ equally to $r,1-r$ and the rest to $1/2$, choosing $h(r)=(1-\alpha/\beta)\ln2$ on the lower half. These are exact-information finite lifts with gain $\beta(1/2-r)>\alpha/2$ tending to that bound. The upper edge can likewise fail: at prior $1/3$, put $r=(2-\sqrt2)/4$ and $s=h(1/3)-h(r)$. Strict Jensen in DR3 forces the upper-gain posterior to have folded error $r$ everywhere. Its high-state weight $1/2-\sqrt2/6$ is irrational, and those two posteriors are affinely independent.

### BL5. Losing a whole interval at maximum information

The nonempty class of finite lifts can be strictly separated from the continuous frontier even in closure. The following is for a general compact convex posterior domain, not necessarily $P_B$.

Choose a transcendental $\rho\in(2,3)$ (integer polynomials are countable and each nonzero one has finitely many roots). Set $b=1/4$, $d_0=b/(\rho-1)$, $a=b+\rho d_0$, $c=b-d_0$, and take $p=(3/8,b,3/8)$. Use the compact convex hull of
$$
             (a,b,c),\quad(c,b,a),\quad(b,a,c),\quad(b,c,a).
$$
They are permutations of one positive probability vector, and $p$ is the midpoint of the first two. Strict concavity of entropy forces all maximizers of information to use these points alone. The mean equations give precisely the weight vectors
$$
  (1/2-t/\rho,\ 1/2-t,\ t/\rho,\ t),\qquad 0\le t\le1/2 .
$$
The two actions with losses $\mathbf1_{\{T=2\}}$ and constant $b$ give gain $td_0$. At $\delta=s_{\max}$ every such value is attained by circle ports. Only zero is attainable by finite strongly blind ports by rationality, and that value is attained by a two-residue sum.

Even **mere target blindness** admits only zero in this example. Equality forces the unconditional product. In any positive slice fixing all but two ports, write $A,B$ for the two disjoint zero-one matrices of tags three and four. The second-coordinate mean constraint in every row and column gives
$$
 K(\rho)v=0,\qquad u^\top K(\rho)=0,\qquad K(x)=xA-B .
$$
Every minor vanishing at $\rho$ is the zero polynomial. Therefore the rank stays constant near $\rho$: keep a nonsingular maximal minor and note that all larger minors vanish identically. For rank zero the claim follows immediately. Otherwise keep the free entries of $v$ fixed and solve the pivot equations to extend $v$ to a differentiable right null vector $v(x)$ nearby. Differentiating and testing against $u$ gives $u^\top A v=0$, hence $u^\top Bv=0$ too. This holds on every slice. Thus the last-information endpoint can lose even **closure**, not just a rational representation of an isolated optimizer. $\square$

### BL6. A sharp dependence modulus for the lost endpoint

In BL5 fix any of the stated transcendental $\rho$, keep $s=s_{\max}$ exactly, and require only target blindness. For every $q$ there is a finite constant $C_{q,\rho}$ such that for every $d\ge2$ and every such panel with at most $q$ values per port, its **full-panel gross** risk gain satisfies
$$
 \Delta \le C_{q,\rho}(\delta_Y-s_{\max}). \tag{BL6}
$$
For $q\ge6$ this is sharp in order as the permitted excess decreases to zero, uniformly in $d$. The result is not a statement that a weakly blind reader must pay for every port on every path.

**Proof.** Fix any slice leaving two ports, write $P$ for their joint law, $Q=u\otimes v$ for the product of the actual marginals, $A,B$ for tags three and four, $C=A+B$, and $K=\rho A-B$. Assign arbitrary allowed tags at joint nulls. Conditional target blindness gives zero row and column sums of $P_{ij}K_{ij}$. Consider
$$
 E_K(u,v)=\sum_i u_i|(Kv)_i|+\sum_j v_j|(u^\top K)_j|.
$$
For any product laws of these sizes,
$$
 u^\top C v\le L_{q,\rho}E_K(u,v).
$$
Indeed subdivide each simplex by the signs of its own linear expressions. On any pair of closed sign cells both sides are bilinear. At a pair of vertices with $E_K=0$, the submatrix on their positive supports has a positive left and right null vector. The rank argument of BL5 gives $u^\top C v=0$ there. Take the maximum of the ratios at all vertex pairs with nonzero denominator (or zero if none), over the finitely many sizes, patterns and signs. Decomposing the two laws as independent mixtures of vertices proves the inequality throughout.

Write $p_C,q_C$ for the two probabilities of the marked cells. With $D=D(P\Vert Q)$,
$$
 E_K\le2\rho\sum_C |P_{ij}-Q_{ij}|,\quad
 |p_C-q_C|\le\sum_C |P_{ij}-Q_{ij}|
 \le\sqrt{2(p_C+q_C)D}.
$$
The last inequality follows by Cauchy–Schwarz and $\sum(\sqrt P-\sqrt Q)^2\le D$, from $-\ln t\ge1-t$ applied to $\sqrt{Q/P}$. Thus $p_C+q_C\le2(1+4\rho L_{q,\rho})^2D$. Average over the other ports and use BL1's excess TC bound on the conditional mutual information of the pair, as in BL2. Since the gain is $d_0$ times the probability of tag four, BL6 follows.

For attainment in order, use an independent switch of probability $\epsilon$ encoded in the first port. On the inactive branch take a fair bit there and independent uniform residues modulo four at the other ports; let parity of the sum choose between tags one and two. On the active branch take the BL1a construction modulo four with one residue per tag and the BL5 weights at $t=1/4$. Each of the other ports has four possible values and the first has $2+4=6$. Both branches give prior $p$ after any strict subpanel, even if the switch itself is unknown. The unconditional product of the actual marginals equals the mixture with this same switch and independent uniform inputs within both branches, since the other marginals coincide and the switch is in the first port. Hence $\delta_Y-s_{\max}=\epsilon D(w\Vert\mathrm{Unif}_4)$ while $\Delta=\epsilon d_0/4$. The multiplier of $\epsilon$ in the excess is positive. $\square$
