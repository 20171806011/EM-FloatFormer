# What Must Survive a Memory Cut?

*Causal composition under hard budgets*

**Research manuscript · 13 December 2026 · Pre-submission draft**

## Abstract

Two modules can agree in isolation on every attainable risk, the law of the public output, and the distribution of expenditure, yet give different optimal risks after the same experiment is attached. We study finite causal systems in which a controller sees only prescribed projections and every positive-probability path must stay within budget. We give an exact replacement criterion and a minimum-memory theorem: under free local randomized decoding and a specified class of terminal audits, two records can share a persistent symbol precisely when their normalized joint evidence columns and conditional peak charges agree. For approximate replacement we characterize the smallest additive difference between two worst-case testing envelopes by a finite system with two shared tolerances. A two-outcome prefix detects every proposed tolerance below the optimum. With ordered charges, replacing a single prescribed binary continuation by all admissible finite contexts can exactly double the number of required symbols, but never more than double it for the symmetric reference considered here. We give the constructions and converse proofs. A separate finite-state forecasting study illustrates why an interface guarantee at one cut does not settle recursive implementability.

## 1. An experiment that costs one unit

An agent observes a public fair bit $q$. It reports $q$ to a scorer, which discards the report. The first module charges $q$ units in system A and $1-q$ in system B. Its public output is $q$ in both systems. No private memory crosses the boundary. The bill is not readable, and the report cannot be used to send a message.

The next module draws a fresh fair bit $T$, independently of $q$. The target is $q\land T$. The agent may spend one unit to read $T$ before answering. The total loss is the expected number of wrong reports; the total charge must not exceed one on any path of positive probability.

In isolation the two first modules have the same risk for each report rule. Their public output laws and their bill laws agree separately. After composition A has optimal loss $1/4$ and B has optimal loss zero. In A the only branch needing the read, $q=1$, has exhausted the budget. An independent guess there has error $1/2$, and the branch has probability $1/2$. In B that branch can afford the read. In both systems the first report can be correct, and $q=0$ requires no read. Private randomization cannot buy the read with even a small positive probability on a forbidden branch.

The missing datum is the assignment of expenditure to exits. More generally, the same hidden entrance may induce different exit laws, and the controller must use one legal policy across all entrances it cannot distinguish. A summary must preserve enough of both dependencies to support a later decision.

### 1.1. Setting and relation to earlier work

We treat a **memory cut** as a boundary between two finite interactions. A history may influence the future through the world, through public records, and through paid controller memory. These channels are separate. A variable may be needed in the analyst's model without being readable by the agent.

The comparison of statistical experiments by postprocessing and decision risk is classical; see [Raginsky](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) and the treatment of binary comparison in [Jenčová](https://arxiv.org/abs/1110.4792). Testing curves, their composition, and positive-part representations also occur in [Dong, Roth and Su](https://arxiv.org/abs/1905.02383) and [Doroshenko et al.](https://arxiv.org/abs/2207.04380). Ordered one-sided approximation has an independent algorithmic literature, including [Cohen, Grinshpoun and Weiss](https://arxiv.org/abs/2207.07916). We use these mathematical mechanisms without claiming priority for them. The questions here concern their consequences under joint constraints on the visible record, the admissible writer and reader, the placement of hard charges, and the order in which a future experiment can be chosen.

Sections 2 and 3 concern exact physical substitution. Sections 4 and 5 compare statistical loss envelopes subject to a separate physical feasibility check. Section 6 changes the evaluation contract and shows why a different memory formula can then apply. Section 7 records separately the available evidence about repeated forecasting.

## 2. Exact composition of finite causal modules

A module has finite entrance and exit sets $I,J$. A complete entrance contains every variable needed by its world kernel. The controller acts only on its authorized view. For a fixed policy, every entrance $i$ induces a finite probability distribution $w_i$ over paths with exit $j(\omega)$, a legality flag, additive loss $\ell$, and a vector of nonnegative additive charges $c^d$. We assume finite horizons; early stopping can use absorbing exits.

Given the complete exit, the next world kernel and its fresh private randomness are conditionally independent of the previous internal path. A persistent seed, a readable balance, or a timing channel must therefore be included in the interface if present. Any fixed design shared across modules is fixed before composing their policy sets. We do not grant separate designs to indistinguishable entrances.

For each policy form a table $A=(O,P,L,C)$:
$$
\begin{aligned}
O_i&=\bigwedge_{\omega:w_i(\omega)>0}\operatorname{legal}(i,\omega),\\
P_{ij}&=\sum_{\omega:j(\omega)=j}w_i(\omega),&
L_i&=\sum_\omega w_i(\omega)\ell(i,\omega),\\
C^d_{ij}&=\max_{\omega:w_i(\omega)>0,\ j(\omega)=j}c^d(i,\omega).
\end{aligned}
$$
An empty maximum is zero. Distinct coordinates may attain their maxima on different paths. The representation applies to coordinatewise hard bounds, not to a joint chance constraint. Fixed memory capacity is represented by the permitted state alphabet and transitions, not by adding peak memory usage across modules.

**Theorem 1 (composition).** For a second table $B=(V,Q,M,H)$, the table of serial execution is $A\diamond B=(O',P',L',C')$, with
$$
\begin{aligned}
P'_{ik}&=\sum_jP_{ij}Q_{jk},&
L'_i&=L_i+\sum_jP_{ij}M_j,\\
O'_i&=O_i\ \wedge\!\!\bigwedge_{j:P_{ij}>0} V_j,&
(C')^d_{ik}&=\max_{j:P_{ij}Q_{jk}>0}(C^d_{ij}+H^d_{jk}).
\end{aligned}
$$
The product is associative and has the zero-charge, zero-loss identity wire. For independently selectable compatible modules, the product of realizable sets consists of products of whole tables.

**Proof.** A concatenated path is a pair of paths meeting at $j$. Its probability is the product of the two path probabilities. Group by $j$ and sum to obtain the first two formulas. Each positive prefix has a positive continuation, so legality requires precisely the indicated rows. For fixed $i,j,k,d$, the sum of the two maxima bounds every concatenation. When both factors are possible, the two maximizing paths can themselves be concatenated with positive probability, proving equality. For three modules the probability and loss calculations are reorderings of finite sums, legality checks the same positive triples, and the charge is the maximum of the same three-term sums. The identity follows by substitution. Choosing one policy per module proves the assertion for sets. Selecting the second policy independently for each hidden entrance would violate the observation contract. $\square$

Write $A\preceq B$ if on every legal entrance of $B$, the table $A$ is legal, has no larger loss, has the same exit distribution and has no larger conditional charges. By Theorem 1 the relation is preserved by composition on either side. Thus a realizable table dominated in this order may be discarded when testing simultaneous upper bounds. There is no requirement to convexify the remaining set.

### 2.1. Which tests make the converse true?

Let $\mathcal H$ be the set of allowed interface transformations, containing the identity and closed under composition. A permitted set of suffixes $\mathcal U$ satisfies $\mathcal H\diamond\mathcal U\subseteq\mathcal U$. The evaluator may specify required entrances, entrance-wise loss ceilings, upper bounds on every terminal probability, and nonnegative terminal charges depending on entrance and terminal mark, subject to common coordinatewise budgets. All demands in one test must be met by a single realization. The evaluator's access to hidden marks does not reveal them to the controller.

**Theorem 2 (contextual substitution).** A set of prefix tables $\mathcal S$ can replace $\mathcal T$ in every such test and permitted suffix set if and only if
$$
\forall t\in\mathcal T\quad
\exists s\in\mathcal S,\ h\in\mathcal H:
\quad s\diamond h\preceq t.
$$

**Proof.** For sufficiency, attach $h$ to the chosen suffix. Closure and monotonicity give the same feasibility. For necessity choose $\mathcal U=\mathcal H$, and for $t$ use the identity. Require precisely the legal entrances of $t$ and use its losses and terminal probabilities as upper bounds. Because each probability row sums to one, these upper bounds force equality. Set $B_d=\max_{i,j}C^d_{ij}(t)$ and impose terminal surcharge $B_d-C^d_{ij}(t)$ under budget $B_d$. On every positive cell this forces the desired peak inequality. On empty cells it holds by the zero convention. The substitute realizing this test supplies the required $s,h$. $\square$

The reverse implication uses a rich evaluator. With only a particular forecast or a single fixed tariff, substitution can be strictly easier.

## 3. The exact price of a lossless record

Fix a legal prefix with exits $(x,r)$, where $x$ is an immutable external mark and $r$ is the readable record. A writer uses a stochastic matrix $F_{rm}$ to write a persistent symbol $m$; a reader uses $G_{ms}$ to draw a replacement record $s$ in the original alphabet. No randomness or old state is shared except $m$. Local sampling is free, and the reconstructed record is not free storage beyond the next authorized action.

Put $v=(i,x)$ and define
$$
k_{vr}=P_i(x,r),\qquad w_r=\sum_v k_{vr},\qquad
\pi_r(v)=k_{vr}/w_r,\qquad c^d_{vr}=C^d_{i,(x,r)}.
$$
Discard zero-weight records. The vector $\pi_r$ is the normalized column of evidence, equivalently the posterior under a uniform mixing of entrance rows. No such prior is imposed on downstream tests. Define the signature
$$
\sigma(r)=\bigl(\pi_r,(c^d_{vr})_{v,d}\bigr).
$$

**Theorem 3 (lossless width).** Under the audits of Theorem 2, with arbitrary free stochastic postprocessing of the readable record only, a fixed writer is lossless if and only if any records writing the same symbol with positive probability have equal signatures. The minimum number of persistent symbols is the number of distinct signatures. Fixed-length binary storage takes the ceiling of its base-two logarithm.

**Proof.** By Theorem 2, losslessness requires a common reader which recovers the joint exit law and does not raise any conditional peak. Additional free postprocessing can be absorbed into $G$. The reverse simulation is available because the full record can implement $F$ and $G$. Thus for $T=FG$ the conditions are
$$
k_vT=k_v,\qquad
k_{vr}T_{rs}>0\ \Longrightarrow\ c^d_{vr}\le c^d_{vs}\quad\text{for every }d.
$$
Both $w$ and the vector with entries $w_r\pi_r(v)$ are stationary for $T$. For each $v$, expansion of the square gives
$$
\sum_{r,s}w_rT_{rs}\bigl(\pi_r(v)-\pi_s(v)\bigr)^2=0.
$$
Indeed the two square terms each sum to $\sum_r w_r\pi_r(v)^2$, and stationarity of the second vector gives the same value for the cross product before its factor of two. Every positive transition therefore preserves the normalized column and its support. Stationarity also gives
$$
\sum_{r,s} k_{vr}T_{rs}(c^d_{vs}-c^d_{vr})=0.
$$
Every contribution with positive weight is nonnegative, so each is zero. On unsupported cells both costs are zero. If two records share a symbol, choose any output of that symbol with positive probability. The two records each reach it, and hence have the same signature.

Conversely, for each used symbol let
$$
G_{ms}=\frac{w_sF_{sm}}{\sum_r w_rF_{rm}}.
$$
Choose any output on unused symbols. The sum $\sum_rk_{vr}F_{rm}$ is the denominator times the common normalized column at $v$. Substitution gives $k_vFG=k_v$. Every positive transition stays within a signature and preserves its charges. One deterministic symbol per signature suffices, and the necessity argument prohibits fewer even for randomized writers. $\square$

This criterion has a decision interpretation. If two posteriors differ at an event $v$, offer a choice between its indicator loss and a constant strictly between the two conditional means. A shared symbol cannot realize both strict optima. If the posteriors agree but the charges differ at $v,d$, choose a threshold $a$ strictly above the smaller charge and no larger than the greater. A purchase revealing a fresh fair bit for a binary prediction task costs $B_d+1-a$ at $v$ and zero elsewhere, with integer charges, integer threshold and budget $B_d$ equal to the largest old charge in that coordinate. Buying is possible exactly on records with peak below $a$ at $v$, with unsupported cells unrestricted. A shared symbol loses a strictly beneficial purchase. These tests use hidden-state-dependent prices only on the evaluator's side.

## 4. Approximate substitution: two tolerances, not one total variation

For each hidden mode $e$ in a nonempty finite set, let $Q_e(x,r)$ be the original joint law. A writer may now read only a projection $o(r)$. A common reader produces
$$
P_e(x,s)=\sum_{r,m}Q_e(x,r)F(m\mid o(r))G(s\mid m).
$$
The mode is not sent to either table. On every positive summand require legal edges, $Q_e(x,s)>0$, and
$$
c_e(x,r)+h(o(r),m,s)\le U_e(x,s)
$$
coordinatewise. Here $h$ is the recoding charge and $U$ is an allowed peak ceiling, which must itself be funded when the suffix is attached. These are physical constraints. A small probability of exceeding a hard budget is not an admissible error.

Let $A_e=(P_e,Q_e)$, and let $B=(P^B,Q^B)$ be a reference pair, possibly on another alphabet. All pairs satisfy $P\ll Q$, meaning $Q_j=0$ implies $P_j=0$. For $u,v\ge0$ define
$$
D_A(u,v)=\sum_j(uP_j-vQ_j)_+,\quad
\phi_A(z)=D_A(1,z),\quad
S_A V(u,v)=\sum_j V(uP_j,vQ_j).
$$
The first expression maximizes $uE_P f-vE_Q f$ over a common score $0\le f\le1$: take the indicator of positive cells. In particular $\phi_A(1)$ is total variation. An earlier observation can change the two weights differently, which is why the single point $z=1$ generally does not suffice.

### 4.1. Admissible comparisons

A finite continuation plan has three constructors. Stopping gives $V(u,v)=(u-v)_+$. Calling a prescribed supported pair $W$ with continuation $T$ gives $S_W V_T$. Choosing between two available plans gives their pointwise maximum. The same choice applies on both sides of an experiment and may depend on previous marks. With complete marks supplied to the evaluator, these recursions give the worst weighted loss increment: at a leaf choose the better endpoint of the score interval; at a call optimize the residual task at each mark; at a choice take a maximizing branch. Induction proves the assertion. More restricted observation permissions may only reduce this envelope.

A supported prefix has probability rows $(U_i)_i,(V_i)_i$, with $U\ll V$. Its outcome selects a mode $e_i$ and continuation plan $T_i$ before the current mark is drawn. Define
$$
J_A=\sum_i S_{A_{e_i}}V_{T_i}(U_i,V_i),\qquad
J_B=\sum_i S_BV_{T_i}(U_i,V_i),\qquad
d_*=\sup(J_A-J_B)
$$
over all such finite contexts. The notation $V_i$ for the right prefix mass is distinct from the function $V_{T_i}$. Within each experiment the score is shared by its two rows. Across $A$ and $B$ we compare their **separate worst increments**, not the performance of one identified score on two different alphabets.

**Lemma 4 (representation of plans).** For each finite plan there is a finite supported pair $W$ with $V_T=D_W$.

**Proof.** For a stop use a one-point pair. A call applied to $D_W$ corresponds to the independent product of the call pair and $W$, by expanding the sum. At a choice, the maximum at $(1,z)$ is a convex nonincreasing piecewise-linear function $f$ with $f(0)=1$, zero beyond some finite $z$, and slopes in $[-1,0]$. Allocate right-row mass equal to each upward jump of its slope at a positive knot $t$, and mass $1+f'(0+)$ at zero. The masses sum to one. The function $\sum_t Q_t(t-z)_+$ has the same slopes and vanishes on the same final ray, hence equals $f$. Its value at zero gives $\sum_t tQ_t=1$. Use $P_t=tQ_t$ as the left row. Positive homogeneity extends the representation to $u>0$, and both sides vanish for $u=0$. This pair represents the value function; it is not a new physical instrument. $\square$

**Theorem 5 (shared margin).** Put
$$
Z=\{0\}\cup\{P^B_j/Q^B_j:Q^B_j>0\},\qquad
g(z)=\max_e\{\phi_{A_e}(z)-\phi_B(z)\}.
$$
Then
$$
d_*=\min_{\alpha,\beta\ge0}
\left\{\alpha+\beta:\ g(z)\le\alpha+z\beta\quad(z\in Z)\right\}.
$$
A two-outcome prefix followed by immediate stopping detects every proposed nonnegative bound strictly below $d_*$. For a single mode the prefix may instead be attached as an independent binary suffix.

**Proof.** A feasible pair of tolerances controls every $z\ge0$. Between consecutive reference knots the right side of $\phi_{A_e}(z)\le\phi_B(z)+\alpha+z\beta$ is affine and the left side is convex. Beyond the last knot the left side is nonincreasing and the right side nondecreasing. Homogeneity gives
$$
D_{A_e}(u,v)\le D_B(u,v)+u\alpha+v\beta .
$$
For a continuation represented by $D_W$, interchange the two finite sums to obtain
$$
S_{A_e}D_W=S_WD_{A_e}\le S_WD_B+u\alpha+v\beta.
$$
Summing over prefix outcomes gives $J_A-J_B\le\alpha+\beta$.

Conversely, suppose every binary prefix with an immediate stop has gap at most $d\ge0$. We claim the following inequalities, with all arguments in $Z$:
$$
\begin{aligned}
g(x)&\le d &&(x\le1),\\
g(y)&\le yd &&(y>1),\\
(y-1)g(x)+(1-x)g(y)&\le (y-x)d &&(x<1<y).
\end{aligned}
$$
For $0<x\le1$ take $U=(1,0)$ and $V=(x,1-x)$, selecting a maximizing mode in the first cell. Also $g(0)=0$. For $y>1$ take $a=1/(y+\eta)$ with $\eta>0$, and use $U=(a,1-a)$ and $V=(ay,1-ay)$. The first cell gives $ag(y)$; the second contributes at least $-(1-ay)$ because $u-v\le D_A(u,v)\le u$ for every pair. Letting $\eta$ decrease to zero gives the second inequality. The perturbation is essential to retain $U\ll V$. For $0<x<1<y$ take $a=(y-1)/(y-x)$, $U=(a,1-a)$ and $V=(ax,(1-a)y)$, choosing a maximizing mode separately in each cell. The resulting gap is the left side of the third inequality divided by $y-x$. For $x=0$ this reduces to the second inequality.

Now set
$$
\beta=\max\bigl(\{0\}\cup\{(g(y)-d)/(y-1):y\in Z,\ y>1\}\bigr),
\qquad \alpha=d-\beta.
$$
The second inequality ensures $\beta\le d$. High knots satisfy the required bound by construction. For low knots the first inequality suffices if $\beta=0$; otherwise the third inequality with a maximizing high knot gives $g(x)\le d-(1-x)\beta$. The knot $1$, when present, uses the first inequality. Hence the finite program is feasible with total $d$. Finally $d_*\ge0$, since prefixes $U=(1,0)$, $V=(t,1-t)$ with $t\downarrow0$ give both immediate-stop envelope values in $[1-t,1]$. For one mode an independent product is unchanged up to permutation when its factors are reversed. $\square$

The proof gives a finite formula: take the largest of zero and the left sides of the three inequalities after dividing by the coefficients of $d$. It does not assume that the worst context attains the supremum. With fixed $F$, remove forbidden reader edges and impose stochastic rows on $G$. Each $P_e(x,s)$ is affine in $G$; introducing a nonnegative upper variable for each positive part at each knot turns Theorem 5 into a linear feasibility test. Simultaneously unknown $F,G$ need not give a linear problem.

### 4.2. What transfers to an installed policy?

At an interface the original policy uses $\pi(a\mid s)$; the replacement draws $(s,a)$ with probability $G(s\mid m)\pi(a\mid s)$. The authorized menu must allow every resulting positive action. Suppose one fixed set of tables works across all histories using each address, physical charges have been funded on every path, and a finite reference plan $T$ covers all the actual continuations. At each call $\ell$, let $\alpha_\ell,\beta_\ell$ satisfy the corresponding pointwise comparison for all its possible modes. For a common terminal loss in $[0,1]$,
$$
R_{\mathrm{new}}-R_{\mathrm{old}}
\le V_T(1,1)
+E_{\mathrm{new}}\sum_{\ell\ {\mathrm{visited}}}\alpha_\ell
+E_{\mathrm{old}}\sum_{\ell\ {\mathrm{visited}}}\beta_\ell.
$$

To prove this, retain the action as part of the analytical mark. Applying the same conditional action law on both rows preserves $D_A$: the common action probability factors out of each positive part and sums to one. Induct on the tree with left and right weights $u,v$. The terminal bound is $(u-v)_+$. At each call the child weights become $uP_j,vQ_j$. The two sums of future charges in the induction hypothesis become the corresponding conditional expectations. Lemma 4 and the propagation inequality in Theorem 5 add $u\alpha_\ell+v\beta_\ell$; a choice takes the prescribed maximum. Setting $u=v=1$ proves the claim. In particular the local margin is not the whole risk bound. Even a zero margin leaves the reference plan's own value. A fixed physical task can be easier than the statistical envelope.

### 4.3. The price of letting a prefix choose the mode

For $0<c<1$ use the symmetric binary pair
$$
B_c=\left(\frac{(1,c)}{1+c},\frac{(c,1)}{1+c}\right),
\qquad
X(p,q)=\sum_j(cq_j-p_j)_+,\quad
Y(p,q)=\sum_j(cp_j-q_j)_+.
$$
Since $X=\phi_{(p,q)}(c)-(1-c)$ and $Y=c\phi_{(p,q)}(1/c)$, Theorem 5 yields
$$
d_{\mathrm{joint}}=\max\{X_*,Y_*,(X_*+Y_*)/(1+c)\},
$$
where each star takes its own maximum over modes. If the mode is fixed before the prefix, the price $d_{\mathrm{sep}}$ is the maximum over modes of the same formula without stars inside it. For every reference, $d_{\mathrm{sep}}\le d_{\mathrm{joint}}\le2d_{\mathrm{sep}}$: use the common allocation $(d_{\mathrm{sep}},d_{\mathrm{sep}})$ for the upper bound.

The factor cannot be reduced even after optimizing the common reader. Let $u=1/n$, $n\ge4$, $c=2u$, and let $\mu$ be uniform on $n$ records. One persistent symbol forces the new law to be a single row $p$. The old modes have laws
$$
L_i=(\mu+\delta_i)/2,\qquad H_i=(1+u)\mu-u\delta_i .
$$
For any $p$, choose $i,j$ with $p_i\le u\le p_j$. The cell $i$ of $L_i$ forces $X\ge u^2$ and cell $j$ of $H_j$ forces $Y\ge u^2$. Conversely $p=\mu$ gives $(X,Y)=(u^2,0)$ for all $L_i$ and $(0,u^2)$ for all $H_i$, by direct substitution using $u\le1/4$. Thus the optimized separate and joint prices are $u^2$ and $2u^2/(1+2u)$. The ratio tends to two although the absolute difference tends to zero.

## 5. Exact width and the cost of protecting all continuations

Assume one known positive law $q$ on ordered records $1,\ldots,n$, no additional external mark, nondecreasing physical charges $a_1,\ldots,a_n$, and slack $s\ge0$. The writer sees the entire record. Local randomization is free. The only edge constraint is that a positive path from input $i$ to output $j$ must satisfy $a_i\le a_j+s$. This condition leaves room for any nonnegative subsequent surcharge based on the replacement record, with the indicated slack.

### 5.1. One decoder that minimizes the entire testing curve

Write $Q_i=\sum_{j\le i}q_j$, $Q_0=0$. For each used symbol of any writer take the greatest input rank that can write it. Let $S$ be the set of those ranks; $n\in S$. Define
$$
U_0=0,\qquad
U_i=\max\bigl(\{0\}\cup\{Q_h:h\in S,\ a_h\le a_i+s\}\bigr)
\quad(1\le i\le n).
$$

**Lemma 6 (prefix capacities).** Every output law $p$ of the original writer has cumulative sums $P_i\le U_i$. By rewriting each input to the least $h\in S$ no smaller than it, every such law is realizable using at most $|S|$ symbols. Moreover one reader for that rewritten table simultaneously attains
$$
\Phi_S(z)=\min_p\phi_{(p,q)}(z)
=\max_{0\le i\le n}\{1-U_i-z(1-Q_i)\}
\qquad (z\ge0).
$$

**Proof.** A symbol contributing to output ranks at most $i$ must have maximum input rank $h$ with $a_h\le a_i+s$. The total mass of such symbols is at most $U_i$. Conversely the threshold writer in the statement assigns consecutive blocks to their final ranks $h$. Arrange these blocks in order on the unit interval with their original masses. Partition the same interval into output intervals of lengths $p_j$ in increasing order. Read from a block by normalized lengths of intersection with output intervals. Every output interval ending at $P_j\le U_j$ overlaps only blocks affordable at $j$, up to endpoints of measure zero. This proves attainability.

The tail after each rank $i$ gives the displayed lower bound by testing its indicator. To attain it simultaneously, minimize $\sum_jp_j^2/q_j$ over the compact nonempty set of feasible laws. If $p_i/q_i>p_j/q_j$ for $i<j$, moving small mass from $i$ to $j$ decreases the objective and only loosens cumulative constraints. Thus the ratios are nondecreasing. At any strict rise from $i$ to $i+1$, moving a small amount back would improve the objective unless $P_i=U_i$. For each $z$, the positive parts therefore occupy a tail starting at a tight constraint, with empty and full tails covered by $i=n,0$. Summing on that tail proves equality at every $z$. $\square$

For example, take uniform $q$, strictly increasing charges and zero slack. At $z=1$ the minimum total variation equals $\max_i(Q_i-U_i)$. Within a block of length $b$ the largest gap is $(b-1)/n$. Therefore with at most $m$ symbols the optimum is
$$
\delta_m=\frac{\lceil n/m\rceil-1}{n}
=\frac{\lfloor(n-1)/m\rfloor}{n}.
$$
The largest block cannot be shorter than $\lceil n/m\rceil$, and consecutive blocks of balanced lengths attain the bound. The reduction from arbitrary writers in Lemma 6 makes this also a converse against randomized writing. This is a one-cut total-variation result, not yet the price of all contexts.

### 5.2. A sharp factor of two in symbols

Fix the reference $B_c$ of Section 4.3 and an additive tolerance $d\ge0$. Let $m_{\mathrm{fixed}}$ be the minimum number of symbols when the only statistical test appends the independent experiment $B_c$ to both the candidate and reference. Let $m_{\mathrm{all}}$ require instead every context of Theorem 5. Each optimization may redesign the tables, but a single installed pair must serve all tests in its own class.

Expanding the product by the two cells of the binary experiment gives
$$
\operatorname{TV}((p,q)\otimes B_c)-\operatorname{TV}(B_c\otimes B_c)
=\frac{X+Y}{1+c}.
$$
Here total variation of a pair compares its left and right rows, and the product is row by row. Indeed the product variation is $(\phi_{(p,q)}(c)+c\phi_{(p,q)}(1/c))/(1+c)$, and the reference product has variation $(1-c)/(1+c)$. Thus the fixed test demands $X+Y\le(1+c)d$; the full test additionally demands $X,Y\le d$.

**Theorem 7 (sharp width overhead).** Under the ordered model,
$$
m_{\mathrm{fixed}}\ \le\ m_{\mathrm{all}}\ \le\ 2m_{\mathrm{fixed}}.
$$
For each positive integer $k$ there is a problem with widths $k$ and $2k$.

**Proof.** Test inclusion proves the first inequality. Take a fixed-test solution of width $m$. Replace it by the threshold writer and simultaneously optimal reader of Lemma 6 without increasing either $X$ or $Y$. For each distinct capacity value $U_i<1$, including zero, add to $S$ the first rank $j$ with $Q_j>U_i+d$, if one exists. There are at most $m$ such values, since $n$ is already a threshold. Call the new capacities $V_i$. They satisfy $V_i\ge U_i$ and
$$
Q_i>U_i+d\quad\Longrightarrow\quad V_i\ge U_i+d ,
$$
since the added rank lies at or before $i$. By Lemma 6 the new optimal reader has
$$
X'=\max_i(cQ_i-V_i),\qquad
Y'=\max_i\bigl(c(1-V_i)-(1-Q_i)\bigr).
$$
Neither term increases, so their sum is still admissible. When $Q_i\le U_i+d$, both expressions inside the maxima are at most $Q_i-U_i\le d$. Otherwise they are bounded by $X-d$ and $Y-cd$, respectively. These are at most $cd$ and $d$ by the original sum constraint. Both new maxima are at most $d$, proving the upper bound.

For sharpness let $n=2k$, $N=2^n-1$, $q_i=2^{i-1}/N$, $a_i=i$, $s=0$, $c=1/2$ and $d=1/(3N)$. If a threshold $i$ is missing, $P_i\le Q_{i-1}$, and the prefix test gives
$$
X\ge Q_i/2-Q_{i-1}=1/(2N)>d.
$$
All $n$ thresholds are necessary for all contexts. The identity attains this width. For the fixed test merge consecutive pairs $(2j-1,2j)$. From pair $j<k$ output $2j$ with probability $1/3$ and $2j+1$ with probability $2/3$; from the last pair always output $n$. All paths are affordable. The output has $p_1=0$ and $p_i=q_i/2$ for $2\le i<n$, with the residual mass at $n$. Hence $X=1/(2N)$ and $Y=0$ (in particular $q_n>1/2$), exactly passing the fixed test. The upper bound just proved forces $m_{\mathrm{fixed}}\ge k$, which completes the proof. $\square$

The example doubles the **alphabet size**, not the bit count. It adds exactly one fixed-length binary bit. Its tolerance also decreases exponentially with $n$. It does not exhibit a doubling law at a fixed positive tolerance for arbitrarily large alphabets.

## 6. Why the evaluation contract matters

Theorem 3 does not imply that every useful memory is a partition into equal posterior-and-charge signatures. Consider instead a choice between stopping and buying one experiment at a publicly posted price $a\ge0$. The price is added to expected Brier loss, not subject to a hard path cap. Under each old history $h$ the same target bit $Y$ is fair. A receipt $o$ has law $q_h(o)$, and an informed agent knows a bit $v_h(o)$ equal to $Y$ on the support. The price is revealed after writing memory. No additional witness is required.

**Proposition 8 (one-read conflict graph).** Join two histories if some receipt has positive probability for both and opposite informed bits. The minimum number of deterministic old memory symbols that preserves the informed optimum for every price and every history is the chromatic number of this graph. Every nonempty finite simple graph occurs in this model.

**Proof.** A stop with forecast $1/2$ costs $1/4$ in expectation. The informed purchase costs $a$ and has zero prediction loss. For $a<1/4$ optimality requires buying and being correct on every supported receipt. Adjacent histories thus cannot share a symbol. In any independent set the partially specified bit maps agree wherever their supports overlap. Their union defines a common perfect decoder. Buy below $1/4$ and otherwise stop, proving sufficiency.

To realize a graph, use a receipt column for each edge and place bits zero and one on its two endpoints, leaving every other entry blank. Add two columns constant across all histories, one zero and one one. In each row assign total probability $1/2$ uniformly to the entries of each bit, and zero to blanks. The bit is fair and the graph is exactly the prescribed one. Equivalently draw the bit first and give receipt $o$ conditional probability $2q_h(o)$ if its bit matches and zero otherwise. This realizes a fixed truth rather than changing it when a purchase is made. $\square$

A matching of $m\ge1$ edges and an isolated vertex needs two memory symbols but exactly $m+2$ receipt labels. Each column with opposite bits covers at most one matching edge, since two would induce extra crossings. The isolate cannot appear in any such column and needs two more labels for its own two bits. The construction above attains the bound. Thus two resources sometimes both called “number of states” can have arbitrarily different sizes.

The more general [economic-signature analysis](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/README.md) allows tests starting at any public node, whereas the [root-exposure analysis](https://github.com/20171806011/EM-FloatFormer/blob/a809e5d189d82baf6e90743f9317cbabb53a5d42/research/causal-root-exposure/README.md) starts only at the root. They show why permission to test a stop and a requirement to supply a common witness must be stated explicitly. Proposition 8 uses only the one-purchase case with automatic witnesses. No general pairwise compatibility claim is made for binding witness requirements.

## 7. Forecast coherence under repeated use: companion evidence

A different question arises if the same small state must produce forecasts at every time. With access to the full past one may compute a new state at each cut. A recursive machine instead updates from its old state and the next observation. Requiring histories with the same exact posterior to receive the same report further restricts this machine. Report equality does not by itself demand equality of internal states.

The completed **Signal Bridge** study reports the following permanent worst-case forecast errors for one six-symbol sensor and **two persistent states**, not two bits:

| Admissible procedure | Reported optimal error |
|:--|--:|
| Recode from full history at each cut | $3/64$ |
| Update recursively, with no equal-report restriction | $1/16$ |
| Update recursively and give equal reports at equal posteriors | $3/32$ |

In that study, a two-state recursive forecaster meeting tolerance $1/16$ must already separate two equal-posterior reports by at least $5/128$ at step three. Three states suffice for coherent reporting at that tolerance. Thus the reported separation concerns the implementability of entire report trajectories, not the statistical sufficiency of a posterior at a single instant.

The same study reports a class boundary for known, time-homogeneous, passive binary hidden-state sources. In its notation each signal's posterior update is a strict contraction, $B$ bounds the sum of the update Lipschitz constants, and $R>1$ bounds all future-word likelihood ratios in both directions. For positive tolerance $e$, the claim that **each model has its own** finite-state permanent coherent forecaster of the probability of a designated next visible symbol is reported to hold exactly when
$$
B\le1\qquad\text{or}\qquad e\ge\frac{R-1}{2(R+1)}.
$$
The alphabet can vary between models. The negative direction concerns the existence of a counterexample in the class, not the impossibility of forecasting every model beyond the boundary.

These statements are **reported companion results**, not deductions from Theorems 1–7. The final verification report identifies a sealed archive, but its full sensor matrices, conventions and proofs are not reproduced here. Neither the numerical example nor the class boundary is used in any proof in this manuscript.

## 8. Discussion

The exact and approximate criteria answer different questions. The exact audit can expose each entrance and each charged exit. Its lossless representation must preserve both conditional evidence and the path budgets paired with it. The approximate criterion prices a loss envelope after the physical path check, and its two tolerances reflect the two probability laws weighting future visits. The ordered model then shows that robustness to continuation choice has a sharp, finite cost in persistent symbols.

Three qualifications matter. First, exposing fewer marks, accepting fewer kinds of scores, or changing a hard budget into an expected fee changes the equivalence relation itself. Second, a reader optimized separately for each hidden mode need not be implementable before the mode is selected. Third, a succession of independently optimal cuts need not admit a common recursive implementation. Even the operation used to combine tasks matters: the [interleaved all-word study](https://github.com/20171806011/EM-FloatFormer/blob/72696102c073aa3dcddf4746a26d19e1ae6c3f68/research/causal-global-tape-and-composition/README.md) concerns conjunction of interleaved inputs under a simultaneous random-tape success criterion, not the serial independent-randomness contract of Theorem 1.

The finite table calculus can require exponentially many distinct realizations. It does not make arbitrary continuous controller design efficient, assign zero cost to real hardware operations, or certify a particular physical sensing device. Its operational conclusion is narrower: when the stated tests and permissions apply, one can tell exactly which evidence and which resource obligations must survive a boundary.

## 9. Evidence and reproducibility ledger

The proofs in Sections 2–6 are mathematical arguments in this manuscript. The following pinned packages provide the source definitions, narrower machine-checked statements, audit commands and exact arithmetic records. Counts are package-wide named declarations including auxiliaries; they are not counts of independent main results. This editorial synthesis did not rerun a Lean build or the sealed signal study.

- **Exact composition.** [Model and substitution](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/MODEL.md), [lossless signatures](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/MEMORY.md), [ordered charges](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/CHAIN.md), [verification log index](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/AUDIT.md). The records cover 54 Lean modules and 538 named theorems. Relevant declarations include `summarize_execute`, `serial_assoc`, `contextual_iff`, `compression_iff`, `causal_width`, `finite_test_basis` and `flat_price`.
- **Approximate composition.** [Context margins](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/MARGINS.md), [mode selection](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/MODES.md), [best curve](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/PATH.md), [sharp overhead](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/OVERHEAD.md), [verification index](https://github.com/20171806011/EM-FloatFormer/blob/f98ff52bdb91f1091891c9dbd0abde746366a083/research/causal-approximate-composition/CHECKS.md). The records cover 183 Lean modules and 1,108 named theorems, including `all_margins`, `margin_prices`, `tolerable_regret`, `reader_optima`, `minimum_curve`, `double_suffices` and `double_is_sharp`. The explicit probabilities of the sharp decoder are also checked by exact arithmetic; the formal width argument need not use that particular decoder.
- **Receipt conflicts.** [One-read construction](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/TAGS.md) and [coverage notes](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/COVERAGE.md). The package reports 142 named theorems, including adapted results. Proposition 8 is the restricted case proved directly above.
- **Signal Bridge, unpublished.** The originating report records 135 Lean modules, 764 named theorems, a fresh aggregate replay and 16 exact CPU programs. Of 2,721 rational-kernel table tests, 1,981 yielded certificates and 740 were left undecided. A separate integrity check covered the archive and 194 manifest entries on the original host. This verifies file integrity, not a second proof replay. Archive SHA-256, grouped for readability:

```text
edd3fe19 ba8634d3 98f4e026 48ba7a16
e1dbe9b9 9d40325c 79deff69 9590f754
```

To reproduce either composition package, use its own pinned revision and change into its corresponding research directory. With Python 3.12, Lean 4.36.0 and the prepared mathlib tree described in the linked audit notes, run:

```bash
sha256sum -c SHA256SUMS
bash verify.sh --cpu
bash verify.sh --lean
```

Both composition packages record per-module builds with `--trust=0`, axiom reports, module checks and a fresh aggregate replay. The reported theorem dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. They do not formalize the Python interpreter, file operations, the entire manuscript, or physical assumptions outside the specified finite models.
