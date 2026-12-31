## Theorem I-A. From log score to decisions, with sharp boundaries

### DR1. The two envelopes, not a conversion factor

Fix a node with a positive prior $p$ on $m$ supported states, finite actions (including any refusal), and losses in $[0,L]$. Take any finite adaptive continuation, with reader coins included, and let $X$ here denote its **terminal posterior**. All quantities in this chapter are conditional on the node. Choose a starting Bayes action $a_0$ and put
$$
 g_a=\ell_{a_0}-\ell_a,\qquad
 R(x)=\max_a x\cdot g_a,\qquad d(x)=D(x\Vert p).
$$
The posterior has mean $p$, by summing the joint table. Thus $\Delta=E R(X)\ge0$ and $I=E d(X)=H(p)-E H(X)$, regardless of the number of steps or optional stopping. Equality $\Delta=0$ holds **exactly** when $a_0$ is optimal at every positive leaf, equivalently the leaves stay in its closed Bayes cell. This remains true with ties and holds for every choice of $a_0$. Net values for a given plan are $I-C_I$ and $\Delta-C_D$, with the plan's expected costs in the two units.

Let $P$ be any compact posterior domain containing $p$. A useful convex instance, for a transcript with two-sided log-likelihood diameter at most $B$, is
$$
 P_B=\{x\in\Delta_m:x_i p_j\le e^B x_j p_i\ \text{for all }i,j\}.
$$
Use the whole simplex for $B=\infty$. Given the sole restrictions $X\in P$ and $E X=p$, the **exact** range of $\Delta$ at any feasible $I=s$ is $[D_-(s),D_+(s)]$, where
$$
\begin{aligned}
 D_+(s)&=\inf_{v,\lambda}\left\{\lambda s+
 \max_{x\in P}\big[R(x)-v\cdot(x-p)-\lambda d(x)\big]\right\},\\
 D_-(s)&=\sup_{v,\lambda}\left\{\lambda s+
 \min_{x\in P}\big[R(x)-v\cdot(x-p)-\lambda d(x)\big]\right\}.
\end{aligned} \tag{DR1}
$$
Both multipliers are unrestricted in sign. Each end is attained by a channel with at most $m+1$ outputs. These are sharp *experiment* bounds, not a claim that a specified panel has all those channels.

**Proof.** Take the compact convex hull of $(x,d(x),R(x))$. Its section above $(p,s)$ is exactly the interval in question: atoms of weight $w_z$ at $x_z$ are implemented by the channel $P(z|t)=w_z x_z(t)/p_t$. For the upper bound separate the hull from $(p,s,D_++\eta)$ for $\eta>0$, interpreting $D_+$ temporarily as the maximum in the section. The last component of an upper separating normal must be strictly positive by comparison with the maximum itself. Normalize and take $\eta\downarrow0$. Reverse the inequality for the minimum. If an extremizer has more than $m+1$ atoms, perturb weights preserving mean, mass and $s$ along a linear dependence. Both small signs are feasible, so the objective must be constant; move until one atom disappears. Realization proves sharpness, including the diameter constraint by the channel formula. $\square$

For polytopes these formulas have a finite cell decomposition. On each cell specified by a maximizing $a$, $R$ is linear; a convex maximum or concave minimum uses a vertex. For an upper maximum with $\lambda>0$, maximize each linear branch minus KL on $P$: putting $z_i\propto p_i e^{(g_{a,i}-v_i)/\lambda}$ leaves a constant minus $\lambda D(x\Vert z)$. The lower minimization with $\lambda<0$ uses the same completion with the sign reversed on each action cell. In particular if $P$ is a polytope then the last information level at which zero gain is possible equals
$$
 s_0=\max\left\{\sum_j w_j d(x_j):\quad
 x_j\in{\rm vert}(P\cap\{R=0\}),\quad \sum_j w_jx_j=p,\quad w_j\ge0\right\}.
$$
Indeed splitting into vertices increases the convex cost $d$ and keeps $R=0$; mixing with the constant posterior fills $[0,s_0]$. A large $s_0$ can make a strong information lower bound useless for continuation.

**DR1a (necessity of the output count).** For every $m\ge2$ use uniform prior and just two loss columns, the unit vectors $e_1,e_2$, with Bayes risk $\min(x_1,x_2)$. Use the unrestricted posterior simplex. By the entropy chain rule and the entropy chord,
$$
 H(x)\ge (x_1+x_2)h(x_1/(x_1+x_2))\ge2\ln2\min(x_1,x_2),
$$
omitting a zero-mass term. Equality throughout requires a simplex vertex or $(e_1+e_2)/2$: the mass on the pair is zero or one and any outside mass is concentrated, while strict concavity gives the three chord contacts inside. At information $s=\ln m-(\ln2)/m$, gain is therefore at least $1/(2m)$. For equality the mean and entropy identities prescribe mass $1/m$ on the midpoint, $1/(2m)$ on each of the first two vertices and $1/m$ on each other vertex. These weights work and all are necessary, proving exact sharpness of $m+1$.


### DR2. Margins, refusal faces and conditional dependence

Write $m_a=-p\cdot g_a\ge0$, $w_a=\max_i g_{a,i}-\min_i g_{a,i}$ and omit every competitor identical to the baseline on the prior support, including the baseline itself. Take these maxima over the remaining competitors, with bound zero if none. Pointwise
$$
 R(x)\le\max_a [w_a\|x-p\|_{\rm TV}-m_a]_+ .
$$
This follows by subtracting the minimum coordinate and using the positive mass of $x-p$. In particular $\Delta\le(\max w_a)\sqrt{I/2}$. If all competing columns have positive margin then
$$
 \Delta\le I\max_a w_a^2/(8m_a)
$$
by $(w t-m)_+\le w^2 t^2/(4m)$ and M2. With no competitors the gain is zero. For a likelihood cap, the crossing test $\max_{x\in P_B} x\cdot g_a\le0$ for every $a$ rules out all improvement. In the binary refusal problem the possible boundaries are $c,1-c$ for refusal price $0<c<1/2$, not just $1/2$.

For convex $P$ with $p$ in its relative interior the least constant in $\Delta\le\Gamma I$ over these experiments is
$$
 \Gamma=\sup_{x\in P,\ x\ne p} R(x)/d(x)
$$
(empty supremum here means zero). For sharpness give a fixed $x$ small weight $t$ and balance with $(p-tx)/(1-t)$, whose KL is $O(t^2)$ by Taylor expansion at the strictly positive $p$; its regret is nonnegative. On the full simplex $\Gamma$ is equivalently the infimum over $\gamma>0$ satisfying
$$
 \sum_i p_i\exp(g_{a,i}/\gamma)\le1\quad\text{for every }a.
$$
Indeed the maximum of $x\cdot g_a-\gamma d(x)$ equals $\gamma$ times the log of the displayed sum by the normalization argument of DR1. On the full simplex, if two Bayes-optimal actions at the starting prior have distinct losses on the support, strict convexity of the exponential forces $\Gamma=\infty$. Conversely a small segment remaining within one action cell in both directions from $p$ supports positive information and no improvement. A strict local margin therefore controls one direction without providing the other.

**Column versus path.** Let $Q_t=\prod_i W_i(\cdot|t)$ use the true single-column laws at the initial node, and let $P_t$ be the full row laws, with $\sum p_t D(P_t\Vert Q_t)\le\delta$. If each column has common support and log-likelihood diameter $\le B$, then a depth-$k$ transcript under $Q$ has posterior in $P_{kB}$: factors for choosing addresses cancel and the row ratios multiply. This is false for $P$ in general. For the same tree, including its costs if comparing those, let $I_Q,\Delta_Q$ use the product experiment and **its own** optimal terminal reports. Then
$$
 |\Delta_P-\Delta_Q|\le L v,\qquad
 |I_P-I_Q|\le \min\{\ln m,\ h(v)+v\ln m\},\quad
 v=\|P_{T,Z}-Q_{T,Z}\|_{\rm TV}\le\min(1,\sqrt{\delta/2}).
 \tag{DR2}
$$
Here $h$ is binary entropy in nats. Expected charges of range $C$ differ by at most $Cv$. The risk bound follows by evaluating each experiment's best rule in the other, since the starting law is common. For the information bound the two joint laws have a common component of mass $1-v$ (pointwise minimum); the residuals of mass $v$ may differ. Conditioning additionally on the component flag decreases conditional entropy by between zero and $h(v)$. Each residual entropy lies in $[0,\ln m]$, giving the stated bound, with the zero-mass cases by omission. Use the actual $v$ or maximize the right side over its allowed interval. Thus intersect DR1 for the actual posterior domain with the enlarged product envelopes at all admissible $I_Q$. For example a log-odds distance greater than $kB$ from both binary refusal boundaries prevents product cell changes; the true gain is at most $L\sqrt{\delta/2}$. At a later positive history $h$ **restart** the comparison at the true posterior $P(T|h)$ and use the original product rows on unread columns. This is not generally $Q(\cdot|h)$. Replace $\delta$ by the true conditional unread KL to those reference rows, averaged under that true posterior. At an interruption or a stopping frontier meeting every path exactly once, the expected residual plus the expected sum of past one-step KL discrepancies is the starting expenditure (BK3). For a partial antichain the weighted residual and the already charged prefix costs sum to at most that budget. Do **not** sum remaining budgets at nested nodes. For example, a fresh independent first column before a dependent panel leaves the entire budget unchanged. BK4–BK8 give sharper paid cuts and hidden-dependence extremizers.

**Exact panel restriction.** If alphabet sizes, costs, tables and depth are fixed, sharp joint constraints on $(I,\Delta,C_I,C_D)$ are also finite dimensional. Vary the full table over the nonnegative row simplices satisfying the given marginals, their diameter restriction and conditional KL budget. For each *one* table form, for each deterministic address/stop tree, its leaf columns $u_z(t)=P(t,z)$ and masses $s_z$. Use the vector
$$
 \left(\sum_z s_z d(u_z/s_z),\ \sum_z\max_a u_z\cdot g_a,\
 E C_I(Z),\ E C_D(Z)\right).
$$
Omit zero leaves. Take the convex hull for observed independent randomization, then the **union** over tables, and slice at the known net information and charges. Minimize and maximize the decision net on that slice. This is an exact two-sided variational rule, not a relaxation: all the maps extend continuously at zero leaves, the fixed-table ambiguity sets are compact, a mixture needs at most five trees by M2, and a sampled tree index known to the reader carries no target information. Conversely any finite policy with such coins is a mixture by pre-sampling the choices. Only include actually available trees. For deterministic-only policies omit the convex hull; if optimizing over unknown column marginals too use the entropy expression for total correlation and the closed ratio inequalities. A union need not fill its interval. Interchanging union and convex hull can silently give the controller a world index.


### DR3. Binary classification: both boundaries in closed form

Put $p=P(T=1)\le1/2$ by exchanging labels and write $h^{-1}$ for the inverse on $[0,1/2]$. For ordinary 0–1 error, no cap and $0\le I\le h(p)$,
$$
 \boxed{\quad
 \max\{0,p-(h(p)-I)/(2\ln2)\}\le \Delta
 \le p-h^{-1}(h(p)-I).\quad} \tag{DR3}
$$
For the proof set $e(x)=\min(x,1-x)$. The conditional entropy is $E h(e)$, between $2\ln2\,E e$ by the chord and $h(Ee)$ by concavity. Also $Ee\le p$. Equality in the upper gain bound uses posterior values $r,1-r$ with $r=h^{-1}(h(p)-I)$ and weights giving mean $p$. For the lower gain bound when $h(p)-I\le 2p\ln2$ use $0,1/2,1$ with middle mass $(h(p)-I)/\ln2$ and remaining weights chosen for mean $p$. At larger entropy mix the mean-$p$ experiment on $0,1/2$ with the constant posterior $p$. This proves simultaneous sharpness of the two bounds separately at every information level. At a constant target only zero gain is possible.

There is an equally small test at **finite** path diameter $B$. For $0<p\le1/2$, let $[l,u]$ be the interval with endpoints of log odds $\ln(p/(1-p))\pm B$. If $u\le1/2$ all feasible gains vanish; conditional entropy ranges from the chord of $h$ on $[l,u]$ evaluated at $p$ to $h(p)$ by concavity and mixing, a singleton if $l=u$. Otherwise $l<1/2<u$ except the already handled singleton. At proposed gain $t\ge0$ put
$$
 r_+=t/(2u-1),\qquad r_-=(1-2p+t)/(1-2l).
$$
Necessarily $r_++r_-\le1$. Subject to this, the attainable conditional entropies are precisely the interval between
$$
 r_-h(l)+r_+h(u)+(1-r_+-r_-)\ln2
$$
and
$$
 \max_{r_+\le v\le1-r_-}
 \left[(1-v)h\!\left(\frac{p-(v+t)/2}{1-v}\right)
       +v h\!\left(\frac{v+t}{2v}\right)\right]. \tag{DR3b}
$$
A zero-mass term is omitted. The maximum is at $v=t/(1-2p+2t)$ clipped to that interval, or any $v$ in the $0/0$ case. To see this, $t=E(2X-1)_+$ while $E(1-2X)_+=1-2p+t$. Spreading each side of the kink to its two endpoints minimizes entropy, giving the stated masses. At fixed upper-side probability $v$ collapse each side to its mean for the maximum. Its objective is concave (each term is an entropy perspective: apply concavity with weights proportional to masses). The unconstrained equal-error choice makes the two folded means equal and attains the global Jensen bound. It lies in the full unrestricted mass interval, so clipping maximizes on any subinterval. Mixing the two experiments fills the interval. With refusal or more kinks one may likewise split at every cell boundary, using a chord for each minimum and a mean for each maximum.

An immediate distinction: **extension** of the observation can never increase Bayes 0–1 error. **Substitution** of another experiment of higher information can. At the fair binary prior compare two optional one-column experiments at equal price (comparing post-observation errors, not optional skip policies) with information difference $d\in[0,\ln2]$ (new minus old). The exact largest new-minus-old error is
$$
 \max_{d\le H\le\ln2}\{(H-d)/(2\ln2)-h^{-1}(H)\},
 \quad H_{\rm opt}=\max\{d,h(1/5)\}.
$$
This follows from DR3 for each of the two experiments; their columns can be drawn independently conditional on the bit. Differentiating in $h^{-1}(H)$ gives $h'(1/5)=2\ln2$. In particular the gap is positive for $0\le d<\ln(5/4)$ and then equals $(\ln(5/4)-d)/(2\ln2)$. The sharp pair is a symmetric noisy bit versus a reveal-or-erase experiment. Smoothing both toward strictly positive rows preserves every strict separation by continuity, though not necessarily the exact boundary value.

### DR4. When a stopping certificate transfers

At each positive node let $j$ index the finite nonempty deterministic continuations, each using at least one read, with optimized terminal reports. Write $I_j,\Delta_j$ for their gross gains and $n_j\ge0$ for their vectors of expected chargeable visits. Coordinates may be addresses or history-address pairs; $\mathbf1\cdot n_j\ge1$. Let $p_c\ge0$ be prices in nats and let decision prices be $\lambda p_c$ with $\lambda>0$. Use $J_j=\Delta_j/\lambda$. Policies with public coins do not raise a linear maximum. Stopping is optimal for score $F=I$ or $J$ on exactly
$$
 S_F=\{p_c\ge0:\ n_j\cdot p_c\ge F_j\ \text{for all }j\}.
$$
Continuation means a **strictly profitable** continuation exists, not that an arbitrary next test is safe. With no nonempty tree both stop sets are the whole orthant.

For **all** prices, exact information STOP implies risk STOP if and only if for each $j$ there are nonnegative numbers $b_i$ (depending on $j$) with
$$
 \sum_i b_i n_i\le n_j,\qquad \sum_i b_i I_i\ge J_j. \tag{DR4}
$$
Exact information CONTINUE implies strict risk CONTINUE if and only if the same test holds with $I,J$ exchanged. Thus the two certificates are interchangeable exactly when the two downward-payoff, upward-resource cones coincide. With positive scalar prices for a fixed count metric this reduces to equality of the largest gain-per-expected-count ratios. To transfer **every** individual profitable information witness at every price it is necessary and sufficient that $J_j\ge I_j$ for all $j$: sufficiency is immediate, and if $J_j<I_j$ choose a uniform component price strictly between $J_j/(\mathbf1\cdot n_j)$ and $I_j/(\mathbf1\cdot n_j)$. This is stronger than recognizing a profitable node. To guarantee optimal next actions compare the maxima restricted to each proposed first address, not just the two stop sets.

**Proof.** The first implication is $S_I\subseteq S_J$. Summing the inequalities with $b_i$ proves sufficiency. Conversely the cone of points $(n,z)$ dominated as in (DR4) by combinations of $(n_i,I_i)$ is closed: along a convergent sequence the sums of coefficients are bounded by $\mathbf1\cdot n$. If $(n_j,J_j)$ is outside, separate it from the cone with a functional $s\cdot n-tz$ nonnegative on the cone and strictly negative at that point. Free disposal implies $s\ge0,t\ge0$; $n_j\ge0$ forces $t>0$. Then $s/t\in S_I\setminus S_J$. The strict continuation implication follows by taking complements. If the user accepts a **weakly** profitable continuation in a tie, a price violating the reverse inclusion with equality for some risk tree can be increased in every component by a sufficiently small positive amount to keep strict information profit and make every risk tree strictly negative. Thus the all-prices test is unchanged. $\square$

**DR4a (the right stop sign, the wrong executed tree).** A fair bit has two conditionally independent binary symmetric signals of crossover $1/4$. Use unit bit error, address prices, $g=\ln2-h(1/4)$ and $\lambda=(1/4)/g$. Either first read gives $I=J=g$. After either outcome the second signal disagrees with probability $3/8$, giving extra information $u=h(3/8)-h(1/4)$ but zero extra risk gain (disagreement gives a tie). Since $0<u<g$, every tree with mean extra count $b$ is dominated for either score by the combination of one first-address plan and $b$ copies of the other single-address plan. The stop cones coincide. Yet at both prices $2/25$, $2/25<u<g<4/25$ by the log expansion in FW8. All information-optimal policies read twice; their normalized risk net $g-4/25$ is negative, although either single-address plan is profitable. This uses address-only prices. Charging arbitrary history-address pairs changes the cone and must be tested anew.

For a possibly incomplete certificate returning $[L_I,U_I]$ around the optimal net **including stop**, trip STOP when $U_I\le0$, CONTINUE when $L_I>0$. With price and observed summary fixed, let $\mathfrak P$ be exactly the compatible laws, assumed nonempty. Its **necessary and sufficient** tests are
$$
 \begin{array}{ll}
 \text{STOP:}&\displaystyle\sup_{P\in\mathfrak P}\max_j(\Delta_j-C_{D,j})\le0,\\[2mm]
 \text{CONTINUE:}&\displaystyle\forall P\in\mathfrak P\quad\max_j(\Delta_j-C_{D,j})>0 .
 \end{array}
$$
For a compact class with continuous values, the second is a positive minimum. These are operational finite table tests by the DR2 leaf formula, with $\max\varnothing=-\infty$. When choosing the next action without learning the law a **common** witness, including terminal decision kernels unless later disclosure is declared, must be tested before taking the worst law; pointwise existence is not such a witness. For all-price certificates that abstain, intersect each trigger set with its required sign set. Equality of cones is sufficient but need not be necessary for such a partial test. At one fixed price, DR1 bounds can be used directly: STOP follows if every feasible tree has decision upper gain at most its cost, and CONTINUE follows from one feasible tree whose lower gain exceeds cost. The nats bound alone does not identify those trees. For example, if $C_D=\lambda C_I$ and $\Gamma\le\lambda$ in DR2, information STOP is always safe.

**Universal experiment criterion.** Suppose $p$ is in the relative interior of a convex posterior domain $P$ and every finite experiment there may be offered as a singleton menu. Both implications at all prices hold exactly when
$$
 R(x)-\lambda d(x)=v\cdot(x-p)\quad(x\in P)
$$
for some $v$. Indeed all such experiments must have $\Delta=\lambda I$ by varying price. Any finite signed affine dependence among points of $P$ splits into two mixtures of the same mean. Give each mixture the same small positive weight and compensate its mean with the same point in $P$ to reach $p$. Their equal expectations show the function annihilates every affine dependence, hence is affine by extending from an affine basis, and it vanishes at $p$. The converse is integration. In positive dimension a finite loss table cannot satisfy this: along a nontrivial line segment in the relative interior there is a nonzero subsegment with $R$ affine while KL is strictly convex. Log scoring with a scale and additive state constants has exactly the required equality. A calibrated **restricted** menu can still have identical stop decisions; the four-way construction uses one.


### DR5. Sharp harm versus information when answers can be refused

The distinction between the two error denominators matters even when the new data **refine** the old data. For $m\ge2$ classes use unit misclassification loss and refusal price $0<c<1-1/m$. Write $e(x)=1-\max_i x_i$; a Bayes rule answers at $e\le c$ including ties. Define coverage $a=P(\mathrm{answer})$, wrong mass $w=P(\mathrm{wrong,\ answer})$ and conditional answered error $w/a$ for $a>0$. The Bayes risk is $w+(1-a)c$. Fix initial coverage $a_0\in(0,1]$, initial answered error $x_0\in[0,c]$, and **additional** conditional information $s>0$ averaged over initial records. Write $F=1-a_0$ and
$$
 H_* = a_0 [h(x_0)+x_0\ln(m-1)] + F\ln m.
$$
Every $0<s\le H_*$ is feasible when optimizing over initial experiments. No larger $s$ is feasible.

Define $f_c$ as the lower convex envelope on $[0,c]$ of the following finite list of points:
$$
 (1-1/j,\ln j)\quad(1\le j\le m,\ 1-1/j\le c),\qquad
 (c,H(v_c)),
$$
where $v_c$ fills as many entries as possible with $1-c$, then one remainder if needed, then zeros. Put $W_{\max}=a_0 x_0+F c$. On $[0,W_{\max}]$ set
$$
 \mathcal F(w)=
 \begin{cases}
 f_c(w), & w\le x_0,\\
 a_0 f_c(x_0)+F f_c((w-a_0 x_0)/F), & w>x_0
 \end{cases}
$$
(the second case requires $F>0$). Then, **over all initial experiments with the stated two statistics and all refinements**,
$$
 \boxed{\quad W^*(s)=\max\{w\le W_{\max}:w\ge0,\ \mathcal F(w)\le H_*-s\}\quad} \tag{DR5}
$$
is simultaneously the largest final wrong mass and the largest final conditional answered error. In particular the sharp increases are $W^*-a_0 x_0$ and $W^*-x_0$, respectively. Both maxima are attained at full final coverage, even with uniform unconditional class prior. The claim is an extremum over experiments, not a prediction for a specified archive. For $c\le1/2$ it simplifies to
$$
 W^*(s)=\min\left\{a_0 x_0+(1-a_0)c,\ \frac{c(H_*-s)}{h(c)}\right\}.
$$
At $s=0$ with the same answer-at-tie rule and Bayes decisions there is no change in either error statistic. The right limit can jump. For a known expected information cost subtract it from $s$ to report information net, or substitute net plus cost for $s$ in the formula. A net number without the price need not specify $s$.

**Proof of the upper bound.** At fixed $e$ entropy is at most $h(e)+e\ln(m-1)$ by distributing the remaining mass equally. Conditional concavity on initially answered nodes gives $H_{\rm initial}\le H_*$. With a cap $1-e$ on each coordinate, entropy is minimized by filling the coordinates to the cap in turn: shifting mass from a smaller to a larger coordinate until one is zero or the other is full cannot increase entropy, by concavity. This minimum increases with $e$ by nesting the capped simplices. Between successive reciprocal-cap breakpoints the filling vector is affine in $e$, so its entropy is concave there. Thus $H(x)\ge f_c(\min(e(x),c))$, and every point of the graph of the convex envelope is attained **in average** by mixing filling vectors from the list. The function is increasing, convex and continuous (the finite list has strictly increasing heights after deleting duplicates).

Let $U=\min(e(X),c)$ at a terminal posterior. On the initially answered group $E U\le x_0$ conditionally: simply keep the initial action. On the initially refused group $U\le c$. For total $w'=E U$ the smallest weighted average of $f_c$ of the two group means is $\mathcal F(w')$: use equal means if possible, otherwise increase the smaller mean to $x_0$ (secant slopes of a convex function are ordered). Hence
$$
 \mathcal F(w')\le E H(X)=H_{\rm initial}-s,\qquad w'\le W_{\max}.
$$
Both $w$ and $w/a$ are at most $w'=w+(1-a)c$, the latter because $w/a\le c$. This establishes the common bound. For $c\le1/2$ the lower envelope is the chord from zero to $(c,h(c))$.


**Proof of attainment.** For any $u\le c$ choose a finite distribution of terminal filling vectors with average error $u$ and average entropy $f_c(u)$. Permuting each so its maximum is in the first position and uniformly permuting the others gives mean
$$
 b(u)=(1-u,u/(m-1),\ldots,u/(m-1)).
$$
Uniformly permuting all entries instead gives uniform mean. By mixing those two procedures one can obtain mean $b(x_0)$ whenever $u\le x_0$, since $b(x_0)$ lies between $b(u)$ and uniform. A mixture of posteriors with the desired mean is a real refinement by the channel construction in DR1, restricted to the positive root support.

When $\mathcal F(W^*)=H_*-s$, start with posterior $b(x_0)$ on the answered group and uniform on the refused group. Use the two optimizing group means from $\mathcal F$ and the permutations just described. This gives exactly $s$, all leaves answer, and both final errors equal $W^*$. If the entropy inequality is slack, necessarily $W^*=W_{\max}$. Keep group terminal errors $x_0,c$ on average and their minimal entropies. The extra information in the answered group can vary from zero (start with those same terminal vectors) to $h(x_0)+x_0\ln(m-1)-f_c(x_0)$ (start at $b(x_0)$), by recording a choice of subexperiment in the initial record. On the refused group take terminal permutations of $v_c$. Their initial mean can follow the line from $v_c$ to uniform. At every strictly positive mixing fraction its largest coordinate is strictly less than $1-c$, so that it really refuses. Entropy varies continuously from $H(v_c)=f_c(c)$ to $\ln m$. The weighted sum therefore fills the full required interval of positive $s$, including the case with no refused group by omission. Initial records can be uniformly relabeled by permutations to give uniform prior without changing any scores. Finally at $s=0$ nonnegative conditional KL forces unchanged posteriors. $\square$

**A frozen initial experiment, not just an extremal choice of priors.** In the binary problem take a fraction $a_0\in(0,1)$ of perfectly resolved nodes and $F$ fair refused nodes. The rest of the law is fixed. For $0\le s\le F\ln2$ let
$$
 b_*=\min\{F,s/(\ln2-h(c))\},\qquad
 w_* = c\min\{b_*,(F\ln2-s)/h(c)\}.
$$
The sharp maxima of the two increases are now $w_*$ and $w_* /(a_0+b_*)$. Indeed if mass $b$ of the fair group becomes answered, $s\ge b(\ln2-h(c))$. Also $w\le cb$ and $(w/c+F-b)h(c)\le F\ln2-s$ by the entropy chord. At small $s$ use $cb/(a_0+b)$, increasing in $b$; at large $s$ the second bound divided by $a_0+b$ is also increasing because $(F\ln2-s)/h(c)\le F$. At small $s$ replace mass $b_*$ of fair nodes by equally likely posteriors $c,1-c$ and leave the rest fair. At large $s$ answer everywhere by mixing this symmetric pair and perfect revelation. The constructions prove both claims.

For example $a_0=1/2$, $c=1/4$ and a binary symmetric channel of error $1/5$ on every fair node give $s=(\ln2-h(1/5))/2>0$. Wrong mass and conditional answered error both rise from zero to $1/10$, yet Bayes risk falls from $1/8$ to $1/10$. No tie is used. With expected information price $1/20$ the information net is positive; with the same numerical price in loss units the risk net is negative. A single fresh column suffices, so conditional total correlation is zero. This is a different statement from a comparison of the B73 policies.

### DR6. Exact local refusal geometry at fixed binary prior

For applications fixing the initial law rather than optimizing it, let $e_0=\min(p,1-p)$ and $H=h(e_0)-s$. Allow either Bayes report at a tie. For proposed final coverage $a$ and wrong mass $w$, choose a mean folded error $r\in[c,1/2]$ on the refused group. The following conditions are necessary and sufficient:
$$
\begin{gathered}
 0\le a\le1,\quad 0\le w\le ac,\quad w+(1-a)r\le e_0,\\
 (w/c) h(c)+(1-a)L_{c,1/2}(r)
 \le H\le a h(w/a)+(1-a)h(r),
\end{gathered}
$$
where $L_{c,1/2}$ linearly interpolates $h$ at the endpoints, zero-mass terms being omitted. For each $a$ the largest $w$ is
$$
 w_a=\min\{ac,\ e_0-(1-a)c,\ c[H/h(c)-(1-a)]\}
$$
if nonnegative and feasible by the preceding test; otherwise that coverage is impossible.

Indeed fold the posterior into $[0,1/2]$. The entropy bounds are the two conditional chords and Jensen. Any intermediate value comes by mixing the two realizations at fixed means. Unfold by assigning the larger probability to state one with common probability $(p-E e)/(1-2E e)$, which is admissible by the mean restriction; if $E e=1/2$ no choice is needed. For the last assertion, at fixed $w$ the least entropy comes at $r=c$, and the largest at $r=\min(1/2,(e_0-w)/(1-a))$ if $a<1$. Continuity fills the intermediate entropies. The maximum is nondecreasing in $w$ since $h'(w/a)\ge h'(r)$ when the mean constraint binds. The zero and full coverage cases follow directly. Thus failure at the largest candidate cannot be repaired by decreasing it. With a fixed tie convention only atoms assigned to the permitted side are legal; DR5 already addresses the answer-at-tie convention exactly.

