## Theorem I-E. From a net certificate to an executed policy: exact prices of mismatch

A certificate can authorize a purchase without specifying **which** purchase. We now price the distinction, derive the entire range of decision values compatible with a scalar information net, and solve for the best constant conversion in a minimax sense. The last calculation includes the transition from bounded to unbounded likelihood ratio. The tree theorem does not require independence **between replies**. It does require exogenous controller randomization.

### RG1. Three execution tests, first with an arbitrary price vector

Use DR4 at a fixed node. Consider a known finite experiment with a finite nonempty family of admissible deterministic read trees, **including** immediate stop $0$. Terminal decisions are Bayes decisions for their own loss on the actual transcript. Only the read tree is transferred. Any authorized randomization among trees is observed by the reader and independent of the joint vector of truth and all potential replies given the starting context. Prices on shared edges are common to all plans, independent of this extra mixing seed. The family of trees is fixed while prices vary; every nonempty tree has positive expected total count. Put
$$
 V(c)=\max_i(I_i-n_i\cdot c),\quad
 W(c)=\max_i(\Delta_i-\lambda n_i\cdot c),\quad
 d_i=\Delta_i-\lambda I_i,\quad \lambda>0.
$$
Prices $c\ge0$ are in nats. $W$ and $d_i$ are in **decision units**, not the normalized units of $J_i$ in DR4. In particular $I_0=\Delta_0=d_0=0$ and $n_0=0$. Both $V,W$ include stop.

For each $i$, let $A_i$ be the closed price polyhedron on which $I_i-n_i\cdot c=V(c)$ and put $A_i^+=A_i\cap\{n_i\cdot c<I_i\}$. The three issues are:

* Existence of some strictly profitable continuation at the information trigger: the DR4 reverse inclusion test.
* Safety of **every information-optimal tree selected at a positive trigger**: discard empty $A_i^+$, then test
$$
              \Delta_i\ \ge\ \lambda\sup_{c\in A_i} n_i\cdot c. \tag{RG1}
$$
For strict safety require in addition that there be no equality $\Delta_i=\lambda n_i\cdot c$ at a point of $A_i^+$. For positive and zero triggers together use every nonempty $A_i$ and weak safety.
* Decision optimality of every information optimizer at every price: for each nonempty $A_i$ require
$$
          \Delta_j-\Delta_i\le\lambda(n_j-n_i)\cdot c
          \qquad(j\ \text{arbitrary},\ c\in A_i).
$$

These criteria are necessary and sufficient. Indeed on $A_i$ the actual risk net is $\Delta_i-\lambda n_i\cdot c$, and if $A_i^+$ is nonempty, segments to any fixed point therein show density in $A_i$. This proves the tests, including for random choices among maximizers by averaging. The third criterion is equivalently $W=\lambda V$ on the orthant and $d_i=0$ for every $i$ with nonempty $A_i$. For necessity, under that criterion the continuous function $W-\lambda V$ takes values in the finite set $\{d_i\}$, hence is constant along every segment. A sufficiently high common price forces stop, fixing the constant at zero. Sufficiency follows by substitution.

There is also an exact magnitude for the two sign errors. Put $T_F(n)=\max\{\sum b_i F_i:b_i\ge0,\ \sum b_i n_i\le n\}$ using only nonempty trees, taking zero for an empty family. Then
$$
 \sup_{V=0}W=\max_j[\Delta_j-\lambda T_I(n_j)],\qquad
 \sup_{W=0}\lambda V=\max_j[\lambda I_j-T_\Delta(n_j)] . \tag{RG1a}
$$
The coefficients for a fixed budget are bounded because every nonempty tree has positive total count. By the cone proof of DR4, the infimum price of a vector $n\ge0$ over $S_F$ equals $T_F(n)$: sum the constraints for one direction and separate $(n,T_F(n)+\epsilon)$ for the other. Interchange the supremum with the finite maximum and rescale prices. The stop index on the right ensures nonnegativity.

**A strict separation for address prices.** DR4a shows that even equal stop cones do not ensure RG1. Conversely RG1 can hold at all prices although some individually profitable information witness is harmful. Change DR4a to crossover $q=1/16$, take $g=\ln2-h(q)$, $u=h(2q(1-q))-h(q)$ and $\lambda=(1/2-q)/g$. The same conditional tie calculation gives every nonempty tree $\Delta_i/\lambda=g$ and $I_i=g+b u$ if the second read occurs with probability $b$. The stop cones still coincide. For an optimal such tree starting at 1 with $b>0$, comparisons against the two singletons give $c_2\le u$ and $c_1\le b u+(1-b)c_2\le u$. Consequently its bill is at most $2u<g$; optimal singletons are also safe at every positive trigger. Interchange the addresses for the other order. Yet at $c_1=c_2=1/4$ committing to both has strictly positive information net and strictly negative decision net: $g<1/2<g+u$. At equal prices strictly between zero and $u$ buying both is information-optimal and strictly decision-suboptimal. The strict inequalities use $.4593<g<.4594$ and $.1274<u<.1275$ by the FW8 series.

### RG2. Predictable prices remove the hidden slack

Now price **each positive history and next address separately**. A history includes the ordered prior choices and replies, and no unrevealed private variable. At this node take an ordinary finite observation tree of possible choices with nonnegative probabilities given by the experiment. Two deterministic plans visiting the same history-address edge have the same probability $p_e>0$ of traversing it: the product of reply probabilities along that history. Only reachable edges are listed; let $E_i$ be the set of edges used by plan $i$. No external hidden action changes the channel. The restriction to a subset of admissible plans, such as a hard depth cap, is harmless. On each edge let $a_e$ be the conditional information in that next reply and $b_e$ the conditional reduction of optimal terminal decision risk from seeing it. Then
$$
          I_i=\sum_{e\in E_i}p_e a_e,\qquad
          \Delta_i=\sum_{e\in E_i}p_e b_e,\qquad
          n_{i,e}=p_e1_{\{e\in E_i\}} . \tag{RG2}
$$
Both increments are nonnegative: the earlier report can be retained. The identities follow by summing conditional entropy and Bayes-risk differences, canceling the intermediate terms. In particular they hold in correlated panels, even when a first read is individually worthless.

Let $d^+=\max_i d_i\ge0$ and $d^-=\min_i d_i\le0$. With arbitrary nonnegative predictable prices, the following are **equalities**, with weak optimal ties included:
$$
\begin{aligned}
 \max_{V(c)=0}W(c)&=d^+,\\
 \max_{W(c)=0}\lambda V(c)&=-d^-,\\
 \max_{c\ge0}\max_{i:\,I_i-n_i\cdot c=V(c)}
 \{W(c)-[\Delta_i-\lambda n_i\cdot c]\}&=d^+-d^- .
\end{aligned}\tag{RG2a}
$$
Indeed write each decision net as $\lambda$ times its information net plus $d_i$. This gives all upper bounds. At $c_e=a_e$ every information net is zero, attaining the first and third. At $c_e=b_e/\lambda$ every decision net is zero, attaining the second. These prices may depend on the known conditional law but never on the next reply. The largest possible **loss below doing nothing** from executing a strictly profitable information optimizer has positive-part supremum $-d^-$, with zero for an empty trigger set. If $d^-<0$, take a minimizing plan $i$ and discount only its edges from the first price by a common proportion $\epsilon\in(0,1)$. Its information net is $\epsilon I_i>0$ and no plan can get more by RG2. Let $\epsilon\downarrow0$. If seeking a *unique* prescribed optimizer, these identities need not all be maxima; the stated convention covers any optimizer the certificate might authorize.

Thus under these prices the two sign implications at **one starting node** for all prices hold together precisely when every admissible plan there has $d_i=0$. This also gives optimal execution. When arbitrary stopping and one-step extensions are admissible, requiring the property on all subproblems is exactly $b_e=\lambda a_e$ on each edge. One implication uses each one-step experiment, the other telescopes. In a family closed under pruning and one-step extensions, even equality for every starting plan implies this edge identity by comparing a plan stopping at a reachable history with its extension by one read there, leaving everything else unchanged.

There is a related fact for prices indexed only by address. Assume no repeated addresses, voluntary stopping after each reply, ordinary availability of each admissible next read by itself, and arbitrary nonnegative prices per address. If both signs transfer for all prices at **every reachable history**, including off-policy histories, the edge identity is again necessary. At the chosen history price all other unused addresses above both $\ln m$ and $L/\lambda$ (notation DR1). Truncating just before any such purchase strictly improves either net on paths reaching it, since the entire remaining conditional gross benefits are bounded by $\ln m$ and $L$. Vary the price of the chosen address. Agreement of its two strict profitability thresholds proves necessity. Sufficiency still follows by telescoping. This argument does not apply to one scalar price for all addresses or to tests allowed to return no verdict.

### RG3. Exact paid interval from one information-net number

Keep RG2 and a fixed known finite experiment. Let only the **prices** be unknown to the analyst given the net number; each controller optimizes at its actual prices. Write $I_*=\max_i I_i$. For every $s\in[0,I_*]$ the range of optimal decision net $W$ subject to $V=s$ is the closed interval
$$
 \boxed{\quad
 L_{\rm net}(s)=\max\left(0,\lambda s+\min_{i:I_i\ge s}d_i\right),
 \qquad
 U_{\rm net}(s)=\max_j\{d_j+\lambda\min(s,I_j)\}.
 \quad}\tag{RG3}
$$
Use **pure trees** in both formulas even when public mixing is allowed. At the same $s$ the smallest possible decision net of an actually executed information optimizer is $\lambda s+\min_{i:I_i\ge s}d_i$, without the positive part. The extrema for the executed plan and for the best risk plan are not required to occur at common prices.

**Proof.** At an information optimizer $i$ we have $I_i\ge s$ and actual decision net $\lambda s+d_i$. Each plan $j$ has information net at most $\min(s,I_j)$. This proves both bounds and the execution inequality. Any eligible $i$ can be made an optimizer at $s$ by discounting its edges from $a_e$ by the proportion $s/I_i$ (leave prices unchanged if $I_i=0$). The discounted mass of any other tree is no larger. This proves the execution assertion.

For the lower endpoint choose the minimizing $i$ and let $r=L_{\rm net}(s)$. From $b_e/\lambda$ discount that tree's edges by $r/\Delta_i$ if $\Delta_i>0$, otherwise use no discount. This is admissible because $0\le r\le\Delta_i$. Exactly as above $W=r$, and the information net of $i$ is $(r-d_i)/\lambda\ge s$. If necessary increase every component by the same amount until $V=s$; this is possible by continuity and eventual stopping. The decision optimum cannot increase and the lower bound still holds.

For the upper endpoint take the maximizing $j$ and discount its edges from $a_e$ by $\min(s,I_j)/I_j$, or zero at $I_j=0$. Then $V=\min(s,I_j)$ and the tree attains the proposed upper value for its own cost. If $V<s$ scale all prices down toward zero until $V=s$. No risk net decreases. This proves attainment including at $s=0,I_*$.

For completeness the price level is path connected. If $s=0$ it is convex; if $s=I_*$ scale each price vector to zero without leaving the level. For $0<s<I_*$ the segment joining two level points satisfies $V\le s$ by convexity. For each point $c$ on it use the continuous factor
$$
                 t(c)=\max_{i:I_i>s}\frac{I_i-s}{n_i\cdot c}\in(0,1].
$$
All denominators in this maximum are positive, and $V(t(c)c)=s$. Join the two original endpoints to their scaled versions along the respective rays; monotonicity keeps those joins on the level. The continuous image under $W$ fills the interval. For a certificate specifying only $l\le V\le u$ with $0\le l\le u\le I_*$, the exact range is $[L_{\rm net}(l),U_{\rm net}(u)]$: both bounds are nondecreasing, and any point in the price band can be scaled down until $V=u$, staying in the band and connecting it to that level. $\square$

**Why not average the plans in RG3?** At a fair bit offer a choice of one noisy bit of crossover $1/4$ or one perfect bit, at most one read, $\lambda=1$. The gross pairs are $(g,1/4)$ and $(\ln2,1/2)$ with $g=\ln2-h(1/4)$. At $s=2/5$ the upper endpoint is $1/4$ since $1/2+2/5-\ln2<1/4$. Treating the mixture with mean information $2/5$ as a new pure tree in the upper formula gives a strictly larger number. Such a mixture cannot impose a separate price on its two constituents if both are already available at their edge prices. In contrast, a new channel available **only** as that mixture is another experiment.

The price-band question is different from incomplete knowledge of a channel **at given prices**. The latter needs the compatible-law quantifiers of DR4 or the table optimization of BK2. Neither formula licenses pooling latent worlds.

**RG3a (approximately optimal witnesses).** If the controller may execute any pure plan $i$ within $\xi\ge0$ nats of $V$, including stop, the greatest decision regret over all prices and permitted choices is
$$
 \max_{i,j}\left\{d_j-d_i+\lambda
 \begin{cases}
  \min(\xi,I_j-I_i),& E_i\subseteq E_j,\\
  \xi,&\text{otherwise}.
 \end{cases}\right\}. \tag{RG3a}
$$
Indeed the information net of $j$ minus that of $i$ is at most $\xi$, and for nested sets at most $I_j-I_i$ since the added bill is nonnegative. If $E_i$ is not a subset of $E_j$, start at $c_e=a_e$ and raise a single price in $E_i\setminus E_j$ by $\xi/p_e$. The optimum remains zero while $i$ loses $\xi$ and $j$ loses nothing. For the subset case discount every edge of $E_j\setminus E_i$ from $a_e$ by a common proportion to give $j$ the indicated net, using no discount when the difference in information is zero. No plan earns more and $i$ earns zero. This proves equality. The expression also covers randomization when **each** plan used is within tolerance. A bound only on mean regret of a randomized plan is a different constraint.

**RG3b (tolerance in mean, not plan by plan).** Allow all observed mixtures $q$ of the pure plans, and require only that their **mean** information net be at least $V-\xi$. Put $\mathscr E=\bigcup_i E_i$, $\bar d=q\cdot d$ and $\bar I=q\cdot I$. The supremum decision regret is now $\max_j R_j$ where
$$
 R_j=
 \begin{cases}
 d_j-d^-+\lambda\xi,&E_j\ne\mathscr E,\\
 d_j+\max_q\{-\bar d+\lambda\min(\xi,I_j-\bar I)\},&E_j=\mathscr E .
 \end{cases} \tag{RG3b}
$$
For the second maximum at most two pure plans suffice. On each side of the cut $\bar I=I_j-\xi$ the objective is affine, and the extreme points of a simplex cut by one half-space have support at most two: otherwise perturb weights preserving sum and $\bar I$ in both directions.

To see the result, compare the net decision gain of $j$ with that of the mixture. The net information advantage of $j$ is at most $\xi$, and when $j$ contains every edge it is also at most $I_j-\bar I$ by comparing expected visit counts. This proves the upper bounds. In the latter case take $c_e=(1-t)a_e$, choosing $0\le t\le1$ so that $t(I_j-\bar I)=\min(\xi,I_j-\bar I)$. Then $j$ is information-optimal and realizes that advantage. In the first case mix a minimizer of $d_i$ with an arbitrarily small positive mass on a plan using a particular edge $e$ absent from $j$. Starting from $c=a$, increase the price there by $\xi/\bar n_e$ where $\bar n_e>0$ is its visit probability under the mixture. Now $V=0$, the mixture's information net is $-\xi$ and $j$ still has net zero. The decision difference approaches $R_j$. In either construction the actual decision optimum can only increase that difference; the proved upper bound completes the proof.

There can be a strict gap between RG3a and RG3b. Let $P(T=1)=1/4$, allow a first binary symmetric read of crossover $1/3$ followed optionally by perfect revelation, or instead a worthless constant read ending the experiment. Include stop. Take bit loss, $\lambda=1/10$ and $\xi=1$. The first informative read gives positive information and zero decision gain since its posteriors are $1/7$ and $2/5$. At either reply revelation adds strictly positive residual $b_e-\lambda a_e$ since $1/7>(\ln2)/10$. Thus the unique minimizing tree up to null choices is the first read alone; the unique maximizing tree reads through to revelation since its residual is $1/4-h(1/4)/10>0$. Their edge sets are nested and all information is below one nat. No pure pair attains the bound $d^+-d^-+\lambda\xi$ in RG3a, while RG3b achieves it as a supremum by the unused constant edge. The costly, rare purchase is possible because there is no cap on the price of a single edge in this example.


### RG4. The best linear conversion equals a vertical width

Two well-defined versions of the pricing problem give the same geometry. In RG2 let $C$ be the convex hull of the pairs $(I_i,\Delta_i)$. Alternatively take the entire compact posterior menu of DR1 at the given prior, with $C$ all pairs $(I,\Delta)$ from posterior splits satisfying its mean and domain constraints. Include the zero pair. In the second version take a worst case over finite experiments whose available trees all give pairs in $C$, including menus allowing a single read chosen between two arbitrary such splits. Both splits can be generated as columns independently conditional on truth, with depth cap one; for $P_B$ this respects the single-column diameter $B$, even with conditional total correlation **zero**. The counts in the two columns can be priced separately.

Write $U(s)$ and $L(s)$ for the upper and lower ordinates of $C$ at information $s$ (not the net functions of RG3). Let $\mathcal R(\lambda)$ be the greatest decision regret of executing an information-optimal tree under the permitted predictable prices, including ties. Then
$$
 \begin{aligned}
 \mathcal R(\lambda)&=\max_{(s,v)\in C}(v-\lambda s)
                       -\min_{(s,v)\in C}(v-\lambda s),\\
 \inf_{\lambda>0}\mathcal R(\lambda)&=\max_s[U(s)-L(s)] .
 \end{aligned}\tag{RG4}
$$
Thus the best possible rate of converting a price in nats to decision units, in this precise minimax sense, is a slope of a narrowest parallel strip measured **vertically**. Convexification is correct for RG4, unlike substitution of arbitrary tree mixtures into RG3.

**Proof.** For a fixed experiment the first equality is RG2a, since taking a convex hull preserves affine extrema. For the posterior version it bounds every experiment, and the two extremizers at the chosen slope are available as the two competing one-read choices just described. Charge each its gross information: doing nothing and both choices are information-optimal; the worst-minus-best difference in decision loss is the claimed range, since the zero pair is in the hull. The required output supports are finite by DR1.

Put $r=\max_s[U(s)-L(s)]$, the greatest height on the vertical axis of the compact convex difference set $C-C$. It lower-bounds every such width. Separate $(0,r+\epsilon)$ strictly from that set. The vertical component of the normal on the side of the point is positive by comparison with $(0,r)$; normalize it to one. The other component is $-\lambda$ for a slope giving width at most $r+\epsilon$. Negative slopes cannot improve on zero, since $C$ is nonnegative and contains the origin. Zero can be approached by positive slopes. Compactness gives continuity of the width in the slope; if some $I>0$ occurs, the width tends to infinity with positive slope, so a minimizer exists on $[0,\infty)$. If none occurs all gains vanish. This proves RG4, including the possibility of an infimum only at zero for the strictly positive problem. $\square$

A vertical width can exist at an information coordinate produced **only by a mixture** in the given tree menu. With a full posterior domain, however, take any maximizing common information level and the two splits there. If the width is positive, that information is positive by DR1. Charge both zero. The two splits tie at a *strictly positive* information net, and the regret of selecting the worse split is the entire minimax width at **every** conversion factor. Perturb only the better decision split's price upward by an arbitrarily small amount to remove this information tie at arbitrarily small loss of regret for any fixed positive factor. Thus a minimax loss need not be an artifact of zero-net ties.

### RG5. Binary solution with a finite or infinite path diameter

Take binary 0–1 error and the second version of RG4 on $P_B$. Reflect the labels so that $0<p\le1/2$, and let $l,u$ be DR3's two probability endpoints, setting $l=0,u=1$ at $B=\infty$. If $u\le1/2$ all gross decision gains vanish and the infimum is zero (likewise for a deterministic prior). Otherwise $l<1/2<u$ and $l\le1-u$. Define
$$
 \begin{aligned}
 t_{\max}&=\frac{(p-l)(2u-1)}{u-l},&
 s_0&=h(p)-\ln2+\frac{1-2p}{1-2l}\{\ln2-h(l)\},\\
 \kappa&=\frac{\ln2-h(l)}{1-2l}+\frac{\ln2-h(u)}{2u-1},&
 v&=\frac{t}{2u-1},\qquad y=\frac{p-uv}{1-v}.
 \end{aligned}
$$
For $0\le t\le t_{\max}$ put
$$
 S(t)=
 \begin{cases}
 h(p)-h(p-t),&t\le p+u-1,\\
 h(p)-(1-v)h(y)-v h(u),&t> p+u-1 .
 \end{cases} \tag{RG5}
$$
Let $t_0=S^{-1}(s_0)$ and let $t_*$ be $t_0$ if $S'(t_0)\ge\kappa$, otherwise the unique solution of $S'(t_*)=\kappa$ above $t_0$. At zero take the right derivative. The **unique** optimal conversion and the smallest worst regret are
$$
 \boxed{\qquad
    \lambda_*=\frac{1}{S'(t_*)},\qquad
    \mathcal R_* =t_*-\frac{S(t_*)-s_0}{\kappa}>0 .
 \qquad}\tag{RG5a}
$$

**Proof.** The expected positive part $E(2X-1)_+$ gives the gain $t$; spreading mass to $l,u$ maximizes it, uniquely at the endpoints because the kink is strictly inside the interval. DR3b shows the **greatest** information at fixed gain is $s_0+\kappa t$ by the chord construction. The **least** is $S(t)$: equal folded error is possible for $t>0$ precisely when $p-t\ge1-u$ and $p-t\ge l$. The first is stronger, and the second always holds since $p-t$ is the mean folded error and each folded error is at least $l$. When the first fails, the optimal upper probability in DR3b clips at its lower bound $v$, so the upper posterior is $u$ and the lower is $y$. At zero gain both formulas for least information, whenever used, give zero. These arguments apply unchanged at $B=\infty$ by the endpoint proof of DR3.

At $t_{\max}$ both information bounds coincide, so $S(t_{\max})=s_0+\kappa t_{\max}$. On the two open pieces,
$$
 S'(t)=h'(p-t)\quad\text{or}\quad S'(t)=\frac{D(\mathrm{Ber}(u)\Vert\mathrm{Ber}(y))}{2u-1} .
$$
The second formula follows by differentiating the entropy perspective, using $(1-v)dy/dv=y-u$. The derivatives match at an interior join since $y=1-u$ there. The first increases strictly; so does the second, as $y$ decreases strictly below $u$. Hence $S$ is strictly increasing and strictly convex, even if its initial slope vanishes. The left derivative at $t_{\max}$, possibly infinite, is strictly above $\kappa$ by the secant from zero and $s_0\ge0$.

Consequently the upper and lower ordinates of RG4 are $S^{-1}(s)$ and $(s-s_0)_+/\kappa$, respectively, on $[0,S(t_{\max})]$. Indeed each is feasible at the indicated boundary, and all intermediate values follow from the information interval at fixed $t$. Their difference, parametrized by $t$, increases up to $t_0$ and then has derivative $1-S'(t)/\kappa$. This proves the formula for its maximum, which is positive and attained at $0<t_*<t_{\max}$. To obtain equality in RG4 at this vertical pair, a supporting upper line has to have the derivative of the upper ordinate there. This gives the unique slope in RG5a. It is also a supporting lower slope, equal to $1/\kappa$ above the lower kink or in $[0,1/\kappa]$ at it. This proves attainment. $\square$


**Two explicit limits.** At $B=\infty$, $\kappa=2\ln2$ and $S(t)=h(p)-h(p-t)$. Thus if $r=h^{-1}(\min\{2p\ln2,h(1/5)\})$ with the smaller entropy inverse, $t_*=p-r$ and
$$
        \lambda_*=1/h'(r),\qquad \mathcal R_*=\frac{h(r)}{2\ln2}-r .
$$
This follows by solving $h'(r)=2\ln2$ or using the lower kink. At $p=1/2$ and **any** $B>0$, $l=1-u$, $s_0=0$ and the first branch of RG5 suffices. Hence
$$
 \kappa=\frac{\ln2-h(l)}{1/2-l},\qquad
 \lambda_*=\frac1\kappa,\qquad
 \mathcal R_*=\frac{\ln\cosh(\kappa/2)}{\kappa} . \tag{RG5b}
$$
Indeed $r=1/2-t_*=1/(1+e^\kappa)$ and $h(r)=\ln(1+e^{-\kappa})+\kappa r$. Here $d_i\ge0$ for every available tree at $\lambda_*$, so any strict information continuation is safe to execute; **stopping** can still lose $\mathcal R_*$. As $B\downarrow0$, $1/2-l\sim B/4$, $\ln2-h(l)\sim2(1/2-l)^2$ by the second derivative, and $\ln\cosh x\sim x^2/2$. Thus $\lambda_*\sim2/B$ while $\mathcal R_*\sim B/16$. At unrestricted diameter these give $\lambda_*=1/(2\ln2)$ and $\mathcal R_*=\ln(5/4)/(2\ln2)$, even allowing the two independent conditional columns above. This last number prices the best possible **constant** nat-to-risk price conversion for this binary model; it is not a conversion theorem for an arbitrary refusal table.


### RG6. One tariff at all interruption points: an exact minimax law

The price class matters even in the specific panel used later to prove the four-way tradeoff. This section connects scalar price calibration, dependence and lookahead. It tests **every remaining-depth subproblem**, not just prefixes reached by a policy run from the start.

Take a binary sign, a fresh $d$-sign parity panel with likelihood $2^{-d}(1+\beta z\prod y_j)$ given truth $z$, $d\ge2$, $0<t<\beta<1$. Decision cost per read is $(\beta-t)/(2d)$. The first $d-r$ replies may already be supplied with sunk costs. The prefix is exogenous or supplied nonanticipatingly, using only the known past and independent coins, with no information from the unseen replies. Test every $1\le r\le d$ and absolute prior bias $0\le m\le1$. Any strict subpanel is uniform and uninformative, so $m$ is unchanged and the residual parity, after the known sign flip, has correlation $\beta$ with truth. Use bit error and full remaining capacity. The controller uses the literal $H$-step optimal information test with forced answer at its horizon, repeated on each reply, and **one fixed positive price** $c$ nats per sign. Take $0\le H\le d$, stop at horizon zero, and allow either optimal choice at a tie. The regret is the true paid decision loss of the executed plan minus that of the optimal paid decision, with Bayes reports in both. Let $\mathfrak r_{d,H}$ be the infimum over $c>0$ of the worst regret over these subproblems and ties.

Write $\omega=\beta-t$, $t_r=\beta-\omega r/d$, $J(m)=\Phi(\beta)-\Phi(\beta m)$, $\delta=J(0)=\Phi(\beta)$ and
$$
 A(s)=
 \begin{cases}
 \beta,&0\le s\le J(\beta),\\
 J^{-1}(s),&J(\beta)<s<\delta,\\
 0,&s\ge\delta.
 \end{cases}
$$
Here $\delta$ is the full-panel conditional total correlation. Then
$$
 \begin{aligned}
 R_d:=\mathfrak r_{d,d}
     &=\tfrac12\min_{0<c\le\delta}\max_{1\le r\le d}|A(rc)-t_r|>0,\\
 \boxed{\ \mathfrak r_{d,H}
     =\max\{R_d,\ t_{H+1}/2\}\quad(0\le H<d).\ }
 \end{aligned}\tag{RG6}
$$
A finite exact feasibility rule for twice-regret allowance $a\ge0$ in the first line is to intersect $(0,\delta]$ with the following closed half-lines for every $r$: impose $c\ge J(t_r+a)/r$ when $t_r+a<\beta$ and $c\le J(t_r-a)/r$ when $t_r>a$. No test is needed at a clipped endpoint.

**Proof.** At $r\le H$ the full information gain is $J(m)$, by subtracting the two binary entropies of the parity measurement. No strict partial read is worth its charge. If completion is selected at a tie, further completion is strictly profitable thereafter. For risk the expected absolute posterior mean on completion is $\max(m,\beta)$ by averaging the two parity outcomes. Thus completion has net benefit
$$
      \tfrac12[(\beta-m)_+-\omega r/d]
            =\tfrac12[t_r-\min(m,\beta)] .
$$
The information decision compares $J(m)$ to $rc$. On $[0,\beta]$ the worst mismatch is exactly half the separation of the decision threshold $t_r$ and the clipped information threshold $A(rc)$; beyond $\beta$ the harm of buying is constant at $\omega r/(2d)$. This proves the formula for each $r$, including the clipping cases and the half-line test. The worst regret is achievable as a worst conditional problem, or as mean regret by realizing the chosen magnitude with a symmetric binary preliminary signal from a fair sign. Ties can also be approached by nearby strict choices whenever the regret is positive. Prices above $\delta$ give no further reduction, and the continuous extension at zero is constant for $dc\le J(\beta)$. A minimum therefore exists at a positive price. A zero minimum would require $c=J(t_r)/r$ simultaneously for every $r$. This ratio decreases strictly with $r$: $J(\beta-\omega r/d)$ is concave in $r$ and has strictly positive intercept at zero. This proves strict positivity.

For $r>H$ the test stops, since no visible reply subset can change the posterior. Its worst regret is $t_r/2$, maximal at $r=H+1$. Using the full-depth minimizing price gives the claimed upper bound. For the converse, given a truncated price $c$, run a **full** test instead with $c'=\max(c,\delta/(H+1))$. For $r>H$ this full test has regret at most $t_{H+1}/2$. For $r\le H$ increasing price can only reduce harm from buying. If the price increased, its missed-purchase regret is at most $t_{H+1}/2$ as well: on $[0,\delta]$ the function $A$ is concave (inverse of decreasing concave $J$ followed by upper clipping). Hence
$$
 A(rc')\ge\beta(1-r/(H+1)),\qquad
 t_r-A(rc')\le r t_{H+1}/(H+1).
$$
Thus a full test can always do at least as well in worst regret as the given truncated test. This proves the lower bound by $R_d$. $\square$

This is not a contradiction to matched information prices. With $C_0=0$, $C_r=J(t_r)$ for $r\ge1$, the positive stage prices $C_r-C_{r-1}$ match every comparison when $H=d$, by telescoping; see FW2. For $H<d$ they attain exactly $t_{H+1}/2$ in this worst-prefix problem. Even a constant price $c=J(t)/d$ with full lookahead works on all paths **started at the root with no supplied prefix**: if it buys there then $m\le t$, and later $m<t_r$ and $J(m)>rc$. Uniform soundness with arbitrary supplied prefixes is a materially stronger demand.


### RG7. Exact limit and the square-root dependence scale

With $\beta,t,\omega,\delta,J,A$ from RG6, extend $r/d$ to $y\in[0,1]$ and write $p=dc$ for the total quoted price. Define
$$
 R_\infty=\tfrac12\inf_{p>0}\max_{0\le y\le1}|A(yp)-\beta+\omega y|.
$$
For $p\ge J(t)$ define
$$
 \begin{aligned}
 F_+(p)&=\max_{t\le m\le\beta}\{m-\beta+\omega J(m)/p\},\\
 F_-(p)&=\begin{cases}
       t-A(p),& J(t)\le p\le\delta,\\
       \beta-\omega\delta/p,&p\ge\delta .
       \end{cases}
 \end{aligned}
$$
There is exactly one $p_*>J(t)$ with $F_+(p_*)=F_-(p_*)$. The minimax value and its nonasymptotic approximation are
$$
 \boxed{\qquad
 R_\infty=\tfrac12 F_+(p_*),\qquad
 0\le R_\infty-R_d\le\frac{\omega}{2d}.
 \qquad}\tag{RG7}
$$
Moreover, fixing $0<a<1$ and setting $t=a\beta$, along any joint limit $\beta\downarrow0,\ d\to\infty$,
$$
 \frac{R_d}{\sqrt{2\delta}}\longrightarrow
                       \min\{1/4,(1-a)/2\}. \tag{RG7a}
$$

**Proof.** For $p\ge J(t)$, a positive error $A(yp)-\beta+\omega y$ needs $A(yp)>t$. For any such magnitude $m$ the largest admissible $y$ is $J(m)/p$, including the boundary $m=\beta$. The positive maximum is therefore $F_+$, and is at least $\omega J(\beta)/p$. The opposite maximum occurs at $y=\min(1,\delta/p)$: up to that point $\beta-\omega y-A(yp)$ is convex, initially zero, and afterwards it is decreasing. This proves the $F_-$ formula. The first function is strictly decreasing, by the positive lower bound on $J(m)$ in its maximum, and tends to zero. The second increases strictly from zero toward $\beta$. Both are continuous; hence they cross exactly once. Prices below $J(t)$ cannot improve the answer because $A(yp)$ is nonincreasing in price and $F_+(J(t))$ already exceeds the common value. This proves the continuous optimum. The maximum in $F_+$ can be evaluated at
$$
 \min\{\beta,\max(t,\ \tanh(p/(\omega\beta))/\beta)\}
$$
by differentiation, since $J'(m)=-\beta\operatorname{atanh}(\beta m)$.

For fixed $p$, rounding $y$ **down** to the grid preserves at least the value of $A$ and loses at most $\omega/d$ from the linear term in the first error. For the opposite error round up. Including zero on the grid does not change the absolute maximum since its error is zero. Taking infima gives RG7 without any uniform derivative estimate on $A$ near $\delta$.

For $t=a\beta$, $J(m)\sim\delta\sim\beta^2/2$ uniformly on $0\le m\le\beta$, by the entropy expansion at zero. For sufficiently small $\beta$, $J(t)>\omega\beta\operatorname{atanh}(\beta^2)$, so $F_+(p)=\omega J(\beta)/p$ throughout the range considered. If $p_*\le\delta$, the common value divided by $\beta$ is asymptotic to $1-a$ and is at most $a$. If $p_*\ge\delta$ then $p_*=\omega(\delta+J(\beta))/\beta$, so that value divided by $\beta$ is $J(\beta)/(\delta+J(\beta))\to1/2$ and is at least $a$. The only possible regime for $a>1/2$ is eventually the former, for $a<1/2$ the latter, and both agree at equality. Apply RG7 to obtain RG7a. $\square$

**Finite reference.** At $\beta=3/5,t=2/5$,
$$
 .180536480519<p_*<.180536480520,\qquad
 .070050680987<R_\infty<.070050680988 .
$$
Here $J(t)>\omega\beta\operatorname{atanh}(\beta^2)$ and $\omega J(\beta)<t\delta$, so $m=A(p_*)$ solves $(t-m)J(m)=\omega J(\beta)$ in $(0,t)$. The left side strictly decreases from $t\delta$ to zero. Use the FW8 interval rule at $.259898638025$ and $.259898638026$, then substitute $p_*=J(m)$ and $R_\infty=(t-m)/2$. In particular, for **every** $d\ge2$ the full-depth minimum is below $.071$ whereas any $H<d$ incurs worst regret at least $.2$ with one fixed positive price. For $d=2$, in fact $R_2=1/20$: take $c=J(t)/2<J(\beta)$, which is exact at $r=2$ and costs $(\beta-t)/4$ at $r=1$. Improving on the latter requires $c>J(\beta)$ and then $2c>\delta$, causing regret $t/2$ at $r=2$. The comparisons follow from $.1264<J(\beta)<.1265$ and $.1927<\delta<.1928$. This is decision loss, not nats. It is a sharp uniform cost of the tariff and lookahead restrictions on this panel, not a universal lower bound on all stopping algorithms.

