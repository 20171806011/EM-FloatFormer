# Past communication as a resource for causal experiment comparison
## A local cone, a sharp second-order law, and a strict reset separation

**Scope and proof status.** A written theorem in a finite causal model. The accompanying Lean module covers specified binary finite lemmas; it does **not** formalize the limit theorem. Exact finite arithmetic is for certificates of the cone, not for hardware. No priority claim. This note stands independently of the balanced special case.

## 1. The resources and the claim

There are $n\ge 2$ addresses and a fixed live alphabet $[q]$ of size $q\ge2$. The current record $x$ belongs to a finite alphabet $A$. Address $j$ asks for $f_j(x)\in[q]$. Each predicate is surjective. Make this checkable structural assumption:

**Partition rigidity.** Any list of $q$ sheets $\{x:f_j(x)=b\}$ partitioning $A$ (pairwise disjoint, with union $A$) consists of all $q$ values at one address. Under binary surjectivity this simply excludes predicates equal up to complement: two sheets partition exactly when complementary. It allows nested predicates and overlapping perfect covers. More generally, if every set of up to $q$ addresses realizes every joint value, a noncanonical list even leaves a record uncovered: choose a missing value at each listed address. Balance is not required.

After choosing $(j,b)$ a mandatory device outputs report $(j,y)$ with law $K_{xjb}$, a vector supported on the $j$ block and strictly positive on every symbol of a fixed finite output alphabet within that block. Write $K^0_{xj}=K_{x,j,f_j(x)}$. Require $K^0_{xj}$ outside the convex hull of the other $K_{xjb}$, $b\ne f_j(x)$. Equivalently there are bounded functions $r_x(j,y)$ of the observable record and report, with
$$\langle r_x,K^0_{xj}\rangle=0,\qquad
\langle r_x,K_{xjb}\rangle\ge1\quad(b\ne f_j(x)).$$
This follows by finite strict separation within each block. Device noise is fresh, conditionally independent per use; the device cannot return information until the logical choice has been made.

The benchmark has full current history and implements $F_x=\sum_j w_j K^0_{xj}$, with $w_j>0$, $\sum w_j=1$, independently at each turn conditional on the chosen input. The competing causal protocol has one current message $M\in[q]$ from the party seeing $x$ to the reporting party. The latter chooses $(J,B)$ before passing through the same device. They share an initial seed $U$ of arbitrary law, independent of inputs and tester coins, with at most $r$ values. Past records and reports are fed back to both after each turn. The clock and program are free. Use one of two resource contracts:

* **Keep**, $\eta=1$. Arbitrary private state and coins, retention of messages, even revelation of all previous $M,J,B,x,y$ to both parties. No sharing of any further private tape. In fact only previous messages and records are needed for achievability.
* **Public reset**, $\eta=0$. Only $U$ and the visible past $(x,J,y)$ with the clock persist. Each turn uses a possibly new pair of conditionally independent private randomizations. The previous message, logical bit, private state and hidden coins cannot be retained or accessed, except insofar as reconstructible from the permitted information. No extra register may be updated under the name of the seed.

A tester knows the protocol but not its seed, selects each new input from the visible past and its own randomness, and observes the full visible transcript. Let $\Delta_h^\eta(r)$ be the infimum over a **single** admissible protocol of the worst such whole-path TV distance to the benchmark. This is equivalent to testing with every post-revealed loss in $[0,1]$ under a common evaluator; subtracting the same reference risk changes no difference. It is not the smaller loss-specific optimization problem. The tester never reads hidden messages, private tapes or the realized seed. There is no bound on program size or a claim of efficient implementation.

Let $T_\eta$ be the positive finite number in Section 2 determined solely by the task, device and resource contract. Logs are natural and $\Phi$ is the standard Gaussian cdf.

**Theorem.** For $G_h=\sqrt h\log h$ and $(hH(w)-\log r_h)/G_h\to c$,
$$\lim_h\Delta_h^\eta(r_h)=2\Phi\!\left(\frac{\max(c,0)}{\sqrt{T_\eta}}\right)-1.$$
The corresponding infinite endpoints are understood by continuity. Equivalently the minimum support for fixed $0<\varepsilon<1$ satisfies
$$\boxed{\log r^*_{h,\eta}(\varepsilon)=hH(w)-
 \sqrt{T_\eta}\ \Phi^{-1}((1+\varepsilon)/2)\sqrt h\log h +o(\sqrt h\log h).}$$
Exact simulation requires and suffices to have $n^h$ seed values. Neither strategy enumeration over histories nor iid policy restrictions enter $T_\eta$. Section 6 exhibits a strict difference between keep and reset, with identical alphabets, costs per step, reporting laws and one-shot capabilities.

## 2. The local geometry and a single convex program

A cone element consists of a signed row variation $V_x$ and a nonnegative information credit $\tau_x$ for each record. Use the following generators and add their effects. For compactness $K_{xkb}$ denotes the entire report vector including its address.

1. **Drift.** $\sum_j t_j K^0_{xj}$ with $\sum t_j=0$ and unrestricted signed $t$; credit zero.
2. **Tag.** At one specified $x,j$ replace the logical value by $b\ne f_j(x)$. Variation $K_{xjb}-K^0_{xj}$ on that row only, credit $\eta$ there. Coefficients $u_{xjb}\ge0$.
3. **Switch.** At address $i$ on logical symbol $a$, replace the response by $(k,b)$, $k\ne i$. Variation $1_{\{f_i(x)=a\}}(K_{xkb}-K^0_{xi})$ and credit $1_{\{f_i(x)=a\}}$. Coefficients $d_{iakb}\ge0$.
4. **Remote replacement.** For any deterministic one-message strategy $\alpha$ let $K^\alpha_x$ be its report row. Add $K^\alpha_x-F_x$ with zero credit, coefficient $z_\alpha\ge0$. This protects the converse against a small fraction of arbitrary nonlocal strategies. Their use does not assume all departures are infinitesimal in every hidden state.

Write $g_x(V)=\sum_v V_x(v)^2/F_x(v)$ for report symbols $v$. For a record distribution $\mu$ let
$$\rho(\mu)^2=\min\left\{\sum_x\mu_x g_x(V):
 (V,\tau)\text{ in the cone},\quad\sum_x\mu_x\tau_x\ge1\right\},
\qquad \rho_*=\sup_\mu\rho(\mu).$$
The feasible set is nonempty with a uniform finite upper bound (switch away at all symbols of one address). The minimum exists by projecting a finite polyhedron onto rows of positive $\mu$ mass, then minimizing a coercive quadratic there. Positive optima have a representative with credit exactly one by scaling. For full-support $\mu$ the optimum is positive. Indeed the separating score $r$ charges at least positive average cost for tags, but need not charge a switch preserving logical truth. The inverse-sheet correction in Section 3.1 supplies a bounded score with baseline zero on every address, positive pairing with each positive-credit tag or switch, and nonnegative pairing on all remote replacements. Finitely many generators suffice, so scale this score to dominate all credits.

**Computing $T_\eta=\rho_*^{-2}$.** Use variables $\mu$ in the probability simplex and signed arrays $S_x(v)$. Minimize
$$\sum_{x,v} F_x(v)\frac{S_x(v)^2}{\mu_x}$$
using the closed perspective (at zero mass the row must be zero). Require $\langle S_x,F_x\rangle=0$ for each $x$, and for every displayed generator impose the linear constraint
$$\sum_x\langle S_x,V_x\rangle\ \ge\ \sum_x\mu_x\tau_x .$$
Signed drift enforces equality in both directions. For remote strategies **do not enumerate encoders**. For every ordered decoder tuple $(j_m,b_m)_{m\in[q]}$ introduce scalars $l_x$ specific to that tuple, with
$$l_x\le\langle S_x,K_{x,j_m,b_m}\rangle\quad(\text{every }m),
 \qquad \sum_x l_x\ge0.$$
This expresses nonnegativity for all senders exactly, since the sender minimizes independently at every record. Thus for fixed $q$ the program has polynomial size in the input table (there are $(nq)^q$ decoder tuples). The perspectives are second-order cone representable. There is no polynomial-size assertion for unbounded $q$ or for the realizing codebook.

To verify duality, fix $\mu$ and assume $\rho(\mu)>0$. The primal minimizing variation $V^*$ defines $s_x=V_x^*/(F_x\rho(\mu)^2)$ on positive rows, with componentwise division. By differentiating the quadratic along feasible segments from $V^*$, any unit-credit variation has $\sum\mu_x\langle s_x,V_x\rangle\ge1$; adding a zero-credit direction gives a nonnegative pairing. Scale positive-credit generators to one. Then $S_x=\mu_x s_x$ is feasible with value $1/\rho(\mu)^2$. Conversely Cauchy–Schwarz with a minimizing variation gives that lower bound for any feasible score, and excludes a finite score if $\rho(\mu)=0$. This proves the program. Its minimum exists by the finite constraint representation and bounded positive sublevel sets in $(\mu,S)$ (eliminate the $l_x$ first). Mixing any feasible point with an arbitrarily small weight on a full-support feasible point and using convexity shows the infimum over full-support priors is the same. In particular the converse only needs full-support priors.

For such a prior and minimizing score, the mean under each canonical address, averaged against $\mu$, is zero: drift makes these means equal and centering makes their weighted sum zero. The benchmark variance is $T(\mu)=1/\rho(\mu)^2$. A deterministic strategy has nonnegative mean score even if far from every canonical strategy. These properties are all consequences of the program, not additional regularity assumptions.

## 3. Converse without a prescribed policy

### 3.1 A rectangle bound at every history

Choose iid records from a full-support $\mu$ for the lower bound. In keep, condition on $U$ and the entire past $x,M,J,B,y$. For a fixed history, its likelihood factors into the sender's consistency with its tape, the decoder's consistency with its tape, and exogenous terms. Thus their posterior private tapes are still independent. In reset use only $U$ and the visible past, as the conditional product form is required. In both cases each fresh step is an independent draw of a deterministic sender map and decoder tuple from their respective laws, applied to the record and message. Random tapes for counterfactual branches can be sampled in advance. The fresh input is independent of this draw.

Call a pair canonical when it transmits one predicate up to a permutation of the symbols, with the matching inverse decoder at that address. Distinct canonical decoders require distinct sender maps: a collision at different addresses would give a noncanonical partition by exchanging a sheet. A logically perfect protocol need not be canonical. The following observable correction detects this failure.

For full-support $\mu$ put $p_{jb}=\mu\{x:f_j(x)=b\}$. Use the sentinel
$$R_x(j,y)=q-\frac{1}{p_{j,f_j(x)}}+C\,r_x(j,y).$$
Its average at each canonical address is zero. If a deterministic sender and decoder use responses $(j_m,b_m)$ and are logically perfect, the records sent to $m$ lie inside that response sheet. Thus
$$E R=q-\sum_m P(M=m)/p_{j_m b_m}\ge0.$$
Equality requires that *every* response receives its full sheet, because each term is at most one and $\mu$ has full support. Those sheets then partition the input, forcing a canonical pair. Any logically imperfect deterministic pair has mean $r$ at least $\mu_{\min}$; choose $C>0$ sufficiently large to dominate the bounded address correction. Rescale the entire sentinel if needed so every noncanonical pair has average at least one. The correction cancels on a tag, while every switch differs from a canonical policy in just one branch and is noncanonical (surjectivity ensures that branch occurs). Thus the same sentinel verifies the positivity argument of Section 2. It may be centered against $F_x$ row by row without changing any difference or any address-averaged baseline.

For instance $x=0,1,2$ with $f_1=1\{x\ge1\}$, $f_2=1\{x=2\}$ admits a logically perfect pair declaring $(1,1)$ on $x=1,2$ and $(2,0)$ on $x=0$. The ordinary error score sees nothing; the unscaled correction under uniform records has mean $2-1-1/2=1/2$. Full crossing fails but partition rigidity holds.

Let $\beta$ denote the conditional probability that the drawn deterministic pair is noncanonical. The mean sentinel is at least $\beta$.

Choose a canonical pair by the most probable canonical sender map, independently of the actual decoder draw. Sender deviation probability is at most $\beta$: the canonical probability of a random pair is at most this maximal sender mass. Decoder deviation probability is at most $\beta$ plus the sender deviation, hence at most $2\beta$. Independence bounds simultaneous deviation by $2\beta^2$. In keep let $m$ be conditional probability of deviation from the chosen canonical triple $(M,J,B)$ on the fresh input. In reset count only a deviation of $J$. For the conditional score mean $e=E s$ we obtain
$$m\le 3\beta,\qquad m\le e+2\beta^2,\qquad 0\le e\le L\beta$$
for a fixed $L\ge1$. For the second inequality, when only the sender changes, its differing symbols are tags relative to the canonical permutation; when only the decoder changes, a changed address is a switch and a changed answer at the same address is a sum of tags. The corresponding score is at least the chance of the counted deviation. This is a statement after averaging over the fresh $\mu$, before mixing the deterministic maps. On a simultaneous departure the score is merely nonnegative. The last inequality follows from bounded scores, zero mean at every canonical pair and nonnegative mean on remote strategies.

In particular if the whole visible law is exactly the ideal one, zero average sentinel forces $\beta=0$ almost surely at every turn. For a fixed seed and record string and a fixed string of output letters $y^h$, the canonical address and latent evolution are determined by induction. The ideal puts positive mass on all $n^h$ address paths with those records and letters, so $r\ge n^h$. A seed of law $w^{\otimes h}$ suffices. The finite-alphabet protocol spaces can be parametrized by finite random strategy tables (or by reset kernels), hence the infimum at fixed horizon is attained.

### 3.2 Compressibility creates a visible test

Put subscripts $t$ on predictable variables at the histories just described. Let $Q_t$ be the conditional law given also the current record of the triple $(M,J,B)$ in keep, or of $J$ in reset. Write $I_t$ for the negative log probability of the realized symbol, and $H_t$ for its conditional mean given past before the current input. A deterministic canonical prediction is available given that past and the record. The binary failure flag followed if necessary by the actual symbol gives
$$H_t\le m_t\log(1/m_t)+O(m_t)
\le e_t\log(L/e_t)+C\beta_t.$$
For the second inequality use $m\log(1/m)\le m\log(1/\beta)+\beta/\mathrm e$ for $\beta>0$, then $m\le e+2\beta^2$, $e\le L\beta$, and bounded $\beta\log(1/\beta)$, with zero limits understood. Finite alphabet and bounded $z\log^2 z$ give uniformly bounded second moments of $I_t$. Hence $\sum(I_t-H_t)=o_P(G_h)$. On $\sum e_t\le b\sqrt h$ and $\sum\beta_t\le K\sqrt h$, Jensen gives $\sum H_t\le(b/2+o(1))G_h$ for fixed $b,K>0$.

Fix $c>0$, $0<b<2c$ and $b/2<a<c$. A visible transcript is **compressible** if there exists a seed and, in keep, compatible candidate latent triples giving $\sum I_t\le aG_h$ (use arbitrary valid kernels at unreachable histories). This is an existential test given the protocol description, not a read of its hidden state. The actual probability of noncompressibility together with both small-sum events tends to zero. Under $F$, compressibility has probability $o(1)$: fix the records and independent driving uniforms of the ideal device. Every candidate address sequence now determines its ideal outputs causally. For each seed the products of $Q_t$ on this tree sum to one; ignoring any incompatibilities only enlarges the count. Thus at most $r_h\exp(aG_h)$ address paths can pass this compression test. Ideal address paths with counts within $\sqrt{h\log h}$ of $hw_j$ for every $j$ have individual probabilities $\exp(-hH(w)+O(\sqrt{h\log h}))$, and atypical counts have total probability tending to zero. This proves the assertion.

### 3.3 The Gaussian score test

Require in addition that the total observed sentinel be at most $K_0\sqrt h$. Under $F$ the probability excluded is at most $C/K_0^2$ by bounded variance. For the competitor choose $K>K_0$. The statistic $R$ is bounded, has conditional mean at least $\beta_t$, but can have **order-one noise even at perfect logical reports**. For this reason an $o(1)$ exception at fixed $K$ does not follow from the mean bound alone. More precisely, use the bounded-variance martingale bound
$$P\{\text{sentinel passes},\ \sum\beta_t>K\sqrt h\}\le
 C/(K-K_0)^2.$$
In the following argument take $h\to\infty$ first at fixed $K_0,K$, then $K_0\to\infty$ with $K=2K_0$. This is the only exception here not already vanishing at fixed constants.

Couple each step with the response of its predictable canonical address on the same fresh record and reporting uniform. Denote that canonical score by $L_t$. The difference between the actual score and $L_t$ has conditional mean $e_t$ and conditional second moment at most $C\beta_t$, because the chosen pair fails to coincide with both drawn maps with probability at most $3\beta_t$. Thus on $\sum\beta_t\le K\sqrt h$ the integrated difference is $\sum e_t+o_P(\sqrt h)$. Formally stop before the predictable sum exceeds the threshold and apply the martingale second-moment bound. Similarly the number of changes of address relative to the canonical path is $O_P(\sqrt h)$ there, by the stopped first-moment bound.

On the intersection with typical visible counts, $\sum L_t/\sqrt h$ is within $o_P(1)$ of a variable converging to $N(0,T(\mu))$. For each address run an independent tape of iid records and reporting uniforms, choosing the next tape by the predictable canonical address; this generates the same fresh innovations. Each canonical tape's score has zero mean. The sum to deterministic lengths $\lfloor hw_j\rfloor$ converges after scaling by the independent CLT to that Gaussian. Replacing the lengths by the realized counts makes a negligible change: with probability tending to one the deviations on the stated event are at most $3\sqrt{h\log h}$ by the preceding address estimate, and the maximum centered partial-sum fluctuations on these windows are $o_P(\sqrt h)$ by the maximal variance bound. This controls probabilities intersected with the event, not a conditional normal approximation given selection.

Take the observable event of typical counts, a passing sentinel, noncompressibility and total score at most $b\sqrt h/2$. Its benchmark probability is at least $\Phi(b/(2\sqrt{T(\mu)}))-C/K_0^2-o(1)$. Under the competitor, up to the exceptions above the predictable score sum exceeds $b\sqrt h$, so the probability is at most $\Phi(-b/(2\sqrt{T(\mu)}))+C/(K-K_0)^2+o(1)$. Send the constants to infinity as specified, $b\uparrow2c$, and take the supremum over full-support $\mu$. All estimates before taking the prior supremum are uniform over protocols. This proves the converse.

## 4. Achievability against every adaptive tester

### 4.1 Choose bounded local directions without knowing the input policy

Fix $\kappa>\max(2c,0)$ and $B>\kappa^2\rho_*^2$. For every $\mu$ there exists a cone element with $\mu$-average credit strictly greater than $\kappa$ and $\mu$-average cost $g$ strictly below $B$ by scaling a near minimizer. A finite list suffices by continuity and compactness of the simplex. Work on the convex hull of this list, including its displayed generator coefficients, so all constants are bounded.

An online deterministic rule **before** seeing $x_t$ ensures on every path and every prefix of length $t$
$$\sum_{u\le t}\tau_{u,x_u}\ge\kappa t-O(\sqrt t),\qquad
\sum_{u\le t}g_{x_u}(V_u)\le Bt+O(\sqrt t).$$
For clarity, use the vector payoff $(\kappa-\tau_x,g_x-B)$. Given a nonnegative weight vector, finite minimax on the finite list against records gives a mixture with weighted payoff nonpositive on every record. Its deterministic convex combination of cone coefficients works at least as well by convexity of $g$. Use the positive part of the past cumulative payoff as weights. The squared norm of the new positive part increases by at most a constant by expansion and the weighted inequality. This is the negative-orthant approachability argument. In particular both sides can compute the direction from public past records alone; it is not a table chosen with foreknowledge of future inputs.

### 4.2 Realize one direction and its credit

First imagine fresh common centers of a specified law at each turn, to be replaced by a finite seed in Section 4.4. Suppress the time index. Write $Z=\sum_\alpha z_\alpha$ and $s_h=h^{-1/2}$. Give center $C$ probabilities
$$P(C=j)=w_j+s_h(t_j-Zw_j),\qquad P(C=\alpha)=s_h z_\alpha,$$
using disjoint names for canonical addresses and remote strategies. These are legitimate for large $h$. A remote center performs its given deterministic policy. At canonical $j$ the sender normally transmits $f_j(x)$, instead sending $b\ne f_j(x)$ with probability $s_h u_{xjb}/w_j$ for each $b$. On the actual message $a$ the decoder normally emits $(j,a)$ logically, but emits $(k,b)$ with probability $s_h d_{jakb}/w_j$ for each switch. The physical channel then runs. In keep let $Z'$ be the actual message (including on remote steps); in reset let $Z'$ be a constant. Unlike the seed, this letter is **not** initially common. It is available at the next turn only under the allowed retention contract.

The visible kernel is
$$\overline D_x(v)=F_x(v)+s_h V_x(v)+O(h^{-1}),$$
uniformly: joint sender/decoder departures cost only $O(h^{-1})$. Given $x$, let $D_x(z',v\mid C)$ be the implemented joint law of the letter and visible report. Under the fresh-center experiment the information increment $\iota=\log[D_x(Z',v\mid C)/\overline D_x(v)]$ satisfies
$$E\iota=H(v)-H(Z',v\mid C)=
 H(w)-\frac{\log h}{2\sqrt h}\tau_x+O(h^{-1/2}).$$
To see the singular term, condition on canonical $j$. At baseline the support is $J=j$, every output symbol $y$, and the canonical letter (in reset, the constant). The probability leaking off that support is
$$\frac{s_h}{w_j}\left(\eta\sum_{b\ne f_j(x)}u_{xjb}+
 \sum_{k\ne j,b} d_{j,f_j(x),k,b}\right)+O(h^{-1}).$$
All original probabilities on the support are bounded below. For a finite set of new probabilities $p=O(s_h)$, each contributes $p\log(1/s_h)+O(s_h)$ by boundedness of $u\log u$ on a compact interval. Remote centers have total mass $O(s_h)$ and bounded conditional entropy. In $H(v)$ all symbols already have positive mass. The constant terms cancel to $H(w)$. This explains why a hidden tag changes the coefficient in keep, whereas merely choosing a rare remote strategy does not. Conditional second moments of $\iota$ remain bounded since $\overline D_x$ is bounded below and $z\log^2z$ is bounded.

### 4.3 TV of the fresh-center law without assuming a deterministic variance

Under the benchmark write $D_t=V_{t,x_t}(v_t)/F_{x_t}(v_t)$, $g_t=g_{x_t}(V_t)$, $S_h=h^{-1/2}\sum D_t$ and $A_h=h^{-1}\sum g_t$. Then $E(D_t\mid\text{past},x_t)=0$ and $E(D_t^2\mid\text{past},x_t)=g_t$. The log likelihood of the new visible law relative to the benchmark is
$$S_h-\tfrac12 A_h+o_P(1).$$
Indeed the $O(h^{-1})$ term of the single-step *ratio* has conditional mean zero by normalization and its total fluctuation vanishes by martingale variance. The corresponding centered quadratic terms also vanish; boundedness handles the cubic remainder. The estimates are uniform over testers.

The realized variance need not converge. From Section 4.1, $A_h\le B_h=B+O(h^{-1/2})$ for a deterministic upper bound. Multiply the true likelihood by an independent conditional mean-one factor
$$\exp(\sqrt{B_h-A_h}\,G-(B_h-A_h)/2),\quad G\sim N(0,1).$$
Convexity of $z\mapsto(1-z)_+$ means the padded TV expression dominates the original one. For each fixed real $u$,
$$E\exp(iu S_h+u^2 A_h/2)=1+O_u(h^{-1/2}).$$
Expand one conditional factor through order two; its error is uniformly $O_u(h^{-3/2})$, and the prefix modulus is bounded by $\exp(u^2B_h/2)$. Multiplication by $\exp(-u^2 B_h/2)$ proves that $S_h+\sqrt{B_h-A_h}\,G$ converges to $N(0,B)$. Thus the limsup of TV is at most $2\Phi(\sqrt B/2)-1$ by bounded continuity of $(1-\exp z)_+$. These bounds apply to a tester varying with $h$, so also to the supremum. Padding is a proof device, not a shared resource of the protocol.

### 4.4 A causal tree code with a uniform guarantee

A fresh common center is not free. Choose uniformly among $r_h$ roots. For each root and each node indexed by **past** public records and past letters $Z'$ assign a center independently from its prescribed distribution. Nodes for different roots or different letter histories are distinct even when their symbols happen to agree. The directions depend on past records, not on the random tree. Both parties can follow a fixed public program tree using only $U$, the permitted feedback and retained information. In reset there is no letter history beyond the constant. The tree is a deterministic offline description once chosen.

Here are details of simultaneous coverage, to avoid mistaking an average over testers for one universal code. Fix a record and report string $x^h,v^h$. At depth $t$, the weight of a root and letter path is
$$W_t=\frac1{r_h}\prod_{u=1}^t
  \frac{D_{u,x_u}(z'_u,v_u\mid C_u)}{\overline D_{u,x_u}(v_u)}.$$
Permanently kill a path as soon as any $W_t>\exp(-\gamma G_h)$, where $0<\gamma<\kappa/2-c$. Root weights meet this bound for large $h$ since $H(w)>0$. The sum of the untruncated final weights is the fixed book's likelihood ratio on the string. Let $Z_t$ be the conditional expectation of the final **retained** sum given tree levels through $t$. Then $Z_0\le1$. Given levels through $t-1$, $Z_t$ is a sum over surviving parents of independent nonnegative contributions, each bounded by $C_0\exp(-\gamma G_h)$: group all child letters at the parent, bound their combined ratio by $1/\min\overline D$, and use that every untruncated continuation has conditional expected mass multiplier one. Killing only decreases this expectation. The conditional sum of means is $Z_{t-1}$.

The lower-tail multiplicative Chernoff bound for independent bounded nonnegative summands gives
$$P\{Z_t<\min(Z_{t-1},1)-h^{-2}\mid\text{previous levels}\}
 \le\exp(-c_0\exp(\gamma G_h)/h^4).$$
Indeed if the sum of means is $m\le1$ the positive deviation threshold is $h^{-2}$ and the exponent contains $h^{-4}/m$; if $m>1$, use $(m-1+h^{-2})^2/m\ge h^{-4}$. Union over depths and at most $(|A|\,|\mathcal V|)^h$ strings, where $\mathcal V$ is the report alphabet. Some book gives final likelihood ratio at least $Z_0-1/h$ on **every** string.

Summing positive deficits along any deterministic tester's response tree leaves at most $1/h$ plus the fresh-center probability of ever crossing the truncation threshold. This follows by expanding the expectation $Z_0$ over the letters and the independent centers on each root-to-leaf path: it is precisely the retained fresh-center mass divided by its visible mass. Adaptive testing preserves this identity because the input choice on each visible path is the same in both calculations. Randomized testers follow by conditioning.

The crossing event is $\max_{t\le h}\sum_{u\le t}\iota_u>\log r_h-\gamma G_h$. By Sections 4.1 and 4.2 the predictable partial means are bounded above by
$$tH(w)-\frac{\kappa t\log h}{2\sqrt h}+O(\sqrt h+\log h).$$
The main part is increasing for large $h$, leaving a gap of order $G_h$ to the threshold. Uniform conditional second moments and the martingale maximal inequality bound the crossing probability by $O(1/\log^2h)$. This establishes simultaneous $o(1)$ synthesis error. Combining with Section 4.3, let $B\downarrow\kappa^2\rho_*^2$ and $\kappa\downarrow\max(2c,0)$. This proves the theorem, with the inverse formula and endpoints following by monotonicity.

## 5. Reading certificates without solving the program numerically

For binary symmetric reporting at crossover $p_{xj}$, put $v_{xj}=p_{xj}(1-p_{xj})/(1-2p_{xj})^2$. A useful score has the form
$$s_x(j,y)=m_{xj}+\ell_{xj}\frac{1\{y\ne f_j(x)\}-p_{xj}}{1-2p_{xj}}.$$
Its expectation at the correct logical value is $m_{xj}$, and at the wrong value $m_{xj}+\ell_{xj}$. To certify $T$, give a prior, a feasible score with $\sum_v F_x(v)s_x(v)^2=T$ for every $x$, and **unnormalized** primal coefficients with $\tau_x=T$ and $V_x(v)=F_x(v)s_x(v)$ for every $x,v$. Dividing those coefficients by $T$ gives $g_x=1/T$ and unit credit simultaneously on all rows. This proves equality by Section 2. In Sections 6 and 7 take $t=z=0$ for the primal; global remote constraints must still be tested on the dual.

## 6. Separating retention from public reset

Let the input be two independent-coordinate bits and a quality label $z\in\{1,2\}$, with all eight records allowed; take the uniform prior for the converse. Address $j$ asks for bit $j$, $w=(1/2,1/2)$. Write $v_{xj}=H$ when $j=z$ and $L$ otherwise, where $H>3L>0$. Record-dependent channel quality is known to the reporting device; the decoder cannot inspect $z$ before the current report. Then
$$T_1=(H+9L)/2,\qquad T_0=8HL/(H+L),\qquad
 T_1-T_0=\frac{(H-3L)^2}{2(H+L)}>0.$$

Set $m=0$ in both cases. In keep choose $\ell_H=1,\ell_L=3$; in reset choose $\ell_H=4L/(H+L),\ell_L=4H/(H+L)$. All remote scores have nonnegative mean, each tag meets $\ell\ge\eta$, and conditional on either value of the old coordinate every switch is incorrect with probability $1/2$ independently of quality. Thus its expected slope is $(\ell_H+\ell_L)/4=1$. The row variance is the displayed $T_\eta$.

In keep give **each** switch to the other address at each source value and each destination value coefficient $3L/2$; add tag coefficient $(H-3L)/2$ on the high-noise address at each record. In reset give every switch coefficient $T_0/4$ and use no tags. Both prescriptions preserve the address masses. The wrong-value masses on a given destination are $v_{xj}\ell_{xj}/2$ in both cases, proving the componentwise certificate of Section 5. The credits are respectively $6L+(H-3L)/2$ and $T_0$. For $p_H=2/5,p_L=1/5$ these give $T_1=5$ and $T_0=96/29$. Since one-turn contracts are identical, **no comparison using only the one-turn deficiencies can recover this continuation price**. It is the hidden history's reuse, not a difference in once-only device quality.

## 7. A family with no balanced prior

For $n\ge5$ take as records the incidence vectors of all two-element subsets of $[n]$ and query the coordinate bits. Every pair realizes all four combinations, but $\sum f_j=2$ pointwise precludes any prior balancing all $n$ predicates. Take uniform $w$ and witness prior. Let the channel variance factor $v=p(1-p)/(1-2p)^2\ge1$ be constant. For either contract the answer is
$$T=\frac{n-2}{2n^2}+v\left(\frac n2+\frac{n(n-2)}{(n-3)^2}\right).$$

Let $A_1=n/2$, $A_0=n/(n-3)$, $\ell_{xj}=A_{f_j(x)}$, $m_1=-(n-2)/(2n)$, $m_0=1/n$. Centering holds over records and over addresses. The variance is $T$. Slope is at least one. For a switch conditioned on a source zero, the chance of a destination one is $2/(n-1)$, and for a source one it is $1/(n-1)$. Since $m_1-m_0=-1/2$, the conditional score gain equals one for switches $(a,b)=(0,0),(0,1),(1,0)$ and is at least one for $(1,1)$. For the global decoder-tuple test, a response declaring zero always has mean at least $m_0$ at each record. With one declaration of one and one of zero, the minimum score is bounded below by $m_1$ when the declared-one coordinate is one and by $m_0$ otherwise, averaging to zero. If both declare one, their minimum has expectation at least $m_1+\frac{(n-2)(n-3)}{n(n-1)}(1/2+A_0)\ge0$, including a repeated address. This proves dual feasibility.

Put $U=vA_1-vA_0/(n-3)-1/(2n)$, $R=(n-1)vA_0/(n-3)$ and $S=U+R+(n-1)/(2n)$. These are positive. For each ordered pair of different addresses assign coefficients $(U,R,S,0)/(n(n-1))$ in the order $(0,0),(0,1),(1,0),(1,1)$; there are no tags. At a destination one the net address change is $(n-2)(U+R-S)/(n(n-1))=m_1/n$; at a destination zero it is $2(S-U-R)/(n(n-1))=m_0/n$. Wrong logical mass at a one is $((n-2)U+S)/(n(n-1))=v A_1/n$ and at a zero is $(n-3)R/(n(n-1))=v A_0/n$. Thus $V=F s$. All active switches are tight, so average credit equals the dual pairing $T$, and every row has the same credit by symmetry. The nonzero address component in this certificate illustrates why a pure overall error estimate can miss structure.

## 8. A nested example where no single local direction attains the bound

Use the nested binary predicates in Section 3.1 with $w=(1/2,1/2)$ and $\eta=1$. At either outer record $x=0,2$, designate the address whose current value occurs at that record only as **unique**, the other as **common**. At $x=1$ both are **middle**. Use the following data, with the dual prior $(1/4,1/2,1/4)$.

| kind | device crossover | offset $m$ | slope $\ell$ |
|---|---:|---:|---:|
| unique | $25/114$ | $-1/2$ | $4$ |
| common | $17/50$ | $1/2$ | $1$ |
| middle | $1/4$ | $0$ | $2$ |

Each row is centered, and the address offsets average to zero. The tag inequalities hold. Switches on a unique source value gain at least one at its sole record. On the other source value, conditional weights are $1/3$ outer and $2/3$ middle. A constant destination symbol wrong on the outer incurs conditional gain $(4-1)/3=1$; if wrong on the middle it incurs $-1/3+4/3=1$. For remote strategies the 16 decoder tuples can be checked by row minima. Explicitly the four response mean-score columns $(j,b)$ in order $(1,0),(1,1),(2,0),(2,1)$ on the three records are
$(-1/2,2,3/2),\quad (7/2,0,1/2),\quad
  (1/2,0,7/2),\quad (3/2,2,-1/2).$
The prior-weighted minimum of each pair of columns is nonnegative.

Here is an unnormalized primal certificate. Use no drift or remote moves. Switch from a unique source value to the opposite address at its correct value on that record with coefficient $4273/2048$. From the other source value use the opposite address, assigning coefficient $2225/2048$ to the response wrong on its outer record, and $3/4$ to the response wrong on the middle. Put a tag of coefficient $561/512$ at each common entry. Componentwise $V=F s$; explicitly the outer net address change is $-1/4$ at the unique and $+1/4$ at the common entry. The wrong masses are $2225/2048$ at the unique, $561/512$ at the common and $3/4$ at each middle entry. The two row types give

| row | $g_x(V)$ | $\tau_x$ |
|---|---:|---:|
| outer | $1457/256$ | $5139/1024$ |
| middle | $3$ | $3761/1024$ |

Put $T=2225/512$. Both row-wise quantities average to $T$ under the dual prior; pointwise $g_x=2\tau_x-T$. For **any** other prior let $a$ be its average credit. Dividing the displayed direction by $a$ gives unit average credit and cost $(2a-T)/a^2\le1/T$, since $(a-T)^2\ge0$. Thus the same cone formula certifies $T_1=T$. However, no single fixed cone element has both $\tau_x\ge1$ and $g_x\le1/T$ on every row. Otherwise at the full-support dual prior, Cauchy–Schwarz must be tight, forcing that element's variation to be $F s/T$. Its outer cost is strictly greater than $1/T$. The approachability construction works precisely where this simultaneous static certificate cannot. This rules out a static **local direction**, not all other possible nonfeedback protocols.

## 9. Aliases: exact and first-order boundary beyond partition rigidity

For binary surjective predicates with aliases, group addresses equal up to complement. Write $g$ for the number of classes and $\bar w$ for their masses. For arbitrary permitted device kernels, the exact support cost is $g^h$ and the limiting log-support rate at every fixed $0<\varepsilon<1$ is $H(\bar w)$, for both contracts. No second-order claim with arbitrary heterogeneous aliases is needed.

For the upper bound share the class string, then choose an actual member independently according to its within-class weights. Transmit the class predicate, complementing at the decoder as appropriate. For positive error one can restrict class strings to typical counts within $\sqrt{h\log h}$ of their expectations and renormalize, with vanishing TV and log support at most $hH(\bar w)+o(h)$. For the lower bound repeat the inverse-sheet argument. Every partition into two sheets specifies a single class and a single orientation, but possibly different member names for the two symbols. The sender map and the **class and orientation** of the decoder are forced to agree whenever the sentinel vanishes. The rectangle argument still gives a canonical class and orientation at each history with joint deviation probability at most $3\beta$, where $\beta$ is the probability of failing to be such an aligned partition. The tuple to be counted in keep is now just $(M,\text{class},\text{logical symbol in class orientation})$, and in reset the class alone. The visible address recovers the original logical symbol from the oriented symbol in keep. When fixing ideal tapes for compression, first draw the actual member from the class by a fixed independent uniform, then draw the report letter. Thus one class path still fixes all the visible names and letters; omitted alias selection probabilities are not needed in the counting tree. Exactness forces one class path per seed at fixed ideal tapes and records. Equivalently fix a positive record string, one listed representative per class, and a letter string: the compatible class paths per seed are unique by induction. This proves the exact lower bound.

If $\log r_h\le h(H(\bar w)-\delta)$ for any fixed $\delta>0$, test also for total sentinel at most $h^{2/3}$. The ideal almost surely passes in the limit; the competitor passes with $\sum\beta_t>2h^{2/3}$ only with probability $o(1)$ by bounded martingale variance. On the remaining paths the canonical deviation flag bound and Jensen yield predictable information sum $O(h^{2/3}\log h)=o(h)$, and actual information sum below $\delta h/2$ except with probability $o(1)$. The compression test of Section 3.2 with this threshold is rare for ideal typical class strings and accepts almost every passing competitor path. TV tends to one. This argument also shows why treating a visible, randomly chosen alias as an additional private seed would be incorrect.

## 10. Scope, replay, and connections

* The theorem binds initial shared **support** and a live cut, not the program's bit length, physical energy, runtime, administrative latency or all working registers. The same causal protocol works against every tester at that horizon. The theorem does not promise one infinite-horizon program attaining every finite optimum, or a nonasymptotic error bar. The tree can be extremely large. If the benchmark output has missing support, the noise is removable, partition rigidity fails outside the coverage of Section 9, or unmodeled shared information arrives during the task, this proof does not apply. No physical records were used.
* Tangent.lean checks rational binary finite ingredients: under the stronger **full-crossing** hypothesis the signed predicates form an antichain and perfect strategies are canonical, the independent-map rectangle bound including the $2\beta^2$ term under a unilateral score envelope, and the strict algebraic separation once the two constants are supplied. The inverse-sheet extension to noncrossing dictionaries, supplying the envelope from the cone, general $q$, probability, optimizations, normal limits and causal construction are written mathematics, **not Lean claims**. Use **python3 verify_cone.py** with stock Linux x86-64 Lean 4.36.0 binaries on PATH and compare with verify_cone.log.
* **python3 certify.py** uses only standard-library fractions. Compare output with certificates.json. It verifies all generator inequalities (remote ones by row minima, not by enumerating exponentially many senders), row normalization, variance, credits and every physical tangent component on nine finite instances. The nested sentinel check also evaluates all 128 deterministic pairs, including four logically perfect but noncanonical pairs. The numbers of implicit sender maps per decoder tuple in the JSON are cardinalities, not loop counts. This arithmetic does not constitute a simulated physical experiment or a proof of the asymptotic transfer.
* Primary conceptual references: [Blackwell's approachability proof](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-p.pdf), [Cuff on stronger soft covering](https://arxiv.org/abs/1508.01602), [Yu and Anantharam on sequential channel synthesis](https://arxiv.org/abs/2202.03100), [Watanabe and Hayashi on second-order channel resolvability](https://arxiv.org/abs/1404.5507), [van Rooyen on constrained data processing](https://arxiv.org/abs/2611.00510). The cone here treats universal adaptive testing with finite initial common support and mandatory reporting noise. It does not claim priority for approachability, likelihood truncation, channel synthesis, or the general idea of sequential reuse of information.
