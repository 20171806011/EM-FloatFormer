## 1. An archive is a constrained split of one experiment

### M1. The object and its units

Fix a block size $n$. Specify
$$
 \mathcal I=(\mathcal X,G,\mathcal W,\mathcal R,\mathcal C,\mathcal Q,\mathcal E).
$$
The following conventions are part of the definition, not a conclusion about any particular hardware.

* $\mathcal X$ comprises the source and its law, or a set of rows for a worst-case problem. $X$ denotes the entire latent source; $T=T(X,q)$ denotes the target of a delayed question $q$. Realizations of the archive-time signal $O$ are called rows. Spaces are finite unless explicitly extended. In the continuous versions use specified measurable kernels on standard Borel spaces and the explicit conditional densities or probability kernels in the construction.
* $G$ acts measurably on signals, questions, actions and any covariant labels; actions may be trivial. A law is equivariant when the kernel at the transformed input is the push-forward of the original kernel. A rule is pathwise equivariant if transformation commutes for each fixed tape, including transformed histories and outputs. Invariance means the output action of $G$ is trivial. Equivariance in law with randomized seeds is weaker. Losses obey $\ell_{gq}(gt,ga)=\ell_q(t,a)$. Examples include the trivial group, cyclic rotations and a common rotation of complex samples. We never presume the quotient admits a continuous section.
* $\mathcal W$ gives the joint experiment: $O$, the post-archive question mechanism, and potential observations $Y$ with their accessible ports and costs. Conditioning a joint law, not remultiplying its one-column tables after a read, defines the next observation. A survivor word is one choice of $Y$. A fresh question may instead activate its own correlated panel. Declare which data are privileged, which are free and which are inaccessible.
* $\mathcal R$ archives $M$ using only $O$ and declared seeds, **before** the question is revealed. Public randomness $R$ is independent of the experiment initially, with the label cap enforced for each tape. All data-dependent auxiliary state available later must be charged to the archive or to an explicit port. A table fixed independently of the realized source is not a free extra record. A fixed-length rate is $r=n^{-1}\ln|\mathcal M|$ in nats per source unit; bank pairs must not be silently counted as individual bits.
* $\mathcal C$ specifies the read/stop rules given $W=(M,R)$, $q$ and past reads. A worst-path cap $K$, an expected price $E\sum_i c_i$, interruption with a required answer at any prefix, and lookahead $H$ of a stopping test are four different restrictions. The final transcript $Z$ contains all free context and the read history including the stopping event.
* $\mathcal Q$ includes the question law or adversarial domain, actions, objective and aggregation. Ordinary finite tables have loss in $[0,L]$ and may have a refusal column. Log scoring is a **separate** proper loss, unbounded near a zero report. For a finite posterior $p$, its optimal expected value is $H(p)=-\sum p_t\ln p_t$; the excess for report $s$ is $D(p\Vert s)=\sum p_t\ln(p_t/s_t)$. We use $0\ln0=0$, and positive mass over zero reference incurs infinite divergence. Costs in nats and in decision units are indexed separately.
* $\mathcal E$ fixes the editable directions, budget $\rho_{\rm edit}$, the information supplied to the editor, target requests $y$, protected responses, and how actions are shared. For instance a common parameter $u(y)$ lies in $\{\|u\|\le\rho_{\rm edit},\ C(u)\in\mathcal P,\ \text{equivariance holds}\}$, with $\mathcal P$ giving tolerances or exact zeros. Only its homogeneous linearized constraints need define a cone. A per-label table of offsets with maximum row norm is one common parameter, not a chance to see the true row. Exact reference equality can instead be enforced by an immutable output branch. A nonzero null direction without a target response is not revision capacity.

The **potential** of the experiment is its set of attainable resource and response vectors with a *single* archive and the declared shared strategies. We minimize coordinates written as costs, include the negatives of benefits, and allow upward slack. A scalar view, for weights $w\ge0$, is the infimum of $w\cdot v$ over this set. Nonconvex questions (label cardinality, an exact output, or pointwise constraints) use the set itself, not just its supported faces. On a fixed observation node the relevant two gains for one and the same transcript are
$$
 I=E D(p_Z\Vert p),\qquad
 \Delta_\ell=L_\ell(p)-E L_\ell(p_Z),\qquad
 L_\ell(p)=\min_a p\cdot\ell_a .
$$
The Bellman potential in BK1 evaluates a priced support in the presence of a reference law. The entropy left over after establishing the archive, rather than the number of parameters, will bound what that optimization can buy.

For any explicitly specified baseline constraints $\mathcal B$, write $r_0(n,\mathcal B)$ for the minimum rate without the new requirements (infimum if necessary), and $r_0(\mathcal B)$ for an asymptotic frontier when defined. The label-rate cushion is $r-r_0$, with the chosen denominator and frontier always identified. A different slice fixes $r$ and allows endpoint risk slack. R304 uses $g_n=\max(D_0-a,D_n-b)$ at $r=\ln 2$. We call its allowed slack $\varepsilon$ in AR, and use $\xi$ when also discussing extra rate. The conversion in the four-way theorem is nonlinear. In general there is **no** conversion independent of the source and baseline.


### M2. Exact finite master identity

Consider any finite joint experiment with positive row masses $\mu_o$ on the supported rows and no encoder side information beyond $O$. Fix a finite label set and a public tape. The following construction parametrizes the **entire** attainable set.

1. Take weights $w_m\ge0$, $\sum_m w_m=1$, and row distributions $v_m$ with $\sum_m w_m v_m=\mu$. A deterministic archive at the fixed tape requires disjoint supports among the positive-weight terms.
2. At label $m$ use the conditional law $\sum_o v_m(o)P(\,\cdot\,|o)$, where the kernel includes the delayed question. Choose one admissible family of trees and reports, and a common edit prescription. Compute the outputs and constraints using these conditional laws, including any conditioning on question arrival. Aggregate by $w_m$ for averages; enforce joint restrictions before minimization. A rowwise requirement is instead evaluated by recombining the label actions at that row with probabilities $w_m v_m(o)/\mu_o$.
3. If the row law is invariant and a label action is prescribed, equivariance of the archive kernel is equivalent to $w_{gm}=w_m$, $v_{gm}=g_\#v_m$ on positive labels. Require equivariant rules also on the label stabilizers and transport them on each orbit. Null labels may be removed in whole orbits. For random tapes apply the construction conditionally, mixing only as the protocol allows. For pathwise constraints use deterministic equivariant maps at each fixed seed. Kernel covariance alone need not admit this realization: a fixed input and two equiprobable labels exchanged by a half-turn admit a covariant law but no equivariant deterministic selection.

**Proof.** Use the joint table $P(O=o,M=m)=w_m v_m(o)$. Starting with an archive gives exactly this factorization by conditioning. Conversely divide the table by $\mu_o$ to obtain a legal encoding kernel. Conditional independence of the rest of the pre-generated experiment from the encoder coins given the row gives the asserted law. Subsequent interventions can equivalently be evaluated by their specified conditional response kernels after the split. Disjointness is exactly zero label entropy conditional on a row. Simultaneous invariance of the joint table under relabeling gives the covariance identities in both directions. Selecting a representative at each orbit and transporting is well defined precisely with the stabilizer condition. This proves necessity and sufficiency, with no convexification of a deterministic counter or of a shared edit. $\square$

A useful calculus follows. For finite distributions $D\ge0$ by $-\ln t\ge1-t$. Factoring a joint density ratio into two conditional ratios gives the chain rule, hence forgetting an observation decreases KL. In particular forgetting the mixing index gives joint convexity. Chain expansion also gives $H(X^n|W)\le\sum_i H(X_i|W)$ and $H(M|R)\le\ln|\mathcal M|$ (compare with the uniform law). For $A=\{p>q\}$ project onto its indicator. Binary KL as a function of its first argument has second derivative $1/[x(1-x)]\ge4$ and value and slope zero at equality. Consequently
$$
 \|p-q\|_{\rm TV}:=\tfrac12\sum_t|p_t-q_t|\le\sqrt{D(p\Vert q)/2}.
$$

We use two elementary finite-dimensional facts. A point outside a closed convex set has a nearest point (restrict to a large closed ball); expanding distance squared along each segment from the nearest point gives strict separation by the difference vector. For an upward closed cost set the separating minimizing weights are nonnegative. Also a finite mixture in affine dimension $d$ needs at most $d+1$ atoms: with more, vary the weights along an affine dependence until an atom vanishes. Thus the convex hull of a compact set in finite dimensions is compact by the bounded-length representation. These arguments also justify separating limiting feasible boundaries via exterior points; they do not guarantee a finite slope at an endpoint.

### M3. The hard row specialization: labels, conflicts and product rate

Take a deterministic encoder, no extra reads, and arbitrary randomized responses. For every row $x$ every delayed question $q$ is possible. The table
$r(x,q,a)=c(x,q,a)-\min_b c(x,q,b)$ is in $[0,1]$, with refusal treated as an action. Define
$$
 v(S)=\max_q\min_{u\in\Delta(A)}\max_{x\in S}\sum_a u_a r(x,q,a),
 \quad \mathcal F=\{\varnothing\}\cup\{S\ne\varnothing:v(S)\le D\}.
$$
For $D\ge0$ the minimum label count equals the minimum cover by members of $\mathcal F$, equivalently the weak chromatic number of the hypergraph of minimal infeasible sets (no hyperedge monochromatic). All such edges have sizes from $2$ to $|A|$. For the full product of $n$ rows tested at **every** position even with all questions visible, write $L_n$ for the minimum count, $T$ for the fractional cover number of $\mathcal F$ and $\alpha=\max_{S\in\mathcal F}|S|$. Then
$$
 T^n\le L_n\le H_{\alpha^n}T^n\le (1+n\ln\alpha)T^n,\qquad
 L_{n+1}\ge\lceil T L_n\rceil,\qquad \lim n^{-1}\ln L_n=\ln T,
$$
where $H_j=\sum_{i=1}^j1/i$.

**Proof.** M2 with disjoint cells requires each cell to be feasible, and every cover yields a partition by assigning each row to one of its covering sets. For a minimal conflict some question gives a minimal empty intersection of convex constraints in the $(|A|-1)$-dimensional action simplex. For each constraint pick a point satisfying all the others. With more than $|A|$ points, split an affine dependence into its positive and negative mixtures: their common value is in every constraint since at least one mixture omits that constraint. This is impossible. The upper size is attained for $k=|A|\ge2$ by $k$ rows with excess $1_{\{a=x\}}/2$ and $D<1/(2k)$: only the full set conflicts. A raw table realizing this with a constant refusal column $a=k$ is $(1_{\{x\ne k\}}+1_{\{a=x\}})/2$.

At a position fix all other questions. A label's projected set at this position must be feasible. Hence cover by boxes with sides in $\mathcal F$ is necessary and sufficient. Minimize $\sum_S w_S$ over nonnegative weights with $\sum_{S\ni x} w_S\ge1$. The dual maximizes $\sum_x y_x$ with $y_x\ge0$, $\sum_{x\in S} y_x\le1$. To see equality, the largest minimum coordinate $v$ of a mixture of incidence vectors is $1/T$. Separate the compact convex hull of these vectors, extended downwards, from $(v+\eta)\mathbf1$ for $\eta>0$. The nonnegative normal normalized to have sum one assigns every set mass at most $v+\eta$. Divide by $v+\eta$ and take a convergent subsequence as $\eta\downarrow0$; the reverse bound follows by multiplying the constraints. Products of primal and dual weights certify fractional value $T^n$. Greedily cover the most new points and charge each new point the reciprocal of their number. On any box with $l$ points still uncovered the next charge per new point is at most $1/l$. Summing in order of coverage gives at most $H_{\alpha^n}$ on any box. Dividing charges by this number is dual feasible; the integral estimate $H_j\le1+\ln j$ gives the claimed upper bound. Fixing the first coordinate requires at least $L_n$ boxes containing it in their first side. Dividing first-side counts by $L_n$ gives a fractional cover. $\square$

This argument also works with extra **cell-local** resources: replace the simplex by the allowable common policy set, and $v(S)$ by joint feasibility. The cover conclusion needs downward closure and independent choice across cells; the edge-size bound additionally needs convex constraints in the stated dimension. A global Euclidean budget shared between labels, or recomputing a Bayesian stopping constraint after shrinking the cell, need not have these properties.


### M4. Average per-word risk: the causal rate and the joint decoder

Retain M3 but impose $\sum_i E r(x_i,q_i,A_i)\le nD$ for every pair of words. The expectation is over decoder randomization only. A local decoder sees $(M,i,q_i)$, a causal decoder sees $(M,i,q^i)$, and a joint decoder sees $(M,i,q^n)$. Denote their counts by $L_n^L,L_n^C,L_n^J$. For a one-row response table $y=(y_q)_q$ of action distributions let $d(x,y)=\max_q\sum_a y_q(a)r(x,q,a)$. Define
$$
 R_1(D)=\sup_P\min_{P_{Y|X}:\ E d(X,Y)\le D} I(X;Y).
$$
Here $X$ is the **observed row**, not an unobserved class. All finite alphabets and all $0\le D\le1$ are allowed. Then
$$
 nR_1(D)\le\ln L_n^C\le \ln L_n^L\le n R_1(D)+O(\ln(n+1)).
$$
For joint decoding let $R_b(D)$ be the same formula with alphabet of $b$-words and tables for the whole $b$-question word, using worst-question *mean* risk. Then
$$
 \lim_n n^{-1}\ln L_n^J=\inf_b R_b(D)/b.
$$
No single-letter claim for $J$ is needed.

**Proof.** A finite reproduction alphabet suffices: take the projection onto $u\in[0,1]^{|X|}$ of the inequalities $u_x\ge\sum_a y_q(a)r(x,q,a)$ for all $x,q$, with the simplex constraints. It is the convex hull of finitely many points. Indeed in the original bounded linear constraint set a point whose tight constraints do not span the ambient space can move along a nonzero common null direction to the two boundary endpoints, gaining rank at each endpoint. Iteration expresses it as a mixture of solutions of full-rank subsystems; then project. For each projected generator fix one implementing table. Given any table represent its vector of worst costs by a mixture of projected points. Drawing the index from the table alone cannot increase mutual information and the implementing tables do not increase expected distortion. For a continuous distribution of tables one may select the first valid affinely independent subsystem in a finite list and solve for its weights, a measurable rule. Include exact zero-cost choices for each row. Compactness now gives the minimum for fixed $P$.

For a causal code feed iid rows with law $P$. For each word choose the question at position $i$ to maximize that position's expected risk knowing the label, row $x_i$ and previously chosen questions; no sampled actions need be seen. The current table $Y_i$ is determined by $(M,X^{i-1})$ with deterministic tie rules. The resulting question word is admissible. For uniform independent $J$ on positions,
$$
 \ln L_n^C\ge\sum_i I(X_i;M,X^{i-1})
 \ge \sum_i I(X_i;Y_i)=n I(X_J;Y_J,J)\ge n R(P,D),
$$
where $R(P,D)$ is the inner minimum. This construction fails for the joint decoder, which can use the future questions.

For achievability fix a row type $P$ (empirical frequencies). Take a minimizing joint law and round **down** each expected pair count, restoring each row sum by assigning the missing units to its exact zero-cost reproduction. Distortion does not increase. There are a bounded number of altered units. The change in mutual information is $O(\ln(n+1)/n)$: each entropy term changes by at most $s(1+|\ln s|)$ for a change $s\le1$ by concavity of $-x\ln x$ and its slope at one. A type on $l$ symbols with denominator $m$ has class size between $e^{mH}/(m+1)^l$ and $e^{mH}$. Discard zero-probability letters first. Under its own product law each such sequence has probability $e^{-mH}$ and its count vector is modal: transferring one count from above its mean to below increases mass by the factorial ratio. There are at most $(m+1)^l$ vectors. The assertion also holds for empty conditional blocks with size one.

For any fixed input of the chosen type, a uniformly drawn reproduction of the rounded output type forms the desired pair type with probability at least $\exp[-nR_1(D)-O(\ln(n+1))]$: divide the product of conditional class sizes by the output class size. Drawing independently a number equal to the ceiling of the reciprocal bound times $1+n\ln |X|$ leaves expected uncovered count below one. Use any successful list and concatenate the lists for at most $(n+1)^{|X|}$ types. This is a deterministic archive; the decoder only needs its label and local question. Finally a joint $b$-word code is a one-letter reproduction experiment with the entire table specified by the label, so $\ln L_b^J\ge R_b(D)$. Conversely apply the local result on blocks of $b$, sending a tail of length less than $b$ exactly. For each fixed $b$ the limsup is at most $R_b(D)/b$. This proves the regularization. $\square$

### M5. A72 recovered with different denominators kept separate

Use deterministic encoding without public lotteries, permitting randomized decoder actions. Take a uniform four-letter class $00,01,10,11$. At row $H_i$ the conditional channel likelihoods across classes are $13/32$ at $i$ and $1/32$ elsewhere; at $L_i$ they are $19/128$ and $15/128$. The eight likelihoods at a fixed class sum to one. Questions ask first bit, second bit or their exclusive sum. An error costs one and refusal costs $7/16$. Subtract the best conditional risk at each row and question.

The high row's three costs in order (matching bit, opposite, refuse) are $(0,3/4,5/16)$ after subtraction, and the low row's are $(1/32,3/32,0)$. At either $D=1/4$ or $7/24$, a shared label for two different high rows fails: choose a separating question and average the two costs, at least $5/16$. Four labels suffice, using the indicated high action also on low rows. The product guarantee needs exactly sixteen labels on two positions: restrict to the high-high core and then use the product code. The mean criterion needs exactly four even for a joint decoder. The four repeated high pairs force four labels by asking the same separating question twice; storing the first index and refusing the second gives mean excess exactly $(1/32+5/16)/2=11/64$ in the worst case. Thus the three counts are $4,16,4$. These label counts by themselves do not optimize distortion at a fixed count. Nothing in M3 licenses replacing the mean task by a box cover.


**M5a (exact four-label distortion).** In fact the minimum worst mean excess with four labels at length two, even with a joint decoder, is **$15/88$**. For the upper bound store the first index. At the first position answer the indicated bit with probability $10/11$ and otherwise refuse; at the second always refuse. Both types of first row cost $5/176$ and the worst second cost is $5/16$.

For the lower bound suppose the worst mean is $D<15/88$. Two high-high words differing in both indices cannot share a label: separate the two values at each coordinate and take their mean across words and positions, at least $5/16$. Hence each label on the $4\times4$ high-high square is contained in a row or a column (once two entries differ along one axis all entries must agree on the other). Four labels force full parallel rows or full parallel columns since the classes are disjoint and each has size at most four. Transpose if needed; label $i$ contains the full row with first symbol $H_i$.

Fix any question pair at label $i$. The maximum second high cost is at least $5/16$, so the first high cost is at most $\eta=2D-5/16<5/176$; necessarily $\eta\ge0$. The decoder puts probability at least $1-16\eta/5>10/11$ on the matching first bit. Every second high cost is at most $5/16+\eta$ and thus at least $5/16-\eta$ by pairing with a high row giving the opposite answer. If $(L_j,H_t)$ were assigned to $i\ne j$, choose a separating first question. Its first cost exceeds $15/176>2\eta$, a contradiction. Thus every $(L_i,H_t)$ is assigned to $i$. Its first cost now exceeds $5/176$, and for some $t$ its second cost is at least $5/16$. This contradicts $D<15/88$. Only the marginals of any joint randomized report were used. $\square$
