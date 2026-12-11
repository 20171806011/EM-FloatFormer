# C · Which successful histories can a small controller realize?

Three finite results, not a universal theorem for all agents:

1. **Delayed evidence.** With two terminal states, deterministic early width equals the number of rows times a weighted binary covering number. Independent private coins replace the binary centers by a *coupled* fractional cover. With three rows and three equally likely questions, at error $1/12$ the exact width drops from 24 to 12.
2. **Multi-address commands.** The old single-route entropy formula fails. A common family of distributions on successful paths, chosen **before** the adversarial prior, gives an exact test of all positive hit targets, including stochastic exogenous observations. Two paths per address already suffice to beat any one-path certificate.
3. **One more observation.** After $j$ blind checks, the entire reliability region is determined by a power transform of the support function of the post-read hit vectors, conditional on one fixed continuation dictionary. A labelled sensor lottery gives $2/9$ rather than $1/5$ in a small example; not retaining which sensor was chosen inside the read phase loses the gain.

The central equivalences are `DelayedCover.exact_width`, `SoftAudit.soft_region` and `ChargedRead.read_region`. See [coverage and replay](#6-replay-and-coverage). No claim about hardware costs, infinite horizons or novelty priority is made.

## 1. Comparison and general finite construction

All sets and horizons here are finite. Public stage is free and data-independent. The old record is read only at loading; there is no uncharged old-history access for the candidate. Legal menus, declassification rules, visible labels and hard caps are fixed in advance. Transient space within a single decision, fixed tables and exact real-valued sampling when specified are not priced. If the table, sampler, randomness or clock must itself be implemented under a budget, restrict the admissible interface accordingly; the simplex theorems below need arbitrary fresh row lotteries. Nothing persists between stages except the charged state and prescribed observations. Nature fixes the environment before the agent's coins; adaptive future tests can be encoded in the environment's causal kernels.

For a common candidate policy $\pi$, let $R_i(\pi)$ be its expected answer loss in environment $i$, and $H$ the class of policies with the entire *legally observed* history, subject to the same physical measurement rules. Distinguish

$$
D_{\rm mem}=\min_\pi\max_i R_i(\pi)-\min_{\eta\in H}\max_i R_i(\eta),\qquad
D_{\rm reg}=\min_\pi\max_i[R_i(\pi)-\min_{\eta\in H}R_i(\eta)].
$$

The second reference may choose a different rule for each $i$. These quantities need not agree: two observationally identical environments requiring opposite constant answers have zero memory gap but regret $1/2$ with private randomization and no other evidence. In the **concrete** delayed-port and address fixtures the legally loaded history identifies the correct ports or address. A single history rule makes every check correctly, disclosing the fresh fair target bit; it does not see that bit in advance. Both reference risks are therefore zero, not necessarily the candidate risk. Miss transcripts (including failure time) are independent of the bit conditional on the record. Exact reading on success and guessing on failure gives error $(1-h_i)/2$ at complete-hit probability $h_i$; even a constant guess works for a fair bit. General algebraic path and region theorems do **not** assume any such zero benchmark.

### Whole tables, not separately optimal entries

This part is a restatement and implementation guide for the [fixed finite risk recursion](https://github.com/20171806011/EM-FloatFormer/tree/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier) extending [joint closure](https://github.com/20171806011/EM-FloatFormer/tree/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers). It is not counted as a new theorem. A scorer index $s$ includes model, true history, candidate state, and any latent resource ledger. The controller sees only $y=Y_t(s)$; unobserved indices have no input wires. Compile the stage into a joint command (including permitted next-state writing) and kernel $K_t(s'|s,a)$ with current expected loss $g_t(s,a)$. Insert separate decision stages when a new observation arrives before the write. Any global design choice required to be common across rows must be fixed outside their lotteries. Absolute costs suffice; subtract fixed model references only after evaluating the table, or use valid additive Bellman gaps.

A certificate $(D,v)$ promises legal service and one risk value on **every** index in $D$. At termination use the prescribed legal terminal losses, allowing all subdomains; compile any terminal choice as a decision stage. Backwards:

* Fix **one** next certificate $(U,w)$ and any common stage design. For every visible row $y$ choose **one** distribution $p_y$ on commands. Every command used with positive probability must be legal at every $s\in D$ with that row and have all positive successors in $U$. Reject infeasible rows; an empty row need not be used.
* Keep the whole table, with backpointers, given by
  $$v(s)=\sum_a p_{Y_t(s)}(a)\left[g_t(s,a)+\sum_{s'}K_t(s'|s,a)w(s')\right].$$
* At the start require the union of initial supports to lie in $D$ and aggregate each model against its initial law. Optimize the resulting **joint** vector, not its entries separately.

Necessity uses the actual controller's common tail on the union of all reachable successors. Conversely, composing the selected rows with that tail realizes the table by backward induction. Backpointers specify the whole program offline, not an online pointer to a hidden branch. At fixed interface, a replacement with larger domain and weakly smaller risk on the original domain preserves upper-threshold feasibility by nonnegative averaging. This is not preservation of all exact vectors. Convexification within a visible row with a common tail and legal commands is valid; convexifying entire programs would require a remembered seed or a proved realization. Hard costs use **all** positive branches, including failures. An unobserved meter may inform legality tests but not policy rows.

For rational bounded primitives, round each terminal entry and each backward result **up** to the next multiple of $\xi>0$. At most $(T+1)\xi$ excess per component after $T$ stages follows from monotonicity and the sup-norm contraction of probability averaging. This bounds the optimum of any maximum of reference-shifted coordinates too. Round only costs, not supports, probabilities or budgets. For a fixed suffix and grid vector, testing upper inequalities per legal row is linear feasibility; equivalently keep upper certificates with attainable cost **at most** the stated cell. The exact optimal controller has rounded witnesses within this error; extracted feasible policies never exceed their certified risks. To insist on an exact grid ceiling use half-open intervals with strict lower faces instead. There is no polynomial-size claim when the scorer history set grows. Zero expected nonnegative Bellman gaps force their vanishing on all positive branches only under the corresponding benchmark and feasibility assumptions; zero minimax memory gap alone is not such a certificate.

## 2. A forced late bit: deterministic and fresh-private widths

**Contract.** As in the [two-cut example](https://github.com/20171806011/EM-FloatFormer/tree/0b5e17f61d044e33d808f2d617b9f9efe6bf33a0/research/causal-sufficiency-randomness-cuts), the record is $(i,x)$ with $i\in[r]$, $r\ge3$, $x\in\{0,1\}^d$, $d\ge1$. From the early label in $[K]$ the row must be announced exactly. There is no feedback of that announcement to the final reader. An independent challenge $u$ of known law $\mu$ arrives once. Early label and $u$ alone produce the late label in $[2]$. From this label alone, choose one exact physical port among $A_1,\ldots,A_r,B_0,B_1$; $A_i$ and $B_{x_u}$ reveal the fresh fair bit, all others give a common erasure. Writes between these cuts are unrestricted within the indicated widths. Risk is **worst record, average over challenge, bit and allowed coins**. This differs from taking the worst challenge and bit in the linked result.

Write $d_\mu(x,z)=\sum_u\mu_u {\bf1}_{x_u\ne z_u}$ and let $C_\mu(\rho)$ be the fewest binary centers with closed balls of radius $\rho$ covering the cube. For $0\le\delta\le1/2$ the exact minimum deterministic early width conditional on two late symbols is

$$K^*_{\mathrm{det}}(\delta;2)=r C_\mu(2\delta).$$

For $\delta<1/2$, if a column port is absent, some row port is absent too. The constant word demanding that column in that row misses surely. Thus both terminal commands are the two column ports. Each early label now predicts one binary word across the challenges; the mandatory row makes the row codebooks disjoint. This proves necessity. Store row and a covering center, then route its challenged bit, proving sufficiency. At $\delta=1/2$ the mandatory row alone is necessary and sufficient. For uniform challenges this is $r C_2(d,\lfloor 2d\delta\rfloor)$. With $K\ge r$, error is half the least weighted covering radius of $\lfloor K/r\rfloor$ binary centers. With $K<r$ the exact row is impossible.

**Widths are not interchangeable.** With one late label the deterministic minimum error is $1/2$ for $K\ge r$ by the missing-row-and-column argument. With three or more late labels and $r=3$, use the row address to get zero error already at $K=3$. Consequently for this three-row fixture the *free* peak optimum is always 3 (two bits); exponential cost concerns the slice $(K,2)$. With the other layer unlimited, one-cut minima are 3 early, and 2 late for $\delta<1/2$ or 1 late at $1/2$. All widths count labels; physical fixed-width storage rounds each $\log_2$ up separately.

**Private coins.** Fix a single pair $D_0,D_1$ of terminal distributions on ports, and put $H_{ic}(a)=D_a(A_i)+D_a(B_c)$, $a,c\in\{0,1\}$. A row-$i$ center is now a vector $z\in[0,1]^d$ of probabilities of writing late label 1. It covers $x$ iff, with $\tau=1-2\delta$,

$$\sum_u \mu_u[(1-z_u)H_{i,x_u}(0)+z_u H_{i,x_u}(1)]\ge\tau.$$

The exact width is the minimum over the **same pair** $D_0,D_1$ of the sum of the minimum numbers of such centers covering each row (infinite if impossible). Necessity: use the update probabilities as centers. A private randomized early write cannot improve this bound: for each old record choose a positive-probability label of conditional loss no larger than its average. The law of the future challenge has not changed. Sufficiency: encode a covering center, sample the label with its designated probability, then use the prescribed terminal row. This is a geometric test; at fixed $K$ maximize the jointly guaranteed $\tau$ and take $(1-\tau)/2$. For fixed terminal rows, feasibility of one center on a specified set of words is linear. Coupling the terminal rows to all centers is not a linear program. In particular one cannot keep binary centers after allowing fresh update coins.

| $r=d=3$, uniform $\mu$ | 0 | $1/12$ | $1/6$ | $1/4$ | $1/3$ | $1/2$ |
|---|---:|---:|---:|---:|---:|---:|
| deterministic $K$ | 24 | 24 | 6 | 6 | 6 | 3 |
| deterministic bits | 5 | 5 | 3 | 3 | 3 | 2 |
| fresh-private $K$ | 24 | 12 | 6 | 3 | 3 | 3 |
| fresh-private bits | 5 | 4 | 3 | 2 | 2 | 2 |

For integer radius 1, centers 000 and 111 cover the cube; radius 2 still cannot use a single center (its complement). With $\mu=(6,1,1)/8$ at $\delta=1/8$, matching the first bit suffices and is necessary, giving 6 labels versus 24 under uniform challenges.

Here is a converse allowing *all* terminal lotteries for the private row of the table. When $\tau>1/2$, for any row $i$ pick distinct other rows $j,k$. Constant words force $H_{j0}\ge\tau$ and $H_{k1}\ge\tau$ at some endpoints, necessarily different because the success sets are disjoint. At each endpoint one of $H_{i0},H_{i1}$ is at most $1-\tau$, so the sum is at most $2-\tau$, also after every mixture. For two words sharing a center, this gives
$$\tau d_\mu(x,x')\le2(1-\tau).$$
At $\tau=1$ a center is unique to one word for uniform challenges. At $\tau=5/6$, distance in bits is at most 1. A binary cluster of diameter 1 has size at most 2 (two distinct neighbors of a vertex have distance 2). Four centers per row suffice by storing two bits and guessing the last column uniformly.

At $\tau=2/3$, if $K<6$ some row $i$ has a single center. Averaging the label over $u$ then has to serve both constant words at $2/3$. The sum bound $4/3$ is tight, both endpoints are used (neither serves both), and each has components 1 and $1/3$ in opposite orders. Therefore each endpoint uses $A_i$ with probability $1/3$ and its respective column with probability $2/3$. Every other row must send exactly the right column for every positive-weight coordinate, needing eight labels per other row, a contradiction. The binary antipodal centers attain 6. For $\delta\ge1/4$, use the mandatory row and a uniformly random column. These private results are not evidence for a free *shared* random tape.


## 3. The right entropy test when a command can save several addresses

**Finite path contract.** Use public time and finite observable rows $r$ (for example stage and cell). At a row draw a fresh command $a$ from a common subprobability row $p_{ra}$; missing mass is a legal abort. A command may include the next charged cell. It is shared by *every* physical situation presenting that row. A complete success discloses the bit; intermediate readings and success signals have their stated conditional laws. There is no hidden branch controller, no retained choice except through the next visible row, and no free shared tape. A common finite menu can be padded by aborts. If legality depends on inaccessible histories, first fix a **joint** admissible support mask (all positive branches legal), apply the test inside it, and take the union over such masks. Simply zeroing the coefficients of *illegal* branches would wrongly turn hard constraints into penalized failures. Row restrictions other than a simplex need not satisfy the formula.

For each environment $i$, index disjoint successful paths by $u$. Pad the common list with zeros as needed. Let $k_{iu}\ge0$ be the product of the exogenous conditional probabilities, including any stochastic terminal acceptance, and $N_{ura}$ the number of visits taking command $a$ at row $r$ on that path. Duplicate path indices for different environments when their counts differ. The chain rule and fresh conditional randomization give

$$P_{iu}(p)=k_{iu}\prod_{r,a}p_{ra}^{N_{ura}},\qquad
h_i(p)=\sum_u P_{iu}(p).$$

The theorem is algebraic and only needs nonnegative coefficients; probability interpretations additionally require the generative contract above. A zero target can be omitted **without relaxing the original legality constraints**.

### Theorem C1 (soft successful paths)

For strictly positive targets $s_i$, there is a single $p$ with $h_i(p)\ge s_i$ simultaneously iff **there exists a family of path laws** $q_i$ supported on $k_{iu}>0$ **such that for every strictly positive prior** $w$,

$$
\sum_i w_i\log(1/s_i)\ \ge\
\sum_r m_r H(\alpha_{r\cdot}/m_r)-\sum_i w_i d_i,\qquad
d_i=\sum_{u:q_{iu}>0}q_{iu}\log(k_{iu}/q_{iu}),
$$

$$
n_{ira}=\sum_u q_{iu}N_{ura},\qquad
\alpha_{ra}=\sum_i w_i n_{ira},\quad m_r=\sum_a\alpha_{ra}.
$$

Natural logs, $0\log0=0$, unused rows contribute zero. The theorem is homogeneous in $w$; boundary priors follow by continuity of $x\log x$. For a scalar target the optimal worst hit is the exponential of the negative **minimum over $q$, then maximum over $w$** of the right side. If any environment has no successful path then that scalar is zero. Otherwise full positive row support gives positive hits and compactness gives attainment. The $q_i$ are proof witnesses, not private measurements supplied to the agent. They can depend on the environment, but one family must withstand **all** priors. The criterion uses path counts and a row-entropy functional, not enumeration of algorithms. Enumerating physical paths may itself be exponential.

**Proof.** For fixed $q$ let $f_i(p)=d_i+\sum_{r,a}n_{ira}\log p_{ra}$. Require positivity on active coordinates ($n_{ira}>0$ for some $i$), and count inactive terms as zero. With $h_i>0$,

$$f_i(p)=\log h_i(p)-D_{\mathrm{KL}}\!\left(q_i\Vert P_{i\cdot}(p)/h_i(p)\right).$$

This follows by expansion; a positive $q$ at a zero path probability costs infinity, not zero. Conversely choosing $q_{iu}=P_{iu}(p)/h_i(p)$ makes the deficit zero and gives active positivity. This is the familiar [variational log-sum identity](https://cse.buffalo.edu/faculty/mbeal/papers/beal03.pdf); the remaining step is simultaneous feasibility with common row parameters.

For fixed $q$, the downward image $\{z:\exists p,\ z_i\le f_i(p)\}$ is convex by concavity of log and bounded above by $d$. The weighted support for $w>0$ is attained by the row law $p^w_{ra}=\alpha_{ra}/m_r$ on used rows, and zero on unused rows. Indeed the gap on each row is a nonnegative relative entropy, also for subprobabilities by adding abort mass. Every active coordinate receives positive mass. Thus the test says exactly that $\log s$ lies below all strictly positive support planes. A separating functional for a point outside the closure of a downward convex set has nonnegative coefficients. Adding a sufficiently small positive constant to every coefficient preserves strict separation since the set has a common upper bound. Hence the test places $\log s$ in the closure. Every vector in that closure is feasible for actual log hits: the set $\{z:\exists p,\ \exp z_i\le h_i(p)\}$ is closed by continuity of the hit polynomials and compactness of the policy product. This proves sufficiency, including zero-probability boundaries. Necessity follows from the posterior witness and the row support calculation. No minimax exchange is used.

**Extraction.** For a certified $q$, solve the joint convex feasibility problem $f_i(p)\ge\log s_i$ with the simplex constraints. It attains a feasible solution: along a sequence approximating the target from below, any active log coordinate is bounded below because every other log contribution is nonpositive and $d_i$ is finite. Pass to a compact subsequence. The resulting row table alone implements the policy; $p^w$ for an arbitrary single prior need not work. The outer $q$ search is not asserted convex. With rational finite primitives exact hit feasibility can also be checked as a finite real polynomial system, without evaluating logarithms.

**Interpretation.** When paths are deterministic conditional on the address and commands, all successful lengths are $T$, $k=1$ on successes and the command sequence determines the path given $I$, draw $I\sim w$, then a path from $q_I$. Write $C_t,A_t$ for the visible cell and chosen command. With rows $(t,C_t)$, the cost becomes

$$
\sum_t H(A_t\mid C_t)-H(A_{1:T}\mid I)
=\sum_t I(A_t; I,A_{<t}\mid C_t).
$$

The conditional cell is a deterministic function of $I,A_{<t}$ here. Omitting the path entropy rebate overprices multiple successful routes. In the older [singleton audit](https://github.com/20171806011/EM-FloatFormer/tree/aeb99117b5a3ae64fb84aed53f9a7dd5c67da7c1/research/causal-sufficiency-address-audit), a correct request at a live cell saves only its proposed address. At a fixed proposed address put all its probability mass on a legal successor best for that address. This does not hurt any other address, which would fail on the command anyway. Backward pruning therefore gives one path per address, and the command uniquely identifies it given the cell. The old $\sum_t H(I\mid C_t)$ is recovered **after** pruning under those assumptions, not for arbitrary multi-survivor menus.

### Smallest obstructions and a closed subclass

One stage, one cell, two addresses, one command saving both: actual hit 1, naive address entropy predicts $1/2$. This is the smallest literal failure with all addresses serviceable. Even adapting the formula to choose **one successful command per address** fails without a universal command:

* Three addresses, commands saving respectively $\{1,2\},\{1,3\},\{2,3\}$. Uniform fresh choice gives $2/3$ and no policy can do better since the hits sum to at most 2. Each single-command assignment uses at least two commands, so its best minimum assigned-path probability is at most $1/2$, attained using two commands. The naive address-only formula gives $1/3$.
* This is minimal by both addresses and commands among one-stage, one-cell, fully covered examples without a universal command. For two addresses every useful proper set is a singleton. With two commands and no universal one, each has a forced exclusive address, so the best minimum is $1/2$ and one-path routing attains it. A single fully covering command would be universal.

More generally, for one row with success sets $S_a$ covering all addresses let $\tau^*$ minimize $\sum_a z_a$ over $z\ge0$ with $\sum_{a:i\in S_a}z_a\ge1$ for all $i$, and let $\tau$ be the integral set-cover number. Scaling a policy by the reciprocal of its minimum hit, and normalizing a fractional cover in reverse, gives optimum $1/\tau^*$. A one-command assignment attains $1/\tau$ by equal allocation on a minimum cover; it is exact iff $\tau=\tau^*$. With $T$ repeated identical tests, no state, only bare continuation on success, independent fresh draws and no surviving information other than the stage, the true guarantee is $(1/\tau^*)^T$. For each $i$ the geometric mean of its stage hits is bounded by its hit under the averaged action law. Repeating one optimal law attains the bound. This last statement does not assume an identical optimal **integral** assignment across stages.

## 4. Locked versus rewritable state, and why whole-policy mixing fails

These are checks against the pinned singleton audit, not new benchmarks. Three addresses; initially blank; four checks; each live action selects exactly one address and a permitted next bit. All live successes give only continue until the final target; failures are absorbing. Public clock, no other state. By pruning use one route per address. With the bit locked after check one, let the two successor group sizes be $n_0,n_1$. Conditional on group $c$, the minimum first-stage probability mass needed for hit $s$ is at least $s n_c^4$: the product across its $n_c$ addresses is bounded by $(P_c/n_c)^{n_c}n_c^{-3n_c}$ by arithmetic-geometric mean, where $P_c$ is first-stage group mass. Ignore empty groups. Equality follows by uniform allocation inside groups with first-stage mass proportional to $n_c^4$. Thus $s^*=1/(1^4+2^4)=1/17$.

If rewritable, the product over addresses of first-stage hits is at most $1/27$; each later stage contributes at most $1/4$ by the best split $1+2$. So $s^*\le1/12$. Rotate which address is singleton in each of the last three stages; use uniform within-cell draws and route the hit address to the designated next cell. Every address sees factors $1/3,1,1/2,1/2$ in some order after the initial check is fixed, attaining equality. Error improves by $(1/12-1/17)/2=5/408$ at one bit and the same number of checks.

With two addresses, two checks and one cell (zero bits), independent fresh probabilities $p,q$ give hits $pq,(1-p)(1-q)$, whose product is at most $1/16$. Uniform independent draws attain $1/4$ worst hit. A common remembered random bit choosing 00 or 11 gives $1/2$, optimal because those paths are disjoint under one tape. Choosing a separate candidate policy for each address would give 1. Thus neither a convex hull of complete programs nor entrywise minimization describes the private-coin controller. These are different interfaces, not rounding errors.


## 5. How one extra read acts on the full region

**Contract.** Unknown address $i\in[k]$ was visible at loading to a full-history rule. The candidate starts blank, not with an arbitrary encoding of $i$. First $j\ge0$ blind singleton checks have one locked cell, publicly known stage and no retained request. Each correct check reports bare continue, every miss is an absorbing rejection, not an informative retry. At the cut one optional *additional* read selects experiment $e$ and obtains $y$ with fixed conditional kernel $K_i^e(y)$, independent of prior draws given $i,e$. The selected $e$ is visible to the same-phase writer, who may choose a permitted label $c$ among $m$ latch states. After this one write the latch is locked. Only its label and stage are visible during $L\ge1$ more singleton checks. No observation of $i$, past requests, $e$, $y$ or random seed carries over unless encoded in that label. Only complete success discloses the independent fair target. The comparison without a read retains the same one-time write permission and may write an independently sampled label. Prefix and suffix widths are 1 and $m$, i.e. 0 and $\lceil\log_2 m\rceil$ bits. The tagged-read result assumes one-phase random choice of $e$ and response-dependent writing are both implementable, with transient knowledge of $e$ charged to that phase.

With time-varying fresh prefix guesses, their arithmetic average $p$ dominates the geometric mean separately for every $i$. Likewise average the suffix guesses separately for each label $c$ to obtain a common dictionary $q_{ci}$ of subprobability rows over addresses. Repeating these laws attains $p_i^j$ and $q_{ci}^L$ respectively, with $p_i^0=1$ even at zero. Thus no *downward* reliability vector is lost. At fixed $q$ define $B_q$ as the set of vectors

$$b_i=\sum_{e,y,c}\pi_e K_i^e(y) W(c\mid e,y)q_{ci}^L.$$

Each $(e,y)$ has a nonempty fixed menu; $\pi$ and $W$ range over legal distributions. This is a compact convex image of joint one-phase weights $\pi_e W(c\mid e,y)$ with sums over $c$ equal to $\pi_e$ for every $y$. Its support is

$$G_q(\lambda)=\max_e \sum_y \max_{c\ \mathrm{allowed}(e,y)}
                  \sum_i \lambda_i K_i^e(y)q_{ci}^L.$$

The maxima choose extreme points for support evaluation. They are **not** instructions to observe the test prior or change experiment for the actual hidden address.

### Theorem C2 (power-support transform)

For any nonempty compact convex $B\subseteq[0,1]^k$, define $G_B(\lambda)=\max_{b\in B}\sum_i\lambda_i b_i$. For $s_i\ge0$,

$$
\exists p\ge0,\ \sum_i p_i\le1,\ \exists b\in B,\quad
s_i\le p_i^j b_i\ \forall i
\quad\Longleftrightarrow\quad
\forall\lambda\ge0,\quad
\left[\sum_i(\lambda_i s_i)^{1/(j+1)}\right]^{j+1}\le G_B(\lambda).
$$

The actual latch model requires **one $q$ before every test $\lambda$**, then this equivalence for $B=B_q$. The set is a union over dictionaries, not their convex hull. A reported worst error at fixed widths is $(1-\max_q S_q)/2$, where
$$S_q=\min_{\lambda\ge0,\ \sum_i\lambda_i=1}
 \frac{G_q(\lambda)}{(\sum_i\lambda_i^{1/(j+1)})^{j+1}}.$$
The smallest feasible label count is the first $m$ permitting the required target at its own menu; a physical bit count rounds up as above.

**Proof.** Put $x_i=s_i^{1/(j+1)}$, $w_i=\lambda_i^{1/(j+1)}$. For $p_i,b_i,x_i\ge0$ the coordinate constraint is equivalent to the linear faces, for all $c,d\ge0$,

$$(j+1)c^j d x_i\le j c^{j+1}p_i+d^{j+1} b_i.$$

For positive $p_i$, apply the elementary tangent inequality $(j+1)u^j v\le j u^{j+1}+v^{j+1}$ at $u=c p_i,v=d x_i$, divide by $p_i^j$, and use the constraint. Conversely take $c=x_i,d=p_i$. If $j>0,p_i=0$, sending $c$ to infinity with $d=1$ forces $x_i=0$; for $j=0$ the test is simply $x_i\le b_i$. Allow arbitrary real $x$ on the face side to get a downward closed convex set, bounded above by 1. It is closed by compactness of $p,b$ and the closed face inequalities.

Write $t=\sum_i w_i x_i$. Summing faces with $c=t,d=w_i$ gives $t^{j+1}\le\sum_i w_i^{j+1} b_i$. Conversely if $H=\sum_i w_i^{j+1} b_i\ge t^{j+1}>0$, set
$$p_i=w_i^{j+1}b_i/H,\qquad z_i=t w_i^j b_i/H.$$
Then $\sum p_i=1$, $\sum w_i z_i=t$ and $z_i^{j+1}\le p_i^j b_i$. At $t=0$ use the zero vector. Thus all strictly positive support tests pass, so the separation argument of Section 3 places $x$ in the closed face region. Nonnegative weights follow by continuity. The argument also proves that the support in $x$ coordinates in direction $w\ge0$ is exactly $G_B(w^{j+1})^{1/(j+1)}$, by taking $t=H^{1/(j+1)}$.

**Extraction.** With one fixed certified $q$, solve the convex face constraints for $p$ and the one-phase joint weights. Recover $W$ by normalizing any positive $\pi_e$, filling zero rows legally. Repeat prefix $p$, run that read/write kernel and repeat the chosen row $q_c$. Equivalently use the coordinate polynomial constraints in nonnegative variables, with the same common $q$. No minimizing prior is shown to the controller.

**Do not convexify the wrong interface.** If only a single fixed experiment is allowed, first choose $e$, then test every $\lambda$ for that experiment. If only the untagged report $y$ is seen by the writer, choose **one** $\pi$ before every test and use $\bar K_i(y)=\sum_e\pi_e K_i^e(y)$ with the common $y$-only writer (assuming identical write menus). A forced experiment, an untagged lottery, and a labelled lottery are generally different. The post-read convexity in C2 is conditional on a fixed continuation dictionary, not a statement about arbitrary private-coin controllers.

### Full writable dictionary: calibration of an extra read

If $m\ge k$ and every label is writable, fix one pure label per address. This dominates any other dictionary: $\sum_i q_{ci}^L\le1$ so the writer can instead randomize over pure labels with those probabilities and fill leftover mass arbitrarily. From now on
$$G(\lambda)=\max_e \sum_y\max_i \lambda_i K_i^e(y).$$
No read has $G_0(\lambda)=\max_i\lambda_i$ and region $\sum_i s_i^{1/(j+1)}\le1$, by the all-ones test and monotonicity. Under the same blind depth, the least factor $a$ such that every measured reliability vector lies in $a$ times the blank region is
$$a=G(\mathbf 1)=\max_e\sum_y\max_i K_i^e(y).$$
Indeed the all-ones plane bounds it; a maximizing writer gives $b$ of total $a$, and $p_i=b_i/a$ attains the bound at $s_i=p_i^j b_i$. This is larger than 1 exactly when some experiment has two different address rows: any distinct pair of probability rows has coordinatewise maximum of sum greater than 1. More generally the inclusion factor from region 1 into region 0 for full dictionaries is $\sup_{\lambda\ge0,\lambda\ne0}G_1(\lambda)/G_0(\lambda)$ by the exact transformed supports. This concerns multiplicative scaling of *hit vectors*, not an identical improvement on all addresses. The unit-weight quantity for one experiment is the exponential of [maximal leakage](https://arxiv.org/abs/1807.07878) on full input support, not a newly named scalar; it alone does not determine the region.

For a deterministic report partition into nonempty blocks $A$, apply the following block argument. Within a block the post-read available hit mass is at most one. If the prefix mass in it is $P_A$, the power inequality on that block gives $|A|^{j+1}s\le P_A^j$ (equivalently, for $j>0$, minimize $\sum_{i\in A}s/p_i^j$ at uniform $p$). Thus for general $j>0$ the precise expression is
$$S^*=\left(\sum_A |A|^{1+1/j}\right)^{-j},$$
attained by $P_A\propto |A|^{1+1/j}$ and uniform guessing within each block at both sides. For $j=0$ it is $1/\max_A |A|$. At $j=1$ it simplifies to the reciprocal sum of squared sizes.

**Examples, $j=1$, any $L\ge1$, full dictionary.**

* Three addresses. Two binary sensors isolate address 1 or address 2. No read gives $1/9$. A fixed sensor gives $1/(1^2+2^2)=1/5$. Mix sensors equally and retain their identity *inside* the read phase. Decode a positive report as its isolated address. After a negative report choose address 3 with probability $2/3$, otherwise the remaining nonisolated address. Then $b=(2/3,2/3,2/3)$ and uniform $p$ gives $2/9$, optimal by the all-ones plane. Without the tag, $b_i$ is at most the larger of the two report-conditioned guess probabilities for address $i$. Assigning addresses to their larger row gives two blocks (one possibly empty), with available mass at most one per block. Their squared sizes sum to at least 5, so even an untagged lottery cannot exceed $1/5$.
* Four addresses. Two individual deterministic sensors, block sizes $1+3$ or $2+2$, both have unit-weight support 2, yet their best common hits are $1/10$ and $1/8$. A single scalar read value cannot rank all constrained performance.

## 6. Replay and coverage

Lean 4.36.0, Linux x86-64, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [mathlib4 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Use the compiled mathlib checkout's `lake env` with its absolute dependency paths; set `PKG` to a **fresh copy** of this directory. The script writes disposable local object files. CPU checks used Python 3.12.16, standard library only.

```bash
# From a prepared, pinned mathlib checkout:
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$PKG"
sha256sum -c SHA256SUMS
bash verify.sh > LEAN.replay.txt
cmp LEAN.txt LEAN.replay.txt
python3 -B replay.py > EXACT.replay.json
cmp EXACT.json EXACT.replay.json
```

`LEAN.txt` records all 37 axiom queries and four `leanchecker` invocations. `verify.sh` uses `--trust=0` and warnings-as-errors. The only listed axioms are `propext`, `Classical.choice` and `Quot.sound`. Identifiers in order:

* `RowDual.lean` (11): `positive_support` (strict-positive separation), `score_upper`, `mixed_pos`, `convex_scores` (downward convex image), `prop_fits`, `weighted_sum`, `cross_term`, `row_opt` (normalized visit optimum), `dual_upper`, `dual_lower` (support directions), `policy_compact`.
* `SoftPaths.lean` (10): `visits_nn`, `path_nn`, `coord_pos`, `active_path`, `log_path`, `score_identity`, `gibbs`, `posterior_witness`, `hit_closed`, `soft_region` (both directions for finite nonnegative path polynomials, positive targets and strictly positive weights).
* `Cuts.lean` (8): `both_columns`, `column_table`, `row_code`, `lower`, `upper`, `exact_width` (weighted deterministic miss-radius law below 1 with a minimum code as input), `miss_pair` (mixed endpoint inequality), `mean_selection` (private write selection).
* `ChargedRead.lean` (8): `tangent`, `faces_iff`, `region_convex`, `sublaw_compact`, `region_closed`, `faces_upper`, `faces_lower`, `read_region` (both directions for abstract compact convex post-read sets using integer powers, positive weights, including $j=0$ and zero target coordinates).

**Written bridges, not end-to-end Lean:** the game compilation and legality tests, risk references and rounding, fair-bit normalization, endpoint $\delta=1/2$, complete private fractional-cover reduction and small private optima beyond the two lemmas, entropy notation, boundary-prior continuity, conditional-information interpretation, all graph and sensor specializations including pruning, AM–GM, leakage and examples. These claims are supported by the arguments above, not by calling every proof kernel-checked.

`replay.py` independently uses exact integer/rational arithmetic. It tests 575 dictionary/radius cases including zero challenge weights, explicit private center constructions and the diameter-1 cluster bound, all 512 binary cell diagrams and their eight locked subcases, all 115 covering simple set families on one to three vertices (primal and prior witnesses agree), 8,988 positive-hit path posteriors versus forward evaluation, and 4,320 fixed-dictionary support comparisons with deterministic and noisy binary kernels, including short dictionaries, $j=0,\ldots,3$, and $L=1,2$. Exact witness comparisons use rational ratios rather than rounded roots. These are finite falsification checks, not a numerical proof of universal optima.

