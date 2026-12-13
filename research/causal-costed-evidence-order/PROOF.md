# Two admissible witnesses, one immutable answer

## 1. Interface and audit

An old recorder saw one fair bit $C$. It can discard it or retain it exactly. The target is $Y=C\oplus H$, with $H$ independent of $C$ and $\Pr(H=1)=q$. Thus $H$ is the old error, not a new environmental truth. It is never shown. The loss is zero for a correct answer, one for an incorrect answer and $r$ for declining to answer, where $0<q\le r<1/2$. Keeping the old bit is an optimal no-read answer when available. Without it, declining is optimal.

Two labelled, passive instruments A and B are available. Their distinct underlying capture opportunities and eligibility tests are fixed before the run. For each $i$, an authenticated pass $E_i=1$ means that the capture is genuinely later than the old record, linked to this instance and available before the answer is due. The instrument returns its signed bit $S_i$ only on pass; otherwise it returns a single erasure. The eligibility test itself is assumed correct, not inferred from payloads. Marginally $E_i$ is independent of $(C,Y)$ and has known pass probability $e_i$. Passes, errors and erasures of different instruments can be dependent. A pass does **not** assert independence from old noise.

An attempted read costs $c$ whether or not it passes. Neither eligibility nor agreement is displayed before purchase. The task ends after at most two attempts, each instrument at most once. If ordered composition is allowed, both schedules meet the same deadline and produce the same potential reports, merely revealed in the requested order. For example, the two fresh captures can be buffered by their respective instruments before either read. A second attempt may be conditioned on the first response. No access to unbought signals. If no common potential table is physically warranted, the order comparison is a different game.

The controller may keep its legitimate within-task transcript. Private randomized choices are independent of the physical draw. No hidden register, action, seed, price or address carries $C$ past deletion. The one-bit charge is only for old information across that cut. We do not price local arithmetic, program tables, randomness or time within the two-attempt window.

**Given evidence.** Independently adjudicated calibration provides the exact paired tables of one candidate and the outcome conditional on each old sign. Specifically, on pass, $p_i=\Pr(S_i\ne Y\mid E_i=1,C)$ and $j_i=\Pr(H=1,S_i\ne Y\mid E_i=1,C)$ are the same for both signs. Take $0\le j_i\le p_i\le q$. When the old sign is known, number a response 0 for erasure, 1 for agreement and 2 for disagreement. For one candidate, let $n$ be total branch mass and $h$ the portion with $H=1$. Then

| Receipt | $n$ | $h$ |
|---|---:|---:|
| 0 | $1-e$ | $(1-e)q$ |
| 1 | $e(1-p-q+2j)$ | $ej$ |
| 2 | $e(p+q-2j)$ | $e(q-j)$ |

These are population quantities or exact declared tables, not confidence bounds. With these symmetries, $j$ can also be recovered from $p,q$ and the valid old/new disagreement frequency. We do not assert that individual audit records or any particular instrumentation are necessary. Reliable matching to truth and the invariance of the deployment law are premises.

**Ambiguity.** Write $n,h$ for A's margins and $m,g$ for B's. For each orientation $C$ separately, nature chooses any real arrays $N_{ij},Z_{ij}$ with $0\le Z\le N$ whose row sums are $n,h$ and column sums are $m,g$. $N$ gives joint response mass, $Z$ its old-error mass. These conditions suffice: in cell $ij$ put masses $Z_{ij}$ and $N_{ij}-Z_{ij}$ on the two possible old error states. The paired audits pin the individual experiments including truth; they do not specify a joint experiment conditional on truth. This is stronger than knowing eligibility rates or separate forecast calibration.

Nature knows the controller but fixes its two tables before any private decision coin. The value is the worst expected loss minimized over these controllers. With retained $C$, the same result holds for each orientation; lower strategies need no orientation-specific model information, and a matching adverse law can repeat the conditional table at both orientations. Without $C$, nature still satisfies the two sets of original audit constraints, but the controller sees only the signs of eligible purchased reports.

## 2. One attempt and restricted minimality

At branch masses $(n,h)$ the best gross gain over always keeping $C$ is

$$
G_r(n,h)=\max(0,h-rn,2h-n)
=(h-rn)_++(h-(1-r)n)_+.
\tag{1}
$$

The alternatives are keep, decline and flip. Formula (1) includes mass zero. Erasure and agreement have $h\le qn\le rn$. For agreement the first inequality follows from $q(1-p-q+2j)-j=(1-2q)(q-j)+q(q-p)\ge0$. On disagreement, flip gives nonnegative gross gain $e(q-p)$. Thus the optimal gross value is

$$
V(e,p,j)=e\max\{q-p,\ (1-r)q-rp-(1-2r)j\}.
\tag{2}
$$

Attempt iff $V>c$ for a strictly profitable result. For competing single reads take the largest positive net value. Unknown cross-instrument dependence is irrelevant for this decision. If the only further uncertainty is an interval in $j$, with the largest endpoint feasible, (2) at that endpoint remains exact for the one-source minimax problem. The optimal choice there either flips on disagreement (constant gain) or declines there (gain decreasing in $j$); its guarantee is attained at that endpoint. For multiple intervals, using all upper endpoints at once requires their simultaneous feasibility.

Use the following fixed panel. Each row lists counts in units of $1/240$, for either old sign:

| Instrument | $n_0,n_1,n_2$ | $h_0,h_1,h_2$ | $(e,p,j)$ |
|---|---|---|---|
| A | 48,168,24 | 12,30,18 | $(4/5,3/16,5/32)$ |
| B | 80,95,65 | 20,5,35 | $(2/3,7/32,1/32)$ |

Here $q=1/4,r=1/3$. Every state has positive mass on every single receipt. The old-error probability on a challenge is $3/4$ for A and $7/13$ for B. A's challenge warrants flipping, B's warrants declining. Values are $1/20$ and $1/18$, respectively. Thus for every equal price $0\le c<1/18$ the optional B-only value strictly exceeds that of A alone, despite A being strictly more likely to pass and less noisy on pass. **A even Blackwell-dominates B before retention**: with no old information, keep a passing A with probability $5/6$ and flip the retained sign independently with probability $1/20$. This simulates B given $Y$; it fails to preserve the audited relationship to $C$.

**What is minimal here.** Require, as above, a symmetric signed binary channel with $0<e<1$, uninformative erasure, no more valid error than the cache, and equal prices. Two candidates are necessary for a strict ordering. Each needs two payload possibilities and a distinct erasure for this nondegenerate interface. A constant target cannot give this phenomenon. With no old information the thinning simulation forbids this reversal whenever $e_A\ge e_B,p_A\le p_B$. One retained bit suffices. With just the two hard reports, (2) reduces to $e(q-p)$, again forbidding reversal; adding a single abstention action suffices. This is minimality under these restrictions, not over arbitrary labelled signals, informative failures or asymmetric loss matrices. After comparing a purchased sign with $C$, just the binary flag “valid disagreement” suffices for the constructive policies below. This flag is computed **after** payment.

## 3. A tight, linear-size certificate for both orders

This section only requires a binary old error, fixed compatible paired margins, arbitrary finite receipt alphabets, $0<r<1/2$, and no restriction on dependence beyond those margins. Neither symmetry nor the specific example is needed. Prices $c_A,c_B$ may differ. Against a **known** coupling, the optimized gain for first trying A is

$$
U_A=-c_A+\sum_i \max\left\{G_r(n_i,h_i),\
\sum_j G_r(N_{ij},Z_{ij})-c_B n_i\right\}.
\tag{3}
$$

Use the transposed formula for $U_B$. This does not grant knowledge of the coupling to the real controller. The controller has finitely many pure plans, and nature's bounded transportation polytope is the convex hull of finitely many vertices. The expected score of each plan is affine in the coupling. Finite minimax therefore gives the private-order value $\min_{N,Z}\max(0,U_A,U_B)$ with $q\le r$; for only one permitted order drop the other term. A distribution on complete plans is implementable with private coins and the stated recall. If an adversary may wait to see the order before choosing a coupling, take the **larger of the two separate** minimax values instead.

**Four-knot certificate.** Let $k=(0,r,1-r,1)$, $d=(0,0,1-2r,1)$. Replace joint tables by nonnegative four-entry rows $R_i,T_j$ satisfying

$$
R_i\cdot\mathbf1=n_i,\quad R_i\cdot k=h_i,\quad
T_j\cdot\mathbf1=m_j,\quad T_j\cdot k=g_j,\qquad
\sum_i R_i=\sum_j T_j.
\tag{4}
$$

Replace the post-both sum in (3) by $R_i\cdot d$ and the analogous column sum by $T_j\cdot d$. **Any simultaneous upper bounds on both (3)'s are feasible in the original problem iff they are feasible in (4).** This is a linear program after putting a variable above each maximum. For fixed margins its unknowns and inequalities are linear in the *sum*, not product, of alphabet sizes. Extra linear constraints on the individual paired margins can be included. Constraints on individual joint cells, independence assumptions or noncomposable orders generally cannot.

*Proof.* Given a physical cell of mass $N>0$, split posterior $Z/N$ between adjacent entries of $k$, preserving its mean. Since (1) is affine between these knots, the corresponding weighted gain is exactly preserved. A zero cell contributes nothing. Sum the four weights over rows and columns. Conversely for each knot $\ell$ with common mass $M_\ell>0$, allocate $R_{i\ell}T_{j\ell}/M_\ell$ to cell $ij$; zero common mass contributes zero. Give it old-error probability $k_\ell$. This constructs one physical coupling with both audits. Hiding the generating knot from the controller can only decrease the optimized gain, by convexity of (1). In particular it cannot make either order exceed the cap. This proves equivalence, not that every auxiliary table must be realized with equal cellwise values. See `paid_equiv` in [Assembly.lean](Assembly.lean).

A useful special case: when the order must start from A, only the two numbers $\sum_j(g_j-rm_j)_+$ and $\sum_j(g_j-(1-r)m_j)_+$ of the B experiment are needed beyond its price, mass and prior. For each candidate A-side knot distribution, demand that its two corresponding hinge moments dominate those of B. This is necessary by Jensen. For sufficiency, the A knot distribution's call function $t\mapsto E[(P-t)_+]$ is linear between successive knots, and the B posterior call is convex; the two inequalities plus the common endpoints imply dominance at every threshold. The finite binary Blackwell/convex-order criterion then supplies a garbling to B, giving the $T_j$ of (4). Equivalently use the elementary finite separation proof in [ORDER.md](ORDER.md). This compression need not keep the B-first cost, which depends on the individual B rows.

## 4. A solved family with a strict value for randomized order

Use equal prices $c$ and the following posterior pattern. A has one hit of mass $a$ with posterior $\alpha>1-r$. B has one hit of mass $b$ with posterior $\beta\in(r,1-r)$. All nonhits have posterior at most $r$; write $\ell_A,\ell_B$ for the respective *smallest* nonhit posteriors of positive mass. These nonhits may be separately labelled and need not be merged by arbitrary competing strategies. Set

$$
L_A=a(\alpha-r),\quad E=a(\alpha-1+r),\quad L_B=b(\beta-r),
\quad \delta=L_B-L_A,\quad J=L_B+E .
$$

Thus on their own A earns $A_*=L_A+E$ and B earns $B_*=L_B$. Assume $a,b>0,\ a+b<1,\ \delta>E>0$. Put

$$
s_A=2-(1-r)a,\quad s_B=1+b+r(1-b),\quad
s_M=1+b+r(1-a-b),
$$

$$
c_A^*=\frac{\delta}{s_A-1},\quad c_B^*=\frac{E}{s_B-1},\quad
c_M^*=\frac{E}{s_M-1}.
$$

The following **sufficient slack conditions** keep all constructed posterior splittings feasible:

$$
\begin{aligned}
c_A^*&\le1-\alpha,& c_B^*&\le\ell_B,\\
\delta+(1-r)(1-b)c_B^*&\le(1-a)\ell_A(1-2r)/(1-r),&
E+(1-r)a c_A^*&\le rL_B/(1-r).
\end{aligned}
\tag{5}
$$

**Claim.** At every $c\ge0$, conditional on the same paired audits and arbitrary dependence, the optimal guaranteed gains are

| Menu | Net gain |
|---|---|
| A first, or decline to buy | $\max(0,A_*-c,J-s_Ac)$ |
| B first, or decline to buy | $\max(0,B_*-c,J-s_Bc)$ |
| Either order privately, or decline to buy | $\max(0,B_*-c,J-s_Mc)$ |

When $0<c<\min(c_M^*,B_*)$ the last row strictly exceeds both fixed-order values: $s_M<s_B$ and $s_M<s_A$ (the latter difference is $(1-r)(1-a-b)+ra$), and $B_*>A_*$. The extra bound $c<B_*$ is only a convenient sufficient positivity condition.

### Lower bounds: use different thresholds on the two readings

Consider the target additive gain per realized old error $H$:
$$
\mathbf1_{\rm A\,hit}(H-1+r)+\mathbf1_{\rm B\,hit}(H-r).
\tag{6}
$$
Its expectation is exactly $J$ under every coupling. On neither hit keep; on B-only decline; on both flip. These three actions earn exactly (6). On A-only, flip with total probability $\theta$ and otherwise keep. Its gain $\theta(2H-1)$ is at least $H-1+r$ for **both** $H=0,1$ precisely when $r\le\theta\le1-r$.

Implement this rule without always buying both:

* A first. If A misses, always buy B. If A hits, flip immediately with probability $s$, otherwise buy B, flipping if it hits and keeping if it misses.
* B first. If B hits, always buy A. Otherwise keep immediately except with probability $t$, when one buys A and flips only on an A hit.

With first-order probability $u$ for A, the only problematic pattern A-only has $\theta=us+(1-u)t$. The expected attempt count is $1+u(1-sa)+(1-u)(b+t(1-b))$. Taking $(u,s,t)=(1,1-r,0),(0,0,r),(r,1,0)$ gives the three slopes and guarantees $J-s_{\bullet}c$. For the mixed plan, no additional stopping coins are used. These policies never test an unpaid branch. Add the legal no-read and one-read alternatives to get all three lower bounds. Committing to always buy both instead gives $J-2c$ before the option to decline, since at zero price the matching upper bound below is $J$.

### Upper bounds: a common adversarial coupling rather than branchwise worst cases

Start every row at its own adjacent-knot split. The total low- and high-hinge moments are initially $(L_A,E)$ for A and $(L_B,0)$ for B. The following displacements on $(0,r,1-r,1)$ preserve total mass and the first moment. Every line increases gross gain by its amount. The pair in the last column gives how the amount is divided between the low and high hinge.

| Row type and amount | Weight displacement per unit amount | Hinge split |
|---|---|---|
| A nonhit, $x_i$ | $(1/r,-(1-r)/(r(1-2r)),1/(1-2r),0)$ | $(1,0)$ |
| A hit, $y$ | $(1,0,-1/r,(1-r)/r)$ | $(r,1-r)$ |
| B nonhit, $v_j$ | $((1-r)/r,-1/r,0,1)$ | $(1-r,r)$ |
| B hit, $t$ | $(0,1/(1-2r),-(1-r)/(r(1-2r)),1/r)$ | $(0,1)$ |

Distribute totals $x$ and $v$ over the respective nonhits in proportion to each row's original mass. Equality of total mass, first moment and both hinge moments determines all four knot weights, by successive differences of the call function. Hence (4) holds precisely when

$$
x=\delta+(1-r)v-ry,\qquad t=E+(1-r)y-rv .
\tag{7}
$$

With these choices the compressed upper bounds on the two compulsory-first scores are

$$
\begin{aligned}
U_A&\le A_*-c+[x-(1-a)c]_++[y-ac]_+,\\
U_B&\le B_*-c+[v-(1-b)c]_++[t-bc]_+ .
\end{aligned}
\tag{8}
$$

The positive parts charge the second purchase only on rows where continuing could pay. Choose the free totals as follows:

| Menu to bound | $y$ | $v$ |
|---|---:|---:|
| A first | $a\min(c,c_A^*)$ | 0 |
| B first | 0 | $(1-b)\min(c,c_B^*)$ |
| Private order | 0 | $(1-a-b)\min(c,c_M^*)$ |

Nonnegativity of $x,t$ follows from the definitions of the cutoffs; when subtracting $ry$ or $rv$, the relevant prior amount suffices even at the cutoff. For feasibility one needs $y\le a(1-\alpha)$, $v\le(1-b)\ell_B$, $x\le(1-a)\ell_A(1-2r)/(1-r)$ and $t\le rL_B/(1-r)$, by the initial weights at the four debited knot positions. All follow from (5), since $(1-a-b)c_M^*\le(1-b)c_B^*$ by monotonicity of $s/(b+rs)$.

For A first, (8) equals $\max(A_*-c,J-s_Ac)$: the hit increment is covered by its fee, while the nonhit increment covers exactly the remaining deficit until $c_A^*$. The B-first formula follows by interchanging these roles. For the mixed row, take first $c\le c_M^*$. Then
$$
t-bc=E-(s_M-1)c,\qquad
x-(1-a)c=\delta-(s_M-1)c .
$$
The first is nonnegative and the second is larger. Thus the **same** coupling caps both orders by $J-s_Mc$. Beyond $c_M^*$ freeze the coupling at that cutoff. Both compulsory-first upper bounds drop at least as fast as $-c$, so each is at most $B_*-c$. This proves the claim without needing the controller to know nature's coupling. Taking independent worst cases after seeing which order was sampled would erase this effect.

### Instantiation and interpretation

For the audited example,
$$
a=1/10,\ b=13/48,\ \alpha=3/4,\ \beta=7/13,\ 
\ell_A=5/28,\ \ell_B=1/19,\quad
L_A=1/24,\ E=1/120,\ L_B=1/18,\ \delta=1/72.
$$
The four inequalities (5) hold strictly. For example the two transfer bounds on the second line reduce to $1/72+(2/3)(35/48)(3/185)<9/112$ and $1/120+(2/3)(1/10)(5/336)<1/36$. Thus

$$
J=23/360,\quad(s_A,s_B,s_M)=(29/15,109/72,533/360),
\quad(c_A^*,c_B^*,c_M^*)=(5/336,3/185,3/173).
$$

At every $3/185\le c<3/173$, neither fixed order benefits strictly from a second read, while a private order does. At $c=1/60$, fixed A-first and B-first net gains are $1/30$ and $7/180$; always buying both gives $11/360$; the optimal private-order gain is $847/21600$. The advantage over the best fixed order is $7/21600$. This is not a free accuracy change or a comparison at equal average attempts. The cap of two is common; the actual attempts are separately priced. Silently demanding independence of A and B given truth would remove allowed adverse laws.

## 5. Deleting the old sign: same latent law, new observation interface

Now erase $C$ before the first action. A paid report still gives an absolute sign on pass, but agreement with $C$ is no longer observable. If a single attempt is allowed, follow A on pass and decline otherwise. This yields terminal risk $13/60$ before the fee, versus $37/144$ with B. The no-read loss is $1/3$.

Even two attempts in either order cannot guarantee a lower terminal risk than $13/60$ once a first purchase is made. To see this, at **each** old orientation use these joint counts, A rows and B columns in original erasure/agreement/challenge order, in units of $1/240$:

$$
N-Z=\begin{pmatrix}28&1&7\\32&89&17\\0&0&6\end{pmatrix},\qquad
Z=\begin{pmatrix}0&0&12\\17&5&8\\3&0&15\end{pmatrix}.
$$

Their sums restore the original paired audits. Translate both signals to absolute signs, reversing their sign labels when $C=1$, and translate $H$ to $Y=C\oplus H$ before averaging the orientations. The full unmasked two-receipt table has the following counts $(Y=0,Y=1)$ in units of $1/480$:

| A \ B | Erased | 0 | 1 |
|---|---:|---:|---:|
| Erased | (28,28) | (13,7) | (7,13) |
| 0 | (35,17) | (104,11) | (17,8) |
| 1 | (17,35) | (8,17) | (11,104) |

In every cell the optimal action is to follow A when valid and decline otherwise. Not even free access to both readings can improve that rule against this law. Any plan that starts must pay at least $c$. The skip option is selected before seeing any report. Hence $R_0=\min(1/3,13/60+c)$ is sharp. The lower strategy needs only A's individual paired audit; it does not depend on symmetry of the unknown coupling.

With the bit retained $R_1=1/4-\max(0,1/18-c,23/360-533c/360)$. Subtracting,
$$
R_0-R_1=
\begin{cases}
(11-173c)/360&0\le c\le3/173,\\
1/45&3/173\le c\le1/18,\\
c-1/30&1/18\le c\le7/60,\\
1/12&c\ge7/60 .
\end{cases}
$$

This compares the two minimax risks, each optimized with its own observation interface against the same ambiguity set. It is **not** a lower bound on realized paired improvement on every particular trial or the minimax value of a jointly randomized pre-cut storage investment. For a deterministic design choice made before nature commits, pay for retaining the bit iff its own fee is below this difference; equality gives a tie. More stored bits cannot help in this model because $C$ is the entire old observation. This is a unit of stipulated loss, not a measurement of energy.
