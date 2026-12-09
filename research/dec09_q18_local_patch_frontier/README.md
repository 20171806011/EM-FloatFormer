# Q18: a local patch can have enough feedback and still not be safe at its rank

Two different failures should get different remedies. **More writable rank does not fix a missing signed contrast.** Once that contrast is available, **more rank can reduce unavoidable damage to old tasks** even if every held correction is already known. A three-mode block gives an exact factor of 25 in the minimum old-loss budget for rank two versus rank one; pairwise noninterference checks falsely pass rank one. This is a deterministic model and exact synthetic replay, not an intervention on a trained host.

## 1. Lock the interface and objective

Use a single local real block. On a predeclared input mode vector $v$ and fixed analysis mode $u$, a patch $P$ subtracts the signed scalar $u^\top Pv$ from the baseline output. In the modal basis it is an ordinary linear update; the readout is bilinear in the two fixed test vectors. An allowable rank-$k$ patch is a sum of at most $k$ outer products, with exact real weights. Do not silently add an input-dependent second patch, bypass, or retune the residual gates. Ranks are not bit counts or power measurements.

Let the held task $i$ use $u=v=e_i$, with unknown signed baseline error $r_i$. The old task $i\leftarrow j$ for $i\ne j$ uses $u=e_i,v=e_j$ and has **independently validated zero signed baseline error**. The held gain and old loss increase are exactly
$$
g_i= r_i^2-(r_i-P_{ii})^2=2r_iP_{ii}-P_{ii}^2,\qquad
d_{ij}=P_{ij}^2.
$$
A single prospective patch, selected after available feedback but before held truth is exposed, must give $g_i\ge G>0$ **for each held task and every feedback-compatible world**; simultaneously $d_{ij}\le D_{ij}$ separately. There is no averaging over tasks, chance of accepting an unsafe patch, or independence assumption. On any transcript incompatible with a nonempty physical model, diagnose the receipt, not a successful write. $G=0$ always allows no update.

Write $m_i=m_i(G)=\ell_i-\sqrt{\ell_i^2-G}$, where $\ell_i$ is the distance of the closest allowed $r_i$ to zero. If a held residual may approach zero, has opposing signs on compatible worlds, or $G>\ell_i^2$, no patch of **any** rank works. Otherwise each sign $s_i$ is known, and a feasible diagonal must have sign $s_i$ and absolute value at least $m_i$. Indeed for $p$ of the correct sign the worst gain is $2\ell_i|p|-p^2$, monotone in $|r_i|$ at fixed $p$. The infimum (if not attained) still gives this inequality by a limit. Choosing $P_{ii}=s_i m_i$ attains $G$ at the lower envelope. Exact recovery of $r_i$ is not required. Correlation between residuals does not defeat this coordinatewise infimum argument: the robust constraint is over every world **and** every held task, not an average joint gain.

The old zero-error assumption is a testable boundary condition, not a generic claim about squared loss. With a nonzero original old error the cost contains a linear term and the conditions below do not apply as written.

## 2. The rank-one test needs directed cycles, not pairs

For $d\ge2$, strictly positive $D_{ij}$, and a held feasible sign/magnitude menu, a rank-one update exists **exactly when**
$$
\prod_{(i,j)\in C}D_{ij}\ \ge\ \prod_{i\in C}m_i^2
\quad \text{for every simple directed cycle }C,\text{ including 2-cycles}.
\tag{1}
$$
A zero finite old budget on any off-diagonal rules out rank one: since all diagonals must be nonzero, every row and column factor is nonzero. Unconstrained edges can instead be omitted from the test and from the graph below.

**Necessity.** In $P=u v^\top$, every cycle product equals the product of its diagonal entries: each row and each column factor occurs once on either side. Square it and use $|P_{ii}|\ge m_i$. This exact identity does not follow for rank two.

**Sufficiency and a reproducible certificate.** Choose
$$
u_i=\sqrt{m_i}\,t_i,\qquad v_i=s_i\sqrt{m_i}/t_i,\qquad t_i>0.
$$
Then each bound is $x_i-x_j\le \frac12\log(D_{ij}/(m_im_j))$ with $x_i=\log t_i$. Put the constraint on graph edge $j\to i$, with a zero-weight edge from a common dummy source to each vertex. Condition (1) is exactly absence of a negative directed cycle (a closed walk is a sum of simple cycles). As each walk can then discard cycles without increasing weight, shortest path distances from the source exist, and their edge inequalities give the required $x_i$. The factors are explicit. For rational $m_i,D_{ij}$ one may equivalently compute shortest multiplicative paths for $S_i=t_i^2$ with edge weights $D_{ij}/(m_i m_j)$, without applying a floating logarithm; a negative-cycle witness is then a rational product below 1. This is the usual difference-constraints argument, here applied to collateral damage of a physical readout block.

For fixed positive relative old tolerances $B_{ij}$, write $D_{ij}=\lambda B_{ij}$. The exact least common multiplier is
$$
\lambda_1(G)=\max_C
  \left(\frac{\prod_{i\in C}m_i^2}{\prod_{(i,j)\in C}B_{ij}}\right)^{1/|C|}.
\tag{2}
$$
If every edge old cap is $D$, this becomes $\max_{i<j}m_i m_j$: any cycle geometric mean of $m_i^2$ is at most the product of the two largest $m_i$, and that pair is itself a directed cycle. The balanced factors $t_i=1$ attain the uniform budget.

A separate exact boundary describes **some rank reduction**. For all-positive finite $D_{ij}$, define $K_{ii}=0$ and $K_{ij}=\sqrt{D_{ij}}/m_i$ off-diagonal. A patch of rank at most $d-1$ is feasible **iff $\rho(K)\ge1$**, where $\rho$ is spectral radius. To see necessity, take a strictly positive Perron vector $w$ of the irreducible nonnegative $K$. In a nonzero kernel vector $z$, choose row $i$ maximizing $|z_i|/w_i>0$; then
$$
m_i|z_i|\le \sum_{j\ne i}|P_{ij}||z_j|\le m_i \rho(K)|z_i|.
$$
For sufficiency, $P=\operatorname{diag}(s_i m_i)(I-K/\rho(K))$ meets every budget and has $Pw=0$. These formulas do not close intermediate ranks for $d\ge4$.

### A complete three-rank example with no remaining unknown true residual

Take $r_i=1$ for all three held modes (in any chosen amplitude unit), $0<G\le1$, $m=1-\sqrt{1-G}$, and asymmetric budgets:
- Along the directed loop $1\to2\to3\to1$ **in matrix-index notation $(i,j)$**, $B_{ij}=1/4$;
- On the reverse loop, $B_{ij}=4$.

The scale parameter $\lambda$ is dimensionless when $B$ is measured in the same squared amplitude units as each $d_{ij}$. At $G=1,\lambda=1$, every two-cycle passes (product 1), yet the forward three-cycle has product $1/64$. A two-mode audit misses the obstruction. The entire frontier is

| Allowed patch rank | Exact minimum old-budget multiplier |
|---|---:|
| 1 | $4m^2$ |
| 2 | $4m^2/25$ |
| 3 | $0$ |

Rank one needs the forward cycle bound and $P=m\mathbf1\mathbf1^\top$ attains it. For rank two, if $\lambda<4m^2/25$, then the old caps force each row's off-diagonal absolute sum at most $(5/2)\sqrt\lambda<m\le|P_{ii}|$. A kernel vector's largest absolute coordinate would give a contradiction. At equality choose all diagonals $m$, forward entries $-m/5$, reverse entries $-4m/5$. Row sums are zero and the top-left $2\times2$ minor is $21m^2/25>0$, proving rank exactly two and attainability. Full rank uses $mI$ and does not modify old outputs. Scaling unit amplitudes replaces $m$ and $B$ in common squared-unit conventions; the factor of 25 is unchanged.

The directed budgets encode unequal engineering tolerances for opposite cross-mode leaks. To see what the claim would predict outside the model, with unobserved extra coupling, numerical rounding, or nonzero baseline old residuals, this exact factor is **not** certified.

## 3. The right signed witness, not extra rank, repairs missing information

Consider two fixed coherent real field modes, a potential calibrated Jones subblock. The signed receiver residual has $R=\operatorname{diag}(r_1,r_2)$ with
$$
r_1=\mu+\theta,\quad r_2=\mu-\theta,\quad 0\le\mu\le\tau/2,\quad \tau\le|\theta|\le2\tau.
$$
For example $\tau\le1/10$ keeps the exact synthetic residual block's spectral norm at most $1/4$ in normalized field units. With a zero baseline prediction the true signed response can be $-R$, a passive contractive example. The software patch is not assumed to be a passive hardware network.

A fixed single signed feedback acquisition chooses one of only these four preapproved actions, before its report:
1. Basis input/analysis on mode 1: exact report $r_1$ before error.
2. The analogous mode 2: $r_2$.
3. Balanced coherent input $(e_1+e_2)/\sqrt2$ and the same signed analysis vector: $(r_1+r_2)/2=\mu$.
4. The same balanced input, with analysis $(e_1-e_2)/\sqrt2$: $(r_1-r_2)/2=\theta$.

All four inputs and analyzer modes have unit norm. The last two are single scalar physical projections, not the sum of two independently queried labels treated as free. A real test needs a matched dual-mode calibration chain and contemporaneous reference of the signed quadrature, ability to prepare/analyze these precise modes, stable residual across the same declared held family, and an independently checked bound $|e|\le\eta$ in the same units **for each** allowed projection. Merely combining two unqualified magnitude reports does not meet it. No arbitrary gain normalization may enlarge one feedback arm. Errors are deterministic, not Gaussian. No other feedback, hidden truth labels, old residual offsets, or arbitrary pilots are in the one-shot menu.

The nearest pair of opposing sign worlds has noiseless report gaps respectively $3\tau/2,3\tau/2,0,2\tau$. For the direct mode this is the adjacent endpoints of $[-2\tau,-\tau/2]$ and $[\tau,5\tau/2]$; the sum has the same supported $\mu$ for both signs; the contrast resolves the sign of $\theta$. For a closed error radius the sign is certified **iff the gap is strictly greater than $2\eta$**. At equality the exact midpoint is a legal common report, not a tie to guess. In the regime $3\tau/4\le\eta<\tau$, only the contrast can guarantee any positive uniform held gain, even at full rank. In the other three arms some common report comes from two worlds that require opposing held diagonal signs. This is a worst-case statement, not a claim that a direct pilot never helps at any report, and it does not rule out another physical pilot outside the locked menu.

After the contrast, the sign is known; for $\theta>0$, $|r_1|\ge\tau$ and $|r_2|\ge\tau/2$, reversed for $\theta<0$. These margins are sharp **for the uniform guarantee over transcripts**: report $\widehat\theta=\tau$ allows both $(\mu,\theta)=(0,\tau)$ and $(\tau/2,\tau)$, realizing the two infima on the same feedback cell (not necessarily the same world). For $0<G\le\tau^2/4$, the best guaranteed rank-one old maximum is
$$
D^*_1(G)=(\tau-\sqrt{\tau^2-G})(\tau/2-\sqrt{\tau^2/4-G}).
$$
The rank-one opposite-sign diagonal factors attain it; rank two costs exactly zero via the corresponding diagonal patch. For example, $G=15\tau^2/64$ forces diagonal absolute strengths at least $\tau/8$ and $3\tau/8$ in a boundary cell: rank one cannot go below $3\tau^2/64$ old maximum and rank two needs zero. For $G>\tau^2/4$ even exact full truth cannot ensure the gain on every held mode, because one baseline squared loss is only $\tau^2/4$. These are simultaneous improvements on both tasks, not estimates of the held residuals or an average-risk claim.

## 4. What this changes in an audit

- Freeze the old tests and direction-specific tolerance **before** fitting the patch. Score every locked cross mode, not just self-residuals or opposite-mode pairs. If the equivalence test passes but the directed cycle fails, do not ask for more of the same feedback: the exact low-rank patch is the bottleneck.
- First certify a signed usable margin on every required held correction over the feedback-compatible set. When a contrast closes an ambiguity and merely increasing rank does not, record the contrast's independent physical receipt and its cost instead of crediting extra capacity. Abstain on a report at an unresolved boundary.
- The prior [Q18 one-cause versus mixture](https://github.com/20171806011/EM-FloatFormer/commit/1a5f918c3dd621eddd576343cb698cf63a56fa65), [signed two-chain design](https://github.com/20171806011/EM-FloatFormer/commit/cc1d00cc8696e9ea3fa1fa77e154b6c4b27c85f3), [M9 nonparametric transfer/fallback cone](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md) and [Antigravity calibration/attribution notes](https://github.com/20171806011/EM-FloatFormer/blob/e5f63b5de7bc89be6b58672ea5d52919f3617019/research/calibration_and_attribution/README.md) concern truth/scope identification, robust error or attribution. The new obstruction remains **with every truth already known**, by restricting one shared patch across old and held families. It neither proves that trained neural weights have this exact gate nor diagnoses packet/receiver/physics scope in real archives.

## Reproduction and scope

Run `python3 -B verify.py | cmp - exact-check.txt` and `lean --trust=0 -DwarningAsError=true PatchFrontier.lean | cmp - lean-axioms.txt` under pipefail, then `sha256sum -c SHA256SUMS`. The exact CPU replay independently checks graph path against cycle and finite potentials on all 729 three-mode relative-budget panels, 1,536 rational four-mode panels, 160 gains at every three-mode rank frontier, and 70,686 synthetic one-probe reports including boundary controls. No floating tolerance or actual receiver data.

Lean 4.19.0 checked 18 statements in the scaled integer model: exact squared-loss improvement and opposite-sign obstruction; rank-one pair and arbitrary closed path product; scaled triangle failure; rank-two witness row sums/minor/squared off-diagonal budgets and strict row-pivot logic; pilot threshold overlaps and strict separation, signed-held margins, and exact rational boundary gain. The real difference-constraints/shortest-path sufficiency, Perron boundary, continuous uncertainty envelopes, effective rank claims as real linear maps, and coherent hardware interpretation are written proofs/assumptions, not an end-to-end Lean theorem. Axiom list is printed; no sorryAx. No new physical acquisitions, sealed result access, host/model or hardware power runs.
