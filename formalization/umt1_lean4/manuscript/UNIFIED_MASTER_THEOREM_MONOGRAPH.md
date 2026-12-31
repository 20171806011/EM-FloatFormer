# UMT-1 · What a compressed experiment can still do

**A posterior, information and geometry theory of delayed decisions, local reads and protected revision**

**压缩之后还能做什么？延迟决策、主动读取与受保护修订的统一理论** · [中文导读与主定理](#guide)

### Abstract

An archive does more than answer an old question. Its label fixes the posterior from which a future reader chooses what to observe, whether to stop and how far a protected response can move. We treat those operations as one experiment. Its finite master description is an exact constrained splitting of the row law. A Bellman recursion under a priced change of measure evaluates transcript benefits; a six-term entropy identity accounts for the resource left after serving a primary task. Neither a nat of information nor a spare parameter has a task-independent decision value.

Three conclusions are central. First, the sharp gains at fixed information are sections of a posterior convex hull. Equality of resource cones, not positivity of mutual information, characterizes when exact STOP versus strictly profitable CONTINUE transfers at every nonnegative price. We derive the exact decision value interval at a given optimal information net under separately variable history prices, a minimax binary conversion at each likelihood diameter, and the frontier for increasing answered error under refinement. Second, a strictly positive **universal** redundancy cushion is false. We give a zero-cushion counterexample, prove exact posterior coding theorems with different roles for deterministic and private stochastic encoders, and identify positive thresholds for specified tasks. In an ordered protocol with one shared read budget, even a joint encoder and data-dependent allocations cannot beat the sum, up to constants, of a sensor penalty, a quadratic edit deficit and an optimized combination of primary-depth and frame-estimation penalties. An explicit archive attains that order. Allowing pilots to influence earlier probe allocations can strictly improve it, but the improvement in order disappears when the full-read and deployed error bounds coincide. At the first binding edit the rate can be quartic in the missing radius rather than quadratic. A separate rank law makes the price of limiting the number of editable parameters explicit, even when one change must protect every other site. Third, an invariant quotient can cost no extra reads at all. An unknown output frame can instead raise the minimum archive rate itself. We quantify both effects on cyclic groups and the circle, and exhibit a separate frequency-offset experiment in which the continuous and long-block limits do not commute. At every interior normalized budget in that three-time experiment the limiting gain depends on the logarithmic phase of the alphabet size.

All statements refer to the experiments and units specified below. The proofs neither assume an unfinished sharp asymptotic constant nor use evidence of neural training or a hardware advantage. The rational certificates check finite consequences and, where marked, complete finite interval inequalities in the proofs.

### What a stopping certificate authorizes

Report *optimal net* including the option of stopping, in each loss's own units. Give each history and possible next observation a common price across plans, adjustable independently of the prices on other edges. For a given finite tree menu including stop, let $I_i,\Delta_i$ be the gross information and bounded-loss gains of tree $i$, and let one nat of charge cost $\lambda>0$ in decision units. Write $d_i=\Delta_i-\lambda I_i$. If only the optimal information net $s$ is given, the optimal decision net ranges **exactly** between
$$
 \max(0,\lambda s+\min_{i:I_i\ge s} d_i)
       \quad\text{and}\quad
 \max_i\{d_i+\lambda\min(s,I_i)\}.
$$
See [RG3](#rg3) for the proof and [DR4](#dr4) for tests with fewer price coordinates. The regret of executing a maximizing information tree can be as high as $\max_i d_i-\min_i d_i$. Optimizing the common conversion is therefore a geometric problem. [PC2](#pc2) solves it for binary error with a cap $B$ on the transcript log-likelihood ratio. For every finite $B>0$ a prior-dependent conversion has strictly smaller worst regret than the best prior-independent one. As $B$ tends to zero their leading coefficients per unit $B$ are $(\sqrt2-1)^2/2$ and $1/8$, respectively. With unrestricted likelihood ratio they coincide at $\ln(5/4)/(2\ln2)$. These are worst regrets over the specified posterior class, not point estimates for a known channel.

### How to read the main result

The following is a guide to the hypotheses of [SC4](#sc4), not a claim about every source. The primary task is to recover a bit of an erased bank given a label and local access to the other bank. It is protected before a fresh, correlated calibration panel becomes available. Only after that decision is frozen can the user request a new signed score in an unknown output frame. The score, the old vote and the stopping certificate must use their actual available transcripts. The revision cannot modify the preserved outputs. The channel is a collection of independent raw cells with a pathwise invariant symmetric MAP statistic for the construction; the read and archive algorithms themselves are not restricted to this statistic in the converse.

A first version of the result has a particularly short expression. For the combined law, including insufficient edit rank, see [UM1–UM3](#um1). At the two binding tolerances of [SC1](#sc1), write $r_{\rm clean}$ for the optimal asymptotic rate **before** the edit request with clean primary data and sufficient reads, and let $\epsilon_c>0$ be the price of adding the request in the known-frame limit. For a sufficiently small excess regime, the least label rate obeys
$$
\boxed{\displaystyle
 r^*_{\rm pool}-r_{\rm clean}-\epsilon_c
 \ \asymp\
 \vartheta+
 (4/5-\rho_{\rm edit}\sigma)_+^2+
 \min_{0\le j\le K-d}
 \left\{\frac{\ln(e j_n)}{j_n}+\Delta_g(K-d-j)\right\},
 \quad j_n=\min(n,\max(1,j)).
}
$$
Here $K$ is the shared path cap; a panel of length $d\ge2$ hides all its information from shorter subsets even though its conditional total correlation is the fixed number $\Phi(3/5)$. Both the cap and the specified stopping lookahead must reach $d$. Otherwise there is a strictly positive rate separation. $\vartheta$ is the raw-cell MAP error, $\sigma$ the protected response scale, and $\Delta_g(P)$ the **mean** posterior squared frame error after $P$ pilots. The split in the minimum is **derived**, not imposed: a depth quantile on the panel-completion event prices the primary and frame costs at the same $j$. The exact intercept here is
$$
 r_{\rm clean}=r_{\rm pair}(p,q)+(x-t)\operatorname{atanh}(x_t),\qquad
 \epsilon_c=\{\Phi(4/5)-(4/5-t)\operatorname{atanh}(x_t)\}/1024
 \in[0.00000766587118,0.00000766587119].
$$
The deliberately small mixture in this example forces almost all paths to use the panel. A different fixed-cap experiment [FW8](#fw8) has a larger exact increment in $[0.0039249260453,0.0039249260454]$ nats per position. These are different services, not different estimates of the same constant.

**Scheduling and curvature.** For the same bank targets with a fixed positive deployment reserve, [FI1](#fi1) allows the pilots, panel and bank probes in **any order**. In the above small regime the minimized sum is replaced by $f_n(K-d)+\Delta_g(K-d)$; here $f_n(j)=\ln(e j_n)/j_n$. No path can spend the same probe twice. The proof uses a short pilot screen and reserves further pilots for the small fraction of paths on which the bank can forgo its usual reads. In the clean $C_2$ example [FI5](#fi5) at the fixed SC1 contact with $\lambda=1$, $H\ge d$ for fixed $d$, the FI1 deployment reserve, $\Gamma=\ln n/n$ and $K=n+d$, the price of requiring order, in **excess** rate, is a factor of order $\ln n/\ln\ln n$.

At the old optimum itself, move the design contact to $z=x_t$, reset the paid reliability target to $x=t+w(z-t)$, and set $u=\beta^2+w(z^2-\beta^2)$. For added squared-gain demand $\eta$ with fixed independent pilot allocation the small extra calibration price is instead
$$
 \frac{\Phi''(z)}{2 w D_*^2}
 \left[\eta+u\Delta_g+w(z-\rho_{\rm edit}\sigma)_+^2\right]^2(1+o(1)),
 \qquad D_*=2z-\frac{z^2-\beta^2}{z-t}.
$$
See [QC2](#qc2) for the exact root equation, the zero case and the uniform regime. [QC3](#qc3) proves the resulting two-sided finite resource orders, even for a decreasing TC budget. At the earlier, positive-price contact the additional clean rate is itself asymptotic to $(4w/225)\delta$ when the panel strength tends to zero in [SC6](#sc6). The tangent model has a zero clean increment at zero deficit. An unrelated system can fail even with unlimited storage if the permitted edit is orthogonal to the requested change.

**When the bank cannot spare mistakes.** Let $h=b+\tau-q$ be the deployed bit-error allowance above the full-survivor cap, $L=K-d$ and $R_P$ the posterior variance of the independent frame at pilot count $P$. For either contact above, [ZR1](#zr1) proves that when $K,H\ge d$ the scheduling term for arbitrary interleaving is, up to constants and truncation at the price of dispensing with the panel,
$$
 \min_{0\le j\le L}\left\{ f_n(j)+
      \delta\left[\Delta_g(L)+\mathfrak T_{1-h}(R_{L-j})\right]^k\right\},
 \quad k=1\ \text{or}\ 2 .
$$
Here $\mathfrak T_q$ integrates the lowest $q$ probability mass; it is not a conditional mean. The first power is for the positive-price edit, the second for the first binding edit. At $h=0$ this recovers the ordered price in order. At fixed positive $h$ the expression before truncation is comparable to $f_n(L)+\delta\Delta_g(L)^k$. The sharper statement [ZR5](#zr5) interpolates between these orders for two roots with a moving pilot energy.

**A constrained architecture.** Instead of an editable table allow a single $D$-dimensional real vector, linear through locked features, for each requested correction. It cannot see any record when chosen. Exact protection of the untouched revision outputs and every singleton sign request of positive gain require $D\ge n$. With worst-request total squared perturbation $\mathcal L$ allowed on the other revision outputs, the primary branches still frozen, $D<n$ and unit response range, put $B_D=\mathcal L D/(n-D)$. In the symmetric protocols of [SL4](#sl4) an individual squared gain requirement $u>0$ costs exactly the same archive and reads as a unit-disk mean gain requirement of
$$
               u+\frac{(u-B_D)_+^2}{4 B_D}\quad(B_D>0).
$$
At $B_D=0$ the request is impossible. This is an identity of feasible optima under the stipulated feature-design and permutation assumptions, not a promise about arbitrary given weights. [SL5](#sl5) also gives a deterministic half-log finite overhead on a sign source. [SL7](#sl7) exhibits a four-site case in which the minimum label count rises from three to four.

**Combined law.** What if rank, allowable perturbation, **and** pointwise amplitude restrict the very same update? [UM1](#um1) gives an exact feasibility test and [UM2](#um2) prices all three together with the stopping and read resources, for both orders and every admissible deployment reserve. In the fixed-allocation regime of [UM3a](#um3a), where primary costs are negligible at the scale of the calibration excess, replace $w(z-\rho_{\rm edit}\sigma)_+^2$ in the tangent formula by
$$
 \min\left\{(1-w)h_0^2+w h_1^2:\ h_0\ge0,\ h_1\ge(z-\rho_{\rm edit}\sigma)_+,\
 2(1-w)\beta h_0+2wz h_1\ge (u-B_D)_+\right\}.
$$
Take $B_D=+\infty$ for $D=n$. This projection has **three** regimes. In the intermediate one neither adding the two individual penalties nor taking their maximum gives its leading coefficient. The converse must rule out uneven allocation across sites, not just optimize a symmetric construction.

**One finite consequence in a different experiment.** For $60\,000\,000$ fair signs, an old sign reliability of $1/4$ and required squared gain $3/16$, [SF2](#sf2) certifies the minimum fixed width of $11\,323\,325$ bits under either of its two specified protection constraints. It neither enumerates a deployed encoder nor infers an integer by rounding a leading asymptotic term.

### Dependency map

* [M1–M5](#m1) define the common experiment and its hard-row and mean-loss slices. [DR1–DR6](#dr1) compare the **same posterior split** under different losses. [BK1–BK9](#bk1) evaluate which splits a paid adaptive experiment can actually produce. [BL1–BL6](#bl1) force the whole experiment to be invisible until completion, exposing a finite-versus-continuous distinction even at fixed information. [GR1–GR5](#gr1) identify the sharp two-probe binary comparison and quantify how the root dependence charge affects it.
* [RG1–RG5](#rg1) price execution errors and solve the finite-diameter binary problem at a fixed prior. [RG6–RG7](#rg6) quantify the difference between a single per-read tariff and stage-specific prices on the interruption panel of FW1. [PC1–PC4](#pc1) compare knowing the current prior with using one common conversion.
* [GE1–GE4](#ge1) turn a menu of simultaneous posterior requirements into a lower bound and, under stated conditions, exact codes. [ED0–ED3](#ed0) describe the protected response set and refute the universal threshold. [GE5–GE9](#ge5) characterize the zero-increment face and the first nonzero cost of leaving it, including the finite price for a one-sided correction.
* [AR1–AR10](#ar1) prove the hard primary-depth obstruction needed in the rest of the work. The long proof may be read after [FW1–FW10](#fw1). The latter use [AR1K](#ar1k) at moving reference parameters; they do **not** assume a conjecture about the critical window. [RA1–RA9a](#ra1) separate the entropy cost of a uniform label fiber from that of an arbitrary joint law, and give the exact-moment construction. [FW9](#fw9) uses the very same erased bit as the edit target, with no independent calibration source.
* [EQ1–EQ10](#eq1) distinguish local quotient simulation, the physical sensor and an absolute frame. [GX1–GX4](#gx1) make the gauge posterior enter the rate. [SC1–SC7](#sc1) couple all of these to an ordered, adaptive shared hard cap. [FI1–FI5](#fi1) and [QC1–QC5](#qc1) test the role of timing and contact geometry.
* [CL1–CL7](#cl1) resolve three-time aliasing by a lattice limit. [PL1–PL4](#pl1) solve the two-date release problem of an **independent** reference. [ZR1–ZR5](#zr1) couple the frame to every allowed deployment reserve. [SL1–SL7](#sl1) return to Theorem II with a single locked real parameter vector per request. [LH1–LH5](#lh1) treat heterogeneous frozen acquisitions, including failure of the scalar rank bound to be sufficient at small response range.
* [SF1–SF2](#sf1) resolve two finite thresholds. [UM1–UM3](#um1) give the combined feasibility test, resource law and joint marginal price for locked edits. [IV1](#iv1) supplies finite harmonic-power and pilot-error enclosures.
* [Recovery and open boundaries](#synthesis) gives the precise specialization map. [Provenance](#sources) identifies the supplied baselines. A separate [acceptance matrix](UMT_ACCEPTANCE_MATRIX.md) links proofs to executable checks. There is no need for the upstream projects on the replay machine.

### Conventions and notation

All logarithms are natural; a bit of storage costs $\ln2$ nats. Write $h(u)=-u\ln u-(1-u)\ln(1-u)$, $\Phi(v)=\ln2-h((1+v)/2)$, $a_+=\max(a,0)$, and $d(p\Vert q)$ for binary KL divergence. Entropy, divergence and expectations use the true law unless another law is displayed. Total variation is half the sum of absolute differences for probabilities. $\lesssim,\gtrsim,\asymp$ compare by positive constants; $\sim$ means ratio tending to one, and $o$ has its usual ratio meaning. When variables move together, neighborhoods and uniformity are stated in the result concerned. Fixed-length label cap at real rate $r$ means at most $\lfloor e^{nr}\rfloor$ labels for each public tape.

| Global distinction | Local notation |
|---|---|
| Latent truth, free record, transcript | $T$ or a sign, often $W=(M,R)$, then the actual history. A private encoder seed is not free decoder information. |
| Rate slack versus error slack | $\epsilon_{\rm lab}$ for rate. AR's $\varepsilon$ and FW's $\xi$ are endpoint distortion allowances. $\tau$ normally controls excess deployed bit error. |
| Dependence versus endpoint gap | $\delta$ denotes conditional total correlation; $\delta_*=e_*-b$ is a two-bank error separation. Neither is the margin of a decision cell. |
| Information versus paid gain | $I$ and $J$ denote information where specified; prices for risk and log score are separate. A stop sign need not identify a good continuation plan. |
| Depth, lookahead and pilots | $K$ is a path budget, $k$ often the primary cap, $H$ the lookahead when not an entropy, $P$ a pilot count. $\ell$ can denote a loss or a local cap. |
| Bank constants and local calculations | $a,b,e_*,\Lambda$ in AR1 are reused by FW, EQ, GX and SC. Within AR, $M=1-b$ and $B=h'(b)$ are **not** a label or a likelihood diameter. The letter $d$ for AR's entropy root is local; in panel formulas $d$ counts signs. |
| Physical notation | $C_M$ has order $M\ge2$; $U(1)=\mathbb T$ is the circle. In noise formulas $W$ is a fresh proper complex Gaussian with density $\pi^{-1}e^{-\lvert w\rvert^2}$. $\gamma_s$ denotes primary SNR; a subscript $\gamma$ on comparison constants is a fixed noncritical gap. |
| Linear edit and posterior strength | $H$ in $Hu=0$ is a protection matrix, $\sigma$ a protected singular value, $\lambda$ a clipped response radius in FW/GX/SC. A KL price called $\lambda$ in BK has no geometric meaning. |

Local letters are redefined at chapter boundaries: in particular the integer $D$ in SL and UM is the number of editable directions, $h$ in ZR is the deployment reserve, and $G$ in the CL displayed gain formulas is a number, not the symmetry group. The labels below are theorem identifiers rather than a chronology of research. Statements called exact include all stated boundary and tie conventions. Where an assertion is about optimal *order*, no optimal numerical comparison constant is implied.

### Contents and proof index

| Chapter | Direct links |
|---|---|
| [中文导读：先固定服务，再谈最小冗余](#guide) | — |
| [1. An archive is a constrained split of one experiment](#master) | [M1](#m1) · [M2](#m2) · [M3](#m3) · [M4](#m4) · [M5](#m5) |
| [Theorem I-A. From log score to decisions, with sharp boundaries](#transfer) | [DR1](#dr1) · [DR2](#dr2) · [DR3](#dr3) · [DR4](#dr4) · [DR5](#dr5) · [DR6](#dr6) |
| [Theorem I-B. A Bellman potential with a price for change of law](#bellman) | [BK1](#bk1) · [BK2](#bk2) · [BK3](#bk3) · [BK4](#bk4) · [BK5](#bk5) · [BK6](#bk6) · [BK7](#bk7) · [BK8](#bk8) · [BK9](#bk9) |
| [Theorem I-C. Exact blind panels for arbitrary priors](#blind) | [BL1](#bl1) · [BL2](#bl2) · [BL3](#bl3) · [BL4](#bl4) · [BL5](#bl5) · [BL6](#bl6) |
| [Theorem I-D. The sharp two-read binary greedy factor](#greedy) | [GR1](#gr1) · [GR2](#gr2) · [GR3](#gr3) · [GR4](#gr4) · [GR5](#gr5) |
| [Theorem I-E. From a net certificate to an executed policy: exact prices of mismatch](#regret) | [RG1](#rg1) · [RG2](#rg2) · [RG3](#rg3) · [RG4](#rg4) · [RG5](#rg5) · [RG6](#rg6) · [RG7](#rg7) |
| [Theorem I-F. One price for every binary prior](#conversion) | [PC1](#pc1) · [PC2](#pc2) · [PC3](#pc3) · [PC4](#pc4) |
| [Theorem II. A conservation identity and a general sharp rate theorem](#conservation) | [GE1](#ge1) · [GE2](#ge2) · [GE3](#ge3) · [GE4](#ge4) |
| [Theorem II-A. What has to be edited?](#edits) | [ED0](#ed0) · [ED1](#ed1) · [ED2](#ed2) · [ED3](#ed3) |
| [Archive rigidity: a two-bank specialization of Theorem II](#archive) | [AR1](#ar1) · [AR2](#ar2) · [AR3](#ar3) · [AR4](#ar4) · [AR5](#ar5) · [AR6](#ar6) · [AR7](#ar7) · [AR8](#ar8) · [AR9](#ar9) · [AR10](#ar10) |
| [Finite-length refinement. Why an inner distribution and an archive differ](#fibers) | [RA0](#ra0) · [RA1](#ra1) · [RA2](#ra2) · [RA7](#ra7) · [RA8](#ra8) · [RA9](#ra9) |
| [Theorem II-B. A four-way law with a computable cushion](#cushion) | [FW1](#fw1) · [FW2](#fw2) · [FW3](#fw3) · [FW4](#fw4) · [FW5](#fw5) · [FW6](#fw6) · [FW7](#fw7) · [FW8](#fw8) · [FW9](#fw9) · [FW10](#fw10) |
| [Theorem II-C. A positivity test and the local price of revising an optimal experiment](#faces) | [GE5](#ge5) · [GE6](#ge6) · [GE7](#ge7) · [GE8](#ge8) · [GE9](#ge9) |
| [Theorem III. Quotient reads, gauge acquisition and the circle limit](#quotient) | [EQ1](#eq1) · [EQ2](#eq2) · [EQ3](#eq3) · [EQ4](#eq4) · [EQ5](#eq5) · [EQ6](#eq6) · [EQ7](#eq7) · [EQ8](#eq8) · [EQ9](#eq9) · [EQ10](#eq10) |
| [Theorem III-B. A joint physical law: pilots alter the rate needed for a protected edit](#physical) | [GX1](#gx1) · [GX2](#gx2) · [GX3](#gx3) · [GX4](#gx4) |
| [Theorem III-C. One shared hard cap, with data-dependent allocation](#shared) | [SC1](#sc1) · [SC2](#sc2) · [SC3](#sc3) · [SC4](#sc4) · [SC5](#sc5) · [SC6](#sc6) · [SC7](#sc7) |
| [Theorem III-D. Free interleaving: an order separation at fixed path budget](#interleaving) | [FI1](#fi1) · [FI2](#fi2) · [FI3](#fi3) · [FI4](#fi4) · [FI5](#fi5) |
| [Theorem III-E. A different four-way law at the first binding edit](#tangent) | [QC1](#qc1) · [QC2](#qc2) · [QC3](#qc3) · [QC4](#qc4) · [QC4a](#qc4a) · [QC5](#qc5) |
| [Theorem III-F. The missing phase coordinate in the circle limit](#profile) | [CL1](#cl1) · [CL2](#cl2) · [CL3](#cl3) · [CL4](#cl4) · [CL5](#cl5) · [CL6](#cl6) · [CL7](#cl7) |
| [Theorem III-G. The sharp early-release rule for the phase reference](#release) | [PL1](#pl1) · [PL2](#pl2) · [PL3](#pl3) · [PL4](#pl4) |
| [Theorem III-H. Interleaving through the entire deployment-reserve transition](#reserve) | [ZR1](#zr1) · [ZR2](#zr2) · [ZR3](#zr3) · [ZR4](#zr4) · [ZR5](#zr5) |
| [Theorem II-D. One shared parameter vector: rank, leakage and archive cost](#locked) | [SL1](#sl1) · [SL2](#sl2) · [SL3](#sl3) · [SL4](#sl4) · [SL5](#sl5) · [SL6](#sl6) · [SL7](#sl7) |
| [Theorem II-E. When heterogeneous sites can share the same protected directions](#heterogeneous) | [LH1](#lh1) · [LH2](#lh2) · [LH3](#lh3) · [LH4](#lh4) · [LH5](#lh5) |
| [Theorem II-F. Exact finite checks beyond the asymptotic remainder](#width) | [SF1](#sf1) · [SF2](#sf2) |
| [The four-way master law with one locked Euclidean update](#combined) | [UM1](#um1) · [UM1a](#um1a) · [UM2](#um2) · [UM3](#um3) |
| [Finite certificates for the circular experiment](#intervals) | [IV1](#iv1) |
| [Recovery and open boundaries](#synthesis) | — |
| [Sources, versions and boundaries](#sources) | — |

---

<a id="guide"></a>

## 中文导读：先固定服务，再谈最小冗余

**结论分两层。** 对所有架构和实验都严格为正的 $\varepsilon_{\min}(G,\mathcal Q,\tau,\rho_{\rm edit})$ 不存在。对给定的实验，可以先判定最小冗余是否为零，再求出它的精确截距和逼近这个截距所需的资源阶。下列结果区分了三件事：标签存了什么，读者还能从哪些端口获取什么，以及在不改动旧响应的条件下，新响应究竟能向哪些方向移动。它们必须属于同一个系统、同一份标签和实际可见的记录。

### 一、反例没有把“编辑”退化成什么都不做

[ED0](#ed0) 的旧任务是延迟精确取回任意一位公平符号。$n$ 位恰好需要 $2^n$ 个标签。存下符号本身，每一位未来的响应都可以沿该符号给定的方向独立调整。一次有界的参数修改能把指定位置的符号判决反转，同时保持所有旧输出和其他位置逐点不变。更强的 [ED0a](#ed0a) 让新任务真的需要一次有价、相关的测量和一次带噪声的相位观测。此时信息净收益严格为正，停止证书正确，修订后的均方误差严格下降，仍然不必增加标签。反过来，若保护条件消掉了唯一需要的方向，任意多标签也救不了这个编辑。

真正可检验的判据是 [GE5](#ge5)。在旧系统达到最低码率的所有后验分解中，找出保护约束下可实现的最大新收益 $\Psi(\rho)$。所需收益 $B$ 不超过它，冗余为零；超过它且联合任务可行，冗余严格为正。这里先得到紧致菜单上的变分结论。只有满足 [GE2–GE4](#ge2) 等编码定理的条件，才能把该数值认作实际固定长度标签的渐近代价。一个可被读者看见的随机种子不能替代编码器的私有随机性。

### 二、为什么一个信息证书不能自动批准一次决策

令 $p$ 是当前后验，$X$ 是某一棵实际续读树在停止时的后验，$a_0$ 是当前贝叶斯动作。包括拒答在内的有限损失表给出
$$
 I=E D(X\Vert p),\qquad
 \Delta=E\max_a X\cdot(\ell_{a_0}-\ell_a).
$$
第一式衡量对数分数，第二式衡量决策损失的下降。即使没有一片叶子离开旧动作的最优区域，第一式也能严格为正。此时第二式恰好为零。[DR1–DR3](#dr1) 给出固定信息量、似然比直径和决策区域下的尖锐上下界；[DR4](#dr4) 给出对所有非负读价成立的充要条件：比较每棵树的期望访问向量和收益所生成的两个锥。两个停止区域一致，仍不足以保证执行信息最优的那棵树不会亏损，[DR4a](#dr4a) 给出了严格反例。

**拒答的分母不能省略。** 初始覆盖率为 $a_0$、已作答样本的条件错误率为 $x_0$，拒答代价 $0<c\le1/2$，类别数 $m$，满足 [DR5](#dr5) 的条件。对给定的新增信息 $s>0$，在所有符合这些统计量的初始实验及其细化中，最终“错误且作答”的概率与“作答条件下的错误率”有相同的最大值
$$
 W^*(s)=\min\!\left\{a_0 x_0+(1-a_0)c,\ \frac{c(H_*-s)}{h(c)}\right\},\qquad
 H_*=a_0[h(x_0)+x_0\ln(m-1)]+(1-a_0)\ln m .
$$
二者各自的增量却要分别减去 $a_0 x_0$ 和 $x_0$。最坏情形可由最终全部作答实现。固定一个已有传感器，或改变平局时的拒答约定，得到的是另一道题。这里的反例由后验构造证明，不是把 B73 的一次观测频率误读为一般定律。

[BK1](#bk1) 将树上的收益和改变参考概率律所付的 KL 代价放进同一优化。固定真实条件律，得到 [BK6](#bk6) 的付费停止递推；选择乘积参考律、首次访问分数和指数补偿，得到 [BK7](#bk7) 的自适应读下界。二者共用一个势函数，不意味着二者的最优策略相同。[BL1–BL6](#bl1) 进一步说明：可让任意严格子集都看不到目标，却在最后一读实现整个后验实验。条件总相关量 $\delta$ 能限制其中的收益，不能单独限定需要看多远。[GR1](#gr1) 还给出了另一个尖锐边界：二元目标、两次免费读取、条件独立时，贪心信息量对最优自适应信息量的最坏比值下确界是 $3/4$。有小的根节点条件总相关预算时，最优阶的加性修正仍能保留这个端点。这里比较的是信息，不是分类准确率。在恰好用尽相关预算时，有限端口甚至可能缺失圆周端口可实现的整段风险边界。

**怎样从一个净值判断最坏损失？** 在 [RG3](#rg3) 中，固定实验，允许对每个历史和下一读分别定价。同一条边对所有策略收费相同。若信息最优净值是 $s$，按比例 $\lambda>0$ 把费用换成决策单位，给每棵树记 $d_i=\Delta_i-\lambda I_i$。真正执行信息最优树的最坏决策净值是 $\lambda s+\min_{I_i\ge s}d_i$，可能为负；如果允许重新选取风险最优树，则最坏净值是这个数的正部。前者回答“执行它是否安全”，后者回答“是否存在值得执行的方案”。

[PC2](#pc2) 解决了另一个问题：给定单条记录的对数似然比直径上限 $B$，在二元判错损失下，能否先选一个对所有先验都合适的换算比例？对每个有限的 $B>0$，最好的统一换算仍比按先验调节有更大的最坏后悔值。$B$ 很小时，前者为 $B/8+O(B^3)$，后者为 $(\sqrt2-1)^2B/2+O(B^3)$。不限制直径时两者才在此模型中同为 $\ln(5/4)/(2\ln2)$。这个分离只用条件独立的传感器就能出现。

**中断以后再接手，和一直从头执行不同。** [RG6–RG7](#rg6) 对下文的奇偶校准面板，要求覆盖所有外部给定的未完成前缀和所有先验。取 $\beta=3/5,t=2/5$，即使能展望所有剩余读取，最好的固定每读纳特价格在面板很长时仍产生约 $.07005$ 的最坏决策损失差；若展望比面板短，至少为 $.2$。按剩余步数调价且展望充分时误差为零。若只要求从根节点启动后实际到达的路径正确，则固定价格也能做到。这就解释了为什么需要先说明停止证书的适用范围。

### 三、四项代价怎样同时进入一个下界

在 [FW1](#fw1) 中，同一标签同时服务于双存储库的擦除位、付费校准判决及其受保护的后续修订。端点误差限为 $p,q$，双库基准率为 $r_{\rm pair}=2\ln2-h(p)-h(q)$。以 $M$ 为标签、$S$ 为两库原始数据、$R$ 为公共随机性，$H(M\mid S,R)$ 是给定两库以后标签还能携带的信息。[GE1](#ge1) 用两个顺序相反、各自归一化的参考律记账：校准后验的信息和局部读取所需的偏离乘积律的代价必须**相加**。各算一次标签长度再取最大值，会漏掉这条约束。

固定读配额时，联合门槛是 [FW7](#fw7) 中带编辑和不带编辑的两个最优值之差。每个最优值至多需要三个后验幅值与读停模式组合。[FW8](#fw8) 给出严格正的例子，区间为 $[0.0039249260453,0.0039249260454]$ 纳特每位置。固定这些目标，允许块长 $n$ 充分大，在此门槛之上再有每位置 $s$ 纳特的余量，非临界双库的必要读深和可达读深同阶，均为 $s^{-1}\ln(1/s)$。原双库的 $\varepsilon$ 则是**固定标签预算下的端点误差余量**，不是这些纳特。[AR1–AR3](#ar1) 分别证明非临界阶和临界上下界、全长对数代价，以及一棵树适应不同中断预算时针对同一标签的最优通用膨胀因子 $4$。

### 四、读取顺序和编辑几何都会改变答案

设 $L=K-d$ 是扣除整组校准面板后剩下的硬预算，$f_n(j)=\ln(e j_n)/j_n$，$j_n=\min(n,\max(1,j))$；$\Delta(P)$ 是 $P$ 个导频之后输出坐标系的后验均方误差。在 [SC4](#sc4) 的指定正价格接触点、充足展望和小余量区间，按顺序先交付旧判决时，扣除干净基准及联合截距后的最小额外码率同阶于
$$
 \vartheta+(z-\rho_{\rm edit}\sigma)_+^2+
 \min_{0\le j\le L}\{f_n(j)+\Delta(L-j)\}.
$$
$\vartheta$ 是原始观测的单元最小判错率，$\sigma$ 是保护子空间上可用响应的尺度。这里的整数拆分不是先验规定，而是从任意按序策略的同一个读深分位数推出的。若允许先试读导频，再按置信程度分配资源，[FI1](#fi1) 在明确保留旧判决的正误差余量时，把最后一项变成 $f_n(L)+\Delta(L)$。它没有重复使用一个探针：只在少数相位难辨的路径上追加导频、放弃通常的双库读深。[FI5](#fi5) 给出两个额外码率相差无界倍数的序列。

**如果旧服务一步都不能退让呢？** 用 $h=b+\tau-q$ 表示实际交付时相对全读端点允许多出的错误率。[ZR1](#zr1) 不再固定这项余量。它取前 $L-j$ 个导频产生的后验方差中最小的 $1-h$ 概率质量，**积分而不重新归一化**。这部分路径可留出 $j$ 次双库读取；其他路径允许继续测相位。$h=0$ 时，自由交错与强制顺序的最优额外码率恢复同阶。[ZR5](#zr5) 的例子使用干净双库，$n=L$、$H\ge d\ge2$ 且 $d$ 固定、$\beta=3/5$、$\lambda=1$、$\xi=0$（相切情形另取 $\eta=0$）。此时若二元相位每读能量为 $\ln L/(kL)$，余量 $h=L^{-\alpha}$，在正价格接触点 $k=1$、在下述相切点 $k=2$。固定 $\alpha>0$ 时，$\alpha<1/k$ 可达 $\ln L/L$ 阶，$\alpha\ge1/k$ 则回到 $(\ln L)^2/(L\ln\ln L)$ 阶。

若旧最优方案恰好能满足理想修订，结果又不同。[QC2](#qc2) 的原接触幅值 $z$ 满足 $(z-t)\Phi'(z)=\Phi(z)$。此时把新增收益要求、坐标系误差、半径短缺的平方先相加，再平方，才得到主导码率代价。因此已知坐标系、目标不变时可出现 $(z-\lambda)^4$，而不是 $(z-\lambda)^2$。这条系数定理针对固定导频配置；[QC3](#qc3) 另证两种读序下统一的有限长度资源阶。[SC7](#sc7) 的可行性检查还解释了为什么相位观测太弱或半径太小时，不能照搬局部展开。

### 五、群作用何时免费，何时昂贵

若一个物理单元与一个商空间符号能逐次双向模拟，则每条路径只要原来的读取次数，[EQ1](#eq1) 不收取额外“维数税”。但在新的绝对参考系上返回一个等变向量，需要可辨识参考系。[GX2](#gx2) 对圆周给出 $P\Gamma\,\Delta(P)\to1/2$，对固定有限循环群给出指数精度区间。另一个问题是带载频偏移的旧窗口压缩：[EQ9](#eq9) 在时刻 $0,1,\sqrt2$ 各观测 $m$ 个独立私有符号，只在时刻 $1$ 延迟提问。在指定的固定能量和正码率条件下，决定盲区和完全可见区的是 $m v_M/M^2$，其中 $v_M$ 是第 $M$ 次角谐波的后验功率。先把相位字母表变成连续圆周，和先让每个时刻的样本数增长，行为可以不同。

**中间尺度有一族极限，不是一条曲线。** 固定正采集预算 $m v_M/M^2\to a$、正码率及指定的均匀频偏先验。[CL3](#cl3) 还需要知道相位字母表大小 $M$ 在相邻两个 $(1+\sqrt2)$ 的整数次幂之间的相对位置。[CL7](#cl7) 证明每个 $a>0$ 都有不同子列极限。例如 $a=2$ 时，两条子列的归一化极限分别落在 $(.99319,.99345)$ 和 $(.99628,.99653)$；想达到 $.995$，所需样本数的主系数就不一样。这不是任意采样时刻的普适结论。另一个独立参考系的早停问题由 [PL1–PL4](#pl1) 解决；可充分分辨的离散相位在固定延迟比例下有 $1/4$ 的临界能量比例及明确的分位数修正。

### 六、把整张可编辑表换成一个真正共享的参数向量

[SL1](#sl1) 限制编辑者只知道要改的位置和极性。它**看不到**具体样本、标签、随机带和任何叶子。特征事先固定，对更新向量是实线性的。若每个位置都要能单独得到正收益、其他位置修订分支必须逐点不变，$n$ 个位置至少要有 $n$ 个可用实方向；只改一处不等于只需一个自由度。若受保护的旧分支仍完全不变，但允许其余修订输出合计有 $\mathcal L$ 的均方扰动，且 $D<n$，则 [SL4](#sl4) 的能量预算变为 $B_D=\mathcal L D/(n-D)$。在可对称化、点态响应范围至少为一的模型中，原收益目标 $u$ 精确替换为 $u+(u-B_D)_+^2/(4B_D)$；$B_D=0$ 时正收益不可行。

[SL5–SL7](#sl5) 给出有限长度的双向证据。例如在四个公平符号、两个可编辑方向和指定的扰动限额下，旧任务至少要三个标签，加入修订要求后恰好要四个。固定相同比例增长时，该例渐近每符号多花约 $.07975758$ 纳特。这和上面的双库面板是不同实验，不能把两个数相加。

**两个编辑限制不宜分别计价。** [UM1–UM2](#um1) 把上述秩、允许扰动量和响应半径放回有付费面板、局部读取、相位观测的同一系统。先检验即使多存标签也避不开的可行性条件，再求两种读取顺序下的码率阶。固定读配额且双库开销相对可忽略时，[UM3](#um3) 进一步给出相切情形的精确主项。设 $e=(z-\lambda)_+$、$l=(u-B_D)_+$。当 $l\le 2wze$ 时，半径的限制已经足以满足能量约束；当 $l\ge 2ue/z$ 时则相反。居中的情形要解一个二维投影：两种短缺一起计入的代价，严格大于二者中的较大值，又严格小于二者之和（两项都有效时）。这个量再与 $\eta+u\Delta$ 相加，最后平方。

**有限块长也能给出确切整数。** 在 [SF2](#sf2) 的独立符号例子中，$60\,000\,000$ 个公平符号、旧判决可靠度 $1/4$、要求修订收益 $3/16$，分别指定单点容许扰动或四点同时精确保留其他位置时，固定宽度二进制标签的最少位数均为 $11\,323\,325$。这不是最少标签**个数**，也不表示已构造可实际部署的巨大码本。

以上导读只解释结论与条件。下文在每个结果处给出定义、量词和证明；[验收矩阵](UMT_ACCEPTANCE_MATRIX.md) 区分无条件结果、限域结果、反例与未解问题。有限有理数检查不是一般极限定理的替代品。

---

<a id="master"></a>

## 1. An archive is a constrained split of one experiment

<a id="m1"></a>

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

<a id="m2"></a>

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

<a id="m3"></a>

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

<a id="m4"></a>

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

<a id="m5"></a>

### M5. A72 recovered with different denominators kept separate

Use deterministic encoding without public lotteries, permitting randomized decoder actions. Take a uniform four-letter class $00,01,10,11$. At row $H_i$ the conditional channel likelihoods across classes are $13/32$ at $i$ and $1/32$ elsewhere; at $L_i$ they are $19/128$ and $15/128$. The eight likelihoods at a fixed class sum to one. Questions ask first bit, second bit or their exclusive sum. An error costs one and refusal costs $7/16$. Subtract the best conditional risk at each row and question.

The high row's three costs in order (matching bit, opposite, refuse) are $(0,3/4,5/16)$ after subtraction, and the low row's are $(1/32,3/32,0)$. At either $D=1/4$ or $7/24$, a shared label for two different high rows fails: choose a separating question and average the two costs, at least $5/16$. Four labels suffice, using the indicated high action also on low rows. The product guarantee needs exactly sixteen labels on two positions: restrict to the high-high core and then use the product code. The mean criterion needs exactly four even for a joint decoder. The four repeated high pairs force four labels by asking the same separating question twice; storing the first index and refusing the second gives mean excess exactly $(1/32+5/16)/2=11/64$ in the worst case. Thus the three counts are $4,16,4$. These label counts by themselves do not optimize distortion at a fixed count. Nothing in M3 licenses replacing the mean task by a box cover.

<a id="m5a"></a>

**M5a (exact four-label distortion).** In fact the minimum worst mean excess with four labels at length two, even with a joint decoder, is **$15/88$**. For the upper bound store the first index. At the first position answer the indicated bit with probability $10/11$ and otherwise refuse; at the second always refuse. Both types of first row cost $5/176$ and the worst second cost is $5/16$.

For the lower bound suppose the worst mean is $D<15/88$. Two high-high words differing in both indices cannot share a label: separate the two values at each coordinate and take their mean across words and positions, at least $5/16$. Hence each label on the $4\times4$ high-high square is contained in a row or a column (once two entries differ along one axis all entries must agree on the other). Four labels force full parallel rows or full parallel columns since the classes are disjoint and each has size at most four. Transpose if needed; label $i$ contains the full row with first symbol $H_i$.

Fix any question pair at label $i$. The maximum second high cost is at least $5/16$, so the first high cost is at most $\eta=2D-5/16<5/176$; necessarily $\eta\ge0$. The decoder puts probability at least $1-16\eta/5>10/11$ on the matching first bit. Every second high cost is at most $5/16+\eta$ and thus at least $5/16-\eta$ by pairing with a high row giving the opposite answer. If $(L_j,H_t)$ were assigned to $i\ne j$, choose a separating first question. Its first cost exceeds $15/176>2\eta$, a contradiction. Thus every $(L_i,H_t)$ is assigned to $i$. Its first cost now exceeds $5/176$, and for some $t$ its second cost is at least $5/16$. This contradicts $D<15/88$. Only the marginals of any joint randomized report were used. $\square$

---

<a id="transfer"></a>

## Theorem I-A. From log score to decisions, with sharp boundaries

<a id="dr1"></a>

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

<a id="dr1a"></a>

**DR1a (necessity of the output count).** For every $m\ge2$ use uniform prior and just two loss columns, the unit vectors $e_1,e_2$, with Bayes risk $\min(x_1,x_2)$. Use the unrestricted posterior simplex. By the entropy chain rule and the entropy chord,
$$
 H(x)\ge (x_1+x_2)h(x_1/(x_1+x_2))\ge2\ln2\min(x_1,x_2),
$$
omitting a zero-mass term. Equality throughout requires a simplex vertex or $(e_1+e_2)/2$: the mass on the pair is zero or one and any outside mass is concentrated, while strict concavity gives the three chord contacts inside. At information $s=\ln m-(\ln2)/m$, gain is therefore at least $1/(2m)$. For equality the mean and entropy identities prescribe mass $1/m$ on the midpoint, $1/(2m)$ on each of the first two vertices and $1/m$ on each other vertex. These weights work and all are necessary, proving exact sharpness of $m+1$.

<a id="dr2"></a>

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

<a id="dr3"></a>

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

<a id="dr3b"></a>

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

<a id="dr4"></a>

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

<a id="dr4a"></a>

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

<a id="dr5"></a>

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

<a id="dr6"></a>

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

---

<a id="bellman"></a>

## Theorem I-B. A Bellman potential with a price for change of law

A reader selects a **tree** using observed data only. A reference-law comparison assigns a **price to changing the experiment**; it does not give the reader the hidden state. Keeping these two optimizations separate will also tell us when missing joint information makes a stopping decision impossible.

Throughout BK1–BK6, $T$ has prior $p$ on a finite support of size $m$, and $Y=(Y_1,\ldots,Y_n)$ has a finite joint law with $T$. The reader may stop, or read an unused column $i$ for cost $c_i\ge0$, to depth at most $k\le n$. A history $h$ lists addresses and outcomes; $U$ denotes its unread set. Independent reader coins may be fixed first and averaged last. All posteriors and expectations in a real experiment use its **true joint law**. Logs are natural. A cost in a mixed objective is in the units of that objective.

<a id="bk1"></a>

### BK1. Exact potential, including stopping

In BK1 take the supremum over deterministic trees. An independent reader tape is fixed before the tilt and averaged afterwards, not distorted for free. All state-indexed log ratios, tilts and maxima in BK1–BK6 are formed only on the **starting node's posterior support**, and summands of zero actual mass are omitted before using any log ratio. A discarded state need not have a row dominated by the current output marginal.

Let $Q_t$ be any reference law of $Y$ given $T=t$, $q$ the starting posterior, and $\pi$ a finite-depth tree including its terminal reports. Let $F_\pi(t,Y)$ be the sum of finite edge rewards $f_i(t,h,z)$, including negative costs, and a finite terminal reward $g(t,h,d)$ for report $d$. The family of reports need not be finite if rewards are uniformly bounded above and each fixed tree has finite rewards. For example take
$$
 g(t,h,d)=u\log(d_t^{\rm prob}/q_t)
  +v[\ell(t,a_0)-\ell(t,d^{\rm act})],\qquad u,v\ge0 ,
$$
where $a_0$ is a starting Bayes action, $\ell$ a bounded table, and probability reports are strictly positive on the starting support. The denominator $q_t$ stays frozen along the path. At a leaf with posterior $x$, the supremum of the expected log term is $uD(x\Vert q)$: the shortfall is $uD(x\Vert d^{\rm prob})$, and zero entries can be approximated by positive reports. Thus expected terminal utility is precisely a weighted sum of information and Bayes-risk reduction after optimizing reports. Refusal, when available, is just another action.

For every $\lambda>0$ define
$$
\begin{aligned}
 \mathfrak B_\lambda(Q,q)
 &=\sup_{\pi,L}\sum_t q_t
     [E_{L_t}F_\pi(t,Y)-\lambda D(L_t\Vert Q_t)]\\
 &=\sup_\pi\sum_t q_t\,\lambda\log E_{Q_t}\exp(F_\pi(t,Y)/\lambda).
\end{aligned}
\tag{BK1}
$$
Here $L_t\ll Q_t$ ranges over full word laws. The second line is exact: at fixed $\pi$, for each $t$ the difference from its first-line objective is $\lambda D(L_t\Vert Q_t^*)$, where $Q_t^*\propto Q_t e^{F_\pi/\lambda}$. KL is nonnegative by $-\log x\ge1-x$; factoring a density ratio into marginal and conditional ratios proves its chain rule. Hence forgetting variables cannot increase KL. In particular only the transcript law need be tilted: keep the conditional reference law on the unseen coordinates.

The same potential has a recursion. Write $x$ for the running posterior, $Q_{i,h}^t$ for a reference conditional row, $r$ for the remaining reads, and $V^t$ for a candidate row dominated by it. Write $s_z=\sum_t x_tV^t(z)$ and $x_t^z=x_tV^t(z)/s_z$ when $s_z>0$. The stop value is $G(h,x)=\sup_d\sum_t x_tg(t,h,d)$. Take the maximum of this and, for every $i\in U$, the quantity
$$
 \sup_V\left\{
 \sum_{t,z}x_tV^t(z) f_i(t,h,z)
 -\lambda\sum_t x_t D(V^t\Vert Q_{i,h}^t)
 +\sum_{z:s_z>0}s_z\,\mathfrak B_{\lambda,r-1}(h+i=z,x^z)
 \right\}.
$$
At $r=0$ or $U=\varnothing$ only the stop is allowed. To prove the recursion, split transcript KL at the first read and optimize each descendant on its own cylinder. Conversely prescribed kernels on disjoint cylinders give a path law, extendible to full words by reference conditionals. Rows on null states are immaterial. The address is chosen once for the history, **not** once for each $t$. This proves both directions also for history-dependent reference conditionals of a consistent full law (or an extension on the fixed tree).

Suppressing changes of law ($V^t=Q_{i,h}^t$), with $Q$ now the true experiment, gives the ordinary paid Bellman equation. In the log-only case let $\Delta_i(h)=I(T;Y_i\mid h)$ and $N_r$ denote optimal net value relative to stopping immediately. Then

<a id="bk1a"></a>

$$
 N_0=0,\qquad
 N_r(h)=\max\{0,\max_{i\in U}[\Delta_i(h)-c_i+E(N_{r-1}(h+i)\mid h)]\}.
 \tag{BK1a}
$$
Indeed $E D(x^z\Vert q)=D(x\Vert q)+I(T;Y_i\mid h)$, by inserting $x_t$ in the ratio. For a decision table substitute its one-step conditional Bayes-risk drop; these drops telescope too. In the other direction, **any** actual tree reward above a reference value forces expenditure:

<a id="bk1b"></a>

$$
 \sum_t q_t D(P_t\Vert Q_t)\ \ge\
 \sup_{\lambda>0}\frac{E_P F_\pi-\mathfrak B_\lambda(Q,q)}{\lambda}.
 \tag{BK1b}
$$
Here $P$ uses the same starting posterior. BK4 and BK7 below give different, compatible evaluations of this same cut.

<a id="bk2"></a>

### BK2. Sharp ambiguity bounds with all single-column tables fixed

Fix the prior $p$ and single-column rows $W_i^t=P(Y_i\in\cdot\mid t)$, and now use $Q_t=\prod_iW_i^t$. Put
$$
 K(L)=\sum_t p_tD(L_t\Vert Q_t),\qquad
 z_{tiz}(L)=p_t\{L_t(Y_i=z)-W_i^t(z)\}.
$$
For $\delta\ge0$ the ambiguity class $\mathcal A=\{L\ll Q:z(L)=0,\ K(L)\le\delta\}$ is nonempty, compact and convex. Indeed it contains $Q$; on the reference support $x\log x$ is continuous at zero and convex. For $z(L)=0$ the cost $K(L)$ is the **conditional total correlation**, the sum of the conditional column entropies minus the conditional full entropy, by expanding the logs.

For any fixed real payoff $F(t,Y)$ the following is an exact finite-dimensional formula:
$$
\begin{aligned}
 \mathcal D(F)&:=\max_{L\in\mathcal A}E_L F\\
 &=\inf_{\lambda>0,\ \nu}\left\{
 \lambda\delta+\sum_t p_t\left[
  \lambda\log E_{Q_t}\exp\!\left(\frac{F(t,Y)+\sum_i\nu_{tiY_i}}{\lambda}\right)
  -\sum_{i,z}W_i^t(z)\nu_{tiz}\right]\right\}.
\end{aligned}
\tag{BK2}
$$
The multipliers $\nu$ are arbitrary real arrays. The formula is BK1 for a fixed payoff with extra marginal prices; unseen rows in this expression can be integrated after the stop, with **no** additional physical reads.

**Proof.** Weak duality follows by adding $\nu\cdot z(L)$ and $\lambda(\delta-K(L))$ to a feasible payoff, then using BK1. For the reverse, the set of triples
$$
 (z(L),s,w),\quad s\ge K(L),\quad w\le E_L F
$$
over the unrestricted reference-support simplices is convex and closed by compactness of the simplices. For $b>\mathcal D(F)$, the point $(0,\delta,b)$ lies outside. The vector from its nearest set point to it strictly separates it from the set: a nearest point exists by restricting to a large closed ball, and differentiating squared distance along each segment proves the separating inequality. The coefficient of $s$ is nonpositive and that of $w$ nonnegative by unboundedness in those directions; the latter is strictly positive since $(0,\delta,E_QF)$ is in the set. Normalize the coefficients to $(\nu,-\lambda,1)$. Then $b$ exceeds the supremum of $E_L F+\nu\cdot z(L)+\lambda(\delta-K(L))$. If $\lambda=0$, arbitrarily small positive prices give the same limit since $K$ is bounded here. Use BK1 and let $b$ decrease to $\mathcal D(F)$. This covers $\delta=0$ without any strict-interior assumption. $\square$

Here is a two-sided version for **strict continuation**. Suppose at least one first read is allowed. Use trees $\pi$ forced to read at least once, with subsequent stopping allowed, and payoffs relative to stopping at the root. Write $V(L)=\sup_\pi E_LF_\pi$. Then

<a id="bk2a"></a>

$$
 \sup_{L\in\mathcal A}V(L)=\sup_\pi\mathcal D(F_\pi),\qquad
 \min_{L\in\mathcal A}V(L)=
 \sup_\mu[-\mathcal D(-\textstyle\sum_\pi\mu_\pi F_\pi)] ,
 \tag{BK2a}
$$
where $\mu$ ranges over finite mixtures of forced trees. In the second formula **average the payoffs before exponentiating**; the experiment cannot change with the private tree draw. The first equality interchanges two suprema, not a supremum and an infimum. For the second, $V$ is lower semicontinuous as a supremum of continuous functions, so has a minimum. For $b$ below that minimum, the open sets $\{L:E_LF_\pi>b\}$ have a finite subcover. Their finite payoff vector has a compact convex image disjoint from the orthant with all coordinates at most $b$. The nearest-pair argument just used separates the two sets strictly, with nonnegative normal toward the image (the orthant extends to $-\infty$). Normalize that normal to sum to one. This yields a mixture guaranteeing more than $b$ for every $L$. The opposite inequality is immediate.

Consequently stopping is optimal in every compatible world exactly when the first quantity is nonpositive; continuation is strictly profitable in every world exactly when the second is positive. Between these tests there is a real distinction between a tie and a strict reversal. This is an exact ambiguity theorem, not an assertion that the optimizations are cheap. It applies directly to decision rewards as well as to nats.

<a id="bk3"></a>

### BK3. Remaining entropy budget, including rare histories

Return to a fixed true law $P\in\mathcal A$. At a positive history $h$ write $q=P(T\mid h)$, $U_i^t=P(Y_i\mid t,h)$ for an unread row, and
$$
\begin{aligned}
 R(h)&=\sum_t q_tD(P_{Y_U\mid t,h}\Vert\textstyle\prod_{i\in U}W_i^t),\\
 a_i(h)&=\sum_tq_tD(U_i^t\Vert W_i^t),\qquad
 C(h)=\sum_tq_tD(P_{Y_U\mid t,h}\Vert\textstyle\prod_{i\in U}U_i^t).
\end{aligned}
$$
All sums omit null states. Inserting the current product rows and then expanding at any next column gives
$$
 R=C+\sum_{i\in U}a_i,\qquad
 R(h)=a_i(h)+E[R(h+i)\mid h].
 \tag{BK3}
$$
In particular, at any bounded interruption $\sigma$, $E R(H_\sigma)$ plus the expected sum of the $a_i$ already charged equals $R(\varnothing)\le\delta$. This follows by summing the recursion on nodes reached before stopping. It is an average, not a bound of $\delta$ on every reached node.

In fact put $v=P(h)$, $u=Q(h)$, $q^0=Q(T\mid h)$ with $Q=p\prod_i W_i^T$; use the cylinder with the reader coins fixed. Since reads never repeat, under $Q$ the unobserved rows still have their original laws conditional on $T,h$. Splitting KL at the event and then at $T$ gives, with $d$ binary KL,
$$
 \delta\ge d(v\Vert u)+v[D(q\Vert q^0)+R(h)].
$$
The infimum of $d(v\Vert u)+vx$ over $v$ is $-\log(1-u+ue^{-x})$ by the two-point tilt. Hence, without $v$, when $u>1-e^{-\delta}$,

<a id="bk3a"></a>

$$
 R(h)\le-\log\!\left(1-\frac{1-e^{-\delta}}{u}\right)-D(q\Vert q^0).
 \tag{BK3a}
$$
The posterior term may be dropped. For smaller $u$ this inversion gives no finite bound. No product posterior may replace the true one just because $\delta$ is small.

<a id="bk4"></a>

### BK4. One price for information and a path observable

Fix $h$, put $r_i=\sum_tq_t W_i^t$, and **freeze** these reference output laws until the end of the continuation. For each unread column let $f_{it}(z)$ be a bounded score. For an arbitrary depth-$r$ continuation, $J$ is its information about $T$ given $h$, $M$ its expected sum of scores, $C_\pi$ its expected cost, and $H'$ its terminal history. For $u\ge0$, $s\in\mathbb R$, $\lambda>u$ define
$$
 b_{it}(u,s,\lambda)
 =(\lambda-u)\log E_{W_i^t}\exp
  \left(\frac{u\log(W_i^t/r_i)+s f_{it}}{\lambda-u}\right).
$$
The ratios in this expectation are evaluated only on positive row entries. Let $S_j$ sum the $j$ largest positive entries of a list, padding by zeros. Then
$$
 uJ+sM-C_\pi+\lambda E[R(H')\mid h]
 \ \le\ \lambda R(h)+\sum_tq_t S_r\big((b_{it}-c_i)_{i\in U}\big).
 \tag{BK4}
$$

**Proof.** At a later node let $x$ be the posterior and $V^t$ the actual next row. The one-step information is at most $\sum_tx_tD(V^t\Vert r_i)$, with gap $D(\sum_tx_t V^t\Vert r_i)$. For each state,
$$
 uD(V^t\Vert r_i)+sE_{V^t}f_{it}-\lambda D(V^t\Vert W_i^t)
 \le b_{it},
$$
by splitting the log ratio at $W_i^t$ and applying BK1 with price $\lambda-u$. Charge the KL terms by BK3. Conditional on $T=t$ the remaining row scores minus costs along any path are at most the sum of the $r$ largest positive ones, since each address is used at most once. Averaging gives the result. The proof works for any true continuation law relative to the frozen product. In particular it is a Bellman upper bound for the distorted-kernel game, not an independence assumption about the physical reader. $\square$

Both signs of $s$ are allowed. To use the result as a converse, retain the terminal residual or drop it, subtract the row sum, and divide by $\lambda$ to lower-bound the necessary initial KL. Charging separate full budgets for $J$ and $M$ is unnecessary.

<a id="bk5"></a>

### BK5. Recovery of the affine comparison with an adaptive optimum

Use zero costs in this paragraph. Let $V_r(h)$ maximize the continuation information, $m_h$ the support size of $q$, and $B$ a finite two-sided log-likelihood diameter of the **original** rows:
$$
 W_i^t(z)\le e^B W_i^{t'}(z)\qquad\text{for all }i,z,t,t'.
$$
Ignore common zero entries. For every $0<\eta<1$ put
$$
 C_\eta=\frac{1+\eta}{1-\eta}e^{2\eta B},
 \qquad b_\eta=1+\frac{1+C_\eta}{\eta}.
$$
Then, writing $\Delta=(\Delta_i(h))_{i\in U}$,
$$
 V_r(h)\le\min\left\{
 H(q),\ \sum_{i\in U}\Delta_i+C(h),\
 C_\eta S_{r m_h}(\Delta)+b_\eta R(h)\right\}.
 \tag{BK5}
$$
The first two bounds require no likelihood assumption. The first is immediate from nonnegativity of conditional entropy. For the second, the full vector determines the transcript; its information equals $\sum_i\Delta_i+C(h)$ minus the total correlation of $Y_U$ given $h$ without conditioning on $T$, by expanding all entropies.

**Proof of the third bound.** In BK4 set $u=1,s=0,\lambda=1+1/\eta$, so the score is
$$
 d^+_{it}=\eta^{-1}\log E_{W_i^t}(W_i^t/r_i)^\eta .
$$
Write $d^-_{it}=-\eta^{-1}\log E_{W_i^t}(W_i^t/r_i)^{-\eta}$. For $e_{it}=D(U_i^t\Vert W_i^t)$ and $g_{it}=D(U_i^t\Vert r_i)$ one has
$$
 d^+_{it}\le C_\eta d^-_{it}
 \le C_\eta[g_{it}+(1/\eta-1)e_{it}].
$$
For the last inequality compare $U_i^t$ to the normalized row $(W_i^t)^{1-\eta}r_i^\eta$ by KL. For the first, put $x=W_i^t/r_i$ and
$f_\alpha(x)=(x^\alpha-1-\alpha(x-1))/(\alpha-1)$.
Both $f_\alpha$ and its derivative vanish at one, and $f_\alpha''(x)=\alpha x^{\alpha-2}$. Since $x\le e^B$, integrating the second-derivative inequality on the segment from one gives $f_{1+\eta}\le C_\eta f_{1-\eta}$. Take expectation under $r_i$ and use $\log z\le z-1$ with the two denominator signs:
$d^+_{it}\le E_{r_i}f_{1+\eta}\le C_\eta E_{r_i}f_{1-\eta}\le C_\eta d^-_{it}$.

For each $t$ take the $r$ highest positive scores $d^+_{it}$ and union their index sets to obtain $A$ with $|A|\le r m_h$. The scores are nonnegative by convexity of $x^{1+\eta}$. Since
$$
 \sum_t q_tg_{it}=\Delta_i+D(\textstyle\sum_tq_t U_i^t\Vert r_i)
 \le\Delta_i+a_i
$$
by forgetting $T$, the row sum is at most $C_\eta[\sum_{i\in A}\Delta_i+\sum_i a_i/\eta]$. Now apply BK3 and BK4. When $R(h)=0$ all remaining rows are independent given $T,h$ and equal the original rows. One can use $D(W_i^t\Vert r_i)$ directly in the path argument, without a likelihood bound, giving $S_{r m_h}(\Delta)$. $\square$

Let $G_j$ be information collected by online greedy through exactly $j$ reads, maximizing the true one-step gain at each history, even if zero. Let $O_k$ be optimal adaptive information to depth $k$, $1\le k\le n$. Write $\rho_k(x)=1-(1-1/x)^k$ for $x\ge1$. If each column has at most $d$ outcomes, let $N_k=\min(n,\sum_{j=0}^{k-1}d^j)$. Then

<a id="bk5a"></a>

$$
 G_k\ge\max\big\{\rho_k(N_k)(O_k-\delta),\
 \rho_k(C_\eta m k)(O_k-b_\eta\delta)\big\}.
 \tag{BK5a}
$$
The first bound always applies. At $\delta=0$, even with zeros, one has $G_k\ge\rho_k(\min(N_k,mk))O_k$. For $k=1$ or $k=n$ greedy is optimal, since it either maximizes the only step or sees everything.

To prove this, append a simulation of an optimal depth-$k$ tree after a length-$j<k$ greedy prefix on the **same word**, reusing known columns and feeding the simulated tree only its own transcript. The combined record contains the optimal record, so $O_k-G_j\le E V_k(H_j)$. Any depth-$k$ tree uses at most $N_k$ distinct columns over all its nodes at a fixed start. Restrict the second BK5 bound to their union; conditional total correlation on a subset is at most $C(h)$ by forgetting variables. This gives a bound $X\max_i\Delta_i+Y R(h)$ with $(X,Y)=(N_k,1)$. The third bound gives $(C_\eta m k,b_\eta)$ instead. Taking expectations and using BK3,
$$
 O_k-G_j\le X(G_{j+1}-G_j)+Y\delta.
$$
Iterate from $G_0=0$. Only the proof appends a tree, and the same penalty enters the affine target $O_k-Y\delta$ rather than being added once per greedy read.

<a id="bk5b"></a>

#### BK5b. Dropping likelihood bounds: an unavoidable logarithm

Allow arbitrary rows, including different supports. For $0<\theta,\eta<1$ put
$$
 L=m\theta(1+\ln(1/\theta)),\quad
 C=\frac{1+\eta}{1-\eta}\theta^{-2\eta},\quad b=1+(1+C)/\eta.
$$
Then
$$
 V_r(h)\le L+C S_{r|K|}(\Delta)+bR(h),\qquad
 G_k\ge\rho_k(Cmk)(O_k-b\delta-L),\qquad K=\{t:q_t\ge\theta\}.
 \tag{BK5b}
$$
In particular for $0<\delta<m$, taking $\theta=\delta/m$ and $\eta=1/(2+\ln(m/\delta))$ gives $C\le3e^2$ and an $O(\delta(1+\ln(m/\delta)))$ penalty, without any dependence on alphabet sizes of the columns, number of ports, depth or minimum state mass. For any fixed $\epsilon>0$ the same order holds with $C\le 1+\epsilon$ and a constant depending on $\epsilon$: take $\eta=\min(1/4,\ln(1+\epsilon)/4)/(2+\ln(m/\delta))$ and use $\ln((1+\eta)/(1-\eta))\le3\eta$.

**Proof.** Mark each state outside $K$ individually and use a common mark inside. The mark entropy is at most $L$, because $-q(K)\ln q(K)\le1-q(K)$ and $u(1+\ln(1/u))$ increases up to one. For the transcript $Z$, the information left after this mark, weighted by $q(K)$, is at most
$$
 \sum_{t\in K}q_t D(P_{Z|t,h}\Vert P_Z^{\rm ref}),
$$
by subtracting the output divergence. The reference uses the same tree under independent frozen mixtures $r_i=\sum_t q_t W_i^t$ from **all** states at $h$. Empty $K$ just gives the mark bound. For kept states $W_i^t/r_i\le1/q_t\le1/\theta$, and $f_{1\pm\eta}$ in BK5 extend continuously to zero. Thus the $d^+,d^-$ argument applies with $C$ in place of $C_\eta$, evaluating negative powers only on positive row entries (equivalently sum $(W_i^t)^{1-\eta}r_i^\eta$). Apply the path inequality of BK4 to these divergences, keeping just the KL charges on $K$, which are at most $R(h)$. The union of selected addresses now has size at most $r|K|$. After the score comparison extend the nonnegative $g,e$ sums to all states. BK5's mixture identity gives $C[S_{r|K|}(\Delta)+\sum_i a_i/\eta]$ for the row sum, proving the first inequality. The same prefix recurrence as BK5a gives the second with additive $L$ in the target, not $kL$. $\square$

<a id="bk5c"></a>

**BK5c (sharp order).** For any fixed $c>0$ independent of the number and alphabet sizes of the columns, a universal inequality $G_2\ge cO_2-E(\delta)$ on binary targets requires $E(\delta)=\Omega_c(\delta\ln(1/\delta))$ as $\delta\downarrow0$. This concerns a nonvanishing comparison factor, not the alphabet-dependent first term of BK5a.

Take $T\sim\mathrm{Ber}(p)$, an independent uniform $J$ on $d\ge3$ indices, and observe ports $Y_0=J$ and $Y_i=1_{\{T=1,J=i\}}$ for $1\le i\le d$. Given the target the joint entropy equals $\ln d$, while the extra marginal entropies sum to $\delta=p\,d h(1/d)$. The optimal policy reads the selector and then its designated indicator, obtaining $O_2=h(p)$. Greedy takes an indicator first as its gain is positive and the selector's zero. A hit identifies $T$. After a miss the target mass is $q=p(d-1)/(d-p)$. The selector gain is at most $q\ln(d/(d-1))$ by comparison with the uniform output, since its rare-state row is uniform on the other $d-1$ sites. Each unused indicator gives
$h(q/(d-1))-q h(1/(d-1))$, larger for all sufficiently small $p$ at fixed $d$. Thus greedy learns whether there was a hit among two indices; the location of any hit cannot further inform the known target. It gets $G_2=h(2p/d)-p h(2/d)$, with $G_2/O_2\to 2/d$ by $h(u)=u\ln(1/u)+O(u)$. Take $d>2/c$. Every small $\delta$ is realized by the linear formula for $p$, so
$$
 \liminf_{\delta\downarrow0}\frac{E(\delta)}{\delta\ln(1/\delta)}
 \ \ge\ \frac{c-2/d}{d h(1/d)}>0 .
$$
This also explains why the finite-diameter regime and the unrestricted one have different uniform error guarantees.

<a id="bk5d"></a>

#### BK5d. Sharp joint dependence on diameter, prior floor and conditional correlation

Fix two target states, horizon two, arbitrary finite alphabets and arbitrarily many finite ports. Let $0<\pi\le1/2$ be a lower bound on both prior probabilities, $0<d_0\le1/2$ a cap on conditional total correlation, and $0\le B\le\infty$ a cap on the one-column log-likelihood diameter, allowing holes at $B=\infty$. Write
$$
E_c(d_0,\pi,B)=\sup [cO_2-G_2]_+
$$
over these experiments and all maximizing greedy tie choices, with zero costs. For every fixed $0<c<7/16$,
$$
\boxed{\quad E_c(d_0,\pi,B)=
\Theta_c\!\left(d_0\left[1+\min\{B,\ln(1/\pi),\ln(1/d_0)\}\right]\right).\quad} \tag{BK5d}
$$
The constants are uniform in the three displayed budgets. This is a sharp order statement, not an exact finite minimax constant. The elementary argument here does not optimize the cutoff $7/16$. [GR1–GR4](#gr1) reach the sharp cutoff $3/4$, including equality, by a separate exchange argument. The lower construction at growing minimum works for every fixed $c>0$, depending on $c$ through the finite alphabet size.

**Proof of the upper bound.**

The diameter and budget cuts follow from BK5a and BK5b, respectively. For the first choose $\eta=a/(2+B)$ if $B$ is finite; for the second choose $\theta=d_0/2$ and $\eta=a/(2+\ln(1/\theta))$. By taking $a>0$ sufficiently small, the factor in either row estimate is at most $1+\epsilon$ for any fixed $\epsilon>0$, with $b=O_\epsilon(1+B)$ or $O_\epsilon(1+\ln(1/d_0))$. In the second case the mark bound has order $d_0(1+\ln(1/d_0))$. Here $\rho_2(4)=7/16$. Take $\epsilon$ small enough that $\rho=\rho_2(4(1+\epsilon))>c$.

For the prior cutoff let $p$ denote the prior vector. In the proof of BK5b keep the actual mark entropy $H(M_h)$ at a prefix with posterior $q$. Choose $\theta=t\pi^2$ with $0<t<1/4$. At every marked rare coordinate $q_i<\theta$,
$$
q_i\ln(q_i/p_i)+p_i-q_i
=p_i[1-v(1+\ln(1/v))]\ \ge\ \pi/4,
\qquad v=q_i/p_i\le1/4 .
$$
Use the limit at zero and $1-(1+\ln4)/4>1/4$. Every other contribution in this representation of KL is nonnegative. The mark entropy is at most the number of rare states times $\theta(1+\ln(1/\theta))$. Consequently
$$
H(M_h)\le\frac{4\theta(1+\ln(1/\theta))}{\pi}D(q\Vert p)
\le\kappa D(q\Vert p),\qquad \kappa=4t(3+\ln(1/t)).
$$
The last bound uses $\pi\le1$ and $\pi\ln(1/\pi)\le1$. The prefix expectation of this KL is $G_j$. With $\eta=a/(2+\ln(1/\theta))$, the retained-state cut has row constant at most $1+\epsilon$ and $b=O_{\epsilon,t}(1+\ln(1/\pi))$. Repeating the appended-tree comparison gives
$$
O_2-G_j\le 4(1+\epsilon)(G_{j+1}-G_j)+b d_0+\kappa G_j,\qquad j=0,1.
$$
Use $G_j\le G_2$ in the last term and iterate. This yields
$$
G_2\ge\frac{\rho}{1+\rho\kappa}(O_2-bd_0).
$$
Choose $t$ small enough to keep the prefactor at least $c$. Taking the least of the three valid penalties proves the upper bound. This proof would fail if the posterior floor at every reached node were silently replaced by the initial prior floor.

**Matching lower bound.**

Put $L=\min\{B,\ln(1/\pi),\ln(1/d_0)\}$. For bounded $L$ use two fair independent bits with target their parity through independent binary noise chosen to give information $d_0$, and an independent decoy. This is possible since $d_0\le1/2<\ln2$. All columns have diameter zero, conditional total correlation is exactly $d_0$, the two useful reads give $O_2=d_0$, and a greedy tie beginning with the decoy gives $G_2=0$. This explains the explicit tie quantifier.

For large $L$ fix an integer $d>\max(3,4/c)$ and set
$$
p=\max(\pi,d_0),\qquad s=d_0/(4dp),\qquad e=s/[d(\exp B-1)]
$$
with $e=0$ for $B=\infty$. Take $T\sim{\rm Ber}(p)$ and an independent uniform selector $J$ on $d$ sites. Readable columns are $J$ and $d$ indicators $Y_i$, conditionally independent given $(T,J)$ with
$$
P(Y_i=1\mid T,J)=e+s\mathbf1_{\{T=1,J=i\}}.
$$
Here $0<s\le1/(4d)$ and $0\le e\le s$ for large $L$. For finite $B$ the likelihood ratio on a one is $(e+s/d)/e=\exp B$, and the reverse ratio on a zero is at most two. Thus the actual diameter satisfies the requested cap, with strictly positive rows for finite $B$.

Let $r=s/(1-e)\le2s$. These observations can be generated by an independent Bernoulli-$r$ activation of the unique true indicator followed by independent false positives of probability $e$ on zeros. The exact conditional total correlation $\delta$ is
$$
\delta=p\,d I(J;Y_i\mid T=1)
=p[d h(e+s/d)-h(e+s)-(d-1)h(e)] .
$$
To see the first equality, the panel is independent given $(T,J)$ and the selector itself is observed as a column. Revealing the independent activation upper-bounds the one-indicator information by $r h(1/d)$. Hence $\delta\le p d r h(1/d)\le d_0$. Reading the selector and then its designated indicator gives
$$
O_2\ge h(e+ps)-h(e)-p[h(e+s)-h(e)]\ge ps(L-\ln4-1).
$$
Indeed $e/s\le \exp(-B)$ for large finite $B$, $p\le\exp(-L)$, and $1-e-ps\ge1/2$. Integrate the decreasing derivative of $h$ up to $e+ps$ to obtain at least $ps\ln(\exp(L)/(4s))$ in the first difference; the other entropy increment is at most $h(s)\le s(1+\ln(1/s))$.

Greedy must start with an indicator $Y_i$, since that gain is strictly positive and the selector's is zero. At each child every other indicator has the same conditional gain. For a fixed $j\ne i$, upper-bound the maximum at that child by the sum of the other-indicator and selector gains. Since $T,J$ are independent,
$$
G_2\le I(T;Y_i,Y_j)+I(T;J\mid Y_i)
\le I(T;Y_i,Y_j)+\delta/d .
$$
The last inequality follows by expanding $I(J;T,Y_i)$ in both orders. Before false positives the pair conveys just whether a hit occurred; the index of a hit does not further inform $T$. Data processing therefore gives
$$
I(T;Y_i,Y_j)\le h(2pr/d)-p h(2r/d)
\le (4ps/d)(\ln(1/p)+1).
$$
Alternatively, for finite $B$, compare to the pair law at $T=0$ and use convexity over selector values. Only two of the $d$ possible addresses change one marginal, so
$$
I(T;Y_i,Y_j)\le(2p/d)D({\rm Ber}(e+s)\Vert{\rm Ber}(e))
\le(4ps/d)(B+\ln d).
$$
The second term of the binary KL is nonpositive, $e+s\le2s$, and $1+s/e\le d\exp B$. Taking the smaller bound gives
$$
cO_2-G_2\ \ge\
ps\left[(c-4/d)L-c(\ln4+1)-(4/d)\ln d-2h(1/d)\right].
$$
Since $ps=d_0/(4d)$ this is at least a positive constant times $d_0 L$ once $L$ exceeds a constant depending only on $c$. Use the decoy construction for all smaller $L$. This completes both sides with no assertion that a fixed alphabet of two or a prescribed prior achieves the same unrestricted lower construction. $\square$

<a id="bk6"></a>

### BK6. Local paid stopping certificates

Suppose $r\ge1$ and $U\ne\varnothing$. Let $A_r$ be any upper bound on $V_r(h)$, for example BK5, using BK3a if needed. Choose any $\eta>0$ for the row bound below (the comparison in BK5 uses $0<\eta<1$). Use the same $d^+_{jt}$ as above. Then
$$
\begin{aligned}
 K_i&=\Delta_i-c_i+(1+1/\eta)(R-a_i)
     +\sum_t q_t S_{r-1}((d^+_{jt}-c_j)_{j\in U\setminus\{i\}}),\\
 \max\{0,\max_i(\Delta_i-c_i),L_{\rm known}\}
 &\le N_r(h)
 \le\min\{(A_r-\min_i c_i)_+,\,(\max_i K_i)_+\}.
\end{aligned}
\tag{BK6}
$$
Here $L_{\rm known}$ is any verified net value lower bound from a feasible policy. For one read the exact answer is $\max_i(\Delta_i-c_i)_+$. For no available reads it is zero.

Indeed any nonempty deterministic policy pays at least once. For its first choice $i$ use the true gain exactly. On all later reads the BK4 proof still works with the original $r_j$ frozen **before** the first choice. Average the remaining distortion cost by BK3 to get $R-a_i$, and for each $t$ take at most $r-1$ positive row surpluses. This gives $K_i$. If necessary replace $R-a_i$ by an upper bound on $R$. At $R=0$ use ordinary KL scores instead, with zero penalty. For finite $B$ one may replace each $d^+_{jt}$ by $B$ while also replacing $1+1/\eta$ by $1$: directly $D(V\Vert r_j)\le D(V\Vert W_j^t)+B$. These coarse cuts do not require the true posterior, but the $\Delta_i$ must still be true gains or correctly bounded in the required direction.

Evaluate BK1a on child intervals to obtain a new interval and intersect with the previous one. This is sound since maximization and expectation are monotone. With one-read base cases, $r-1$ additional expansions suffice for exactness. An upper bound of zero certifies stopping (possibly a tie); a positive lower bound certifies strict continuation. Otherwise the certificate is inconclusive. This recovers the information rule in nats. In `node_certificate` terminology, set `net_lower` and `net_upper` to valid endpoints for the optional net value. The triggers are `net_upper <= 0` for STOP and `net_lower > 0` for strict CONTINUE, not a sign test on the information alone. A risk certificate requires the corresponding reward or a transfer proved by DR4. The partial interval test characterizes a node, not the safety of executing the information-maximizing plan.

<a id="bk7"></a>

### BK7. Archive specialization: the adaptive first-visit and replay cuts

The other specialization takes $u=0$, so only an observable of the read process remains. Condition on arbitrary finite background $B_0$ and a possibly word-dependent side record $A$. The reference for a word $X=(X_e)_{e=1}^n$ is $Q=\prod_e Q_e$ conditional on $B_0$, not on $A$. Write
$$
 D_0'=E D(P_{X\mid A,B_0}\Vert Q).
$$
Assume this is finite. Given $A,B_0$, run any adaptive programs, allowing overlap and reuse. On the first visit to $e$ add a score $f_e(X_e)$ of absolute value at most $L$, chosen from the preceding transcript and background, with $E_{Q_e}f_e=0$. Let $Z$ be the sum and $\nu$ the expected number of distinct visits under the true law. Then
$$
 |E Z|\le L\sqrt{2\nu D_0'} .
 \tag{BK7}
$$
In particular if $\nu>0$, a measured drift $|EZ|$ forces a KL expenditure, or for a given expenditure forces a minimum number of fresh reads.

**Proof.** Reuse requires no extra edge. Conditional on the preceding reference transcript a fresh coordinate still has law $Q_e$. Its log moment $\log E_{Q_e}e^{s f_e}$ has value and derivative zero at $s=0$ and second derivative equal to a tilted variance at most $L^2$. Hence with edge reward $s f_e-s^2L^2/2$ and price one, each reference Bellman step has exponential moment at most one, even for predictable scores. Iterating from a zero terminal payoff gives $\mathfrak B_1\le0$ conditional on $A,B_0$. BK1b implies $sEZ\le D_0'+s^2 L^2\nu/2$ for both signs of $s$. Optimize, taking limits in zero cases. This use of compensated edges charges the **actual expected** fresh count rather than a worst-case union size. $\square$

Here is the replay form needed when the selection of whole programs depends on the data. Given $B_0$, fix depth-$k$ programs with visited sets $T_i(X)$, scores $h_i(X)\in[0,1]$, and nonnegative finite prices $\theta_i$ known from $B_0$. Use fixed centered coordinate functions $f_e$ (depending on $B_0$). Define
$$
 w_e=\exp\left(-\sum_{i:e\in T_i(X)}\theta_i h_i(X)\right),\quad
 K=E D(P_{X\mid B_0}\Vert Q),\quad
 \Theta=E\sum_i\theta_i,\quad H_\theta=E\sum_i\theta_i h_i(X).
$$
With $\nu=E\sum_e(1-w_e)$ one has

<a id="bk7a"></a>

$$
 \left|E\sum_e(1-w_e) f_e(X_e)\right|^2
 \le 2L^2\nu(K+\Theta-H_\theta),
 \qquad \nu\le\min(n,kH_\theta).
 \tag{BK7a}
$$
To prove it, draw conditionally independent replay flags $A_i$ with probabilities $1-e^{-\theta_i h_i(X)}$. Under the comparison law draw them independently of $X$ with probabilities $1-e^{-\theta_i}$. At $\theta_i>0$, writing $p_i$ and $q_i$ for these two probabilities, convexity gives
$d(p_i\Vert q_i)\le(1-p_i/q_i)\theta_i\le(1-h_i)\theta_i$
because $1-e^{-\theta_i h}$ is concave in $h$. Zero prices give zero cost. Expanding joint KL first at $X$ and then alternatively at $A$ shows $D_0'\le K+\Theta-H_\theta$. Replay only flagged programs in fixed order, retaining actual histories and counting each address once. Given the word, the inclusion probability of $e$ is exactly $1-w_e$. The expected count is at most $k\sum_i E p_i\le kH_\theta$. Apply BK7. No bound on visitors per column or independence of the flags from the **true** word was assumed.

#### The two-bank budget and the drift term

Replay uses a finite list of programs with finite prices. In the sampled-list application assume $0<\rho<\infty$, $0\le\mu<\infty$; the estimate is at a single time, not an evolution equation.

Take two independent uniform $n$-bit words and a joint label of at most $2^n$ values per fixed independent tape. Give the tape and label as $W$. XOR each word with its zero-read coordinate modes to form residuals $U,V$. Let $D_0,D_n$ be the average modal errors for a uniform coordinate and direction without, respectively with, the other word. Use $0<b<a<1/2$ with $h_{\rm bin}(a)+h_{\rm bin}(b)=\ln2$, where $h_{\rm bin}(x)=-x\ln x-(1-x)\ln(1-x)$. Set $A_*=h_{\rm bin}'(a)$, $B_*=h_{\rm bin}'(b)$, $\Lambda=A_*+B_*$. Compare each residual marginal given $W$ with independent bias-$a$ bits, and each conditional word given $W$ and the other word with independent bias-$b$ flips around its full-read coordinate modes. The sum of the four average KLs is

<a id="bk7b"></a>

$$
 2n[A_*(D_0-a)+B_*(D_n-b)]-2[H(U,V\mid W)-n\ln2].
 \tag{BK7b}
$$
Indeed a cross entropy at empirical average error $x$ against flip rate $y$ is $h_{\rm bin}(y)+h'_{\rm bin}(y)(x-y)$ per bit. Two applications of the entropy chain rule subtract twice the joint entropy. The latter is at least $n\ln2$ since the label removes at most $n\ln2$ nats and conditional XOR is invertible. In particular all four costs together are at most $2n\Lambda\varepsilon$ if $\max(D_0-a,D_n-b)\le\varepsilon$. This $\varepsilon$ is an **endpoint error** slack, not extra index bits.

For example let $B_0=(W,U)$ and replay on $V$, then reverse directions. For each direction use its conditional product reference and bounded centered scores, and call the left-hand expectation inside the absolute value of BK7a $M_j$, $j=1,2$. Let $\Theta,H_\theta$ now total the two directions. Summing BK7a by Cauchy–Schwarz gives the finite cut

<a id="bk7c"></a>

$$
 (|M_1|+|M_2|)^2
 \le 2L^2\min(2n,kH_\theta)
       [2n\Lambda\varepsilon+\Theta-H_\theta].
 \tag{BK7c}
$$
For the dynamic drift comparison choose a current conditional product $Q^t$, a fixed reset law $\pi_e$, and $f_e(x)=\pi_e(x)/Q_e^t(x)-1$ with uniformly positive reference atoms. These scores are centered. If a preliminary sampled list of mean size $n\rho$ is in the background and costs $\theta_i=\mu/\rho$ on this list, then $\Theta=n\mu$ and BK7a gives precisely
$$
 \left|E\sum_e(w_e-1)(\pi_e(X_e)/Q_e^t(X_e)-1)\right|
 \le L\sqrt{2n(K(t)+n\mu)},
$$
where $K(t)$ is the actual conditional KL given the list and background at that time. One must **not** replace it by the initial cost without a dynamical argument. This is the overlapping-tree drift estimate of the archive lower-bound method. It is not by itself the logarithmic read law; the remaining calibration and achievability arguments belong to the archive theorem.

<a id="bk8"></a>

### BK8. Sharp joint frontier when every shorter observation is blind

In BK8 a log-net value is mutual information minus expected price. For a fixed tree it is the **supremum** over strictly positive probability reports. An attaining tree does not imply an attaining strictly positive report at a leaf with posterior zeros. Regrets below use these optimized values unless a common report is explicitly required.

Fix integers $m\ge2$, $2\le k\le n$, a uniform target on $\mathbb Z/m\mathbb Z$, costs $0\le c_1\le\cdots\le c_n$, $C_k=\sum_{i=1}^k c_i$, and $\delta\ge0$. Optimize over **all finite column alphabets and joint laws** satisfying conditional total correlation at most $\delta$ and
$$
 T\ \text{independent of }Y_S\quad\text{for every }S\subseteq\{1,\ldots,n\},\quad |S|<k .
 \tag{BK8}
$$
The horizon is $k$, not $n$. In particular the single-column diameter is $B=0$. The reader's private or public randomization is independent of the experiment; it does not reveal latent variables. The argument also applies conditionally on any fixed independent public tape on which the hypotheses hold with these same parameters.

For any **finite list** of bounded decision tables whose Bayes envelopes $R_j$ are invariant under cyclic shifts of the target probabilities, put
$$
 \mathcal V=\left\{\left(D(x\Vert p),\ (R_j(p)-R_j(x))_j\right):x\in\Delta_m\right\},
 \qquad p=(1/m,\ldots,1/m).
$$
For trees forced to continue initially, let $a$ be the probability of reaching $k$ reads, $J$ the information, and $G_j$ the gross Bayes gains, reporting separately for each table. Then

<a id="bk8a"></a>

$$
 0\le a\le1,\qquad (J,(G_j)_j)\in a\,\operatorname{conv}\mathcal V,
 \qquad J\le\delta,\qquad E\,\mathrm{cost}\ge c_1+(C_k-c_1)a .
 \tag{BK8a}
$$
**Every tuple** on the right with these conditions on $a,J,G_j$ is achieved at the stated minimum cost, with actual total correlation $J$. The statement concerns the lower cost surface, not the possibility of arbitrary waste. Optional stopping at the root adds the zero choice, with independent mixing allowed.

**Converse.** After fixing the coins, a transcript of length below $k$ is a cylinder on fewer than $k$ entries, so its posterior is uniform. At depth $k$ take the actual posterior as $x$ and average. There are only finitely many histories, even if the addresses are randomized: conditional on a compatible coin value the posterior on a cylinder does not depend on that coin. This proves the convex-hull assertion. By BK5's full-vector bound all singleton gains vanish and $J\le\delta$. Every forced path pays at least $c_1$ and every full path pays at least $C_k$.

**Construction.** Write the chosen normalized tuple for $a>0$ as a finite mixture of elements indexed by posteriors $x^j$ with weights $\omega_j$. Draw an independent branch $D$ with probabilities $a\omega_j$ on the active branches and $1-a$ on a silent branch. The first column contains **both** $D$ and a symbol $B_1$; $D$ is not known until that column is read. Columns $2,\ldots,n$ contain the symbols $B_2,\ldots,B_n$. Equivalently generate the experiment by first drawing all the $B_i$ independently uniform, independent of $D$. On an active branch $j$ put
$$
 T=B_1+\cdots+B_k+N_j\pmod m,\qquad N_j\sim x^j
$$
with independent noise, and on the silent branch draw $T$ independently uniform. This specifies a channel given $T$ by ordinary conditioning. For $a=0$ use only the silent branch.

Missing any of the first $k$ symbols leaves an independent uniform summand even if $D$ is given; this proves (BK8). The full posterior on an active branch is a shift of $x^j$. The columns are unconditionally independent, each also independent of $T$. Thus their conditional total correlation is exactly the full-vector information, which is $J$; the branch is included in that accounting. Read column one and stop on silence; otherwise read $2,\ldots,k$. The posterior, gains and cost are as claimed. No other tree can improve on this cost **for that tuple and $a$**. $\square$

#### Closed paid values

Use the same hypotheses, write $d_0=\min(\delta,\ln m)$ and $w=C_k-c_1$. The largest optional log-net value is

<a id="bk8b"></a>

$$
 \boxed{\ \big[d_0-c_1-wd_0/\ln m\big]_+\ } .
 \tag{BK8b}
$$
Indeed $0\le J\le d_0$ and $a\ge J/\ln m$, and a point posterior on the active branch attains the lower cost at each $J$. If $w\ge\ln m$ no positive value is possible. Otherwise use $J=d_0$ or stop.

For unit error and refusal price $0\le\kappa\le1-1/m$, use $t_0=1-\kappa$. The endpoint $\kappa=1-1/m$ gives ordinary zero-one Bayes risk. With costs now in risk units, the largest optional risk-net value is

<a id="bk8c"></a>

$$
 \boxed{\
 \max_{\substack{0\le b\le1,\ t_0\le x\le1\\ b\,d(x\Vert1/m)\le\delta}}
 [\,b(x-t_0)-c_1-wb\,]_+ \ } .
 \tag{BK8c}
$$
Here $b$ denotes the probability of a **strict** terminal improvement, not an archive crossover rate. The leaf gain is $(\max_t P(t\mid H')-t_0)_+$. On the event of improvement let $x$ be the conditional mean of that maximum. Project the posterior to its maximizing symbol versus the rest; KL can only decrease, and $d(\cdot\Vert1/m)$ is convex by its nonnegative second derivative. Hence $J\ge b\,d(x\Vert1/m)$, and $a\ge b$. For $b=0$ there is no gain. Conversely use active probability $b$ and posterior $(x,(1-x)/(m-1),\ldots,(1-x)/(m-1))$ to attain any positive candidate. Equality at the refusal threshold gives zero gross gain under either tie convention. This proves the formula.

For an interior contact take $m=3$, $k=2$, $\kappa=3/5$, $c_1=1/40$, $c_2=1/10$, $\delta=\ln2/6$. The tangent at $x=2/3$ is $d(x\Vert1/3)\ge(\ln4)(x-1/2)$. Thus net value is at most $\delta/\ln4-1/40=7/120$, attained at $b=1/2,x=2/3$.

#### Indistinguishability and the exact price of a first-step mistake

If $n\ge k+1$, in the construction replace the active sum by $B_1+\cdots+B_{k+1}$. This second world has the **same** exact total correlation, prior, full unconditional observation law, and all joint tables $(T,Y_S)$ with $|S|\le k-1$. Even every depth-$k$ transcript now has uniform posterior. Thus its best forced value is $-c_1$. Whenever (BK8b) or (BK8c) is positive, choose the maximizing construction for that objective in the first world and denote its value by $V$. Then even a rule given all the preceding short tables and the exact root total correlation cannot certify a common strict first decision if $c_1>0$. The first world attains the largest possible loss from early stopping under the stated class. A rule allowed to abstain may correctly return “undetermined.”

More quantitatively, if the rule initiates a read with probability $x$, the regrets are at least $(1-x)V$ and $xc_1$. The best worst-case regret **for this pair with an oracle after the first read** is exactly $Vc_1/(V+c_1)$: randomize with $x=V/(V+c_1)$, read column one if continuing, then let the oracle use the optimal remainder in the actual world. Without that oracle this is still a lower bound. If $c_1=0$, the second world may tie, so no strictly harmful first read follows from this argument. The indistinguishability is a statement about depth of available true tables, not about an algorithm already given the entire joint law. In particular, inspecting one-step gains at histories of length $k-1$ would access depth $k$ and lies outside the negative result.

<a id="bk8d"></a>

#### BK8d. Removing the continuation oracle

For the single-active-branch pair attaining a positive BK8c value write $a=b>0$, $C=c_1+a(C_k-c_1)$, $V=a(x-t_0)-C>0$ and $D'=C+a(t_0-1/m)$. Use the same nondecreasing costs in both worlds. A rule not told the world sees the same unconditional column law in both. Denote by regret the world optimum minus the rule's value in that world. Allow independent randomization.

* With one common read/stop policy but terminal reports optimized separately by world, the minimum worst regret is $VC/(V+C)$. Let $q$ be the probability of obtaining all $k$ designated symbols conditional on activation. The probability of starting is at least $q$: before the first read the choice is independent of activation. The cost is at least $qC$ because each start costs at least $c_1$ and on a completed active path the total is at least $C_k$. Before completion the posterior is uniform, and in the second world stays uniform throughout the budget. The two regrets are therefore at least $(1-q)V,qC$. Mixing root stop and the positive-world tree attains both bounds; equalize them.
* With common reports as well, the minimum worst regret is $VD'/(V+D')$. Now use $q$ for completion **and answering**, conditional on activation. Each such answer gains at most $x-t_0$ in the positive world and loses $t_0-1/m$ in the hidden world. Elsewhere an answer cannot beat refusal. The lower pair becomes $(1-q)V,qD'$, attained by mixing root stop and the positive-world plan with MAP answers on completed active paths and refusal elsewhere. In the ternary contact with $n=3,c_3=c_2$, the three regrets (oracle, common tree, common reports) are $7/400,21/640,91/2400$.

For a cost-free binary example take $k=2,n=3$ and always-active parity of the first two symbols versus parity of all three. With common probability reports the minimax log regret is $\ln(5/4)$ rather than zero. Weight the worlds $3/5,2/5$. Their observation laws coincide. Under this mixture, after the first pair the indicated parity has probability $4/5$, while any other pair or single leaves the prior unchanged (also for adaptive choices, by their cylinders). The largest mixture gain is $d(4/5\Vert1/2)$, giving the lower bound $(3/5)\ln2-d(4/5\Vert1/2)=\ln(5/4)$. Reading that pair and reporting $(4/5,1/5)$ oriented by parity equalizes the two regrets at the bound.

<a id="bk8e"></a>

**BK8e (common log reports with prices).** More generally take one active branch of mass $a>0$, posterior a cyclic shift of $x\ne p$ with $p$ uniform, and the $k+1$-symbol hidden twin. For $C=c_1+a(C_k-c_1)$ let
$$
 f(z)=aD((1-z)p+zx\Vert p),\qquad V=f(1)-C>0 .
$$
For one common policy and common positive probability reports the exact minimax regret against the two Bayes optima is
$$
 \boxed{\ \max_{0\le z\le1}\{zV-[f(z)-C]_+\}\ } . \tag{BK8e}
$$
Indeed the mixture weighting the visible world by $z$ has the same unconditional column law and posterior the corresponding mixture. Only completed active paths inform. If their conditional probability given activation is $q$, information is $q f(z)$ and cost at least $qC$ by BK8d. Taking the full plan or stopping gives mixture optimal gain $[f(z)-C]_+$, interpreted as a supremum at reports with zero entries. This proves the lower bound on maximum regret by averaging the two regrets.

Now $f$ is strictly convex, $f(0)=f'(0)=0$, $f'(1-)>V$. Let $z_0$ solve $f(z_0)=C$, $z_1$ solve $f'(z_1)=V$. The maximum occurs at $z_*=\max(z_0,z_1)\in(0,1)$. Run the visible plan with probability $q=V/f'(z_*)\le1$ and otherwise stop. Report the shifted $(1-z_*)p+z_*x$ on active completions and $p$ elsewhere. This is optimal at the indicated mixture: if $q<1$ then $z_*=z_0$ and the plan ties with stop. The difference of its gains between the two worlds is
$q a\sum_i (x_i-p_i)\ln(((1-z_*)p_i+z_*x_i)/p_i)=q f'(z_*)=V$,
so both regrets equal their mixture bound. All proposed reports are positive. For $a=1/2$, $m=k=2,n=3$, point $x$, equal costs $c_i=f(3/5)/(1+a)$, the mixture weight is $3/5$, $q=h(1/5)/\ln2<1$ and the value is $3h(1/5)/10$. This exhibits strict randomization even with fully specified costs. $\square$

<a id="bk9"></a>

### BK9. A finite, nonsymmetric B73 witness with exact margins

Here is a separate recovery in which the columns have nonzero individual information. Under the fixed label $w$, take prior $(15,2,3)/20$ and binary columns $A,B,C,D$ with probabilities of one given the three target states:
$$
 W_A=(11,10,9)/20,\quad W_B=(10,9,11)/20,\quad
 W_C=(10,14,6)/20,\quad W_D=(1,10,2)/200.
$$
In world I the columns are conditionally independent. In world H, draw a fair independent sign and add it times $(8,9,8)/20$ to row vector $W_A$ and the **same** sign times $(9,-8,-8)/20$ to $W_B$, drawing all columns independently given sign and target. These are valid probabilities, and marginalizing the sign leaves each original table intact. With depth three, let each read cost any amount in $[7/200,1/20]$ nats.

In I every forced tree has net value **strictly below** $-163/40000$. Indeed, for $y=(x-1)/(x+1)$ and $x>0$,
$$
 \log x\le 2y+\frac{2(y_+)^3}{3(1-y^2)}.
$$
This follows by integrating the geometric series for $2/(1-y^2)$; the tail after the linear term is nonpositive for $y\le0$. For each column with probabilities $b_t$ and $\bar b=\sum_t p_tb_t$, substitute this upper bound $U$ in
$$
 \sum_t p_t[b_t U(b_t/\bar b)+(1-b_t)U((1-b_t)/(1-\bar b))].
$$
The four rational sums are respectively strictly below $(2735,1251,21173,5766)/10^6$ (entrywise). By BK5 the total upper bound is $30925/10^6$ before the mandatory first cost; subtract $7/200$.

In H, just reading $A,B$ has net value at least $666979/8000000$. Conditional equality probabilities for $A=B$ are
$e=(43/50,7/50,7/40)$, by averaging the products for both equal outcomes over the sign. With $\bar e=\sum p_te_t$, binary KL satisfies $d(x\Vert y)\ge2(x-y)^2$ by the second derivative $1/[x(1-x)]\ge4$ and tangency at $y$. Thus the information of the pair is at least
$$
 2\sum_t p_t(e_t-\bar e)^2=1466979/8000000 .
$$
Subtract at most $2/20$. This proves opposite strict decisions throughout the interval without any numerical optimization. It says nothing by itself about the direction of the change in answered error.

#### Additional finite diagnostics and their scope

For reproducibility the additional labels $u,v$ use priors $(14,4,2)/20,(4,8,8)/20$; label masses for $u,v,w$ are $(33,6,1)/40$. World I is independent on all labels, H uses the shared sign on all labels, R only on $w$. With a common cost $c$ there are $3(1+8+24)=99$ nonterminal cylinders per world after merging orders. Define a myopic mistake by $\max_i\Delta_i\le c$ but positive optimal net. The following finite results concern these tables only. Paired counts are for the two cost endpoints in increasing order.

| World | Positive optimal net | Myopic mistakes | Probability of a mistake on an actual myopic run, both endpoints |
|---|---:|---:|---:|
| I | 24 / 15 | 0 / 0 | 0 |
| H | 82 / 76 | 11 / 12 | 1 |
| R | 46 / 41 | 4 / 5 | $1/40$ |

The certificate constructs each joint atom from the displayed probabilities. At each cylinder it conditions by exact division, evaluates BK1a, and independently bounds the forced sign by one child expansion of the single-read lower and full-vector upper cuts. It compares the strictly separated signs, not rounded midpoints. For the last column only reached histories are weighted; the myopic reader takes a largest-gain read if strictly profitable, else stops. For a further check, each nonempty tree has slope at most $-1$ in its cost variable, so endpoint signs bracket all switches. In the 20 endpoint-switching cylinders there are at most two remaining reads. At price $M=\max_i\Delta_i$, one read attains zero; for each first action the certificate checks either that no child gain exceeds $M$ or that the entire continuation is strictly negative at that price. Thus their common rule is to continue strictly below the local $M$ and tie there. The history counts are not path probabilities and the diagnostic is not a general lookahead guarantee.

For all interval logs in this chapter's replay, scale by an exact power of two to $x\in[1,2]$ and set $y=(x-1)/(x+1)$. Then $0\le y\le1/3$, and after $N$ terms the omitted series is at most $2y^{2N+1}/((2N+1)(1-y^2))$. Take $N=42$, floor each retained term in units of $10^{-35}$ and add one unit per term plus a rounded-up tail to the upper endpoint. The same method bounds $\ln2$. Square roots use integer square-root floors with the next grid point as upper endpoint. Overlapping enclosures test consistency of independently derived identities; the identities themselves follow from the proofs, not from enclosure overlap.

---

<a id="blind"></a>

## Theorem I-C. Exact blind panels for arbitrary priors

Can the optimal channels in DR1 actually occur in a paid sequential problem whose **every strict subpanel** has zero information? Here the starting prior need not be uniform, the loss need not be symmetric, and the dependence budget may be microscopically close to the useful information. The answer depends on whether the ports are finite or continuous and on whether an attained boundary or just a supremum is intended.

<a id="bl1"></a>

### BL1. Lifting a posterior law, with exact dependence accounting

Fix $d\ge2$, a finite strictly positive prior $p$, and a finite list of distinct posterior vectors $x^j$ with positive weights $w_j$ summing to one and $\sum w_jx^j=p$. Let $J$ be the tag of the posterior, $P(T=\cdot\mid J=j)=x^j$, and $s=\sum_j w_j D(x^j\Vert p)$. Call a panel $Y=(Y_1,\ldots,Y_d)$ a lift if $J$ is a function of the full panel, the full observation gives exactly $P(T=\cdot\mid Y)=x^J$ almost surely, and every strict subpanel is independent of $T$. Set $\delta_Y=E_T D(P_{Y|T}\Vert\prod_i P_{Y_i|T})$. Then
$$
 \delta_Y=s+D(P_Y\Vert\textstyle\prod_i P_{Y_i})\ge s.
 \tag{BL1}
$$
This is the chain rule for the joint law relative to $p\prod_i P_{Y_i}$, since each column is independent of $T$ and $I(T;Y)=s$. It holds also with infinite costs. The following lifts have the stronger property that every strict subpanel is independent of the **pair** $(T,J)$.

* **Circle.** Draw the columns independently Haar on $\mathbb R/\mathbb Z$, partition their sum modulo one into half-open intervals of lengths $w_j$ to obtain $J$, and draw $T$ from $x^J$. The missing Haar summand makes the sum uniform after fixing any strict subpanel. Hence $\delta_Y=s$.
* **Finite.** For an integer $q$ partition the $q$ residues into sets of positive sizes $n_j$ summing to $q$. Draw a residue $S$ giving each member of group $j$ probability $w_j/n_j$. Take $Y_1,\ldots,Y_{d-1}$ independent uniform residues independent of $S$, and choose $Y_d=S-\sum_{i<d}Y_i$ modulo $q$. Use the group of $S$ as $J$ and generate $T$ as before. Given $S$, any $d-1$ entries are uniform independent by the bijection solving for the missing residue. Thus

<a id="bl1a"></a>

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

<a id="bl2"></a>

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

<a id="bl3"></a>

### BL3. Sharp sequential envelopes and stopping under blind summaries

Use any compact convex posterior domain containing $p$ (including $P_B$), and let $s_{\max}$ maximize information under the mean constraint. For a fixed $0\le s\le s_{\max}$ let the full posterior be required to lie in that domain, and fix $d\ge2$. Even imposing the stronger BL1 blindness and a TC cap $\delta\ge s$, the two DR1 bounds at $s$ are both **attained** by continuous ports, and by finite ports when $\delta>s$. For $\delta=s$ with finite ports and $0<s<s_{\max}$ they are still the exact infimum and supremum over unrestricted finite alphabet sizes. At $s=0$ the constant posterior suffices. At $s=s_{\max}$ attainment can fail, as in BL2.

**Proof.** Use the finite extremizers of DR1 and BL1. For the remaining exact-budget interior case, mix a proportion $\epsilon$ of a finite experiment of information strictly larger than $s$ into the extremizer. Represent the resulting law by a step function on the unit interval with these posterior values and interval lengths equal to the weights. Average this function over $q$ equal subintervals. The resulting $q$ equally likely posteriors have exact mean $p$, remain in the convex domain, and their information and risk gains converge to those of the mixture: only intervals containing one of finitely many breaks can change the averages. For each $\epsilon$ choose $q$ so the information $s'$ is above $s$ and the risk error is at most $\epsilon$. By convexity $s'$ is at most the mixture information. Contract each averaged posterior $y$ to $p+\lambda(y-p)$ with common $\lambda\in[0,1]$ chosen by continuity for exact information $s$. Convexity gives $s\le\lambda s'$, so $\lambda\to1$ as $\epsilon\downarrow0$. The risk change tends to zero by uniform continuity. The weights are rational even after merging identical points. BL1a now gives conditional TC exactly $s$, as required. $\square$

In a nonempty class of **strongly blind** lifts attaining both extrema, when completion fits, a triggered information STOP at $s\le C_I$ is sound for all such lifts **exactly if** $D_+(s)\le C_D$. A triggered strict CONTINUE at $s>C_I$ is sound for all of them **exactly if** $D_-(s)>C_D$. Both follow from the all-or-nothing values and attainment. If a finite-alphabet infimum alone is known, equality of that infimum with $C_D$ requires a separate attainment check for strict continuation. These are sharp **sequential** counterexamples to a purely marginal criterion, not just isolated one-shot channels. They complement the different optimization in BK8, which allows the conditional gain of completion to depend on an early branch.

<a id="bl4"></a>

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

<a id="bl5"></a>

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

<a id="bl6"></a>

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

---

<a id="greedy"></a>

## Theorem I-D. The sharp two-read binary greedy factor

This chapter sharpens BK5d **including the endpoint**. Its scalar exchange estimate has two finite interval subproofs. Their directed arithmetic and exhaustive subdivisions are described in GR2 and implemented in `repro/check_review_greedy.py`. This is not a grid estimate extrapolated between sampled values.

<a id="gr1"></a>

### GR1. Exact cutoff and scope

In BK5d keep the finite binary target, at least two ports, horizon two, zero prices and any maximizing greedy tie choice. Then
$$
 E_c(d_0,\pi,B)=
 \Theta_c\!\left(d_0[1+\min\{B,\ln(1/\pi),\ln(1/d_0)\}]\right),
 \qquad 0<c\le 3/4 .
 \tag{GR1}
$$
For every fixed $c>3/4$ this order fails even for a sufficiently small **fixed** positive prior floor and sufficiently large **fixed finite** diameter, uniformly as $d_0\downarrow0$. Under conditional independence the infimum of $G_2/O_2$ for $O_2>0$, with no restriction on priors or diameter, is $3/4$. This is not a claim that the same infimum holds with a prescribed prior or prescribed diameter.

The proof starts with a pointwise comparison of **two entire binary-input channels at a changed prior**. Merely comparing the number of selected addresses or transferring product-law values up to a fixed relative error loses the endpoint.

<a id="gr2"></a>

### GR2. Binary exchange lemma

For a finite binary-input channel $W$ write $I_W(x)$ for its mutual information at prior $P(T=1)=x$. Suppose $0<p<1$ and two channels $G,C$ satisfy $I_C(p)\le I_G(p)$. For every $0\le x\le1$,
$$
 D_*(x):=d(x\Vert p)+4I_G(x)-3I_C(x)\ge0 .
 \tag{GR2}
$$
It is strict except when $x=p$ and $I_G(p)=0$.

**Reduction to scalar channels.** It suffices to treat $p<x<1$: interchange the states for the other side. At the endpoints or at $p$ the assertion follows directly. Among experiments of given information $g=I_G(p)$, the **largest** $I_W(x)$ is obtained by detecting state zero without false positives and the **smallest** by detecting state one without false positives, with appropriate probabilities. A channel of lesser information at $p$ can be brought to $g$ by an independent lottery, observed by the user, replacing the channel by a perfect one on some draws. This cannot reduce its information at $x$.

To verify the two extremizers, write $\nu$ for the distribution of the channel's posterior $z$ at $p$. Its mean is $p$ and $\int h(z)\,d\nu=h(p)-g$. At the other prior the remaining entropy is $\int f(z)\,d\nu$, where
$$
 A=x/p,\quad B'=(1-x)/(1-p),\quad D(z)=Az+B'(1-z),\quad
 f(z)=D(z) h(Az/D(z)).
$$
The ratio $f''/h''=AB'/D(z)$ strictly decreases. For $0<g<h(p)$ the two experiments have support $\{0,v\}$ or $\{w,1\}$ with $0<w<p<v<1$ (existence also follows from the entropy formulas below). Subtract a linear combination of $1,z,h(z)$ agreeing with $f$ at $0,v$ and tangent there at $v$. The three coefficients exist uniquely since $h(v)-v h'(v)>0$. The residual second derivative has exactly one zero in $(0,v)$: at least one by Rolle applied twice using the tangency, at most one by the ratio. Its signs are minus then plus. On the convex piece the residual is nonnegative by its zero tangent, on the concave piece by its endpoints. This proves the minimum remaining entropy at $\{0,v\}$. Interpolating at $w,1$ with tangency at $w$ gives the opposite signs of the residual value and the maximum at $\{w,1\}$. The cases of zero and full information follow directly.

Put
$$
 u(t)=\ln(1+t),\quad \ell(t)=\ln(1+1/t),\quad L(t)=t\ell(t),
 \qquad F(t)=u(t)+L(t)
$$
with $F(0)=L(0)=0$. Let $r=(1-p)/p$, $s=(1-x)/x\le r$, $y=s/r$. Write $a,b\in[0,1]$ for the respective non-detection probabilities in the two extremizers, so
$$
 F(ar)=bF(r/b)=F(r)-g/p.
$$
Both sides increase continuously from zero to $F(r)$ in their own probability, using $F'=\ell$, $\partial_b[bF(r/b)]=u(r/b)$, and zero at $b=0$. At prior $x$ their information divided by $x$ is, respectively,
$$
 A_s=F(s)-F(as),\qquad B_s=F(s)-bF(s/b).
$$
These formulas just multiply the ambiguous output's entropy by its mass. In particular $A_r=B_r=d_*=g/p$. Since $d(x\Vert p)/x=u(r)+s\ell(r)-F(s)$, it remains to prove

<a id="gr2a"></a>

$$
 \frac{D_*(x)}x\ \ge\
 U:=T-3A_s+4B_s
 =u(r)+s\ell(r)+3F(as)-4bF(s/b)>0,\qquad
 T=u(r)+yL(r)-F(yr),
 \tag{GR2a}
$$
unless $s=r$ and $g=0$. When $b=1$, $U=T$ and strictness follows from KL. When $b=0$ the channels are perfect and $U=T+F(s)$. For later use we will prove $U>1/16$ when $r\ge256$ and $1/8\le b\le3/4$.

**Ratio bounds.** For $0<b<1$, the two ratios $P=A_s/d_*$, $Q=B_s/d_*$ have the following representations as weighted averages:
$$
 \begin{array}{c|c|c|c}
  &\text{function of }t&\text{interval}&\text{weight}\\ \hline
 P& L(yt)/L(t)&[ar,r]&\ell(t)\,dt\\
 Q& u(yt)/u(t)&[r,r/b]&u(t)t^{-2}\,dt
 \end{array}
$$
Integrate $F'$ for the first; for the second integrate $\partial_b[bF(s/b)]$ and substitute $t=r/b$ with the integration variable in place of $b$. Both functions in the table are increasing in $t$ for $0<y<1$. Indeed the logarithmic derivatives with respect to $\ln t$ of $L,u$ are respectively $1-1/[(1+t)\ell(t)]$ and $t/[(1+t)u(t)]$, both decreasing by $\ell(t)<1/t$, $u(t)<t$. Thus the averages increase when either interval endpoint increases. Both increase with $r$ and $y$, and at fixed $r,y$, $P$ increases with $b$ while $Q$ decreases with $b$; here $ar=F^{-1}(bF(r/b))$ increases in both arguments. At $b=1$ use the limiting ratios $L(s)/L(r),u(s)/u(r)$. In particular
$$
 P\le L(s)/L(r)\le1,\qquad Q\ge u(s)/u(r)\ge y .
$$
This proves $U\ge T$ at $y\ge3/4$ (and $U=d_*$ at $y=1$). The value $s=0$ needs no estimates.

**Small $r$.** If $r\le1/64$, set $v=\ln(r/s)$. Since $Q/P\ge\ell(r)/\ell(s)$, either $U\ge T$ or, using $A_s\le F(s)\le s(1+\ell(s))$,
$$
 \begin{aligned}
 U/s &\ge u(r)/s+\ell(r)-4(\ell(s)-\ell(r))(1+1/\ell(s))\\
     &\ge (64/65)e^v+4-5v>0 .
 \end{aligned}
$$
Here $u(r)\ge r/(1+r)$, $\ell(r)\ge\ln65>4$, and $\ell(s)-\ell(r)\le v$. The minimum on the last line is at $v=\ln(325/64)<5/3$.

**Large $r$.** Let $R=256$, $r\ge R$. If $b\le1/8$, then $4bF(s/b)\le F(8r)/2\le[u(r)+\ln8+1]/2<u(r)$. For $b\ge3/4$ put $z=u(s)/u(r)$. If $z\ge3/4$ use $Q\ge z$. Otherwise $d_*\le(1-b)u(r/b)\le [u(r)+\ln(4/3)]/4$ and
$$
 U\ge u(r)(1-z)-1-(3-4z)d_*
 \ge u(r)/4-1-(3/4)\ln(4/3)>0 .
$$

For the middle interval $1/8\le b\le3/4$, use
$$
 \ln(1+e t)\le F(t)=1+\int_0^1\ln(t+v)\,dv\le1+\ln(t+1/2).
$$
The lower inequality is Jensen for the convex function $\ln(t+e^z)$ at $z=\ln v$ with mean $-1$, and the upper one is concavity of $\ln$. Define
$$
 V=b(1+\ln(R/b))-1,\qquad
 W=(1-b)\ln(R/b)-b(1+b/(2R)).
$$
Both are positive. $V$ increases with $b$ and $W$ decreases. From $F(ar)=bF(r/b)$ and the last display,
$$
 \ln(ab)\ge(1-b)(\ln b-\ln r-1)+\ln(1-e^{-V}/2),
 \qquad eab/2\le e^{-W}/2 .
$$
For the first use $ar\ge\exp[b(1+\ln(r/b))-1]-1/2$. For the second use $e ar\le\exp[b(1+\ln(r/b+1/2))]$ and $\ln(1+b/(2r))\le b/(2r)$.

Put $X=eas$, $D=eab/2$, $\kappa=4b/3$. Weighted arithmetic–geometric mean applied to $(X+D)+(1-D)$ gives
$$
 \ln(1+X)-\kappa\ln(X+D)\ge h(\kappa)+(1-\kappa)\ln(1-D)
$$
including $\kappa=1$ by continuity. Substituting both bounds for $F$ into GR2a and using $\ln(1-z)\ge-z/(1-z)$ gives, with $J(v)=1/(2\sum_{j=0}^{12}v^j/j!-1)$,

<a id="gr2b"></a>

$$
 \begin{aligned}
 U &\ge \ln r+4b\ln(ab)+3\ln(1+X)-4b\ln(X+D)\\
 &\ge (1-2b)^2\ln R
   +4b[(1-b)(\ln b-1)-J(V)]
   -(3-4b)J(W)+3h(4b/3)>1/16 .
 \end{aligned}\tag{GR2b}
$$
The final strict rational inequality is certified on the 160 closed intervals $[i/256,(i+1)/256]$, $32\le i<192$. Take the smaller endpoint square, the most negative product using the right multiplier and left bracket, the largest $3-4b$ and the right endpoint for $W$, and the smaller endpoint entropy by concavity. No interval straddles $1/2$.

**Compact range, complete interval certificate.** For $r\in[1/64,256]$, $0\le y\le3/4$, $0\le b\le1$, test on a closed box with endpoint subscripts $-,+$ the inequality

<a id="gr2c"></a>

$$
 T(r_-,y_+)>
 d_*(r_+,b_-)
 \left[3P(r_+,y_+,b_+)-4Q(r_-,y_-,b_+)\right]_+ . \tag{GR2c}
$$
This suffices by the average monotonicities. Indeed $T(r,y)=r\int_y^1(t-y)/[t(1+rt)]\,dt$ increases with $r$ and decreases with $y$, and $d_*=\int_b^1u(r/v)\,dv$ increases with $r$ and decreases with $b$. At the upper corner for $P$ one needs only an **upper** bracket on $ar$; bisect $[0,r]$ at most 13 times comparing $F(ar)$ with $bF(r/b)$, discarding neither half on an uncertain comparison. If rounding would divide by an uncertain denominator, use $L(yr)/L(r)$. All other ratios are obtained by direct division of the stated function differences, using the limiting ratios at $b=1$.

Here is full subdivision pseudocode. Initial boxes have $r$ endpoints $2^i,2^{i+1}$ for $-6\le i<8$ and the entire indicated $y,b$ intervals.
~~~text
cover(box):
    if directed lower bound in (GR2c) is strictly positive: accept
    else bisect the axis with largest of the following (first in a tie):
      ((r+ - r-)/(r+ + r-))*min(1,3*(1-b-))
      ((y+ - y-)/y+)*min(1,(3/2)*(1-b-))
      (b+ - b-)
    cover each closed child
~~~
The checked cover has **9,638 leaves, maximum depth 16**, and total volume $(256-1/64)3/4$. In both GR2b and GR2c the verifier uses the grid $1/S$, $S=10^{20}$. For $1\le z\le2$, floor $S$ times the exact sum $2\sum_{j=0}^{22}[(z-1)/(z+1)]^{2j+1}/(2j+1)$ and add two grid units for the upper endpoint. The omitted tail is bounded by $2(1/3)^{47}/[47(1-1/9)]<1/S$. Reduce any other rational argument by inversion and powers of two; add each log interval with its sign. Round products by nonnegative rational weights on this grid outwards, add or subtract endpoint bounds exactly and compare ratios as exact fractions. The verifier computes each accepted box independently of the box count, checks the volume and rejects exhaustion of the recursion allowance. This completes the pointwise proof. $\square$

**Product consequence.** In a conditionally independent experiment suppose the optimal tree's first address $A$ differs from the greedy root $G$. Add a second unused read if needed since gross information cannot decrease. At outcome $a$ write $x=P(T=1\mid A=a)$ and $C=C(a)$ for its second address. The optimal gain is $I_A(p)+E I_C(x)$, and greedily starting at $G$ and then choosing optimally is at least as good as reading $G,A$, of gain $I_A(p)+E I_G(x)$. Since $E d(x\Vert p)=I_A(p)$, GR2 proves $3O_2\le4G_2$. If the first addresses agree, greedy is already optimal.

<a id="gr3"></a>

### GR3. Stability of the exchange lemma at its sharp constant

Assume $0<p\le1/2$, by interchanging states if necessary. Put $L_0=\ln(1/p)$ and $L_b=\min(B,L_0)$, with $B$ a bound on the two-sided log-likelihood diameter of the original one-column channels. For an actual continuation after a first outcome, the rows may have changed. Denote candidate changed rows of either channel $i=G,C$ by $V_i^t\ll W_i^t$, write $x_1=x$, $x_0=1-x$, and put
$$
 r_i(q)=(1-q)W_i^0+qW_i^1,\qquad
 l_{it}(q)=\ln(W_i^t/r_i(q)),\qquad
 K_i=\sum_t x_t D(V_i^t\Vert W_i^t).
$$
Only positive-mass terms are evaluated. Set $c_C=0$, $c_G=1/2$. The following inequality holds for either role, even if the two roles use the same channel, for each fixed $\epsilon>0$ with an absolute finite constant depending only on $\epsilon$:
$$
 \left|\sum_t x_t(E_{V_i^t}-E_{W_i^t})
       [l_{it}(x)-c_i l_{it}(p)]\right|
 \ \le\ \epsilon D_*(x)+C_\epsilon(1+L_b)K_i .
 \tag{GR3}
$$
Here $D_*$ uses only the **original** channels at $x$. The correction $l_{Gt}(p)/2$ is essential to this proof. Its expectation difference will cancel across all first outcomes.

**An elementary score estimate.** If $V\ll W\ll R$ and $W/R\le e^L$, $L\ge0$, then

<a id="gr3a"></a>

$$
 |(E_V-E_W)\ln(W/R)|
 \le \epsilon D(W\Vert R)+C_\epsilon(1+L)D(V\Vert W) . \tag{GR3a}
$$
Use BK1 on both signs with log-MGF parameter $\eta=a_\epsilon/(2+L)$ and the BK5 comparison $d^+\le(1+\epsilon')d^-$, which requires only this upper ratio. Jensen gives $d^-\le D(W\Vert R)\le d^+$. Choosing $\epsilon'$ small proves the claim, including holes. Decompose
$$
 l_{it}(x)-c_i l_{it}(p)=(1-c_i)l_{it}(p)-\ln(r_i(x)/r_i(p)).
$$
Each ratio on the right is at most $e^{L_b}$, by the prior floor or the original diameter. Apply GR3a to the first term separately under each row, and to the second under the changed and original mixtures at $x$. The latter KL change is at most $K_i$. The reference KLs are bounded since
$$
 \sum_t x_t D(W_i^t\Vert r_i(p))=I_i(x)+D(r_i(x)\Vert r_i(p)),
 \qquad D(r_i(x)\Vert r_i(p))\le d(x\Vert p).
$$
Consequently GR3 follows wherever $D_*(x)\gtrsim d(x\Vert p)+I_G(x)$, since $3I_C(x)\le d(x\Vert p)+4I_G(x)$. We next isolate the only region where this last uniform comparison can fail.

**Conditional information profiles.** For $f(q)=-q\ln q$, let $F_1=f(x)/f(p)$, $F_0=f(1-x)/f(1-p)$. Every nonzero binary-input channel profile satisfies

<a id="gr3b"></a>

$$
 \min(F_0,F_1)\le I_i(x)/I_i(p)\le\max(F_0,F_1).
 \tag{GR3b}
$$
Indeed $I_i$ vanishes at both ends and
$$
 -I_i''(q)=\sum_z (W_i^1(z)-W_i^0(z))^2/r_i(q)(z).
$$
Any such profile is the integral of its negative second derivative against $\min(q,t)[1-\max(q,t)]\,dt$, evaluating the derivative at $t$. This follows by integration by parts on $(0,q),(q,1)$, since the endpoint derivative singularities here are at most logarithmic. For $x>p$ the ratio of kernels at $x,p$ is increasing in $t$ (constant outside $[p,x]$). The curvature ratio to that of $f$ is increasing and to that of $f(1-\cdot)$ decreasing, because each summand multiplied by $t$ increases and multiplied by $1-t$ decreases. Comparing weighted averages gives the bracket: for two increasing functions the covariance is nonnegative by integrating the product of their differences against two independent draws. For $x<p$ reverse the monotonicities of the kernel ratio. Degenerate zero profiles vanish identically.

When $p$ stays bounded below, $D_*\gtrsim d+I_G$ follows by GR3b near $x=p$ and compactness away from $p$, using strictness of GR2a. More explicitly, away from $x=p$ the lower bound from the two extremal channels is positive and continuous in $(p,x,g)$ including $x=0,1$, by their continuous entropy parametrization and the bound $I_i(x)\le h(x)$. Near $x=p$ both ratios tend uniformly to one.

It remains to analyze sufficiently small $p$. For $p^{9/8}\le x\le p^{7/8}$ both ratios are in $[7/8,9/8]$ times $x/p$, since $1-z\le f(1-z)/z\le1$. Hence $I_C(x)\le (9/7) I_G(x)$. For $x<p^{9/8}$, $h(x)=o(p)$ uniformly and $d(x\Vert p)\ge p-x-x\ln(p/x)\ge p/2$, using the usual limit at zero. This leaves $x>p^{7/8}$.

**Rare state normalization.** For each channel under its row $W_i^1$, put
$$
 Z_i=\min\{1,\max(0,\ln(W_i^1/W_i^0)/L_0)\},\qquad
 t=\ln(1/x)/L_0\in[0,7/8),\qquad a_*=E Z_G .
$$
A zero denominator gives $Z_i=1$. In this paragraph expectations of each $Z_i$ are under its own original state-one row. Uniformly on the indicated range,

<a id="gr3c"></a>

$$
 \frac{I_i(x)}x=L_0 E\min(Z_i,t)+O(1),\qquad
 \frac{I_i(p)}p=L_0 E Z_i+O(1),\qquad
 \frac{d(x\Vert p)}x=L_0(1-t)+O(1).
 \tag{GR3c}
$$
For the first identity, write $l=\ln(W_i^1/W_i^0)$. At $l\ge0$, $l_{i1}(x)$ differs from $\min(l,\ln(1/x))$ by at most $\ln 2$ by bounding the denominator by twice its larger term in the form $1-x+xe^l$ (it is also at least one). At $l<0$ the error is at most $-l$ and $E\exp((-l)_+)\le2$. The state-zero contribution lies between zero and $-(1-x)\ln(1-x)\le x$. This proves the first two identities and the same elementary bound gives the third.

The root comparison gives $E Z_C\le a_*+O(1/L_0)$. Therefore
$$
 \frac{D_*}{xL_0}\ge
 F_*(t,a_*)-O(1/L_0),\qquad
 F_*(t,a)=1-t+4ta-3\min(a,t).
$$
Here $\min(Z,t)\ge t Z$ and $E\min(Z,t)\le\min(E Z,t)$. On $0\le t\le3/4$ the minimum in $a$ is $(1-2t)^2$ at $a=t$, and on $3/4\le t\le7/8$ it is $1-t$. Thus except when

<a id="gr3d"></a>

$$
 2/5\le t\le3/5,\qquad 3/10\le a_*\le7/10 \tag{GR3d}
$$
there is a fixed positive lower bound on $F_*$. This again gives $D_*\gtrsim d+I_G$ by GR3c.

**At the critical exchange.** On GR3d, $B\gtrsim L_0$ by $I_G(p)/p\le B+1$ for finite $B$ and GR3c. In GR2a the extremizer parameter satisfies $b=1-a_*+O(1/L_0)$, since $F(r)-bF(r/b)=(1-b)L_0+O(1)$ uniformly for $b\in[0,1]$ by the same integral bounds for $F$ and boundedness of $b\ln b$. Hence $b\in[1/8,3/4]$ for all sufficiently small $p$, and **GR2b gives $D_*\ge x/16$**. This is the margin needed to retain the endpoint.

Write $m_i=\min(Z_i,t)$. Retaining both nonnegative gains of the preceding $F_*$ comparison (up to an $O(1/L_0)$ error), we obtain

<a id="gr3e"></a>

$$
 (t-1/2)^2+|a_*-t|+E(m_G-t Z_G)+E(t-m_C)
 \ \lesssim\ D_* /(x L_0).
 \tag{GR3e}
$$
Indeed the normalized expression equals
$$
 F_*(t,a_*)+4 E(m_G-t Z_G)+3(\min(a_*,t)-E m_C)+O(1/L_0).
$$
The third term is at least $-O(1/L_0)$. In GR3d,
$F_*\ge(1-2t)^2+(3/5)|a_*-t|$ by its two linear slopes. Also $t-E m_C\le |a_*-t|+\min(a_*,t)-E m_C$. The error is absorbed by the margin just proved.

For state zero use GR3a at $x,p$ separately: originally $D(W_i^0\Vert r_i(q))\le-\ln(1-q)\le2q$ at these small priors $q=x,p$. Thus these contributions cost at most any prescribed small multiple of $x$ plus a fixed multiple of $K_i$.

For state one the scores, up to adding constants and uniformly exponentially integrable remainders, are
$$
 X_C=L_0(m_C-t),\qquad X_G=L_0(m_G-Z_G/2).
$$
In fact the remainders have absolute value at most $(3/2)(\ln2+(-l)_+)$ by the proof of GR3c, giving $E e^{|\mathrm{remainder}|/2}\le4$. For any such remainder $Z$,
$|(E_V-E_W)Z|\le\epsilon+C_\epsilon D(V\Vert W)$: for $|\eta|\le1/4$ expand the exponential with absolute remainder at most $\eta^2 Z^2 e^{|Z|/4}$, uniformly bounded in expectation after dividing by $\eta^2$, then use the two signs in BK1. Its weighted error thus costs an arbitrarily small multiple of $x$ plus a fixed multiple of $K_i$.

Finally $|X_i|\le L_0$ and $E X_i^2\lesssim L_0 D_* /x$ by GR3e: use $(t-m_C)^2\le t-m_C$ and
$(m_G-Z_G/2)^2\le2(m_G-tZ_G)+2(t-1/2)^2$. For $\eta=e_0/L_0$, $0<e_0<1$, use $e^v\le1+v+2v^2$ at $|v|\le1$ and BK1 on both signs to get
$$
 |(E_V-E_W)X_i|\le 2\eta E_W X_i^2 + \eta^{-1}D(V\Vert W).
$$
Multiply by $x$ and take $e_0$ small, recalling $L_0=O(1+L_b)$ here. Combining these estimates with $D_*\ge x/16$ proves GR3 on GR3d and completes it everywhere. $\square$

<a id="gr4"></a>

### GR4. Completing the endpoint proof and proving sharpness

Use the **actual** posterior $x$ after an optimal first column $A\ne G$, the actual second choice $C=C(A)$ of that optimal policy, and the unconditional one-column channels $W_C,W_G$. Let $V_i$ denote the conditional channels at that history. Chain rule gives
$$
 I_{V_i}(x)-I_i(x)
 =\sum_t x_t(E_{V_i^t}-E_{W_i^t})l_{it}(x)
    +K_i-D(\textstyle\sum_t x_t V_i^t\Vert r_i(x)).
$$
The last two terms together are in $[0,K_i]$ by data processing. The correction in GR3 for $G$ averages to zero over $A$, by the fixed $(T,Y_G)$ marginal (and $G$ does not depend on $A$). No such cancellation is assumed for $C(A)$. Both $E K_G$ and $E K_C$ are at most the root conditional total correlation $\delta$ by BK3: the root step spends zero, and the next addressed row costs at most the residual. Apply GR3 with $\epsilon=1/8$ to obtain
$$
 3E I_{V_C}(x)-4E I_{V_G}(x)
 \le E[d(x\Vert p)-D_*(x)/8]+O((1+L_b)\delta).
$$
Since $E d(x\Vert p)=I_A(p)$, the same two orders $A,C(A)$ and $G,A$ as in the product proof yield
$$
 G_2\ge \tfrac34 O_2-O((1+\min\{B,\ln(1/p)\})\delta).
 \tag{GR4}
$$
If $A=G$ then the final greedy step optimizes the same problem. A tie in the greedy root therefore causes no difficulty. For the three-way minimum in GR1, $p$ was the rarer state, so $\ln(1/p)\le\ln(1/\pi)$. If $p<d_0$ one also has $O_2\le h(p)\le d_0(1+\ln(1/d_0))$. Otherwise $\ln(1/p)\le\ln(1/d_0)$. Combining gives the upper side including equality at $3/4$. BK5d's lower construction works for every fixed $c>0$ and needs no change.

**Upper barrier, every fixed horizon.** For any fixed $k\ge2$ choose odds $r=(1-p)/p>1$. Provide $k$ conditionally independent decoys, each revealing $T$ with probability $1/k$ and otherwise returning an erasure, and $k$ conditionally independent test columns (all $2k$ independent given $T$). Each test detects state zero with probability $1-r^{-1/k}$ and makes no false detection. A test has gain divided by $p$ equal to
$F(r)-F(r^{1-1/k})<(\ln r)/k<F(r)/k$, since $tF'(t)=L(t)<1$ and $F(r)>\ln r$. Thus greedy uses the decoys on every still informative path, achieving
$$
 G_k=[1-(1-1/k)^k]h(p).
$$
Reading all test columns leaves residual entropy $pF(1)=2p\ln2$, because no detection leaves equal posterior weights. Therefore

<a id="gr4a"></a>

$$
 1-(1-1/k)^k\le G_k/O_k\le
 \frac{1-(1-1/k)^k}{1-F(1)/F(r)}
 \longrightarrow 1-(1-1/k)^k .
 \tag{GR4a}
$$
For $k=2$ this proves sharpness. For any fixed $c>3/4$ first fix finite $r$ so that the ratio is strictly below $c$. Mix a small positive amount of input-independent uniform noise into each column separately, preserving conditional independence. The strict gap between decoys and tests persists on all-erasure paths by continuity, and the total possible contribution from the other paths tends to zero as the mixing tends to zero (after a nonerasure their limiting posterior is certain). Equivalently, every subsequential limit among the finitely many greedy trees uses decoys on the positive-probability informative paths of the original experiment. Information of each fixed tree and of the optimum is continuous in these finite tables. Thus a fixed smoothed experiment with finite diameter and fixed positive prior floor has $cO_2-G_2>0$ even at zero TC. This proves all claims of GR1 without requiring infinite likelihood ratios or a zero-probability state for the failure above the cutoff. $\square$

<a id="gr5"></a>

### GR5. Quantitative bounds for arbitrary horizons (not a sharp constant claim)

For $k\ge2$ let $E_{c,k}$ have the same meaning as BK5d at horizon $k$, over arbitrary finite numbers of ports at least $k$, still with a binary target. Put $L_*=\min\{B,\ln(1/\pi),\ln(1/d_0)\}$ and $\rho_k$ as in BK5a. For each fixed $k$ and
$$
 0<c<\rho_k(1+(k-1)17/16),\qquad
 E_{c,k}=\Theta_{c,k}(d_0(1+L_*)).
 \tag{GR5}
$$
The upper constant can be made uniform in $k$ for every fixed $c<1-e^{-16/17}$. At zero TC we have
$$
 G_k\ge \rho_k(1+(k-1)17/16)\,O_k
$$
even with holes. The upper barrier $1-(1-1/k)^k$ from GR4a leaves an unresolved interval for $k\ge3$. For the lower penalty with moving horizons, one has $E_{c,k}\gtrsim_c d_0(1+L_*)/(1+\ln k)$ at every fixed $c>0$ when $k\le d_0^{-1/2}$, and the decoy lower bound $c d_0$ without this restriction.

**Averaged change of prior.** For *any* random posterior $X$ on $[0,1]$ with mean $p\in(0,1)$, write $R(X,p)=\max(F_0,F_1)$ from GR3b. Then $E R(X,p)\le17/16$. To see it, take $p\le1/2$ by reflection. For a number $0\le z\le1$ put $a=\ln(1/p)$ and $b=f(1-p)/p$. The maximum of $-q\ln q-u q$ over all positive $q$ is $e^{-1-u}$. Hence subtracting $(z/p)(X-p)$ from each ratio gives
$$
 E R(X,p)\le\max\left\{
 z+\frac{e^{(1-z)a-1}}a,\quad
 z+\frac{e^{zb-1}-zb}{p b}
 \right\}.
$$
At $p\le1/512$ use $z=1$, $1-p\le b\le1$ and $e^{b-1}\le b+(1-b)^2/2$. The first excess is at most $3/(8\ln512)$, the second at most $p/[2(1-p)]$, both below $1/16$.

For the rest an exact certificate covers $[1/512,1/2]$ with 660 closed intervals, maximum bisection depth ten. At a candidate interval test a common $z$. In the first expression take the larger of the two endpoint values over the enclosure for $a$ (log-convexity of $e^{(1-z)a-1}/a$). In the second use the smallest $b$ since $e^{t-1}-t$ decreases on $t\le1$, and separately the smallest endpoint $p b=f(1-p)$ by concavity. The function $b$ decreases because its derivative is $(p+\ln(1-p))/p^2$. Use the log grid described after GR2c. For a nonpositive exponent $-v$, start at grid integer $S$ and successively multiply by $\lfloor Sv\rfloor/(Sj)$ rounding down for $j=1,\ldots,12$. Divide $S$ by the sum of all thirteen integers for a rational upper bound on $e^{-v}$. For each interval seek a usable $z$ by up to 14 bisections on $[0,1]$, initially testing the midpoint. Increase $z$ if the first exponent may be positive or the first upper bound is below the second; otherwise decrease $z$. The search need not be optimal: accept only if **both** certified upper bounds are below $17/16$, or else bisect the prior interval and recurse. Thus the check certifies the continuum, not a prior grid.

**Application to adaptive acquisition.** At a positive starting history $h$ write $p$ for the local state-one posterior, $U_i^t$ for the current rows, $W_i^t$ for the original ones, $g$ the maximal current one-step gain, $R(h)$ as in BK3. Degenerate posteriors have zero gain. A descendant posterior $X$ at a fixed later depth has mean $p$, keeping stopped paths constant. The current rows $U$ held fixed would give at most $R(X,p)g$ on **any** single address at that descendant by GR3b. In the product case $R(h)=0$, they remain the actual rows. Thus $V_r(h)\le[1+(r-1)17/16]g$.

For general laws, let $l\in(0,1)$ and at the later depth use the address-wise probability reference
$$
 r'_i=(1-l)\sum_t X_t U_i^t+l r_i,\qquad r_i=\sum_t p_t W_i^t ,
$$
with $p_t,X_t$ denoting the two state probabilities. This reference is predictable at the descendant, not an output law selected separately by each hidden state. Use a cap $L=B$ when finite, or $L=\ln(1/\theta)$ retaining both states only if their masses at $h$ are at least $\theta$. In the latter case otherwise use the entire mark entropy $h(p)$, as there are only two states. At retained starts $W_i^t/r'_i\le e^L/l$. Apply BK4's one-step inequality at the actual descendant row $V^t$ and BK5's score comparison to the row $U_i^t$:
$$
 D(V^t\Vert r'_i)
 \le (1+1/\eta)D(V^t\Vert W_i^t)+
 C[D(U_i^t\Vert r'_i)+(1/\eta-1)D(U_i^t\Vert W_i^t)],
 \qquad C=\frac{1+\eta}{1-\eta}e^{2\eta(L+\ln(1/l))}.
$$
The first KL charges sum in expectation to at most $R(h)$ by BK3; the last charges without coefficients are also at most $R(h)$ since the start-state functions are fixed and each address is used at most once. For the middle term use convexity in the reference. The first, weight $1-l$, pays at most $(r-1)(17/16)g$ before weighting, by averaging the prior-change bound. For the weight $l$ term, take the $r-1$ largest nonnegative scores $D(U_i^t\Vert r_i)$ separately in each state and then their union. Extending both states on this union and applying BK5's mixture identity costs at most $2(r-1)g+R(h)$ before weighting. Thus, including the first read evaluated exactly,
$$
 V_r(h)\le H(M_h)+[1+(r-1)C((1-l)17/16+2l)]g
            +[1+(1+C)/\eta]R(h).
$$
Here $M_h$ is either constant or the rare-state mark. At fixed $l$ choose $\eta=a_\epsilon/(2+L+\ln(1/l))$ so $C\le1+\epsilon$. The BK5a prefix recursion and BK5d prior cutoff apply without change, with the displayed coefficient at $r=k$ in place of $4(1+\epsilon)$. First take $l,\epsilon$ sufficiently small, then choose the prior-mark parameter $t$ small if needed. The budget mark uses $\theta=d_0/2$. For the uniform statement use $\rho_k(1+(k-1)X)\ge1-e^{-1/X}$ for $X\ge1$. This proves the upper estimates.

**A lower family also allowing growing horizons.** For bounded $L_*$ use a noisy parity pair and $k-1$ independent decoys as in BK5d. For large $L_*$ suppose $2\le k\le d_0^{-1/2}$. Choose an integer $d=\lceil\max(3,4/c)k\rceil$, let $p=\max(\pi,k d_0)$ and put $L=\min(B,\ln(1/p))\ge L_*/2$. In the BK5d selector construction replace the amplitude by
$$
 s=\frac{d_0}{4p(1+\ln d)},\qquad
 e=s/[d(e^B-1)],\qquad r=s/(1-e)
$$
with $e=0$ if $B=\infty$. The same diameter calculation applies; $s\le1/(4k)$ and $r\le2s$. Hence conditional TC is at most $p d r h(1/d)\le d_0$ since $d h(1/d)\le1+\ln d$. With the selector revealed, only $Y_J$ informs the target; the full information $O_k$ is already attained in two reads and is at least $ps(L-\ln4-1)$ as in BK5d.

Greedy reads only indicators on the all-zero path. Indeed after $m<k$ zeros the posterior is $q=p(1-mr/d)/(1-pmr/d)\le p$. Conditional on state one the selector has relative weights $(1-r)$ on the tested sites and one elsewhere before normalization against uniform; in state zero it stays uniform. The selector gain is at most
$$
 q\,\frac{(m/d)(1-m/d)r^2}{(1-mr/d)^2}
 \le16 q k s^2/d\le 4q s/d
$$
by comparison with the uniform law and the quadratic KL bound. An untested indicator has success probabilities $e,e+s'$ with $s'=s/(d-mr)\ge s/d$. Since $e/s'\le 2e^{-B}$, the same binary entropy increment proof as in BK5d gives at least $q s'(L-\ln6-1)$, strictly larger for large $L$ uniformly in $k$. This verifies the zero path for every greedy tie convention.

Fix its $k$ distinct addresses as a set $S$. A stronger observer can simulate greedy by seeing $J$ first. If $J\in S$, supply all indicators. If $J\notin S$, supply $Y_S$ and reveal the remaining indicators only when $Y_S$ has a hit; otherwise the greedy path is known entirely. Conditional on $J\notin S$ and the actual $J$, the first replies are independent false positives, independent of the target and remaining indicators. Their hit probability is at most $k e$. Thus
$$
 G_k\le (k/d+k e)O_k\le(2k/d)O_k\le(c/2) O_k.
$$
This proves the moving lower bound and the fixed-$k$ version. For fixed $k$ and $k>d_0^{-1/2}$, $L_*\le 2\ln k$ and the decoy lower bound already suffices with constants depending on $k$. $\square$

---

<a id="regret"></a>

## Theorem I-E. From a net certificate to an executed policy: exact prices of mismatch

A certificate can authorize a purchase without specifying **which** purchase. We now price the distinction, derive the entire range of decision values compatible with a scalar information net, and solve for the best constant conversion in a minimax sense. The last calculation includes the transition from bounded to unbounded likelihood ratio. The tree theorem does not require independence **between replies**. It does require exogenous controller randomization.

<a id="rg1"></a>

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

<a id="rg1a"></a>

$$
 \sup_{V=0}W=\max_j[\Delta_j-\lambda T_I(n_j)],\qquad
 \sup_{W=0}\lambda V=\max_j[\lambda I_j-T_\Delta(n_j)] . \tag{RG1a}
$$
The coefficients for a fixed budget are bounded because every nonempty tree has positive total count. By the cone proof of DR4, the infimum price of a vector $n\ge0$ over $S_F$ equals $T_F(n)$: sum the constraints for one direction and separate $(n,T_F(n)+\epsilon)$ for the other. Interchange the supremum with the finite maximum and rescale prices. The stop index on the right ensures nonnegativity.

**A strict separation for address prices.** DR4a shows that even equal stop cones do not ensure RG1. Conversely RG1 can hold at all prices although some individually profitable information witness is harmful. Change DR4a to crossover $q=1/16$, take $g=\ln2-h(q)$, $u=h(2q(1-q))-h(q)$ and $\lambda=(1/2-q)/g$. The same conditional tie calculation gives every nonempty tree $\Delta_i/\lambda=g$ and $I_i=g+b u$ if the second read occurs with probability $b$. The stop cones still coincide. For an optimal such tree starting at 1 with $b>0$, comparisons against the two singletons give $c_2\le u$ and $c_1\le b u+(1-b)c_2\le u$. Consequently its bill is at most $2u<g$; optimal singletons are also safe at every positive trigger. Interchange the addresses for the other order. Yet at $c_1=c_2=1/4$ committing to both has strictly positive information net and strictly negative decision net: $g<1/2<g+u$. At equal prices strictly between zero and $u$ buying both is information-optimal and strictly decision-suboptimal. The strict inequalities use $.4593<g<.4594$ and $.1274<u<.1275$ by the FW8 series.

<a id="rg2"></a>

### RG2. Predictable prices remove the hidden slack

Now price **each positive history and next address separately**. A history includes the ordered prior choices and replies, and no unrevealed private variable. At this node take an ordinary finite observation tree of possible choices with nonnegative probabilities given by the experiment. Two deterministic plans visiting the same history-address edge have the same probability $p_e>0$ of traversing it: the product of reply probabilities along that history. Only reachable edges are listed; let $E_i$ be the set of edges used by plan $i$. No external hidden action changes the channel. The restriction to a subset of admissible plans, such as a hard depth cap, is harmless. On each edge let $a_e$ be the conditional information in that next reply and $b_e$ the conditional reduction of optimal terminal decision risk from seeing it. Then
$$
          I_i=\sum_{e\in E_i}p_e a_e,\qquad
          \Delta_i=\sum_{e\in E_i}p_e b_e,\qquad
          n_{i,e}=p_e1_{\{e\in E_i\}} . \tag{RG2}
$$
Both increments are nonnegative: the earlier report can be retained. The identities follow by summing conditional entropy and Bayes-risk differences, canceling the intermediate terms. In particular they hold in correlated panels, even when a first read is individually worthless.

Let $d^+=\max_i d_i\ge0$ and $d^-=\min_i d_i\le0$. With arbitrary nonnegative predictable prices, the following are **equalities**, with weak optimal ties included:

<a id="rg2a"></a>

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

<a id="rg3"></a>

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

<a id="rg3a"></a>

**RG3a (approximately optimal witnesses).** If the controller may execute any pure plan $i$ within $\xi\ge0$ nats of $V$, including stop, the greatest decision regret over all prices and permitted choices is
$$
 \max_{i,j}\left\{d_j-d_i+\lambda
 \begin{cases}
  \min(\xi,I_j-I_i),& E_i\subseteq E_j,\\
  \xi,&\text{otherwise}.
 \end{cases}\right\}. \tag{RG3a}
$$
Indeed the information net of $j$ minus that of $i$ is at most $\xi$, and for nested sets at most $I_j-I_i$ since the added bill is nonnegative. If $E_i$ is not a subset of $E_j$, start at $c_e=a_e$ and raise a single price in $E_i\setminus E_j$ by $\xi/p_e$. The optimum remains zero while $i$ loses $\xi$ and $j$ loses nothing. For the subset case discount every edge of $E_j\setminus E_i$ from $a_e$ by a common proportion to give $j$ the indicated net, using no discount when the difference in information is zero. No plan earns more and $i$ earns zero. This proves equality. The expression also covers randomization when **each** plan used is within tolerance. A bound only on mean regret of a randomized plan is a different constraint.

<a id="rg3b"></a>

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

<a id="rg4"></a>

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

<a id="rg5"></a>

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

<a id="rg5a"></a>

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

<a id="rg5b"></a>

$$
 \kappa=\frac{\ln2-h(l)}{1/2-l},\qquad
 \lambda_*=\frac1\kappa,\qquad
 \mathcal R_*=\frac{\ln\cosh(\kappa/2)}{\kappa} . \tag{RG5b}
$$
Indeed $r=1/2-t_*=1/(1+e^\kappa)$ and $h(r)=\ln(1+e^{-\kappa})+\kappa r$. Here $d_i\ge0$ for every available tree at $\lambda_*$, so any strict information continuation is safe to execute; **stopping** can still lose $\mathcal R_*$. As $B\downarrow0$, $1/2-l\sim B/4$, $\ln2-h(l)\sim2(1/2-l)^2$ by the second derivative, and $\ln\cosh x\sim x^2/2$. Thus $\lambda_*\sim2/B$ while $\mathcal R_*\sim B/16$. At unrestricted diameter these give $\lambda_*=1/(2\ln2)$ and $\mathcal R_*=\ln(5/4)/(2\ln2)$, even allowing the two independent conditional columns above. This last number prices the best possible **constant** nat-to-risk price conversion for this binary model; it is not a conversion theorem for an arbitrary refusal table.

<a id="rg6"></a>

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

<a id="rg7"></a>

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

<a id="rg7a"></a>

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

---

<a id="conversion"></a>

## Theorem I-F. One price for every binary prior

The rule of RG5 may adjust the conversion to the **current posterior**. A common price manual cannot. We solve both orders of calibration at small diameter, and the common-price problem exactly at every diameter. Even when two prices have the same physical units, interchanging the infimum over price conversion and the supremum over prior can cost a strictly positive amount.

<a id="pc1"></a>

### PC1. The margin coordinate and the last information with no bit gain

Use binary error, the full posterior-domain experiment of RG4–5 at path log-likelihood diameter $B>0$, and predictable nonnegative prices. Write $\mathcal R_{p,B}(\lambda)$ for RG4's worst regret in decision units at prior $p$ and conversion $\lambda>0$. In particular the transfer retains the Bayes report for the decision loss. Define
$$
 \begin{aligned}
 L_B&=\sup_{0\le p\le1}\inf_{\lambda>0}\mathcal R_{p,B}(\lambda),\\
 U_B&=\inf_{\lambda>0}\sup_{0\le p\le1}\mathcal R_{p,B}(\lambda).
 \end{aligned} \tag{PC1}
$$
Reflect labels to take $p\le1/2$ and put $m=1-2p$. First take $B$ finite. Write $q=B/2$, $x=\tanh q$, $v=\operatorname{atanh}m$ for $m<1$, and
$$
 g(s)=\frac{\Phi(\tanh s)}{\tanh s}
     =s-\frac{\ln\cosh s}{\tanh s}\quad (s>0),\qquad g(0)=0 .
$$
The function $g$ is strictly increasing and strictly concave for $s>0$. Indeed $g'(s)=\ln\cosh(s)/\sinh^2 s$ is positive, with limit $1/2$ at zero. It decreases strictly because $2\ln\cosh s>\tanh^2 s$, as seen by differentiating the difference. In particular $0<g(s)<s/2$. The entropy identities use
$$
 \Phi(z)=z\operatorname{atanh}z+\tfrac12\ln(1-z^2),\qquad
 \max_{0\le z\le1}\{\gamma z-\Phi(z)\}=\ln\cosh\gamma
 \quad(\gamma\ge0),
$$
with the first identity inside $(-1,1)$ and the second maximized at $z=\tanh\gamma$ by differentiation.

Let $S_B(m)$ denote the **most information that can be acquired with zero decision gain**, and put $M_B=\max_{0\le m\le1}S_B(m)$. Then

<a id="pc1a"></a>

$$
 S_B(m)=
 \begin{cases}
  m g(q+v)-\Phi(m),&0\le m\le x,\\
  \Phi(x)-\Phi(mx),&x\le m\le1 .
 \end{cases}
 \qquad
 M_B=\max_{0\le m\le x}\{m g(q+v)-\Phi(m)\}. \tag{PC1a}
$$
For $m<x$, set $a=1-2l=\tanh(q+v)$ and $b=2u-1=\tanh(q-v)$ with the notation of RG5. Substitution in $s_0$ gives the first formula. Also
$$
                \kappa=g(q+v)+g(q-v)\le2g(q).
$$
At $m\ge x$, the upper posterior endpoint is at most $1/2$. Every experiment stays in the old decision cell. Its maximum information is achieved by spreading to the interval endpoints. The endpoints are the posteriors of a binary symmetric observation of crossover $(1-x)/2$, since its two log-likelihood ratios are $\pm B$. That observation has output bias magnitude $mx$ and conditional bias magnitude $x$, proving the second formula, including the deterministic limit. At $m=x$ the two calculations coincide because the zero-gain chord uses both endpoints, the upper one exactly $1/2$. The second expression decreases on $[x,1]$.

**An optimizer simplification for RG5.** If $t_*>t_0$ then the folded-error branch is active and $t_*=p-(1+e^\kappa)^{-1}$. In particular the branch constrained by the upper endpoint can be optimal only at the kink. To prove it take $m<x$ and let $z=1-2y\ge b$ on the constrained branch of RG5, including a join. If $S'(t)\le\kappa$, use
$D(\mathrm{Ber}(u)\Vert\mathrm{Ber}(y))=\Phi(b)-\Phi(z)+(z+b)\Phi'(z)$ to get
$$
 \frac{\Phi(a)}a\ge\Phi'(z)+\frac{z\Phi'(z)-\Phi(z)}b
      \ge z+\frac{z^2}{2b}\ge\tfrac32 z .
$$
Here $z\Phi'(z)-\Phi(z)=-\ln(1-z^2)/2$. The positive series for $\Phi(a)/a^2$ increases to $\ln2<3/4$, by integrating the series of $\operatorname{atanh}a$ and taking the endpoint limit. Thus $a>2z$. But $a=\tanh(\operatorname{atanh} b+2\operatorname{atanh}m)\le b+2m$, so $m>z/2$. The information $S(t)$ plus $\Phi(m)$ is a convex combination of $\Phi(z)$ and $\Phi(b)$, at most $\Phi(z)<3z^2/4<m\Phi(a)/a$. This gives $S(t)<s_0$, as required. The case of a missing constrained branch needs no such calculation.

**A fixed positive margin.** Fix $0<p<1/2$, put $A_0=\ln((1-p)/p)$ and take $B\downarrow A_0$ from above. Then

<a id="pc1b"></a>

$$
 \inf_{\lambda>0}\mathcal R_{p,B}(\lambda)
       \sim p(1-p)(B-A_0),\qquad
 \lambda_*(p,B)\sim\frac{B-A_0}{2\ln\cosh A_0}. \tag{PC1b}
$$
Indeed $b=\tanh((B-A_0)/2)$ tends to zero, $l\to l_c=p^2/(p^2+(1-p)^2)$ and $(p-l)/(u-l)\to2p(1-p)$. All positive gains are on the constrained branch. There $S'(t)\ge D(\mathrm{Ber}(u)\Vert\mathrm{Ber}(p))/b\to\infty$, while $\kappa$ stays bounded. Thus $t_*=t_0$ and $S(t_{\max})-S(t_0)=\kappa t_{\max}=O(b)$ implies $t_{\max}-t_0=O(b^2)$. The upper posterior mass $t_0/b$ tends to $2p(1-p)$, hence $y(t_0)\to l_c$. Directly $D(\mathrm{Ber}(1/2)\Vert\mathrm{Ber}(l_c))=\ln\cosh A_0$. Apply RG5a. The conversion tends to **zero** here, whereas it diverges at the fair bit when the diameter shrinks.

<a id="pc2"></a>

### PC2. Exact common conversion and the cost of not knowing the prior

Let $\gamma_B>0$ solve $\ln\cosh\gamma_B=M_B$. For every $0<B<\infty$,
$$
 \boxed{\qquad
    \lambda_B=\frac1{2\gamma_B},\qquad
    U_B=\frac{M_B}{2\gamma_B},\qquad
    0<L_B<U_B .
 \qquad}\tag{PC2}
$$
Here $\lambda_B$ is the unique minimizer for the common price. The largest price of information-licensed **premature stopping** and the supremal loss below doing nothing from a strictly profitable information optimizer are both $U_B$ at this conversion. The greatest decision regret of any information optimizer is also $U_B$, **not** their sum. These extrema are over all priors and experiments in PC1, not over prices at one common prior. Each kind of failure is witnessed, or approached, by just one column, so no positive conditional dependence budget is needed. At $B=\infty$ the formula extends with
$$
 M_\infty=\ln(5/4),\qquad \gamma_\infty=\ln2,\qquad
              L_\infty=U_\infty=\frac{\ln(5/4)}{2\ln2}.
$$
At $B=0$ no information or decision gain is possible and every positive conversion has zero regret.

**Proof, two lower bounds.** Write $\gamma=\gamma_B$, $M=M_B$ for finite positive $B$. By the entropy maximization in PC1,
$$
              g(q)<\gamma\le g(2q)<q .
$$
For the first inequality, evaluate the expression for $M$ at $m=\tanh g(q)\in(0,x)$ and use the strict increase of $g$. The middle inequality uses $g(q+v)\le g(2q)$ on $0\le m\le x$. For every conversion $\lambda$ the prior realizing $M$ and its zero-gain experiment force width at least $\lambda M$, by comparison with stop. The fair prior forces width at least
$$
           \max_{0\le z\le x}\{z/2-\lambda\Phi(z)\},
$$
using symmetric posteriors $(1\pm z)/2$ and stop. At $\lambda_B$ the maximizer is $z_0=\tanh\gamma<x$, and the value equals $\lambda_B M$. For every smaller $\lambda$ that same pair gives a strictly larger value; for every larger $\lambda$ the zero-gain bound is strictly larger. It remains to prove that no prior costs more at $\lambda_B$.

**Proof, upper bound.** The regret at each prior is the width of $\Delta-\lambda_B I$. For $m\ge x$ this is $\lambda_B S_B(m)$. For $m<x$ the lower ordinate in RG5 and $2\gamma>\kappa$ show that the least residual is exactly $-\lambda_B S_B(m)$. For the upper end put $z=m+2\Delta$, so that $z$ is the final mean absolute posterior bias. Jensen gives $I\ge\Phi(z)-\Phi(m)$, and hence
$$
 \Delta-\lambda_B I\le
 \lambda_B\{\gamma(z-m)-\Phi(z)+\Phi(m)\},\qquad m\le z\le1 .
$$
When $m\ge z_0$ the right side is nonpositive, proving the upper bound there. Otherwise apply the identity of PC1 and add $\lambda_B S_B(m)$. The width is at most
$$
           \lambda_B\{ M + m[g(q+v)-\gamma]\}.
$$
This is at most $\lambda_B M$. In fact substituting $z_0$ into the expression defining $M$ gives
$$
 z_0 g(q+\operatorname{atanh}z_0)-\Phi(z_0)
      \le M=z_0\gamma-\Phi(z_0),
$$
and $g$ is increasing. It follows also that for $0<m<z_0$ the bound is strict. This argument does not exchange the order of the adversarial choice of prior and the choice of slope. Charging the fair experiment its full information permits a premature stop losing exactly $U_B$; charging the zero-gain experiment slightly less than $M$ forces a strictly profitable but harmful information purchase approaching the same loss. This proves the claims on the two errors and the unique common price.

**Proof, strict price of a common slope.** At $m=0$ the unique minimizing slope of RG5b is $1/(2g(q))>\lambda_B$. Thus the local optimum there is strictly below $U_B$. We already have strict inequality at $0<m<z_0$. If $m=z_0$, equality would require $S_B(z_0)=M$, hence $g(q+\operatorname{atanh}z_0)=\gamma$. But then $S_B'(z_0)=z_0 g'(q+\operatorname{atanh}z_0)/(1-z_0^2)>0$, contradicting maximization at an interior point. If $z_0<m<x$, decrease the price conversion slightly to $\lambda'$ with $\gamma<1/(2\lambda')<\operatorname{atanh}m$. The Jensen upper end is still zero and the lower end is $-\lambda'S_B(m)$, strictly improving on the common worst bound. For $m\ge x$ the local infimum is zero.

These pointwise strict inequalities imply a strict inequality of suprema. For fixed $\lambda$, the largest residual difference over two posterior splits is upper semicontinuous in $p$: each extremizer uses at most three points by DR1 (take its information coordinate), so along a convergent sequence of priors take subsequences of both sets of weights and posteriors. The diameter inequalities are closed; the entropy-difference and Bayes-gain expressions are continuous even at the deterministic priors, where the mean condition forces a constant supported posterior. The infimum of upper semicontinuous functions is upper semicontinuous, so its maximum on $[0,1]$ is attained. Positivity follows from the fair prior. This proves strictness.

For infinite diameter, $S_\infty(m)=m\ln2-\Phi(m)$ from DR3, maximized at $m=\tanh(\ln2)=3/5$. Thus $M_\infty=\ln\cosh(\ln2)=\ln(5/4)$. Use the same width proof with $x=1$, $g(q\pm v)=\ln2$, $\kappa=2\ln2=2\gamma_\infty$ for $m<1$ (equality of the lower slopes suffices). The deterministic priors are trivial. Now the fair prior by itself has the common optimal width, so the strict gap disappears. $\square$

<a id="pc3"></a>

### PC3. Locating the worst zero-gain prior

There is a single transition in PC1a. Let $B_c$ be the unique positive root of
$$
          (2\cosh B-1)\ln\cosh B=B\sinh B . \tag{PC3}
$$
For $0<B\le B_c$, $M_B=\Phi(x)-\Phi(x^2)$ and the unique maximizing bias magnitude is $m=x$. For $B>B_c$ it is $m=\tanh v$ at the unique $0<v<q$ solving
$$
           q=\sinh q\,\cosh(q+2v)\,g'(q+v).
$$
Consequently the common conversion and value can be computed by monotone scalar equations without any optimization over observation trees. As $B\downarrow0$,

<a id="pc3a"></a>

$$
 \lambda_B=1/B+B/6+O(B^3),\qquad
 U_B=B/8-5B^3/192+O(B^5). \tag{PC3a}
$$

**Proof.** Differentiate PC1a for $0\le m\le x$ from its first branch:
$$
 S_B'(m)=g(q+v)+\sinh v\cosh v\,g'(q+v)-v
          =q-\sinh q\,\cosh(q+2v)\,g'(q+v).
$$
Use $\sinh(q+v)\cosh(q+v)-\sinh v\cosh v=\sinh q\cosh(q+2v)$. The subtracted expression is strictly increasing in $v$. Its log derivative, with $s=q+v$, is
$$
 2\tanh(2s-q)+\frac{\tanh s}{\ln\cosh s}-2\coth s>0 ,
$$
since $2s-q\ge s$ and $\sinh^2s>2\ln\cosh s$ by differentiation. Thus $S_B$ is strictly concave on this interval. Its initial slope is $g(q)>0$. The slope from the left at $m=x$ is
$$
  \frac{B\sinh B-(2\cosh B-1)\ln\cosh B}{2\sinh B}
$$
by the double-angle identities. For $f(B)=(2\cosh B-1)\ln\cosh B-B\sinh B$,
$$
 f'(B)/\sinh B=2\ln\cosh B+1-1/\cosh B-B\coth B .
$$
This last expression increases from $-1$ to infinity: its derivative is at least $2\tanh B-\coth B+B/\sinh^2 B\ge\tanh B>0$, using $B\ge\tanh B$. Since $f(0)=0$ and $f$ eventually grows without bound, it has a unique positive root. This proves the location claims. Finally $\tanh(B/2)=B/2-B^3/24+O(B^5)$ and $\Phi(x)=x^2/2+x^4/12+O(x^6)$. It follows that $M_B=B^2/8-3B^4/64+O(B^6)$. Solving $\ln\cosh\gamma_B=\gamma_B^2/2-\gamma_B^4/12+O(\gamma_B^6)=M_B$ gives $\gamma_B=B/2-B^3/12+O(B^5)$, proving PC3a. $\square$

**Numerical checks at finite diameter.** We have
$$
   1.517886336690<B_c<1.517886336691 .
$$
For $B=\ln3$, $m=x=1/2$ maximizes the zero-gain information and
$$
 1.104028420707<\lambda_B<1.104028420708,\qquad
 .109550635399<U_B<.109550635400 .
$$
In contrast the fair-prior conversion in RG5b at $B=\ln3$ is in $(1.9111391257,1.9111391258)$ and its minimized regret is in $(.06467321750,.06467321751)$. For the first bracket test $f(\ln R)$ at $R=4.562571256686,4.562571256687$, using $\cosh(\ln R)=(R+1/R)/2$, $\sinh(\ln R)=(R-1/R)/2$ and the FW8 log bounds. For the common price take $M_B=\Phi(1/2)-\Phi(1/4)$, bisect $-\ln(1-z^2)/2=M_B$ on $[0,1/2]$ for 59 steps and use $\gamma_B=\operatorname{atanh}z$. For the fair price $e^\kappa=27/16$ so $\ln\cosh(\kappa/2)=\ln(43/24)-(\ln3)/2$.

<a id="pc4"></a>

### PC4. The local alternative has three small-diameter regimes

Here $x$ is a normalized information coordinate, **not** the endpoint in PC1. At the exact no-crossing boundary use the minimizing slope zero of the closed problem, i.e. an infimum for strictly positive conversions. We show
$$
       L_B=\tfrac12(\sqrt2-1)^2\,B+O(B^3),\qquad
       U_B-L_B=\left[\tfrac18-\tfrac12(\sqrt2-1)^2\right]B+O(B^3).
       \tag{PC4}
$$
For sufficiently small diameter, the maximizing priors for the local problem are neither the fair bit nor the maximizers of the no-gain information in PC3.

Let $B\downarrow0$, $0<p\le1/2$, $r=B^{-1}\ln((1-p)/p)\in[0,1]$, and normalize the gross pair as $(x,T)=(8I/B^2,2\Delta/B)$. In these units the price slope is $\nu=\lambda B/4$. Uniformly in $r$, the normalized feasible set is within $O(B^2)$ in both directions of
$$
 C_r=\{(E Z^2,E(Z-r)_+): E Z=0,\quad -1\le Z\le1\}.
$$
Indeed $Z=4(X-p)/B$ for posterior $X$ has mean zero and is bounded by one in magnitude since the derivative of the logistic function is at most $1/4$. Its allowed interval contains $[-1+O(B^2),1-O(B^2)]$ with a common inward shrinkage: over the whole logit range $[-2B,2B]$ the derivative differs from $1/4$ by $O(B^2)$. Every limiting law can therefore be shrunk by the same factor $1-O(B^2)$ to give a feasible posterior split. Taylor expansion $h(1/2+u)=\ln2-2u^2+O(u^4)$ and $4(p-1/2)/B=-r+O(B^2)$ give the two normalized coordinates, uniformly since $Z$ is bounded. Finite realizations suffice for the moment hull.

The lower ordinate of $C_r$ is $(x-r)_+/2$ on $[0,1]$. Use $(Z-r)_+\ge(Z-r)(Z+1)/2$ and nonnegativity. The law on $-1,r$ of mean zero has $x=r$ and zero gain. Mix it with zero or the symmetric endpoints. The upper ordinate is
$$
 U_r(x)=
 \begin{cases}
 (\sqrt{x+r^2}-r)/2,&x\le1-2r,\\
 (1-r)x/(1+x),&x\ge1-2r.
 \end{cases}
$$
In the first case $2T+r=E|Z-r|\le\sqrt{x+r^2}$, with equality at a mean-zero mixture on $r\pm\sqrt{x+r^2}$, including the degenerate zero law when needed. Otherwise use $(Z-r)_+\le(1-r)(Z+x)^2/(1+x)^2$: on $Z>r$ the ratio $(Z-r)/(Z+x)^2$ is increasing up to one because $x+2r\ge1$. Equality in expectation is attained on $-x,1$ with weights $1/(1+x),x/(1+x)$.

The normalized strip width for bounded $\nu$ differs from its $C_r$ counterpart by $O(B^2)$ uniformly. All minimizing nonnegative slopes can be kept in a fixed bounded interval: there is a point with $x=1+O(B^2)$ and bounded $T$, as well as the origin, while slope zero has bounded width. The profile at $r<1$ has a unique minimizer by strict concavity of the upper boundary and agreement of derivatives at the join. At $r=1$ the optimum is zero slope. For any sequence with $r$ tending to a point in $[0,1]$, compactness of the slopes and continuity of the two limiting ordinates force convergence to that minimizer (for $r=1$ itself use the relaxed slope). The vertical width for $r<1$ is maximized at $x_*=\max(r,1/4-r^2)$: differentiate the upper branch against slope $1/2$ above the kink at $r$, and below it use monotonicity. This gives with $r_c=(\sqrt2-1)/2$ and $\mathcal R_* = \inf_{\lambda>0}\mathcal R_{p,B}(\lambda)$
$$
 \begin{array}{c|c|c}
  \text{range of } r & \mathcal R_*/B\ \text{to } O(B^2)
      & \lambda_* B\ \text{to } o(1)\\ \hline
  0\le r\le r_c & 1/16+r^2/4 & 2\\
  r_c\le r\le1/3 & (\sqrt{r+r^2}-r)/4 & 1/\sqrt{r+r^2}\\
  1/3\le r\le1 & r(1-r)/(2(1+r)) & 4(1-r)/(1+r)^2 .
 \end{array}
$$
For $r>1$ the infimum regret is zero. In particular the hardest prior if the price conversion can depend on it has $r\to\sqrt2-1$ by the derivative in the last row, and $\sup_p\mathcal R_*/B\to(\sqrt2-1)^2/2$. It is not the fair bit.

Indeed the first row increases, and so does the second because $1+2r>2\sqrt{r+r^2}$. The third row has derivative with the sign of $1-2r-r^2$, giving its unique peak at $\sqrt2-1$. The uniform $O(B^2)$ normalized error survives maximization. Combining with PC3a proves PC4. The normalized optimal slopes converge uniformly to the displayed continuous piecewise function: otherwise take a violating sequence, extract a convergent subsequence of $r$ and bounded normalized slopes and use the uniqueness argument just given. $\square$

---

<a id="conservation"></a>

## Theorem II. A conservation identity and a general sharp rate theorem

<a id="ge1"></a>

### GE1. Six terms that cannot spend the same nat twice

For each $n$, take finite primary data $S$ and secondary truths $Z_1,\dots,Z_n$ with **arbitrary** joint law. An independent tape $R$, one label $M$ and $W=(M,R)$ are as in M1. The free record $V_i$ available just before the secondary experiment may depend on the primary read tree. Require
$$
 Z_i\;-\;(S,W)\;-\;V_i
$$
to be a Markov chain, meaning conditional independence of the ends given the middle. For example $V_i$ may be the primary transcript at a randomized side for index $i$. A new sensor informative about $Z_i$ beyond $(S,W)$ must be priced *after* this cut or included in $S$; it is not a free record. Use any finite list of normalized conditional primary reference laws $Q_{j,W}$ on the entire $S$, with weights $\omega_j\ge0$ summing to one and finite cross-entropies. Let
$$
 \begin{aligned}
 \mathcal A&=\sum_j\omega_j E[-\ln Q_{j,W}(S)],&
 \mathcal K&=\sum_j\omega_j E D(P_{S|W}\Vert Q_{j,W}),\\
 \mathcal D&=\sum_i H(Z_i)-H(Z^n|S),&
 \mathcal J&=\sum_i E D(P_{Z_i|V_i}\Vert P_{Z_i}).
 \end{aligned}
$$
Use $\operatorname{TC}(Z^n|S,W)=\sum H(Z_i|S,W)-H(Z^n|S,W)$. Then the following is an **identity**:
$$
\begin{aligned}
 \ln|\mathcal M|-H(S)+\mathcal A+\mathcal D
 &=\mathcal K+\mathcal J\\
 &\quad+\ln|\mathcal M|-H(M|R)+H(M|S,Z^n,R)\\
 &\quad+\operatorname{TC}(Z^n|S,W)+\sum_i I(Z_i;S,W|V_i).
\end{aligned} \tag{GE1}
$$
In particular the last four nonnegative terms describe exactly when the first two expenditures saturate the supply. No conditional independence of the targets given the archive is presumed.

**Proof.** By expansion $\mathcal A-\mathcal K=H(S|W)$ and $H(S)-H(S|W)=H(M|R)-H(M|S,R)$. Split $H(M|S,R)$ into $H(M|S,Z^n,R)$ and $H(Z^n|S)-H(Z^n|S,W)$. Insert $\sum_i H(Z_i|S,W)$ and use $I(Z_i;S,W)=I(Z_i;V_i)+I(Z_i;S,W|V_i)$ by the Markov hypothesis. Rearranging proves GE1. $\square$

One primary reference can generate the first bank from independent flips of its zero-read predictions using the common comparison crossover in AR1K and then generate the second from a product of flips about a **full-read** decoder evaluated on that first word. Reverse the order for the other reference, and average with equal weights. Both are genuine distributions, even when multiplying the two full conditionals together would not give a joint law. Then $\mathcal K$ is half the four-KL cost in AR1K. This is a place where a choice of normalized reference, rather than a heuristic sum of local errors, changes the proof.

At a secondary node with prior $x=P_{Z_i|V_i}$ define the feasible menu of cost vectors $v$ by evaluating the *same* conditional experiment, admissible information or risk stopping rule, original reports and protected edit table. For example $v$ may contain a paid classification loss, a premature-stop probability, and a revision residual in the units of ED2. Use a common prescription constraint if the law is ambiguous. For finite policies one can enumerate the BK1 choices, use DR4 to test soundness and ED3 to optimize linear responses. For identical marginal law $\pi$ of all $Z_i$ and a common menu $\mathcal A_{\rm loc}$ of pairs $(x,v)$, put
$$
 L(\lambda,u)=\inf_{(x,v)\in\mathcal A_{\rm loc}}
 \{D(x\Vert\pi)+\lambda\cdot v+u\cdot(x-\pi)\},\qquad \lambda\ge0 .
$$
Any implementation with average cost vector $\bar v$ obeys

<a id="ge1a"></a>

$$
 r\ \ge\ \frac{H(S)-\mathcal A-\mathcal D+\mathcal K}{n}
          +L(\lambda,u)-\lambda\cdot\bar v,\qquad
 r=\ln|\mathcal M|/n . \tag{GE1a}
$$
Indeed the posterior means average to $\pi$; integrate and use GE1. This cut remains valid for a relaxation of the local menu. If the posterior belongs to a smaller polytope, or if one has an actual conditional dependence budget, restrict the menu using DR1–DR2 or the BK cuts. The decoder's value on one law and the editor's value on a different law cannot be used as though observed together. The term $\mathcal D$ is indispensable: if $Z_i$ is already part of the primary data, charging all its revealed information again would give a false universal redundancy theorem.

<a id="ge2"></a>

### GE2. Exact rate for local posterior constraints, beyond a binary panel

First take no primary data, and iid $Z_i\sim\pi$ with positive probabilities on a finite alphabet $\mathcal Z$ of size $m$. The archive sees the word. The queried index is uniform and independent of the word, tape, label and coins. Its reader sees the label, coordinate and public tape, then may run its own experiment. Suppose all its conditional requirements and costs $v\in[0,C]^j$ are described by a compact menu $\mathcal A_{\rm loc}$ of posterior-cost pairs: each listed pair has a realizable strategy at that posterior, independent across coordinate-label entries, with no communication between queries or additional shared norm bound. An upper cost bound may be used by closing the menu upwards within the box, including all attainable values. The cost target is $E v\le D$ componentwise. Define
$$
 \mathcal R(D)=\min_{\mu}
 \left\{E_\mu D(x\Vert\pi):
  (x,v)\in\mathcal A_{\rm loc},\quad E_\mu x=\pi,\quad E_\mu v\le D\right\}.
 \tag{GE2}
$$
A nonempty minimum needs at most $m+j$ atoms. For every $n$, $r\ge\mathcal R(D)$, and
$$
 \mathcal R(D)=\sup_{\lambda\ge0,u}[L(\lambda,u)-\lambda\cdot D].
$$
Here $D(\cdot\Vert\cdot)$ denotes divergence, not the target vector. These assertions follow from GE1 or the posterior chain rule, compactness, weight elimination keeping mass, $m-1$ means and $j$ costs, and separation of $(\pi,D,\mathcal R(D)-\epsilon)$ from the compact convex hull of $(x,v,D(x\Vert\pi))$ extended upwards in costs and rate. The rate coefficient must be strictly positive since the optimum is feasible. An empty feasible set gives $+\infty$: if the menu is nonempty separate $(\pi,D)$ strictly from the compact convex hull of $(x,v)$ extended upwards in cost. Its normal has nonnegative cost components. Scaling this strict gap in the dual gives $+\infty$ since divergence is nonnegative. An empty menu has empty infimum by convention.

For a matching assertion assume:

* every posterior has some admissible fallback policy with costs in the box;
* the optimum can be approached by **finite** mixtures with mean exactly $\pi$, strict mean slack in each retained constraint, and the following stability at each atom $(x,v)$: for every $\eta>0$, all sufficiently close posteriors supported on $\operatorname{supp}x$ have an admissible policy costing at most $v+\eta\mathbf1$.

Then the limit of minimum fixed-length rates is exactly $\mathcal R(D)$, attained asymptotically by deterministic encoders, even with a requirement of actual, not surrogate, posterior soundness at every record. Stability is a genuine hypothesis: a hard tie constraint on a vanishingly rare label is not automatically preserved by approximation.

**Proof of achievability.** Fix such a mixture $(w_a,x_a,v_a)$ on finitely many positive atoms. For every input type $P$ with $\|P-\pi\|_\infty\le n^{-1/4}$ choose integer counts $n_{za}$ with row sums $nP_z$ by rounding
$$
 nP_z w_a x_a(z)/\pi_z
$$
down and distributing the bounded remainder within the positive entries of that row. Set $n_a=\sum_z n_{za}$. Uniformly over those types, $n_a/n\to w_a$ and $n_{za}/n_a\to x_a(z)$ with no new positive entries. Write $N$ for the size of the input type. For each sequence of indices of counts $n_a$, the number of compatible input words with this joint type is
$$
 V=\prod_a n_a!/\prod_{z,a}n_{za}!.
$$
By the type bound of M4, $\ln(N/V)=n[H(\pi)-\sum_a w_a H(x_a)+o(1)]$ uniformly. The expression in brackets is $E D(x_a\Vert\pi)+o(1)$ by the mean constraint.

If $\sum_a w_a H(x_a)>0$, then $V$ is exponentially large. Draw $\lceil n^8 N/V\rceil$ independent index sequences of type $(n_a)$ uniformly. By permutation symmetry every word has incidence probability $V/N$. All word degrees concentrate to relative error $n^{-2}$ on some list: for a sum of independent indicators of mean $b$, the failure probability at relative error $u\in(0,1)$ is at most $2e^{-bu^2/3}$ (proved in FW6), so even the union over $m^n$ words has probability tending to zero. Assign each word independently to a uniformly chosen incident list entry. For a fixed entry all $V$ selection probabilities lie between the reciprocal extreme degrees. At a position with index $a$, precisely the fraction $n_{za}/n_a$ of its candidates have symbol $z$. For a nonzero fraction this is bounded away from zero for large $n$. Thus the expected cell sizes and all nonzero coordinate counts are exponentially large. The same concentration estimate with a union bound over entries, positions and symbols yields a deterministic assignment making all these counts accurate within relative error $n^{-2}$. Ratios of the counts differ uniformly from $n_{za}/n_a$ by $o(1)$. They are the **actual** posteriors because the type is part of the label and the source law is constant on a type. Zeros are preserved. If the average conditional entropy is zero, each $x_a$ is a point mass and sending each typical word exactly with one compatible index sequence prescribed for it has the asserted rate and posteriors.

Concatenate the polynomially many type lists, and give the atypical union one fallback label. Its probability tends to zero: each empirical proportion has variance at most $1/(4n)$, so a union bound after the second-moment inequality suffices. Apply stability at the finitely many atoms with $\eta$ strictly inside the mean slack. Costs from atypical words and rounding are absorbed for large $n$. The limiting rate is bounded by that of every approximating mixture, proving the claim. $\square$

<a id="ge2a"></a>

**GE2a (why stability matters).** Let $Z_i$ be fair signs, $x$ the posterior probability of a plus, and $a=\sqrt2/4$. Permit cost zero only for $x=a,1-a$, and unit cost everywhere; include upward closure inside $[0,1]$. This compact menu has a fallback everywhere. The symmetric two-atom law at the special points gives strict slack for $D=1/4$, and mixing this law into an optimum approximates the value with strict slack. Nevertheless every deterministic encoder of the finite fair word, even conditionally on a public tape, has rational posterior at each reached label. The special values are irrational (squaring a reduced fraction for $\sqrt2$ would force both numerator and denominator even). Such a code pays one, for every length. Strict cost slack alone cannot replace posterior stability in the deterministic matching claim. This example does not preclude private randomization.

**Joint consequence.** With independent primary banks and this iid secondary word, no direct secondary sensor before the primary decision, and conditional menus implemented as above, the rate of GE2 adds to the primary entropy rate in FW5, with an *additional* lower charge $\mathscr L/(2n)$ from GE1. Indeed $\mathcal D=0$, and a primary reference in each order gives exactly this KL. GE2's code can be paired with the independent primary code, which does not change the secondary posteriors. Thus for growing depth and length the intercept is exact whenever FW5 applies. GE2 alone promises no finite convergence rate at constraint boundaries. FW6 below obtains the stronger finite order for a symmetric menu even without the fallback hypothesis. M3 and GE2 differ crucially: in M3 all rows must pass, while here typicality only controls averages; admissibility itself is still required on every record.

<a id="ge3"></a>

### GE3. Private randomization removes the posterior-stability hypothesis

Keep GE2's finite iid source, bounded menu and fallback at every posterior. Now allow the encoder private randomization, **not revealed** to the reader and not charged as an extra port. For each finite Bayes-plausible mixture $(w_a,x_a,v_a)$ of menu points write
$$
 I=\sum_a w_a D(x_a\Vert\pi),\qquad \bar v=\sum_a w_a v_a .
$$
Discard zero weights. For this fixed mixture there exist fixed-length codes, for all sufficiently large $n$, with
$$
 r\le I+O(\sqrt{\ln n/n}),\qquad E v\le\bar v+O(\sqrt{\ln n/n})\mathbf1.
 \tag{GE3}
$$
Outside **one** fallback label of probability $O(1/n)$, every true conditional marginal at every coordinate is **exactly** a prescribed $x_a$, not just close. Hence with mixtures approaching the optimum with strict mean slack as in GE2 the asymptotic rate is $\mathcal R(D)$ without any local stability assumption. In particular a strict feasible finite law suffices when the optimum is finite: mix a small proportion into an optimizer. At a boundary without strict slack (GE3) gives the limiting region with vanishing cost allowance, not necessarily exact feasibility at each $n$.

**Proof.** The two operations below have different purposes: first repair conditional moments after discarding high-density words, then control pointwise overshoot with a small list of repaired laws. Mere closeness in variation before the first operation would not suffice.

Draw a candidate sequence $a^n$ independently with law $w$. Call it good if its empirical frequencies are within $C\sqrt{\ln n/n}$ of $w$ in every entry, taking $C$ large and fixed. The probability of failure is at most $n^{-10}$ for large $n$. For such a candidate write $P=\prod_i x_{a_i}$ and $\Pi=\pi^{\otimes n}$. There is a constant $C'$ independent of the particular good sequence such that the set
$$
 B=\{z:P(z)\le e^{n(I+C'\sqrt{\ln n/n})}\Pi(z)\}
$$
has $P(B^c)\le n^{-10}$. Indeed under $P$ the log density ratio is a sum of independent variables bounded per site on the support of a fixed finite mixture, with mean at most $nI+O(\sqrt{n\ln n})$ by goodness. For both estimates the elementary upper tail bound for a sum of $n$ independent variables of range length at most $b>0$ is $\exp(-2t^2/(nb^2))$ above its mean by $t>0$, and likewise below. The log moment generating function of a centered summand starts with value and derivative zero and has second derivative the variance under exponential reweighting. It is at most $b^2/4$ by comparison with the squared distance to the midpoint. Integrate twice, multiply the bounds and test at $4t/(nb^2)$.

Let $F$ be a column vector consisting of one and, for each coordinate, the centered indicators of all but one of its positive-probability symbols. The Gram matrix $E_P FF^\top$ is block diagonal by independence. The constant block is one and the others are positive definite: a linear combination of the uncentered indicators constant on the support must vanish, by evaluation at the omitted symbol. A point mass needs no indicators. There are only finitely many different blocks, so their least eigenvalues have a common positive lower bound. Since $\|F\|^2=O(n)$, deleting $B^c$ changes this matrix in operator norm by $O(n^{-9})$. The inverse of $G=E_P[1_B FF^\top]$ therefore has bounded norm. Put
$$
 d=G^{-1}E_P[1_{B^c}F],\qquad \widetilde P(z)=1_B(z)(1+F(z)^\top d)P(z).
$$
The added factor differs from one on $B$ by $O(n^{-9})$ uniformly. This is a nonnegative distribution for large $n$, with $E_{\widetilde P}F=E_P F$ by substitution. The first entry ensures normalization and the others fix every required marginal, including the omitted symbols since zeros stay zero.

For a bad candidate take $\widetilde P=0$. At every $z$ the random variable $X=\widetilde P(z)/\Pi(z)$ lies in $[0,B_n]$ with $B_n=2\exp(nI+C'\sqrt{n\ln n})$, and $EX\le 1+O(n^{-9})$, since the unmodified mixture equals $\Pi$ exactly. Take $L=\lceil n^6 B_n\rceil$ independent candidates. With positive probability at least $1-1/n$ of them are good and, simultaneously for **every** input word,
$$
 L^{-1}\sum_{j=1}^L\widetilde P_j(z)\le(1+2/n)\Pi(z).
$$
Indeed Markov bounds the chance of too many bad candidates by $n^{-9}$. For the other test $E\exp(sX/B_n)\le\exp((e^s-1)EX/B_n)$ by the chord on $[0,1]$. Taking $s=1/(2n)$ and $e^s-1\le s+s^2$ for $0\le s\le1$ (by the exponential series), the upper failure probability for one word is at most $\exp(-L/(3n^2 B_n))$ for all large $n$. This dominates a union over $m^n$ words.

Fix a successful list. Give each good label weight $1/[L(1+2/n)]$ with row posterior $\widetilde P_j$. The nonnegative residual of $\Pi$ has total mass at most $3/n$; normalize it as a single fallback label unless zero. This is an exact M2 split: conditional on the input word, select label $j$ with probability its weight times $\widetilde P_j(z)/\Pi(z)$ and otherwise use fallback. On a good label the costs follow from the listed policies, the exact posterior repair and the empirical frequencies. On fallback use the promised policies at its actual marginals. At most $L+1$ labels are needed, proving (GE3). $\square$

This construction also pairs with the independent primary code of FW5, while GE1 pays for arbitrary joint encoders. It makes no claim for a protocol revealing the private seed: disclosure can destroy the very posterior being prescribed.

<a id="ge4"></a>

### GE4. Exact posterior coding without a fallback or distortion slack

If **every atom has full support**, there is a stronger fixed-length result. Fix any finite mixture as in GE3 with $x_a(z)>0$ for all $a,z$. No stability assumption, fallback policy or strict tolerance is required. For all large $n$ a private stochastic encoder of rate
$$
 r\le I+O(\sqrt{\ln n/n})
$$
gives, at every coordinate $i$, a posterior exactly equal to the prescribed $x_{a_i(M)}$ at each reached label, and moreover
$$
 \Pr\{a_i(M)=a\}=w_a\quad\text{for every }a,i . \tag{GE4}
$$
Thus each coordinate has the exact prescribed average costs (upper bounds if the menu entries were upper bounds). Together with GE1 this identifies the asymptotic rate even for hard tie policies and boundary tolerances when a finite full-support optimizing mixture exists, or when finite full-support feasible laws approximate the optimum with **no** cost relaxation. All operations are on probability kernels; unrestricted real weights do not imply a finite fair-bit sampler for arbitrary input parameters.

**Proof.** Set $\alpha=1/n$ and temporarily replace each posterior by
$$
 y_a=\frac{x_a-\alpha\pi}{1-\alpha}.
$$
Their mean under $w$ is still $\pi$; for large $n$ their coordinates stay uniformly positive. This expansion away from the prior takes place **inside the encoder design**, not at a real decision node. The information cost changes by $O(1/n)$ by bounded derivatives. Apply the first, moment-repair part of GE3 with these replacements. All its constants can be uniform: the log ratios are bounded on a common compact set, and the finitely many covariance blocks stay positive definite by continuity. Choose the tail exponents $20$ instead of $10$. For a good candidate sequence the resulting law $P_j$ has exact marginals $y_{a_i^j}$ and density ratio at most $B_n$ with $C'$ enlarged. Set $P_j=0$ otherwise. For every word the expected ratio is at most $1+O(n^{-19})$.

It remains to force the **label proportions** exactly, not only in expectation over the random list. Sample $L=\lceil n^{30} B_n\rceil$ independent candidate sequences as in GE3. The chord bound with $s=1/(4n^2)$ gives
$$
 L^{-1}\sum_j P_j(z)/\Pi(z)\le1+n^{-2}\quad\text{simultaneously for all }z
$$
with probability tending to one: each failure has probability at most $\exp[-L/(10n^4 B_n)]$ for large $n$. Define $F_A$ on sequences of candidate indices just like $F$ in GE3, with the constant and the centered single-site indicators under $w^{\otimes n}$. Its population mean $e$ has just the constant entry one. Its population Gram matrix has uniformly positive least eigenvalue. With the same high probability the empirical mean and Gram matrix, both **zeroing out bad candidates** but dividing by $L$, differ entrywise from the untruncated population versions by at most $2n^{-8}$. The expectation discrepancy is at most $n^{-20}$, and the bounded-summand estimate from GE3 controls the $O(n^2)$ empirical entries. Fix one list satisfying both tests.

Call the empirical pair $b_A,G_A$. The matrix perturbation has operator norm $O(n^{-7})$ and the mean perturbation has Euclidean norm $O(n^{-15/2})$. Hence the weights
$$
 \lambda_j=L^{-1}1_{\{j\ {\rm good}\}}
 \left(1+ F_A(a^j)^\top G_A^{-1}(e-b_A)\right)
$$
are nonnegative, with parenthesis $1+O(n^{-7})$. By substitution $\sum_j\lambda_jF_A(a^j)=e$. Thus the weights sum to one and the indices at **each** site have exactly law $w$ under these weights. In particular $Q=\sum_j\lambda_jP_j$ has all one-site marginals $\pi$, and
$$
 Q\le (1+O(n^{-7}))(1+n^{-2})\Pi\le\Pi/(1-\alpha).
$$
Define the probability law $R_*=(\Pi-(1-\alpha)Q)/\alpha$. All its marginals are also $\pi$. At each positive label take the row law
$$
 P_j^*=(1-\alpha)P_j+\alpha R_* .
$$
Its $i$-th marginal is $(1-\alpha)y_{a_i^j}+\alpha\pi=x_{a_i^j}$. The weighted mixture equals $\Pi$ pointwise. Implement this split by M2 with **no flag** disclosing which part of $P_j^*$ was used. This proves GE4, including the rate since $\ln L=nI+O(\sqrt{n\ln n})$. $\square$

**Limits of this strengthening.** With only point-mass posteriors permitted, zero symbol errors, and a nonuniform full-support iid source, each reached label specifies an entire word. Even with private randomness the fixed-length rate is at least $\ln m$, strictly larger than $H(\pi)$, which is the single-letter information charge. A zero face can therefore obstruct boundary achievability. In the irrational two-atom example GE2a, in contrast, the atoms have full support and GE4 works with no fallback. This distinguishes a stochastic archive from deterministic labels even at nonzero allowed cost.

---

<a id="edits"></a>

## Theorem II-A. What has to be edited?

<a id="ed0"></a>

### ED0. The proposed universally positive cushion is false

For every $n\ge1$, every $\rho_{\rm edit}>0$ and any of $G=\{1\},C_M,U(1)$, take $n$ independent fair signs and a nuisance phase $g\in G$ with its uniform law. Observations reveal the signs and phase; the group rotates the nuisance. Require a deterministic archive to answer any delayed position with zero error. Even with independent randomization the minimum is $2^n$ labels: conditional on almost every public seed, a positive-probability mixture of two distinct sign words in one label would make a distinguishing position ambiguous. Equivalently the signs must be a function of the label and seed. Store precisely the sign word. All further ports, if present, are independent of the source and one another, with strictly positive prices. They have zero value for both criteria at every history; depth zero and one-step stopping are sufficient.

Keep the answer branch immutable. A revised score for question $j$ changes by $\theta_j X_j$ with $\|\theta\|_2\le\rho_{\rm edit}$. When a correction is requested at index $i$, any common prescribed signed coefficient $|y|\le\rho_{\rm edit}$ is realized by $\theta=y e_i$. It changes the response in a **source-dependent** direction and preserves every old answer and every other score exactly. At baseline the revised head may have score $-y_0 X_i/2$ for all $i$ with fixed $0<y_0\le\rho_{\rm edit}$, so the edit $y_0 e_i$ actually reverses a binary decision. No retained data beyond the archive are used; the request is not the hidden sign. Everything is invariant pathwise. A nontrivial covariant output can also be obtained by multiplying by a separately supplied current frame, if that is an explicit free input.

Thus zero slack, zero excess error, no premature stops, and a positive useful protected radius coexist. If a strictly positive realized slack is required, additionally split one label using an additional observed invariant nuisance coin at encoding (not a public tape), giving rate increment $\ln(1+2^{-n})/n\to0$; or allow any positive budget increment without using it. Conversely a scalar edit with protected response $u$ required to stay exactly zero cannot achieve target change $u\ne0$ even with unlimited memory. Rescaling the edit coordinates can also change a parameter radius with no change in behavior. An architecture-independent number depending only on the group, question names, tolerance and parameter norm cannot be positive in general, nor can all systems succeed just because their archives are large. The missing inputs include the response geometry and the information not already determined by protected decisions.

<a id="ed0a"></a>

**ED0a (no cushion despite a useful paid experiment and a nontrivial frame).** Fix one per-site task and repeat it at blocklength $n$. Use the same exact protected sign word $X^n$, but add iid fair signs $Z_i$ independent of it. The old service also predicts the queried $Z_i$ under FW1's prices and panel with $0<t<\beta<1$ and $d\ge2$. The panel is fresh, but the encoder may even see $Z^n$. Require mean paid loss at most $(1-t)/2$. Store only $X^n$. The prior at each panel is fair, so FW2 buys the whole panel strictly profitably for risk and for its matched nats price, with sound decisions at every reached history at lookahead $d$. The terminal sign mean is $\beta S_i$ where $S_i$ is the product of the $d$ replies. The paid target is met exactly. This does not weaken the original label lower bound: exact recovery of all $X_i$ is still required from the label alone. The base specification on a site and the product question rule are fixed throughout.

Give the editor one fresh GX1 pilot of positive energy for a new independent frame $g$ on $C_M$ or $U(1)$. For a correction requested at $i$, use the covariant response
$$
 \theta_i X_i S_i Q_g,\qquad Q_g=E(g\mid\text{pilot}),
 \quad \|\theta\|_2\le\rho_{\rm edit}.
$$
At baseline take zero. For a polarity $y=\pm1$ the request is to estimate $y c X_i Z_i g$, with fixed $0<c\le\min(1,\rho_{\rm edit}/\beta)$. The update $\theta=yc\beta e_i$ realizes exactly the posterior mean, changes no other site, preserves both old branches and gives squared error $c^2(1-\beta^2 E|Q_g|^2)<c^2$ by GX1. Neither $Z_i$ nor $g$ is supplied to the editor. All sign ports may use invariant pairs and the pilot rule transforms pathwise. Thus even with $\delta=\Phi(\beta)>0$, strict profitable continuation, a genuinely noisy output frame, a nonzero desired change and $K=d+1$ independent of length there is no positive necessary overhead. The same redundant-label split mentioned in ED0 is independent of $Z^n$ and so also works here. This is an existential counterexample, not a claim that every minimum-size encoder supports every edit.

<a id="ed1"></a>

### ED1. Exact protected linear inverse and local stability

Use Euclidean coordinates (a positive definite cost is whitened first). Let a finite linear edit $u$ satisfy $Hu=0$ for all exact protected and equivariance constraints, and let the target change be $Au$. If $Z$ has orthonormal columns spanning $\ker H$, set $K_e=AZ$ and
$$
 \sigma=\min_{\|s\|=1}\|K_e^\top s\|,\qquad \rho=\rho_{\rm edit}.
$$
Use a nonempty target dimension; a missing row direction gives $\sigma=0$. Exactly the requests $y$ with $K_e K_e^\dagger y=y$ and $\|K_e^\dagger y\|\le\rho$ are possible. The unique minimum-cost edit is $ZK_e^\dagger y$ for feasible $y$. The largest centered target ball has radius $\rho\sigma$, positive for $\rho>0$ exactly when
$$
 {\rm rank}\binom H A-{\rm rank}\,H=\dim y.
$$
Here $K_e^\dagger$ inverts the restriction to the orthogonal complement of the kernel onto its image and sends the orthogonal complement of the image to zero. These statements follow because $u=Zv$, every solution for $v$ is the minimum solution plus an orthogonal kernel vector, and the support in direction $s$ is $\rho\|K_e^\top s\|$ by Cauchy–Schwarz. Separation gives the ball criterion. Projecting the stacked image onto its first component gives the rank difference. The same argument treats shared channels by stacking their rows **before** computing the nullspace.

For a $C^1$ response $(C,T)$ vanishing at zero with derivatives $(H,A)$ suppose the exact protected set near zero has a $C^1$ coordinate chart $\varphi$ at zero with derivative $Z$. Then $\sigma>0$ is equivalent to a local $C^1$ right inverse through zero on this set, and to solvability for every sufficiently small $y$ with $\|u\|\le M\|y\|$ for some finite $M$. The infimum amplification is $1/\sigma$ for $\sigma>0$. Indeed $f(v)=T(\varphi(K_e^\dagger v))$ has derivative identity at zero. On a small closed ball its difference from identity is Lipschitz with constant $\eta<1$ by integrating the derivative. Iterating $v\mapsto y+v-f(v)$ stays in that ball for $\|y\|\le(1-\eta)$ times the radius and converges by the geometric-series bound to the unique fixed point there. The solution is Lipschitz in $y$ with constant $1/(1-\eta)$; substitution in the first-order expansion gives derivative $Df(v)^{-1}$, continuous since the derivatives stay within $\eta$ of identity. The lifted derivative at zero is $ZK_e^\dagger$, whose norm is $1/\sigma$ (equivalently use the unit-ball support criterion). Conversely, for each unit $s$ let $y=ts$, take $t\downarrow0$ and extract a convergent subsequence of $u/t$. Its limit lies in $\ker H$, maps to $s$ and has norm at most $M$. This proves necessity and the best asymptotic constant. A tangent nullspace alone is not enough: $C(u)=u^2$ has derivative zero but isolates zero.

<a id="ed2"></a>

### ED2. A finite-step certificate with the quantifiers in the right order

On $\|u\|\le\rho$ with positive input and output dimensions, consider **all** $C^{1,1}$ responses $F$ with $F(0)=0$, $\|DF(0)-J\|\le\eta$, and derivative Lipschitz constant at most $L$. Here $\eta,L\ge0$ and matrix norms are induced Euclidean norms. Exact protections already eliminated by structure need not be charged again. For a request $b$ write
$$
 \begin{aligned}
 g(r)&=\eta r+Lr^2/2,\qquad h_s(a)=\max_{0\le r\le s}(ra-g(r)),\\
 d(r)&=\max_{\|z\|=1}(z^\top b-r\|J^\top z\|).
 \end{aligned}
$$
Let $S_r=\{u:\|u\|=r\}$. For the residual $\|F(u)-b\|$ the following three optima are exact:
$$
\begin{aligned}
 v_-&=\inf_F\min_u\|F(u)-b\|
    =\min_{0\le r\le\rho}[\operatorname{dist}(b,JS_r)-g(r)]_+,\\
 v_*&=\sup_F\min_u\|F(u)-b\|
    =[\min_{0\le r\le\rho}(d(r)+g(r))]_+\\
    &=[\max_{\|z\|=1}(z^\top b-h_\rho(\|J^\top z\|))]_+,\\
 v_+&=\min_u\sup_F\|F(u)-b\|
    =\min_{\|u\|\le\rho}(\|Ju-b\|+g(\|u\|)).
\end{aligned} \tag{ED2}
$$
These are respectively possibility, retuning after identifying the model, and delivery from the given bounds alone. For a narrower true class the outer class still gives safe one-sided tests, not necessarily equalities.

**Proof.** Integration gives $\|F(u)-Ju\|\le g(\|u\|)$. For $u\ne0$, $w=u/\|u\|$, every point of this error ball occurs via $F(x)=Jx+v(\eta w^\top x+L\|x\|^2/2)$, $\|v\|\le1$. This proves $v_-$ and $v_+$; zero is immediate.

We record the elementary fixed-point fact used here. A continuous self-map of a nonempty compact convex body in finite dimension has a fixed point. Embed the body in a simplex and first project to the body by nearest point, unique by strict convexity of squared distance and continuous by compactness and uniqueness. On the simplex subdivide repeatedly by face barycenters: simplices of one subdivision correspond to nested faces, covering by ordering barycentric coordinates and expressing a point via their successive differences times face sizes. The mesh shrinks at least by the factor $d/(d+1)$ in dimension $d>0$ since for nested faces one barycenter is a mixture of the other and the remaining vertices. Unless already fixed, label each vertex $x$ by a coordinate $i$ with $x_i>F_i(x)$ in barycentric coordinates. The label belongs to its face. The number of fully labeled small simplices is odd: induct from dimension zero, counting incidences of facets carrying precisely the first $d$ labels. Interior facets count twice; on the boundary only the facet opposite the last label contributes and the inductive count is odd. Each small simplex contributes zero or two unless fully labeled, when it contributes one. A subsequential limit of fully labeled simplices as the mesh shrinks has $x_i\ge F_i(x)$ for all $i$, hence equality by the unit sum. The extension has image in the original body, so the point belongs to it.

Write $E_r=J\{\|u\|\le r\}$, $D(u)=F(u)-Ju$. The map $u\mapsto J^\dagger\operatorname{proj}_{E_r}(b-D(u))$ sends the $r$-ball continuously to itself. At a fixed point the residual is $\operatorname{dist}(b-D(u),E_r)\le[d(r)+g(r)]_+$: the distance to a compact convex set is the positive part of the largest unit-normal support violation, by the nearest-point inequality. Conversely for a unit $z$ put $a=\|J^\top z\|$ and $w=J^\top z/a$ for $a>0$, zero otherwise. The admissible response
$$
 F(x)=Jx-z(\min(a,\eta)w^\top x+L\|x\|^2/2)
$$
satisfies $z^\top F(x)\le h_\rho(a)$ everywhere. This proves opposite bounds on $v_*$.

For equality we justify the apparent minimax exchange on a **nonconvex sphere**. First suppose $J$ has full row rank. For each $r>0$, all maximizers of $d(r)$ have the same $\|J^\top z\|$. Outside the ellipsoid the closest point gives the unique maximizing direction; on its boundary the normal is unique by the positive definite quadratic boundary equation. Inside let $\delta=-d(r)>0$. The ball centered at $b$ of radius $\delta$ lies inside by support comparison and touches at $b+\delta z$ for every maximizing $z$. In principal axes write the ellipsoid as $D_0 B_r$ for a positive diagonal $D_0={\rm diag}(s_i)$ (diagonalize $JJ^\top$). The contacts are nearest boundary points $D_0v$, $\|v\|=r$. They all solve
$$
 (D_0^2+\lambda I)v=D_0 b,\qquad \lambda\ge-\min_i s_i^2
$$
for a common $\lambda$. To see this, decrease $\lambda$ from infinity: the length of $(s_i b_i/(s_i^2+\lambda))_i$ grows continuously until reaching $r$, or has a limit at most $r$ at the endpoint. In the latter case the right side vanishes on the minimum eigenspace; use that space to fill the missing length. For any other $v'$ on the sphere the increase of squared distance is exactly $(v'-v)^\top(D_0^2+\lambda I)(v'-v)\ge0$, and equality forces the same equation. Thus $\|J^\top z\|=\|D_0z\|=|\lambda|r/\delta$ at all contacts.

Left and right derivatives of the upper envelope of affine functions $d(r)$ are the smallest and largest active slopes: compare with one fixed maximizer, then take a convergent subsequence of maximizers at neighboring radii for the opposite bound. Hence $d$ is differentiable for $r>0$. At a minimizer $r_0>0$ of $g+d$, any active $z$ has the same derivative there, so the convex function $g(r)+z^\top b-r\|J^\top z\|$ is also minimized there, including the one-sided condition at $\rho$. At zero use the unique maximizer for $b\ne0$ or the smallest singular direction if $b=0$. This gives a saddle and equality of the two bounds. For a rank-deficient matrix augment it by columns $\epsilon I$; the two scalar objectives change uniformly by at most $\rho\epsilon$. Let $\epsilon\downarrow0$. The singleton case $\rho=0$ follows directly. $\square$

For example, the largest Euclidean request ball deliverable to tolerance $\tau\ge0$ using a **single action per request for all models** has radius
$$
 \tau+h_{r_\tau}(\sigma_J),\quad r_\tau=\max\{0\le r\le\rho:g(r)\le\tau\},
 \qquad \sigma_J=\min_{\|z\|=1}\|J^\top z\|.
$$
Indeed its full feasible set is the compact convex set of $Ju+v$ with $\|u\|\le\rho$ and $\|v\|+g(\|u\|)\le\tau$. Its support is $\tau+h_{r_\tau}(\|J^\top z\|)$ on unit directions. ED2 gives the possibly larger retunable radius $\tau+h_\rho(\sigma_J)$. In particular $\tau=0$ and strictly positive uncertainty away from zero can preclude all nonzero robust requests despite a positive retunable radius. A finite record without derivative control cannot certify even the derivative in general: on the zero-response path with finitely many nonzero tested points $x_i$, the polynomials $0$ and $Ju\prod_i\|u-x_i\|^2/\|x_i\|^2$ agree at all observations while realizing different derivatives at zero.

<a id="ed3"></a>

### ED3. The transcript itself as a protected edit space

Let $Z$ be a finite **frozen** transcript. Independent edit blocks $u_z$ have $\|u_z\|\le\rho_z$. In a common linear edit the targets and protected outputs are respectively $\sum_z A_z u_z$ and $\sum_z H_z u_z$, where any probabilities are incorporated into the matrices. Require $\|\sum_z H_z u_z\|\le\zeta$ for $\zeta\ge0$. Then the full support in direction $s$ of possible targets is
$$
 \inf_v\left\{\zeta\|v\|+\sum_z\rho_z\|A_z^\top s-H_z^\top v\|\right\}. \tag{ED3}
$$
Indeed add an independent ball of radius $\zeta$ to the protected output and require the sum to be zero. The image of these compact convex inputs in (protected output, directional score) space is compact convex. A point at zero protected output and score strictly above the best separates, and the score coefficient of the upper separating normal must be positive by comparison with the best point. Normalize it to one, compute the support by aligning each input vector, and let the excess tend to zero. The reverse inequality follows by substitution. This also proves the formula for exact protection even if there is no interior feasible point.

Now let $S=\pm1$ be the delayed truth, $W$ the context before the new reads and $Z$ the transcript including $W$. Let $D_Z$ be the Bayes bit error. Suppose each leaf has the same ED1 protected linear map, norm budget $\rho$ per block, and the request is for the **mean signed response** $E[S A u_Z]$, not for the realized truth at each leaf. The exact centered ball radius is

<a id="ed3a"></a>

$$
 \mathfrak r_Z=\rho\sigma E|m_Z|=\rho\sigma(1-2D_Z),\qquad m_Z=E(S\mid Z).
 \tag{ED3a}
$$
In fact the achievable set is $E|m_Z|$ times the protected ellipsoid: add independent scaled copies and use symmetry and convexity, or choose a common feasible vector times $\operatorname{sign}(m_Z)$. For measurable contexts the same argument uses $E[m_Zu_Z]\in\ker H$ of norm at most $\rho E|m_Z|$ and the measurable sign rule for attainment. All original outputs constrained by $Hu_z=0$ are unchanged pointwise. Formula (ED3a) yields the exact same-transcript identity
$$
 \mathfrak r_Z-\mathfrak r_W=2\rho\sigma\Delta_{01}.
$$
Apply DR3 **within each starting context**, not by substituting the pooled error for a prior. This identity concerns one design, not two independently optimized modules.

**Exact allocation across contexts.** Put $e_w=\min_s P(S=s|w)$ and $H_{\rm rem}=E h(e_W)-I(S;Z|W)$. If the conditional experiments may be chosen freely, at fixed total information the exact interval for the error improvement (multiply by $2\rho\sigma$ for radius growth) is

<a id="ed3b"></a>

$$
 \left[
  \max\{0,D_W-H_{\rm rem}/(2\ln2)\},\
  D_W-E\min(e_W,t)
 \right],\qquad
 E h(\min(e_W,t))=H_{\rm rem},\quad 0\le t\le1/2 .
 \tag{ED3b}
$$
For the lower endpoint, the entropy chord gives the bound. When $H_{\rm rem}\ge2D_W\ln2$, mix the zero-gain experiments at each context's two entropy endpoints in DR3, with a common mixing fraction. Below that level use a common fraction of each chord entropy, attaining the lower endpoint again. For the upper endpoint, the remaining errors $r_w$ obey $0\le r_w\le e_w$ and $E h(r_W)\ge H_{\rm rem}$. For $0<t<1/2$ concavity and monotonicity of $h'$ give
$$
 h(r_w)-h(\min(e_w,t))\le h'(t)(r_w-\min(e_w,t)):
$$
when the cap is active the increment is nonpositive and the slope there is at least $h'(t)$. Averaging proves the lower bound on remaining error. DR3's two-posterior construction attains it for each $w$. Continuity gives a solution $t$; zero entropy or full initial entropy needs only perfect revelation or the constant experiments. Mix the extremizers to fill the interval. With panel constraints this is an outer interval. For example half resolved at one fixed sign and half fair, with only the latter measured through crossover $2/5$, gives errors $1/4,1/5$ and information $(\ln2-h(2/5))/2$. Pooling the priors before DR3 would incorrectly exclude this improvement.

In contrast, with scalar changes $|u_z|\le\rho$ and the **aggregate** protections $E(u_Z\mid W)=0$ on that same output, the maximum $E[S u_Z]$ equals
$$
 \rho\, E\!\left[\min_{v\in\mathbb R} E(|m_Z-v|\mid W)\right].
$$
The minimizer is a conditional median: choose the sign of $m_Z-v$ off its ties, and a fractional sign on ties to give conditional mean zero. The sign construction matches the absolute-deviation upper bound obtained by subtracting $v$. The value lies between $\rho\Delta_{01}$ and $\rho\min\{1-2D_Z,\sqrt{2I(S;Z|W)}\}$. For the lower bound take $u_Z=(\rho/2)(\operatorname{sign}m_Z-E(\operatorname{sign}m_Z\mid W))$ and use $m_W E(\operatorname{sign}m_Z|W)\le |m_W|$. For the upper bounds set $v=0$ or $m_W$ and use M2 and Cauchy–Schwarz. The lower coefficient cannot increase: at a fair root take $m_Z=1$ with probability $t<1/2$, otherwise $-t/(1-t)$, so $\Delta_{01}=t$ and the median value divided by $\rho$ is $t/(1-t)$. This example also explains why freezing a protected **mean** must not be reported as preserving every reference output.

---

<a id="archive"></a>

## Archive rigidity: a two-bank specialization of Theorem II

The labels AR1–AR3 denote results. AR4–AR10 are their proof sections. The
derivations reproduce the *proved core* of the two-bank problem, not the
unresolved sharp first constant for unrestricted trees, the unresolved
intermediate critical window, or the second-order limiting behavior of the
finite-length optimum. Here and below, all constants in order notation are
uniform unless a dependence is indicated. All logarithms are natural. In this
chapter $|x|$ counts ones, $d_H$ is Hamming distance, $\oplus$ acts bitwise,
and $D(p\Vert q)$ on scalars is Bernoulli relative entropy.

<a id="ar1"></a>

### AR1. Profile, and the information-budget version

Two independent fair binary words of length $n$ are encoded as an index with
at most $2^n$ values per independent public tape. A uniformly random side is
erased and a uniformly random bit on that side requested, independently.
A reader has the tape, index, side and position free. It probes at most $k$
raw bits of the other word on **every path**, without inter-request caching.
Different rows (requested bits) may have arbitrary overlapping, adaptive trees.
$D_k$ is the minimum mean bit error for one fixed archive, changing the tree
but not the archive between budgets; take $D_k=D_n$ for $k>n$.
$W$ contains the tape and index, and $U,V$ are the words XORed with their
respective zero-read predictions. Full-read predictions on these residuals
are $I=I(W,V)$ for $U$ and $J=J(W,U)$ for $V$. All ties may be fixed.
Independent private tapes can be exposed in a converse and the original
rules retained or improved; at fixed length the finite list of deterministic
strategies suffices. In particular all uniform-fiber arguments below first
expose the independent encoder tape, retaining the tested reader and
allowing both optimal endpoint errors to decrease. This decreases the
slack for a converse. A hidden stochastic encoder need not have uniform
fibers. AR3's upper comparison uses the deployed archive without exposure.

Let $h(x)=-x\ln x-(1-x)\ln(1-x)$ with the usual zero convention. Define
$$
 h(d)=\tfrac12\ln2,\quad a=b+d,\quad h(a)+h(b)=\ln2,
 \quad 0<b<d<a<\tfrac12 .
$$
These roots are unique by strict increase ($d<1/4$ and
$h(2d)+h(d)>\ln2$). Use the following **local** constants; in particular $B$
is not a likelihood-diameter bound:
$$
 A=h'(a),\quad B=h'(b),\quad\Lambda=A+B,\quad
 c=1-2b,\quad M=1-b,\quad\theta=(a-b)/c,\quad
 e_*=2b(1-a),\quad \delta_*=e_*-b.
$$
Thus $a\in(.17240,.17241)$, $b\in(.06237,.06239)$ and
$\delta_*\in(.0408,.0410)$. The slack is **endpoint distortion**, not an
extra bit rate:
$$
 g_n=\max(D_0-a,D_n-b),\qquad
 L_k(\varepsilon)=\liminf_{n\to\infty}\inf_{g_n\le\varepsilon}(D_k-b),
 \qquad K^*=\inf\{k\in\mathbb N:k\ge1,\ L_k(\varepsilon)\le\tau\}.
$$
An empty infimum is infinite. Fix $\varepsilon,\tau,k$ before taking the
length limit.

For sufficiently small $\varepsilon>0$ put $P=a+\varepsilon$,
$Q=b+\varepsilon$ and choose the small positive $t$ with
$$
 u=Q-Pt,\quad v=Q+(1-P)t,\qquad
 h(P)+(1-P)h(u)+P h(v)=\ln2 .
$$
Then $E_1=b+L_1=2(1-P)u=e_*-\Theta(\sqrt\varepsilon)$.
For every $\tau\ge0$, $K^*=1$ if $\eta=E_1-b-\tau\le0$;
otherwise, with $H_0=\varepsilon^{-1/2}$, $L=\ln(e/\eta)$,
$\ln_+(x)=\max(0,\ln x)$, there are absolute positive constants bounding
$$
 H_0+\frac{\eta}{\varepsilon}(1+\eta\ln(1/\varepsilon))
 \ \lesssim\ K^*(\varepsilon,\tau)\ \lesssim\
 H_0(1+\ln_+(H_0/L))+\frac{\eta}{\varepsilon}\ln(1/\varepsilon).
 \tag{AR1}
$$
In fact at **every** length, if $g_n\le\varepsilon$, $k\ge1$ and
$p=E_1-D_{\rm dec}>0$ for a specified depth-$k$ decoder, then

<a id="ar1f"></a>

$$
 k\gtrsim H_0+p/\varepsilon,\qquad
 k\varepsilon\gtrsim p^2\ln(e k).
 \tag{AR1f}
$$
For each $0<\gamma<\delta_*$ this yields uniformly for
$0\le\tau\le\delta_*-\gamma$ the order
$\Theta_\gamma(\varepsilon^{-1}\ln(1/\varepsilon))$.
For $0<\eta\le e^{-c_0H_0}$ and fixed $c_0>0$ the order is
$\Theta_{c_0}(H_0)$. When $\eta=\varepsilon^{\nu+o(1)}$, $\nu\ge0$,
the power exponent $\ln K^*/\ln(1/\varepsilon)$ tends to
$\max(1/2,1-\nu)$ by squeezing. No matching logarithm in the remaining
window is inferred.

<a id="ar1k"></a>

**AR1K (information-budget obstruction).** For each fixed $\gamma>0$
there exist a neighborhood of $(a,b)$ and $c_\gamma>0$ with the following
property for every $(p_0,q_0)$ in that neighborhood and every $n,k\ge1$.
Allow *any* joint law of $(W,U,V)$, with binary length-$n$ words, and any
deterministic centers $I(W,V),J(W,U)$. Let $\mathscr L$ be the sum of the two
marginal KL costs given $W$ against independent $\mathrm{Ber}(p_0)$ bits
and the two conditional KL costs given $W$ and the other word against
independent $q_0$ flips of the respective center. Costs are averaged over
all conditioning variables and **not** divided by length. Uniformly random
side and position have the same conventions as before. Here $D_{\rm dec}$
is the error of a reader with a pathwise cap of $k$ probes of the opposite
word. Only $W$, independent reader coins and the independent side and index
are free; any extra correlated side information must enter $W$ before all
four costs are computed. Then
$$
 D_{\rm dec}\le e_*-\gamma
 \quad\Longrightarrow\quad
 k\,\mathscr L/(2n)\ \ge\ c_\gamma\ln(e k).
 \tag{AR1K}
$$
There is no cardinality, independence or uniform-fiber assumption here.
A fresh independent tape for reading may be included in $W$. A standard
Borel background can be replaced by the tuple of the two center maps and
all reading trees as functions of the word, since that tuple is finite at
fixed $n,k$, leaves error unchanged and by convexity cannot increase the
four costs.

<a id="ar1c"></a>

**AR1C (entropy-rich blocks).** Uniformly for $(p_0,q_0)$ in a sufficiently
small fixed neighborhood of $(a,b)$ and all sufficiently large $k$ there
is a pair $X,Y$ of binary $k$-words, exchangeable under swapping the two
words (not necessarily under simultaneous coordinate permutations), with
$E|X|=kp_0$ and a fixed nearest-center map $C$ such that
$$
 E d_H(X,C(Y))\le k q_0,\qquad
 H(X,Y)\ge k[h(p_0)+h(q_0)]-\tfrac12\ln k-O(1).
 \tag{AR1C}
$$
This is an inner distribution, **not** a standalone archive. Separately,
there are standalone $k$-bit archives of two $k$-words with
$D_0\le a+C_b\ln k/k$ and $D_k<b$ for all sufficiently large $k$.

<a id="ar2"></a>

### AR2. An explicit all-length remainder

For the original two-bank model, including independent public tapes,
$$
 -64\ \le\ n\Lambda\inf g_n-\ln n\ \le\ 32
 \qquad(n=1,2,\ldots).
 \tag{AR2}
$$
These deliberately loose additive constants are proved below. The exact
leading coefficient does not specify a limit for the bounded remainder.

<a id="ar3"></a>

### AR3. Interruption without changing the archive

At each side, position and $W$ require one tree not told the eventual
budget. It can report at each depth. The least universal $C$ such that every
archive admits mean error at most $D_k$ at time
$\min(n,\lceil Ck\rceil)$ for every $k=0,\ldots,n$ is $4$. The lower
bound holds even if only sequences with $g_n\to0$ are tested. This
compares against the budget-specific optimal policies for the **same**
archive, not against a simultaneous optimum over different archives.

<a id="ar4"></a>

### AR4. Slack accounting, translation and the upper bounds

**Conventions for KL.** Expanding logarithms gives the chain rule.
Nonnegativity follows from $-\ln x\ge1-x$; dropping coordinates and joint
convexity follow by applying the rule before forgetting an auxiliary label.
Adding a report to a conditioning set with the same reference increases
the average KL by the corresponding conditional information. For a product
reference the costs of subwords of multiplicity at most $r$ sum to at
most $r$ times the whole cost: expand in the same order and drop prior
variables outside each subword. If the subwords depend on a record, first
condition on and charge that record. We use $D(p\Vert q)\ge2(p-q)^2$
by twice differentiating, hence the TV version by projection onto the
positive difference set. Also $D(P\Vert Q)\le\sum(P-Q)^2/Q$ by
$\ln x\le x-1$, and
$E_P F\le D(P\Vert Q)+\ln E_Q e^F$ by tilting. These estimates are used
for finite alphabets or finite exponential moments.

In the original model the pair given $W$ is uniform on a nonempty fiber,
and $H(U,V|W)\ge n\ln2$. At $(p_0,q_0)=(a,b)$ the four costs satisfy

<a id="ar4-1"></a>

$$
 \mathscr L+2[H(U,V|W)-n\ln2]
 =2n[A(D_0-a)+B(D_n-b)]\le 2n\Lambda g_n .
 \tag{AR4.1}
$$
Indeed the two marginal cross-entropies are affine in the one counts,
the conditionals in the error counts; subtract the joint entropy twice.
A nonempty uniform conditional fiber is not a full-support nonuniform
product of $b$ flips, so $g_n>0$.

The entropy equation defining $t$ has positive surplus at zero; its
derivative $P(1-P)[h'(v)-h'(u)]$ is negative for $t>0$ locally. Its surplus
is $\Lambda\varepsilon-\frac{a(1-a)}{2b(1-b)}t^2+ O(\varepsilon^2+\varepsilon t^2+t^3)$, proving existence, uniqueness
locally and $t\asymp\sqrt\varepsilon$. In particular
$\Delta=h'(u)-h'(v)\asymp\sqrt\varepsilon$.

For a target $U_i$ write $z_i$ for its conditional error about $I_i$ given
$W,V$; reverse the letters in the other direction. Let $\mathcal K$ be
the four-cost sum with marginal bias $P$ and conditional flip rates
$[z_i]_{[u,v]}$ (clipped to this interval). In each direction pair the
targets bijectively to survivor bits $Y_i$, with the bijection chosen
using $W$, the survivor and fresh coins only. Let $\mathcal K'$ instead
use rates $\alpha_{Y_i}$, $\alpha_0=u,\alpha_1=v$, without changing the
true conditional law. Put $S=(2n)^{-1}\sum E(1-Y_i)z_i$ over both
directions, $S_0=(1-P)u$. If $g_n\le\varepsilon$ then

<a id="ar4-2"></a>

$$
 0\le\mathcal K\le\mathcal K'
 \le2n\{[h'(P)+\ln((1-u)/(1-v))](D_0-P)
           +h'(v)(D_n-Q)+\Delta(S-S_0)\}
 \le2n\Delta(S-S_0).
 \tag{AR4.2}
$$
Clipping minimizes each conditional cross-entropy over the interval;
before subtraction the conditional contribution per bit averages
$-(1-D_0)\ln(1-u)-D_0\ln(1-v)+h'(v)D_n+\Delta S$.
Using the common rate $Q$ also gives
$\mathcal K\le2n[h(P)+h(Q)-\ln2]\le2n\Lambda\varepsilon$.
If a report adds $o(m)$ mutual information with the words given $W$,
all old costs increase by at most $o(m)$ for unchanged references.
Whenever a new array of rates in a fixed compact interior interval
differs by total mean square $o(m)$ from old rates, old cost $o(m)$
implies new cost $o(m)$: apply the two Bernoulli quadratic bounds along
the same physical chain. Only the changed coordinates incur the extra
squared differences.

<a id="ar4a"></a>

#### AR4a. Inner flags and exterior translation

Use fixed block size $k$, a publicly prearranged block type $Z$, a
latent flag word $F$, and residuals $X,Y$ exchangeable given $Z,F$.
The type and flag alphabets are finite for fixed block parameters.
Use zero for zero reads, $FX$ (coordinatewise multiplication) for a full
read predicting $Y$ once the flag is recovered, and any local predictor
using only $Z,X$. The roles may be reversed. If
$$
 kT:=H(X|Z)+H(Y|X,F,Z)>k\ln2,
$$
all three specified losses are simultaneous upper bounds in the length
limit, with hard endpoint feasibility whenever the two endpoint losses
have strict slack. This also holds with an arbitrary full predictor based
on $X,F,Z$.

Indeed prearrange $m$ types with frequencies tending to their law. Put
$I_f=I(F;X|Z)=I(F;Y|Z)$ so $kT=I_f+H(X,Y|F,Z)$. If $I_f>0$ choose
$0<R<I_f$ with $R+H(X,Y|F,Z)>k\ln2$; otherwise take $R=0$. Generate
$\lfloor e^{mR}\rfloor$ independent flag sequences, each by the conditional
product law. Choose a uniform label and generate residual pairs independently
blockwise from its flags. Each survivor decodes the unique label with
log-likelihood ratio against its type-only marginal exceeding
$m(I_f+R)/2$ (trivial with one label). For the true label the score is a
sum of independent bounded terms on the positive support, with mean
$m(I_f+o(1))$; a wrong label has exponential score of expectation one.
Variance and union bounds suffice on both sides. The negative conditional
log-likelihood and the prescribed losses concentrate by the same variance
bound. Fix a table with good probability tending to one. Each good label
and pair has mass at most
$\exp[-m(R+H(X,Y|F,Z)-o(1))]$, and its pair identifies the label.
Thus for $n=mk$ there are at least $\exp[n(\ln2+\xi)]$ distinct good pairs
for some $\xi>0$. Sample $2^n$ independent uniform XOR translations. For
each fixed source pair, the chance none hits the good set is at most
$\exp(-e^{n\xi})$. Fix a table with no larger mean failure; store only
a hitting index, or a default on failure. A probe XORs out its known
translation and predictions XOR back. No latent flag is supplied to a
local reader. If the flag is constant, the same argument works without
exchangeability, charging the prescribed losses in both directions.

For one bit take
$$
 r_0=u/(1-v+u),\quad r_1=u/(u+v),\qquad
 \Pr(F=1)=(P-r_0)/(r_1-r_0).
$$
Given $F$, draw $X$ with bias $r_F$; take $Y=FX$ flipped at rate
$\alpha_X$. The two off-diagonal probabilities agree for each flag,
$r_0<P<r_1$ near the limit, and the endpoint and copy errors are
$P,Q,2S_0$. Use a slightly smaller positive slack and then a slightly
smaller $t$ than its root to get strict entropy and endpoint slack.
Taking limits proves $b+L_1\le E_1$; the finite converse follows in AR8.

<a id="ar4b"></a>

#### AR4b. Proof of AR1C, and the wide-block regime

We will use a binomial fact uniform over probabilities bounded away from zero
and one. For $m$ trials every atom within a fixed multiple of $\sqrt m$ of
the mean is $\asymp m^{-1/2}$ and the maximum is $O(m^{-1/2})$: the mode
is within one of the mean, a radius $\sqrt m$ contains at least $3/4$ of
the mass by the variance bound, and successive mass ratios
$(m-j)p/[(j+1)(1-p)]$ are $1+O(m^{-1/2})$ in each such window.

Write $p=p_0,q=q_0,\alpha=h'(p),\beta=h'(q)$,
$R_0=h(p)-h(q)>0,\ \vartheta=(p-q)/(1-2q)$.
Draw $N=\lfloor c_1\sqrt k e^{kR_0}\rfloor$ centers with independent
$\mathrm{Ber}(\vartheta)$ coordinates. From one center $C$ take an
independent $q$-flip output $X$. With $j=|X|$, $l=d_H(X,C)$ retain
the two strips
$$
 \sqrt k\le |j-kp|\le2\sqrt k,\qquad
 l=\max\{d'\in\mathbb Z:d'\le kq+\alpha(j-kp)/\beta,\
                         d'\equiv j-|C|\pmod 2\}.
$$
If $||C|-k\vartheta|\le\sqrt k$, each strip has mass at least
$c_2/\sqrt k$. Indeed for each allowed $j$ the two flip counts
$(l\pm(j-|C|))/2$ are in fixed central windows of independent binomials
of sizes comparable to $k$, giving mass $\gtrsim1/k$ per $j$.
A random center is typical in this sense with probability at least $3/4$.

Require also that this center be uniquely nearest. For fixed $x$,
$|x|=j$, a fresh random center $C'$ satisfies
$$
 \Pr(d_H(x,C')=d')
 =e^{-kR_0+\beta(d'-kq)-\alpha(j-kp)}
 \Pr_{\rm ideal}(d_H(X,C')=d'\mid X=x)
$$
by Bayes' formula under the center/flip experiment. Its posterior has
independent error probabilities $(1-\vartheta)q/p$ at ones and
$\vartheta q/(1-p)$ at zeros, giving maximum point mass $O(k^{-1/2})$
for the distance by convolution. Summing geometrically through $l$ bounds
the rival chance by $O(e^{-kR_0}/\sqrt k)$. Choose $c_1$ small so the
total rival probability is at most $1/16$. For each typical center the
chance either strip loses more than half its mass is at most $1/4$ by
Markov's inequality. There is therefore a table with at least half of
all centers typical and retaining both fractions. Choose uniformly among
these centers, then mix its two conditional restricted strip laws to make
$E[j|C]=kp$; this gives $kq-2<E[l|C]\le kq$. Each restricted entropy is
$kh(q)+\beta E[l-kq\mid C,\text{strip}]+\ln(\text{retained mass})$.
Generate $X,Y$ independently by this mixture given $C$. Both identify $C$,
and the joint entropy is at least
$\ln(N/2)+2kh(q)-\ln k-O(1)$, as required.

For the standalone statement use a different argument. Put
$p=a+100\ln k/k,\ q=b-\ln k/k$. Use the one-bit experiment above with
$r_0=q,r_1=1/2$, flag probability $(p-q)/(1/2-q)$ and constant flip $q$.
Then $I_f+H(X,Y|F)=h(p)+h(q)\ge\ln2+100\ln k/k$ eventually since
$100A-B>100$. Round the eight positive cell counts to integers summing
to $k$, changing each by at most one. Draw
$\lfloor e^{kI_f}k^{-10}\rfloor$ independent product flag words and use
one uniform label. Require the rounded triple type exactly, and that no
other label have either corresponding flag/survivor type. The rounded type
has probability at least $c'(k+1)^{-8}$: under its empirical law it is a
mode (move one count from an overfull to a deficient cell), and changing
to the original law costs the factor $e^{-kD({\rm type}\Vert{\rm law})} =e^{-O(1/k)}$. Given a true rounded triple each rival has probability at
most $2e^{-kI_f+O(1)}$ of matching either projection: count compatible
words using the conditional empirical product distribution, and multiply
by the mass of one such word. All empirical entropies differ by $O(1/k)$
because the limiting cells are interior. Fixing a table with good
probability at least half this type bound, each good triple has probability
at most $O(k^{10})e^{-k(I_f+H(X,Y|F))}$ and a good pair identifies its
label. Hence at least $2^k k^2$ good pairs exist for large $k$. Using
$2^k$ translations as before leaves failure at most $e^{-k^2}$ and
proves the claimed standalone bounds.

Set $r=e_*-(b+\tau)\asymp\sqrt\varepsilon+\eta$ when $\eta>0$.
Use a fraction $\lambda=\min(1,2r/\delta_*)$ of coordinates in these wide
blocks and use the one-read construction approaching $(a,b,e_*)$ on the
rest, in a separate part of the same index. Choose
$k=\lceil C(\sqrt\varepsilon+\eta)\ln(1/\varepsilon)/\varepsilon\rceil$;
large fixed $C$ gives $\lambda C_b\ln k/k<\varepsilon/2$. For
$\lambda<1$ the limiting local error is at most
$e_*-\lambda\delta_*<b+\tau$; for $\lambda=1$ the standalone bound
suffices even at $\tau=0$. Rounding fractions is harmless by taking the
length subsequence after the parameters. This proves the upper bound when
$L<H_0^{2/3}$ because then $\ln(H_0/L)\ge(\ln H_0)/3$.

<a id="ar4c"></a>

#### AR4c. The rare end: reweighting only a narrow likelihood strip

Fix the one-bit root table with $P,Q,u,v$ as in AR4a. Denote its survivor
kernel by $W_F=\mathrm{Ber}(r_F)$, target kernel by $V_{F,X}$ and marginal
by $\pi_P=\mathrm{Ber}(P)$. In an arbitrary symmetric block experiment
of AR4a set $P'=E|X|/k$, $Q'=E d_H(Y,FX)/k$,
$S'=E\#\{i:X_i=0,Y_i=1\}/k$ and
$$
 D'= E D(P_{X|Z}\Vert\pi_P^k)+E D(P_{Y|X,F,Z}\Vert V_{F,X}^k).
$$
The superscript on the kernel denotes its coordinatewise product.
Expanding the cross-entropies as in AR4.2 gives

<a id="ar4-3"></a>

$$
 T-\ln2=[h'(P)+\ln((1-u)/(1-v))](P'-P)
       +h'(v)(Q'-Q)+\Delta(S'-S_0)-D'/k .
 \tag{AR4.3}
$$
Any nearby triple $(\bar P,\bar Q,\bar S)$ is realized by the independent
one-bit construction with $\bar u=\bar S/(1-\bar P)$ and
$\bar v=(\bar Q-\bar S)/\bar P$; a change at most $w$ in these moments
costs $D'=O(kw^2)$ by smoothness and the quadratic KL bound. No ordering
of the adjusted rates is needed.

In the root experiment let
$\xi=\ln[W_F(X)/\pi_P(X)]$, with $\xi'$ replacing $X$ by $Y$;
$\psi(z)=\ln E e^{z\xi}$, $R=\psi'(z)$, $J=zR-\psi(z)$.
Uniformly for $k^{-1/4}\le z\le z_0$ with $z_0>0$ sufficiently small,
$R\gtrsim1,\ J\asymp z^2$: the limiting mutual information and tilted
variance are positive. Put
$$
 N=\lceil e^{kR}\rceil,\quad p_*=e^{-kJ}/\sqrt k,\qquad q_*=p_*/z .
$$
The public type $Z$ now comprises a table of $N$ independent root-law
flag words. Take one uniform row as $F$ and generate $X,Y$ coordinatewise
by the root law. This defines $P^0$, including the true row number.
It is not the long flag codebook in AR4a. Define
$$
 x=\sum_i\xi_i-\ln N,\quad y=\sum_i\xi'_i-\ln N,\quad
 \mathcal B=[8,12],\quad j=\#\{i:F_i=0,X_i=1\},\quad
 g=P^0(y\le12\mid F,X).
$$
For a fixed $c_2>0$ small enough,

<a id="ar4-4"></a>

$$
 \begin{split}
 P^0(x\in\mathcal B)&\asymp p_*,\quad P^0(x>12)=O(q_*),\\
 E^0[1_{\{x\le12\}}\ln(1+e^x)]&=O(p_*),\\
 P^0(x\in\mathcal B,\ j\ge c_2 k,\ g\ge .99)&\gtrsim p_* .
 \end{split}\tag{AR4.4}
$$
Tilt by $e^{z\sum\xi_i-k\psi(z)}$. The true triples remain independent,
$E_z x=o(1)$. Each unit interval has tilted mass $O(1/\sqrt k)$ and
$\mathcal B$ has at least $c'/\sqrt k$: expose flags and the $X$ bits
where $F_i=0$. The remaining sum is a translated scaled binomial of mesh
$h'(P)-h'(r_1)\to A\in(1,2)$ with interior parameter. Its length is at
least a fixed fraction of $k$ except with probability $O(1/k)$ by variance.
Its conditional mean is within $C\sqrt k$ of zero with probability at
least $3/4$ for a large constant $C$, by total variance. Apply the local
binomial bounds of AR4b. Untilt with
$\exp[-kJ-zx-z(\ln N-kR)]$; the right geometric tail costs $O(1/z)$,
and for $x<0$ the logarithm is at most $e^x$, proving the first two lines.
Under this tilt $j<c_2 k$ has probability $O(1/k)$, and exchangeability
gives $E^0(\xi-\xi')=0$,
$\partial_z E_z(\xi-\xi')|_0=E^0(\xi-\xi')^2/2>0$ uniformly near the
limit. Thus $E_z y\le-c'kz$. The fourth centered moment of the bounded
independent sum is $O(k^2)$ by expanding (only pairs or fourth powers
survive), so $P_z(y>12)=O(1/(k^2 z^4))=O(1/k)$. The tilt depends on
$F,X$ only, so $P_z(g<.99)=O(1/k)$. Removing both exceptions and untilting
on the strip proves the last line.

Reweight $P^0$ by $w/E^0 w$, taking $w=0$ for $\max(x,y)>12$,
$w=1/z$ for $\max(x,y)\in\mathcal B$, and $w=1$ otherwise.
Call the new law $P^1$, and prearrange type frequencies by **its**
$Z$ marginal. Symmetry is preserved. From AR4.4, $E^0w=1+O(q_*)$,
the TV and all three moment shifts are $O(q_*)$,
$D(P^1\Vert P^0)=O(q_*\ln(e/z))$, and $kq_*=o(1)$.
In fact

<a id="ar4-5"></a>

$$
 D'\le C_4 q_*\ln(e/z).
 \tag{AR4.5}
$$
For the conditional part use the joint KL chain rule. For the marginal
part upper bound it by $D(P^1_{Z,X}\Vert P^0_Z\pi_P^k)$. Insert the
subprobability $\widetilde P=1_{\{x\le12\}}P^0$ as intermediate measure.
The KL to its projection is at most $D(P^1\Vert P^0)$ by the log-sum
inequality since $P^1$ is supported on the truncation. The remaining
log density has argument $\sum_{i:x_i\le12} e^{x_i}$ with $x_i$ the score
for row $i$. Conditional on true row number, flag and both words, the
other rows are still independent and each $e^{x_i}$ has expectation $1/N$
by the root marginal. Jensen bounds the expected log by $\ln(1+e^x)$;
average using $w\le1/z$ and AR4.4.

Under $P^1$ the last event of AR4.4 has probability $\gtrsim q_*$:
retain $y\le12$ and multiply by $1/z$ there. Given $Z,X$, the posterior
row weights are proportional to $e^{x_i}E^0[w|i,Z,X]$. On the event the
true weight is at least $.99e^8/z$. Given the true row number, flag and
words, the expected sum of rival weights is at most $1/z$, so with
conditional probability at least $.9$ the true posterior exceeds $.99$.
Given this row and $Z,X$, the target law is its root conditional law
restricted to $y\le12$, TV change at most $.01$. Each $F_i=0,X_i=1$
coordinate then has posterior one probability given $Z,X$ at most
$v+.02<1/4$. Replacing copy by zero there saves at least $1/2$ each.
The event itself need not be visible: the Bayes predictor using just
$Z,X$ improves weakly everywhere and by this amount on those realizations.
Thus it saves at least $c_5 q_*$ over copy in block-average risk,
symmetrically.

Use this law on half the blocks, and on the other half the adjusted
one-bit product law with
$$
 \bar P=2P-P',\quad \bar Q=2Q-Q',\quad
 \bar S=2S_0-S'+C_5 q_*\ln(e/z)/(k\Delta),\qquad C_5>C_4+1 .
$$
If $k\sqrt\varepsilon\ge C_6\ln(e/z)$ with $C_6$ large, these changes
are $O(q_*)$, costing $O(kq_*^2)=o(q_*)$. By AR4.3–AR4.5 the mixed
entropy has strict surplus, the endpoints are $P,Q$, and the mixed copy
cost above $E_1$ is at most $c_5 q_*/4$ by enlarging $C_6$.
Reduce $\bar P,\bar Q$ a sufficiently small positive amount keeping
$\bar S$ fixed; continuity preserves both the entropy and local gain.
AR4a gives $b+L_k\le E_1-c_5 q_*/4$.
For $L\ge H_0^{2/3}$ set
$k=\lceil C_7 H_0(1+\ln_+(H_0/L))\rceil$ and
$z=c_7\min(1,\sqrt{L/k})$. Choose $c_7$ first so $kJ\le L/4$ and then
$C_7$ large: $\ln(e/z)\le\ln(e/c_7)+\frac12\ln(2C_7)+\ln_+(H_0/L)$.
As $L/\sqrt k\to\infty$ uniformly, $z\ge k^{-1/4}$ and
$q_*/\eta\ge e^{3L/4-1}/\sqrt k\to\infty$. This completes the upper
bound of AR1.

<a id="ar5"></a>

### AR5. Why a calibrated noisy word can do no better than copying

A one-coordinate posterior statement is not a product posterior statement.
This section supplies the stability implication needed below, including the
case of an arbitrarily long observation word per expected target. We give a
level-one proof; the scalar step uses **two** bounds obtained by splitting
off a coordinate, avoiding an assumption of pairwise independence after
selecting that coordinate.

Consider a sequence of finite experiments, background $D$ specifying
$m_D$ rows, $m=E m_D>0$ (possibly tending to zero), and use
$\langle f\rangle=m^{-1}E\sum_i f_i$. A visible word $X$ has arbitrary
finite length given $D$. Hidden data $Y$ specify binary centers $J_j$
and binary row marks $T_i$ (both in $\{0,1\}$), together with $D$. A reference draws independent
$J_j$ and then conditionally independent $X_j$ with biases $v_{0j},v_{1j}$
tending uniformly to $b,M$. Its marginal bias is common $P\to a$ (uniformly in $D$),
so the center prior is $\theta_j=(P-v_{0j})/(v_{1j}-v_{0j})$.
The table parameters may depend on $D$. Write $\pi$ for its observation
product, $Q_Y$ for its conditional product and $\zeta_j(x)$ for the ideal
center posterior, extended affinely from the bit values. Suppose

<a id="ar5-1"></a>

$$
 K_m+K_c+\sum_j E(E[J_j|D,X]-\zeta_j(X_j))^2=o(m),\quad
 K_m=E D(P_{X|D}\Vert\pi),\quad K_c=E D(P_{X|D,Y}\Vert Q_Y),
 \tag{AR5.1}
$$
and for **every** auxiliary record $L$, even using both sides and coins,

<a id="ar5-2"></a>

$$
 H(L|D)=o(m)\quad\Longrightarrow\quad
 \langle(E[T_i|D,L]-\theta)^2\rangle=o(1).
 \tag{AR5.2}
$$
Set
$$
 s=a(1-a),\quad v_\theta=\theta(1-\theta),\quad
 R=c^2v_\theta/s=1-b(1-b)/s<.591,\quad
 H=M/2,\quad U_0=M(\theta-a/2).
$$
For arbitrary $f_i=f_i(D,X)\in[0,1]$,

<a id="ar5-3"></a>

$$
 G:=U_0+H\langle f\rangle-\langle Tf\rangle\ge-o(1).
 \tag{AR5.3}
$$
If $G\to0$ there is a deterministic record of $D,X$ with entropy $o(m)$
given $D$, specifying a column $l_i$ per row or an abstention, with
expected abstentions and total expected
$|f_i-X_{l_i}|+|T_i-J_{l_i}|$ on specified rows all $o(m)$.
The expected fraction of rows attached to columns used more than $C$ times
has limsup tending to zero as $C\to\infty$.

<a id="ar5a"></a>

#### AR5a. Small records and conditional projections

We spell out the limiting convention to avoid any bounded aspect-ratio
assumption. Pass on any subsequence to a free ultralimit (extend the
cofinite filter to a maximal proper filter by the chain-union argument
and Zorn's lemma; for a bounded scalar sequence nested closed bisections
give its unique limit). A counterexample separated by a fixed positive
amount on a subsequence suffices for any failed conclusion. A premise
about every $o(m)$ record applies also along this filter: otherwise
extract a subsequence with entropy ratios tending to zero and use trivial
records off it. Brackets hereafter may denote the limiting row average.
The norm is from $\langle FG\rangle$ after killing zero norm and completing.
Let $P_Z$ project onto the closed span of bounded arrays known from
$D,Z$ and one common record $A$ of entropy $o(m)$ given $D$;
$P_0$ omits $Z$. For bounded arrays this is ordinary conditional
expectation up to zero norm, using a suitable maximizing record: take
records approaching the supremum of the squared norm of the conditional
mean, merging finitely many by concatenation. Select a diagonal record
whose entropy ratio tends to zero and whose norm attains the supremum
in the limit. Indeed intersect the first $r$ limiting requirements and
the constraint that the index be at least $r$; using the largest
admissible $r$ at each index gives the diagonal. Any further small record
then adds zero squared norm by orthogonality of nested conditional means.
This proves the representation and orthogonality. In particular the
projections preserve bounds, and a bounded measurable factor pulls
outside. Joint limiting laws of finitely many bounded arrays can equivalently
be taken by weak limits on a compact box; thresholds may be chosen away
from atoms.

The convention is unchanged for records with $H(A|D,Z)=h'=o(m)$:
on nonempty batches send the rank $N$ in decreasing conditional-probability
order, elsewhere set $N=1$. Then $E\ln N\le h'$,
$r=\Pr(N>1)\le h'/\ln2$ and
$H(N|D)\le m h(r/m)+2h'+O(r)=o(m)$, by conditioning on $N>1$ and
comparing there with probabilities proportional to $j^{-2}$. The first
term uses $\Pr(m_D>0)\le m$ and that $x h(r/x)$ increases with $x$.
The rank together with $D,Z$ recovers the record on all rows.

For $|F_i|\le1$ sample rows independently at rate $\alpha$, mask $B_0$,
and report independent coins of means $(1+\lambda F_i)/2$ on sampled
rows, written collectively $N$. Then

<a id="ar5-4"></a>

$$
 \|(P_{Z,V}-P_Z)F\|^2
 =\lim_{\lambda\downarrow0}\lim_{\alpha\downarrow0}\lim
   \frac{2I(V;N|D,Z,B_0)}{\lambda^2\alpha m}.
 \tag{AR5.4}
$$
For the entropy without $V$ an upper bound is
$H(A|D)+\alpha E\sum_i h((1+\lambda E[F_i|D,Z,A])/2)$ with a
representing record $A$ and fresh coins. Conversely expand along the
rows; after averaging over the current selection indicator, independence
of fresh masks gives exactly $\alpha$ times the sum of the expected
entropies with means conditioned on $D,Z$ and the preceding mask and
coin history. Only **after** removing that indicator can we further
condition on the full mask and coins to lower-bound the sum. Their total
entropy is at most $m[h(\alpha)+\alpha\ln2]$. On any diagonal as
$\alpha\downarrow0$ they constitute a small record, and adding the
representing $A$ can only decrease the sum, with conditional means then
approaching the projection in row mean square. This proves the two-sided
limit, also with $V$. Subtract and expand
$h((1+x)/2)=\ln2-x^2/2+O(x^4)$ to obtain AR5.4.
In particular if $I(X;Y|D,Z)=o(m)$ and $F$ is in the $X,Z$ space,
$P_{Y,Z}F=P_ZF$: the numerator for a bounded representative is bounded
by twice this information plus twice its record entropy. Extend by closure.
Public randomness conditionally independent of old data given $D$ does not
alter old projections. These are statements of *limiting projection*
independence, not exact finite-word independence.

<a id="ar5b"></a>

#### AR5b. Information subtraction, smoothing and sparse center sampling

Suppress $D$ temporarily. For a report $N$ put
$x_j=E[X_j|N,X_{<j}]$, $y_j=E[J_j|N,X_{<j}]$. Then

<a id="ar5-5"></a>

$$
 \begin{split}
 I(Y;N)&\le K_c+I(Y;N|X)+\sum_j E D(y_j\Vert\theta_j),\\
 \sum_j E D(x_j\Vert P)&=K_m+I(X;N).
 \end{split}\tag{AR5.5}
$$
Subtract $I(Y;X|N)\ge\sum_j I(J_j;X_j|N,X_{<j})$ from
$I(Y;X)+I(Y;N|X)$ and use
$I(Y;X)\le K_c+E\ln(Q_Y(X)/\pi(X))$.
The single-site likelihood ratio is the posterior-to-prior ratio;
expansion drops the nonpositive negative KL from the actual posterior to
the ideal one. The second line is the chain rule.
For a visible report $\sum E(y_j-\zeta_j(x_j))^2=o(m)$ by Jensen.
On compact interior tables, for each fixed $\xi>0$,
$$
 D(y\Vert\theta_j)
 \le (r+\xi)D(x\Vert P)+C_\xi(y-\zeta_j(x))^2,
 \qquad
 r=\sup_{j,x\ne P} D(\zeta_j(x)\Vert\theta_j)/D(x\Vert P).
$$
Expand at $\zeta_j(x)$: the linear coefficient is $O(|x-P|)$ and
the KL remainder quadratic from above. At the limiting symmetric table
$r=R$: the ratio of second derivatives is
$\zeta'^2x(1-x)/[\zeta(x)(1-\zeta(x))]$. Subtract
$\zeta'^2x(1-x)$ from the denominator and divide by $x(1-x)$; the
result is $w_0/x+w_1/(1-x)$ where $w_i=v_\theta b(1-b)/\pi_i^2$,
$\pi_1=a,\ \pi_0=1-a$, minimized at $x=a$. Integrate from the common
tangency point. The ratio of KLs extends continuously by second derivatives
there, so $r\le R+o(1)$ for the original tables. Consequently

<a id="ar5-6"></a>

$$
 I(Y;N|D)\le .592 I(X;N|D)+o(m)
 \tag{AR5.6}
$$
uniformly over visible reports. When the **joint** observed and hidden
word is within $o(m)$ KL of the ideal product of coordinate pairs, the
calibration property persists after any small record by the chain rule
and Pinsker. Applying AR5.5 to the sparse coins of AR5.4, including any
representing record as input at extra information cost at most its entropy,
gives

<a id="ar5-7"></a>

$$
 \|(P_J-P_0)F\|^2\le r_{\rm lim}\|(1-P_0)F\|^2
 \quad (F\text{ in the }X\text{ space}).
 \tag{AR5.7}
$$
Here $r_{\rm lim}$ is any limiting upper bound on $r$; take the problem
limit before the coin parameters and then let $\xi\downarrow0$.

Now independently refresh each $X_j$ with probability $\delta\in(0,1/4)$
from bias $P$, concealing the mask, giving $Z$. Set $g=P_Z f$.
Apply AR5.5 with $Z$ in the background to the **original** $f$, not an
arbitrary small-record augmentation. Both references extend by this
same kernel, and given $X$ neither posterior changes. The ideal bias
of $X_j$ becomes $p=(1-\delta)Z_j+\delta P$ and the center prior becomes
$\zeta_j(p)$. The ratio
$D(\zeta_j(x)\Vert\zeta_j(p))/D(x\Vert p)$ tends uniformly to zero as
$p\to0,1$: for small $p$ the numerator is $O((x-p)^2)$, the denominator
at least $(x-p)^2/(2\sqrt p)$ if $x\le\sqrt p$, and at least
$x(\ln(x/p)-1)$ otherwise; use complements near one. For each fixed
$\delta$ the constants in the expansion may depend on it. AR5.4 now gives

<a id="ar5-8"></a>

$$
 \|(P_{Y,Z}-P_Z)f\|^2\le r_\delta\|(1-P_Z)f\|^2,\qquad
 \|P_0((f-g)T)\|\le\sqrt{r_\delta},\qquad r_\delta\to0 .
 \tag{AR5.8}
$$

There is a fixed $p_\delta>0$ such that, for a publicly sampled
independent subset $S$ of rate at most $p_\delta$, $(Z,J_S)$ has
$o(m)$ KL to the corresponding ideal product. To see this, independently
report per site $X_j$ with probability $x$, $(X_j,J_j)$ with probability
$y$, otherwise nothing. Write $\Phi(x,y)$ for average KL to ideal given
the mask. Differentiating the finite sampling polynomial gives the sum
of the one-site conditional KLs of adding the respective report after
sampling the other sites. The conditional pair TV is at most a constant
times the sum of the visible bias error and the conditional mean absolute
channel error given also $Y$: solve first for the center bias using the
uniform gap $v_{1j}-v_{0j}>0$, then expand the four cells. Each ideal cell
is bounded below. The squared channel errors summed with weight $1-x-y$
are bounded by a constant times $K_c$: given $Y$ and the sampled sites,
use the conditional product KL on the remaining sites. Thus
$\partial_y\Phi\le C\partial_x\Phi+C K_c/(1-x-y)$.
For $x=(1-\delta)(1-p)$, $y=p$, $Cp<\delta/2$ (enlarge $C$ to at
least one), integrate along slope $dx/dy=-C$ from $y=0$, where
$\Phi\le K_m$. This gives $o(m)$. The sampled experiment reveals all
original bits not refreshed and all pairs at independently chosen
center sites; adding independent replacement bits and forgetting the
refresh mask proves the assertion.

<a id="ar5c"></a>

#### AR5c. Orthogonal colors and the linear energy

Color the coordinates independently uniformly in $r$ colors after choosing
$g$, and make the colors public. For a color set $A$ let $P_A$ project
onto $Z$ on those colors. Because $Z$ has $o(m)$ marginal product KL,
$P_A P_B=P_{A\cap B}$ by AR5a applied conditionally on the overlap.
Consequently $g=\sum_A g_A$ orthogonally, where
$g_A=\sum_{B\subseteq A}(-1)^{|A|-|B|}P_Bg$ and
$P_B g_A=1_{\{A\subseteq B\}}g_A$ by inclusion-exclusion.

Here is the corresponding paired fact. If a collection of source and
destination groups is within $o(m)$ KL of a product of group pairs,
project one group at a time onto its mate, retaining the other current
groups. This equals projection onto the final collection: conditional
on the intermediate word the unused source groups and the yet-unseen
destinations belong to disjoint sets of pairs, with conditional
information at most the between-pairs KL. Apply AR5a at each step.
The label stays $A$; no group outside $A$ is needed and dropping any
group in $A$ kills the projection, by the same disjoint-pairs argument.
Each active replacement therefore contracts the squared norm by at
most its factor in AR5.7, taking the other groups as background (the
conditional joint cost is still $o(m)$ by the chain rule).

Fix $h_0$, take $r$ large with $2h_0/r\le p_\delta$.
For $1\le|A|\le h_0$, $P_Yg_A=P_{J_A}g_A$ since
$I(Z_A;Y|D,J_A)$ is bounded by the conditional product KL (colors
understood). The paired fact and sparse-center result give squared norm
at most $R^{|A|}\|g_A\|^2$. Indeed the ideal inverse posterior for
refreshed data is contracted toward its prior by $1-\delta$, so convexity
suffices. Projections for distinct such labels are orthogonal using the
same result on their union. Project all higher terms together first onto
$X$ then onto $Y$, using the conditional chain $Y-X-Z$ given $D$.
The full $(X,Z)$ joint product comparison costs $o(m)$; the refresh
kernel is reversible and its inverse contracts KL by at most $1-\delta$
by convexity. Thus the combined higher projection has squared norm at
most $(1-\delta)^{h_0+1}\|g\|^2$.

Let $q=P_0g=P_0f$, and $B(t)=\|P_{Z_{S_t}} g\|^2$ for an independently
sampled public subset of rate $t$. Symmetry gives
$$
 B(j/r)-B(0)=\sum_{\ell=1}^j
 \frac{\binom j\ell}{\binom r\ell}\sum_{|A|=\ell}\|g_A\|^2 .
$$
As $r\to\infty$ pass to a subsequence with all fixed-order energies
convergent to $b_\ell$. The ratio is at most $(j/r)^\ell$; squeezing
between adjacent grid points using nested masks proves
$B(t)-B(0)=\sum_{\ell\ge1}b_\ell t^\ell$ for $t<1$, hence unique
coefficients. Letting $r$ and then $h_0$ grow yields

<a id="ar5-9"></a>

$$
 \|P_Yg-q\|^2\le R^2\|g-q\|^2+R(1-R)b_1,\qquad b_1=B'(0+).
 \tag{AR5.9}
$$
There is no assumption of continuity at one. The same expansion gives
$\|(P_{Z_{S_t}}-P_0)F\|^2\le t\|(P_Z-P_0)F\|^2$ for any fixed bounded
$F$ by first projecting onto $Z$. All these statements also hold with
$g$ replaced by $\sqrt\psi\,g$ for a bounded common weight
$0\le\psi\le1$ in the $P_0$ space chosen before the fresh masks.

<a id="ar5d"></a>

#### AR5d. Returning from the derivative to independent coordinates

Fix the refresh rate. In this subsection take the problem limit, then
$\alpha\downarrow0$, then $z\downarrow0$, using diagonals as needed.
Let $t$ be uniform on $[z,2z]$ with $0<z<1/8$. Reveal $Z_{S_t}$.
Independently choose $\lambda$ uniform on $[\alpha,2\alpha]$, and draw
independent $\mathrm{Poisson}(\lambda)$ counts for the rows, giving
conditionally independent coins of mean $1/4+g_i/2$ for each count of
row $i$. Here $g$ is a bounded representing array. Include in $D_t$
the old $D$, parameters, masks, counts, coins, revealed bits and any
preselected small record specifying $\psi$. Continuous parameters just
denote integration; after counts and masks are fixed the parameters
alone convey nothing about the old data. Countable Poisson records
have finite entropy and may equivalently be truncated at a sufficiently
large cutoff per finite experiment, making all normalized errors vanish
by tail convergence. Put
$$
 q'_i=E[g_i|D_t],\quad p_j=E[Z_j|D_t],\quad
 \Gamma_{ij}=\frac{\operatorname{Cov}(g_i,Z_j|D_t)}
                    {\sqrt{p_j(1-p_j)}} ,
$$
zeroing revealed and degenerate columns. For fixed $t,\lambda$ let
$V(t,\lambda)=\langle\psi(q')^2\rangle$. Sampling differentiation and
the variance increment on revealing a bit give
$$
 (1-t)\partial_t V=m^{-1}\sum_{i,j}E\psi_i\Gamma_{ij}^2 .
$$

At fixed $t$ the first two limits of the $\lambda$-average of $V$
equal $B_{\sqrt\psi g}(t)$. The upper bound follows since counts and
coins cost $O(\alpha\ln(e/\alpha)m)$ entropy (compare counts with a
geometric law of the same mean), hence are small on a diagonal.
For the lower bound take a small record $A'$ representing the projection
after the mask, prior to the new coins. Write $\mathcal B$ for the
conditioning data prior to counts and coins, $N_\lambda$ for counts and
coins, $B_i'$ for one extra fresh coin from row $i$. Then
$$
 \begin{split}
 \partial_\lambda I(A';N_\lambda|\mathcal B)
 &=\sum_i I(A';B_i'|\mathcal B,N_\lambda)\\
 &\ge\tfrac12 E\sum_i
  (E[g_i|\mathcal B,N_\lambda,A']-E[g_i|\mathcal B,N_\lambda])^2 .
 \end{split}
$$
Indeed, condition on the counts, independent of $A'$ given $\mathcal B$.
Differentiating their absolutely convergent series uses
$p_j'=p_{j-1}-p_j$ for the Poisson probabilities and adds one coin;
the increment is conditional information by the chain rule, and Pinsker
gives the inequality. Integrate from zero to $2\alpha$: the added
squared prediction gain divided by $\alpha m$ vanishes in the inner
limit. Adding both the coins and $A'$ is no worse than $A'$ alone.
This argument also realizes any bounded array's projection by pinning
only that array with fresh coins and including the conditioning data:
take a sufficiently slow diagonal and rescale the array into $[0,1]$.
Integrating in $t$ at endpoints $z,2z$ gives

<a id="ar5-10"></a>

$$
 \lim_{z\downarrow0}\lim_{\alpha\downarrow0}\lim
 m^{-1}\sum_{ij} E\psi_i\Gamma_{ij}^2=b_1(\sqrt\psi g).
 \tag{AR5.10}
$$
The relative change from the factor $1-t$ is at most $2z$. Also
$q'\to q$ in row mean square: the pinning argument recovers $P_0g$
with or without the mask, and the excess squared prediction norm is
bounded using an extension of the mask to rate $2z$ and AR5c.
The same extension gives
$\langle E[F-P_0 F|D_t]^2\rangle\to0$ for every fixed bounded $F$.

We next control a possible concentration of this derivative on a few
rows or highly dependent coordinates. Let $\Sigma_g,\Sigma_Z$ denote
the conditional covariance matrices, restricting $Z$ to unrevealed
coordinates, and $E_Z$ the off-diagonal part of $\Sigma_Z$. At fixed $z$,

<a id="ar5-11"></a>

$$
 E\sum_{\rm unrev}(p_j-P)^2+E\|E_Z\|_F^2
 \le O_z(\alpha m)+o_{\alpha,z}(m),\qquad
 \lim_{\alpha\downarrow0}\lim \alpha E\|\Sigma_g\|_F^2/m=0.
 \tag{AR5.11}
$$
Indeed the remaining-word KL costs at most the original marginal
cost plus preselected record entropy and $2\alpha m\ln2$; counts alone
are independent. For the second term on the left, given pins and record,
the KL of the randomly sampled coordinates to product is increasing
convex in $t$: its second derivative is the sum over ordered distinct
sites of the conditional information between them given the sample
off that pair. This follows by differentiating the mask polynomial
twice. Its value at one is $O(\alpha m)+o(m)$ on average, so the
average second derivative on $[z,2z]$ is $O_z(\alpha m)+o_z(m)$
by convexity. Pinsker bounds squared off-diagonal covariance by these
costs. For the last assertion, one new row-$i$ coin increases the squared
prediction norm for $g_l$ by at least the squared conditional covariance
of $g_i,g_l$ (the coin variance is at most $1/4$). Integrate in $\lambda$;
the bound for the last expression is the difference of unweighted $V$
at $2\alpha,\alpha$ averaged over $t$, which vanishes because the inner
limit of this average is bounded monotone in $\lambda$.

Small denominators require separate care. Take $\xi>0$ small and define
the convex function $\phi(x)=D(x\Vert\xi)$ for $x<\xi$, by reflection
near one and zero in between. It is at most $C\xi D(x\Vert P)$.
When $0<p_j<\xi/4$, one extra coin changes the posterior to at most
$3p_j$; along that interval $\phi''\ge1/(3p_j)$ and the posterior
increment has conditional variance at least
$\operatorname{Cov}(g_i,Z_j|D_t)^2$. Thus the expected $\phi$ increment
is at least a fixed multiple of $\Gamma_{ij}^2$. The same holds near
one and all other increments are nonnegative. Integrating the Poisson
derivative and using the remaining KL bound shows the extreme columns
cost $O(\xi m)$ squared norm in the first two limits.

Write $G_0$ for the unnormalized conditional cross covariance. Positivity
of joint covariance gives
$G_0=\Sigma_g^{1/2}C\Sigma_Z^{1/2}$, $\|C\|_{\rm op}\le1$ by Cauchy on
the two ranges, zero on kernels. For the spectral projection $\Pi$ of
$\Sigma_g$ above $N$ and a projection $P'$ onto bad columns
$|p_j-P|>\xi'$,
$$
 \begin{split}
 \|\Pi G_0\|_F^2&\le\|\Sigma_g\|_F^2/N+\|\Sigma_g\|_F\|E_Z\|_F,\\
 \|G_0P'\|_F^2&\le\|\Sigma_g\|_F(\sqrt{\operatorname{rank}P'}+\|E_Z\|_F).
 \end{split}
$$
Use trace Cauchy and the diagonal bound one. The expected rank is
$O_{\xi'}(\alpha m)+o(m)$. For the spectral projection $P''$ of
$\Sigma_Z$ above two, $\|P''\Sigma_Z\|_F\le2\|E_Z\|_F$ since the
diagonal has norm at most one; hence
$\|G_0P''\|_F^2\le2\|\Sigma_g\|_F\|E_Z\|_F$.
Replace $G_0$ by $(1-\Pi)G_0(1-P'')$, standardize only nonbad,
nonextreme columns and zero the rest. Choose $N\to\infty$ with
$\alpha N\to0$ and $E\|\Sigma_g\|_F^2/(mN)\to0$ by AR5.11.
Cauchy in expectation first at fixed $z,\xi,\xi'$, then letting the
cutoffs decrease sufficiently slowly, gives a matrix $L$ with

<a id="ar5-12"></a>

$$
 E\|\Gamma-L\|_F^2=o(m),\qquad
 \alpha\sup\|L\|_{\rm op}^2=o(1),\qquad
 p_j=P+o(1)\ \text{uniformly on retained columns}.
 \tag{AR5.12}
$$
Indeed the unstandardized retained operator norm is at most $\sqrt{2N}$,
and the discarded extreme standardized contribution was bounded before
taking cutoffs to zero.

For row length $\tau_i=\|L_{i:}\|_2>0$ put $h_{ij}=L_{ij}/\tau_i$.
On the true **reference product** of remaining bits form
$$
 S_i=\sum_j h_{ij}(Z_j-P)/\sqrt{P(1-P)},\qquad
 U_i^*=\max_{0\le F\le1,\ E_\pi F=q'_i} E_\pi FS_i.
$$
Set $U_i^*=0$ on zero rows. We claim

<a id="ar5-13"></a>

$$
 \langle(\tau^2-(U^*)^2)_+\rangle=o(1),\qquad
 (U_i^*)^2\le q'_i(1-q'_i).
 \tag{AR5.13}
$$
On any row family selected by $D_t$, the actual sum
$\sum E g_i\tau_i S_i$ equals $\sum E\tau_i^2+o(m)$: use
AR5.10–AR5.12 on covariances and bound the mean contribution by
$C\sqrt m\sup\|L\|_{\rm op}\sqrt{E\sum_{\rm unrev}(p_j-P)^2}=o(m)$.
Choose each ideal upper-tail threshold $r_i$, randomizing at equality,
so $q'_i r_i+E_\pi(\tau_i S_i-r_i)_+=\tau_i U_i^*$. On the actual law
the corresponding expression is an upper bound with its actual positive
part. The sum $\Psi$ of selected positive parts is convex with subgradient
norm at most $C\sqrt{m_D}\|L\|_{\rm op}$, since the subgradient is
$L^\top$ applied to entries in $[0,1]$ divided by the standard deviation.

For clarity, write $\operatorname{Ent}(G)=E G\ln G-EG\ln EG$.
Under product, $\operatorname{Ent}(G)\le\sum_j E\operatorname{Ent}_j(G)$
by expanding the KL of the density $G/EG$ and increasing the conditioning.
For $G=e^{u\Psi}$, $u>0$, use the upper bound
$E_j[G\ln(G/d)-G+d]$ on each summand with $d$ the smaller of the two
values of $G$. The inequality $x-1+e^{-x}\le x^2/2$ for $x\ge0$
bounds it by $u^2 E_j G(\Psi-\min_j\Psi)^2/2$.
Convexity bounds the decrease by the corresponding subgradient component
in absolute value. Integrating the derivative of $u^{-1}\ln E_\pi G$
gives $\ln E_\pi e^{u(\Psi-E_\pi\Psi)}\le C u^2 m_D\|L\|_{\rm op}^2$.
Tilting and optimizing $u$ therefore bound the excess of the actual
expectation by $C\sqrt{m_D D_{\rm rem}}\|L\|_{\rm op}$, with $D_{\rm rem}$
the conditional remaining-word KL. The average is $o(m)$ by AR5.11–12
and the KL estimate preceding them. Select rows with $\tau_i>U_i^*$
and use $\tau_i^2-(U_i^*)^2\le2\tau_i(\tau_i-U_i^*)$ there.
This proves AR5.13; its last inequality is Cauchy.

<a id="ar5e"></a>

#### AR5e. A scalar test with a second split

We establish the following product estimate, also for limits of finite
products of biases $P\to a$. Write $t_q=q(1-q)$, $\ell=H-\theta$,
$F\in[0,1]$ of mean tending to $q$, and $W_1$ for the limiting sum of
squares of its coefficients against the independent standardized bits.
Then

<a id="ar5-14"></a>

$$
 v_\theta R\{R t_q+(1-R)W_1\}\le (U_0+\ell q)^2,
 \quad\text{strict unless }q=a .
 \tag{AR5.14}
$$
For $q\ge a$ this follows from $W_1\le t_q$: the strictly concave
$\sqrt{v_\theta R t_q}$ meets $U_0+\ell q$ at $a$ with derivative
strictly less than $\ell$.

For $q<a$ put $d=a-q$,
$$
 G_1=\frac{2\ell(U_0+\ell a)/(v_\theta R)-(1-2a)}{1-R},
 \qquad
 G_2=\frac{1+\ell^2/(v_\theta R)}{1-R}.
$$
Failure of strictness means
$W_1\ge T(q):=t_q-d(G_1-G_2d)$, by expansion at $a$.
A first bound is
$$
 W_1\le w(q):=t_q-q(a-q)(1-a)/a
           =q\{a+(1-2a)q/a\}.
$$
Indeed on the finite product couple two copies independently by coordinate
so that ones are never simultaneous. The one-coordinate nonconstant
eigenvalue is $-\omega=-P/(1-P)$. Products of standardized coordinates
over subsets form an orthonormal basis by independence and dimension,
with eigenvalues $(-\omega)^j$ at degree $j$. Nonnegativity of the
expected product of the two evaluations of $F$ implies
$0\le q^2-\omega W_1+\omega^2(t_q-W_1)$ with the finite parameters,
giving the bound in the limit. It forces $0<d<.028$ since
$G_2>(1-a)/a$ and
$(G_1-(1-a))/(G_2-(1-a)/a)<.028$.

In this range $x^2=T(q)/t_q>.82$ and
$[x^2(1-q)-q]/\sqrt{t_q}>1.61$ (finite rational tests described below).
Let $S$ be the standardized linear form along the vector of first-degree
coefficients of $F$, with unit coefficient vector $h$, and replace $x$
by $\sqrt{W_1/t_q}$, which only increases the last expression.
Use limiting moments $m_j=E_\pi S^j$ along any convergent subsequence.
With $\kappa=(1-2a)/\sqrt s$, $2<\kappa^2<1.735^2$,
$$
 m_3=\kappa\lim\sum h_j^3,\quad
 m_4=3+(\kappa^2-2)\lim\sum h_j^4\le1+\kappa^2
$$
by independence. By $E_\pi FS^2\ge(E_\pi FS)^2/E_\pi F$ and
Cauchy on the residuals of $F,S^2$ after projection on $1,S$,
$$
 1.61<\frac{x^2(1-q)-q}{\sqrt{t_q}}
 \le xm_3+\sqrt{(1-x^2)(m_4-1-m_3^2)} .
$$
If the largest positive $h_j$ had limiting upper bound $.65$, the
right side would be at most
$\kappa[.65\sqrt{.82}+\sqrt{.18(1-.65^2)}]<1.59$ by the scalar product
of two unit vectors (also when $m_3$ is negative). Thus a largest
positive coordinate gives a limiting slope
$\sqrt{W_1}h_j/\sqrt s>1/2$. All limiting statements here can be made
after further subsequences without changing $q,W_1$.

Split on this coordinate $V$. Write $p=E[F|V=0]$ and
$r=E[1-F|V=1]$ in the limit. Then $p+r<1/2$,
$d=ar-(1-a)p$, and

<a id="ar5-15"></a>

$$
 \begin{split}
 W_1&\le s(1-p-r)^2+
       [(1-a)\sqrt{w(p)}+a\sqrt{w(r)}]^2,\\
 t_q-W_1&\ge s(p+r)(1-p-r).
 \end{split}\tag{AR5.15}
$$
The first bound uses the triangle inequality on the remaining coefficients
of the two restricted functions and the preceding coupling bound, which
also holds (though vacuously weaker) above $a$. For the second, make
$F$ binary using one extra independent uniform seed shared between its
two restrictions $F_1,F_0$; no original coefficient changes. The variance
left after projecting on all functions of the other bits and seed, and
the linear $V$ term, is
$s\operatorname{Var}(F_1-F_0)$. Since $F_1-F_0$ is integer with mean
$1-p-r$, this is at least $s(p+r)(1-p-r)$.

Set $y=p/d,\ u'=(1+(1-a)y)/a$, so $r=du'$,
$p+r=d(1+y)/a$. Write $G'=G_1-G_2d$. The second bound requires
$$
 (1-a)(1+y)(1-d(1+y)/a)\le G'.
$$
The left side increases up to $p+r=1/2$ and at $y=.1$ exceeds $G'$
for both endpoints $d=0,.028$ and hence throughout. Thus $y<.1$.
Put $\lambda_0=(1-2a)/a$,
$P_1=y(a+\lambda_0dy),\ P_2=u'(a+\lambda_0du')$ and
$$
 D_*=2(1-a)(1+y)-(1-2a)-d
      -(1-a)d(1+y)^2/a-G'-(1-a)^2P_1-a^2P_2 .
$$
For $0\le d\le.028,\ 0\le y\le.1$ the following strict disjunction holds:

<a id="ar5-16"></a>

$$
 (1-a)(1+y)(1-d(1+y)/a)>G'
 \quad\text{or}\quad
 D_*>0\ \text{ and }\ D_*^2>4s^2P_1P_2 .
 \tag{AR5.16}
$$
The second alternative makes the first upper bound in AR5.15 strictly
less than $T(q)$ after division of their difference by $d$. This proves
AR5.14.

Here is the finite interval proof specification for the numerical
inequalities in this step. Enclose $d$ of the entropy roots (not the
local displacement) and then $b$ by monotone bisection with logarithms
on $[1,2]$ bounded by
$2\sum_{j=0}^{N-1} z^{2j+1}/(2j+1)$ plus a remainder between zero
and $2z^{2N+1}/[(2N+1)(1-z^2)]$, $z=(x-1)/(x+1)$, using powers of
two to rescale. Apply ordinary rational interval operations. For the
moment tests partition $[0,.028]$ into short closed subintervals,
checking $x^2>.82$ and positivity before squaring the $1.61$ bound.
For AR5.16 start with its closed rectangle, accept a box only when one
strict alternative holds by interval endpoints; otherwise bisect it,
alternating coordinates. The executable proof in
`repro/check_archive.py` uses 280 intervals for the moment tests and
171 plus 253 terminal rectangles for the respective alternatives, with
a failure guard on recursion depth. Thus no conclusion here comes from interpolating
a grid of point evaluations.

<a id="ar5e-plus"></a>

**AR5e+ (quantitative limiting gap; alternative finite proof).**
In fact the difference of the right and left sides of AR5.14 is at
least $\lambda_*|q-a|$ with $\lambda_*=1/200000$. Here are small
reproducible arithmetic instructions requiring no rectangle recursion.
Enclose $a-b,b$ respectively in
$[.11002786443,.11002786445]$ and $[.06237927332,.06237927336]$
by the log bounds above, testing the second root at the unfavorable
endpoints of the first interval. For $q\ge a$ the lower quadratic
using $W_1\le t_q$ has value zero at $a$ by $U_0+\ell a=c v_\theta$,
positive second derivative and derivative
$2\ell c v_\theta-v_\theta R(1-2a)>\lambda_*$ at $a$.

For $q<a$ replace $G_1$ throughout AR5e by
$G_1+\lambda_*/[v_\theta R(1-R)]$. Failure still forces $W_1\ge T(q)$
with this modified threshold and the coupling still gives $d<.028$.
For the four polynomials in $d$, with $E=T(q)-q^2$,
$$
 T(q)-.82t_q,\quad T(q)-s/(4\cdot.65^2),\quad
 E,\quad E^2-1.61^2 q^2 t_q ,
$$
all 14 coefficients in the Bernstein bases of degrees $2,2,2,4$
on $[0,.028]$ exceed $1/5000$. For explicit verification, for
$\sum_{j=0}^n c_jd^j$ test
$\sum_{j=0}^i c_j .028^j\binom ij/\binom nj$ for $0\le i\le n$
using the two root boxes. These coefficients are sufficient since
expanding monomials by the binomial rule gives the stated basis
$\binom ni z^i(1-z)^{n-i}$, $z=d/.028$, nonnegative and summing to one.
This proves both moment thresholds and the positive slope condition.
The argument through AR5.15 therefore still applies.

Put $E_2=(1-a)(1+y)(1-d(1+y)/a)-G'$ with the modified $G'$.
The endpoint test at $y=.1$ still gives $E_2>0$; hence $y<.1$.
Now on the entire remaining rectangle
$$
 D_*+\tfrac75 E_2-s(68P_1+P_2/68)>1/5000 .
$$
Indeed the left side is affine in $d$ for fixed $y$ and concave
quadratic in $y$ for fixed $d$ by its coefficients. Substituting the
four corners using the same root intervals suffices. But AR5.15
requires $E_2\le0$ and $D_*\le2s\sqrt{P_1P_2}$, impossible by
AM–GM. All finite substitutions here are reproduced independently
in `repro/check_audit_arcore.py`. This also proves the unstrengthened
scalar estimate without the mesh. It does **not** give an effective
finite modulus for the earlier small-record limits.

<a id="ar5f"></a>

#### AR5f. Completion of AR5 and recovery of the column names

For any support point $(q_0,r_0)$ of the limiting joint row law of
$q=P_0 f,\ r=P_0(Tf)$, localize by $\psi$ the indicator of a small
positive-mass neighborhood with null boundary. By AR5.2, $P_0 T=\theta$.
Apply AR5.8–9 with that weight and Cauchy against $T-\theta$.
Take the limits of AR5d first, then $\delta\downarrow0$, then shrink
the neighborhood. Any subsequential limit $W$ of
$b_1(\sqrt\psi\,g)/\langle\psi\rangle$ satisfies
$$
 (r_0-\theta q_0)^2
 \le v_\theta R\{R t_{q_0}+(1-R)W\}.
$$
AR5.10, AR5.13 and $q'\to q$ bound $W$ by the largest limiting
first-level energy at mean $q_0$ on ideal products: $U_i^*$ is an
inner product against a unit linear form, hence its square is at most
that energy. More explicitly, outside arbitrarily small mean windows
the weight vanishes in the successive limits and $(U_i^*)^2\le1/4$;
if a larger average were possible, selecting one violating row per
shrinking window would contradict the product estimate on a subsequence.
By AR5.14, $r_0\le U_0+H q_0$ with equality possible only at $q_0=a$.
In fact $U_0+H q_0-r_0\ge\lambda_*|q_0-a|$ by AR5e+, since the sum of
$U_0+\ell q_0$ and $|r_0-\theta q_0|$ is at most $2(U_0+\ell)<1$.
This proves AR5.3.

If $G\to0$, then $q=a,r=M\theta$ in the limiting row law. With $\psi=1$
the preceding inequalities force $b_1\to s$ as $\delta\downarrow0$ and
$\langle|f-g|\rangle\le\langle f+g-2fg\rangle =2\langle g-g^2\rangle\to0$. Hence
$\tau_i^2,(U_i^*)^2\to s$ in row $L^1$ by AR5.10, AR5.13.
Use a visible version of $g$ obtained by pinning $f$ as in AR5d, with
$Z$ given, prior to the second pinning experiment. No hidden record is
needed for weight one. For all but a vanishing fraction of rows, choose
the largest positive coefficient of the form $S_i$ of AR5d (abstain on
failures). It tends to one in row probability: in the preceding moment
argument take $F$ attaining $U_i^*$, $q\to a$, $x=U_i^*/\sqrt{t_{q'_i}} \to1$. The left side then tends to $\kappa$, and $m_3$ is at most
$\kappa$ times the limiting largest positive coefficient. This also
works for a form not exactly along the coefficient vector of $F$,
since the projection calculation uses only $E_\pi FS_i$.
AR5.12 now gives covariance with the chosen column tending to $s$ in
row mean (normalized row errors are bounded by the Frobenius error).
The two means tend to $a$, so
$\langle|f-Z_l|\rangle\to0$ on specified rows, since $Z_l$ is binary.

High column reuse can first be truncated at a fixed large $C$, and its
discarded fraction tends to zero in the successive limits. Indeed if
a positive fraction remained on columns of multiplicity tending to
infinity, reveal their values in addition to $D_t$. Given $D_t$ this
costs at most $m\ln2/C$. At fixed $\delta$ first take $C\to\infty$
on a diagonal with $z,\alpha\downarrow0$. The extra records, including
the pins, are then small; the rank argument of AR5a also applies after
the revealed sample. Extend that sample to any fixed rate $z_0>0$.
By AR5c the added squared prediction norm over $P_0$ is at most
$O(z_0)$ for each of $T,f,Tf$, and $z_0$ can tend to zero. Thus the
conditional means still tend to $\theta,a,M\theta$ respectively.
On those rows $f$ is close to the now known $Z_l$, contradicting
$M\theta>\theta a$ on taking $\delta\downarrow0$.
On any fixed multiplicity truncation, given $Y$ and $D_t$ the remaining
$Z$ bits have conditional product KL $o(m)$ in the successive small-pin
limits: refresh the old reference, reveal the mask sample first and
charge the pins. The selected columns were not revealed. Their conditional
means can therefore be replaced by $b+cJ_l+O(\delta)+o(1)$ with
vanishing average error via the bounded multiplicity rule. Their ordinary
means tend to $a$, so the selected center means tend to $\theta$ per
retained row on average. Also $E TZ_l$ there has row average tending
to $M\theta$ because $Tf$ has that common projection. Using the same
conditional comparison with $T$ present gives mean $TJ_l\to\theta$,
hence negligible mark mismatch. All statements with a fixed truncation
take the row-law limit first; send the cap to infinity before the last
refresh limit.

It remains to transmit column names cheaply; a small error rate alone
would not pay for long addresses. At the same $t,\lambda$, using the
same $Z$ and pins, generate two disjoint masks by independent three-way
choices at each site with probabilities $t,t,1-2t$. Each resulting name
list $l,l'$ uses only its own revealed values, mask and common pins.
Given public data (background, both masks and parameters, **not** the
refresh randomness), $I(l;l'|\mathrm{public})=o(m)$: the disjoint
subwords cost at most the marginal KL, and pins add $o(m)$.
A selected column falls in the other mask with probability at most
$t/(1-t)$. Off the union, given both subwords and pins the remaining
word still has $o(m)$ product KL. At fixed cap, two different chosen
columns disagree with probability $2s+o(1)$ in row aggregate by
two-site projections of bounded multiplicity. Both values fit $f$;
thus $E d_H(l,l')=o(m)$ including abstentions in the successive limits.
Likewise, on the original selected list one may replace $Z_l$ by $X_l$
at average cost at most $\delta+o(1)$: condition only on its own sample
and pins and use the remaining product comparison for pairs $(X_j,Z_j)$
before removing the cap.

Use independent fair binary colors for each row and possible name,
including abstention, as an additional public table. The color string
$A_l$ has conditional entropy $o(m)$: information with $l'$ is $o(m)$
and the remaining entropy is at most $m h(E d_H(l,l')/m)$ by the
binary error indicators and concavity. Independently redraw a list
$\tilde l$ from its posterior given the colors, public data and string.
The expected number of changes times $\ln2$ is at most the entropy of
the string. Indeed compare the two lists and table with the reference
making them all independent given the old public data and retaining
their marginal laws. Each list is separately independent of the table
and the joint KL is the conditional list information, at most the
string entropy. Given the two lists the reference probability of equal
strings is $2^{-d_H(l,\tilde l)}$, while equality is certain in truth.
Apply the KL chain rule. Thus the redrawn list changes only $o(m)$
entries. Fix all independent generator tapes, masks and public tables
by averaging the sum of conditional string entropy and the two
nonnegative mismatch costs including abstentions. Conditioning on the
tapes can only decrease average string entropy. This supplies a
deterministic visible record and decoder with total cost $o(m)$.
Its high-multiplicity tail still vanishes: otherwise reveal the record
and the center bits of columns of diverging multiplicity, using $o(m)$
entropy, contrary to AR5.2 on the well-fitted rows. All diagonal
choices can be made for successive error tolerances; failure along any
subsequence would contradict the corresponding ultralimit. This
finishes the stability proof.

<a id="ar6"></a>

### AR6. Two-sided near-optimality on a short target batch

AR5.2 is a substantive constraint. We next derive it from *two*
conditional product comparisons without assuming the observed word has
bounded length per target.

<a id="ar6a"></a>

#### AR6a. A three-state decomposition

In this subsection $U$ has length $m_D$ and $V$ arbitrary finite length,
$I=I(D,V)$ and $J=J(D,U)$ have the respective lengths. Suppose the
conditional KLs to independent flips of these centers sum to
$\sigma=k_U+k_V=o(m)$, with rate $b$ for $U$ and rates
$b_j(D)\in[.05,.08]$ for $V$. Then there is
$C=C(D,U)\in\{0,1,*\}^{m_D}$ with

<a id="ar6-1"></a>

$$
 H(C|D,I)=o(m),\qquad E\#\{i:C_i\ne *,\,I_i\ne C_i\}=o(m).
 \tag{AR6.1}
$$
Given $D,C$, each of $I_*,U_*$ separately has $o(m)$ average KL to
the fair product on positions $C_i=*$. Given also $V$, $U$ still has
$o(m)$ KL to the same flips of $I$.

**Compress the long centers for analysis.** Suppress conditioning on $D$.
Choose $L\to\infty$ slowly so $L\sigma=o(m)$ and let $T$ be $J$ with
independent flips of probability $\alpha=e^{-L}$. We claim

<a id="ar6-2"></a>

$$
 I(U;V|T)=o(m),\qquad I(U;T)\le H(I)+o(m).
 \tag{AR6.2}
$$
At a fixed state of $F_j=(T_{<j},V_{>j})$, write $r=\Pr(J_j=1|F_j)$,
$S=\min(r,1-r)$ and
$$
 \begin{array}{ll}
 P_j=I(U;T_j|F_j),& Q_j=I(I;V_j|F_j),\\
 E_j=I(I;T_j|F_j,V_j),& R_j=I(U;V_j|F_j,T_j),\\
 k_j=E[D(P_{V_j|F_j,U}\Vert\mathrm{Ber}(b_j+(1-2b_j)J_j))|F_j]
             +I(V_j;U|F_j,I).&
 \end{array}
$$
Summation of these quantities includes state expectation. Then
$$
 \sum P_j\le m\ln2,\quad \sum Q_j\le m\ln2+k_U,\quad
 \sum k_j\le\sigma,\quad
 I(U;V|T)\le\sum R_j,\quad\sum E_j\le\sum R_j .
$$
In the first bound drop $V_{>j}$ since $T$ is independent of $V$ given
$U$. In the second augment $I$ by $U$: the $U$ part sums to at most
$I(U;V)$ by dropping $T_{<j}$ and the other part to $H(I|U)$, together
$H(I)+I(U;V|I)\le H(I)+k_U$. The conditional product depends on $V$
only through $I$, giving the last inequality. Similarly the $k_j$ KLs
sum to $k_V$ and their other terms to at most $I(U;V|I)$.
The fourth bound drops $T_{>j}$. For the fifth replace $I$ by $V_{<j}$
in $E_j$ for an upper bound and use
$$
 \sum I(T_j;V_{<j}|F_j,V_j)=\sum I(V_j;T_{>j}|F_j,T_j).
$$
Expand the entropies: $\sum[H(T_j|F_j)-H(V_j|F_j)]=H(T)-H(V)$
by successive replacements and $H(T|V)-H(V|T)$ cancels it. Add $U$
on the right to finish.

Using the comparison mean $b_j+(1-2b_j)E[J_j|F_j,T_j]$, the quadratic
KL upper bound and Pinsker give
$R_j\le48[k_j+\min(S,\alpha)]$: insert the original reference mean,
square with factor two and predict $J_j$ by the better of its mode
and $T_j$. Similarly $I(V_j;T_j|F_j)\le48(k_j+S)$.
But $P_j=h(\alpha+(1-2\alpha)S)-h(\alpha)$ increases concavely from
zero, with value at $S=\alpha$ at least $\alpha L/4$ for large $L$
by the entropy derivative. Hence $\min(S,\alpha)\le4P_j/L$ and
$\sum R_j,\sum E_j=o(m)$. For the second claim of AR6.2 it suffices
that $\sum(P_j-Q_j)\le o(m)$: the telescoping identity for $I(U;T) -I(U;V)$ replaces $P_j$ by subtracting $I(U;V_j|F_j)$, and
$Q_j-I(U;V_j|F_j)\le I(I;V_j|F_j,U)$ whose sum is $H(I|U)$.

For $S\le 2^{-16384}$ we show $P_j-Q_j\le256(E_j+Lk_j)$.
Assume $0<S$ and $\alpha\le2^{-16384}$, complementing $J_j,V_j,T_j$
if necessary so $r=S$. Put $d=\ln(1/(S+\alpha))>8191$,
$\rho=\sqrt{S+\alpha}$. Concavity gives $P_j\le LS$; integrating
$h'(x)\le\ln(1/x)$ from $\alpha$ to $\alpha+S$ also gives $P_j\le2dS$.
If $k_j\ge S/256$ we are done. Otherwise write
$p=E[J_j|F_j,I]$, $x=E[V_j|F_j,I]$. Conditional on $F_j$, the
covariance of $J_j,V_j$ differs from $(1-2b_j)S(1-S)$ by at most
$\sqrt{Sk_j/2}$ by Cauchy and the KL term. The expected absolute
covariance after conditioning also on $I$ is at most the same, using
the information term of $k_j$. Thus $\operatorname{Cov}(p,x|F_j)\ge S/4$.
If $E[p1_{\{p\ge\rho\}}|F_j]\le S/8$ then
$S/8\le\sqrt{\rho S\operatorname{Var}(x|F_j)}$ and
$Q_j\ge S/(32\rho)\ge2dS$. Otherwise, with
$\widehat p=\alpha+(1-2\alpha)p$ and similarly $\widehat S$, on
$p\ge\rho$ we have $\widehat p/\widehat S\ge1/(2\rho)$ and
$D(\widehat p\Vert\widehat S)\ge\widehat p[\ln(\widehat p/\widehat S)-1] \ge pd/8$. Thus $Sd/64\le I(I;T_j|F_j)\le E_j+49S$,
so $E_j\ge Sd/128$. This proves the rare bound, including $S=0$
trivially.

On the remaining states the total mass is $O(m)$ since
$P_j\ge2S(\ln2-h(\alpha))$. There
$\sum I(I;J_j|F_j,V_j)\le\sum E_j+O(m)h(\alpha)=o(m)$.
For the ideal bias $r$ followed by a $b_j$ flip let $\eta_r(V_j)$
be the inverse posterior. Swapping the KL chain order and using the last
information estimate, $E[J_j|F_j,V_j,I]$ has total KL $o(m)$ to
$\eta_r(V_j)$; its total KL to $p$ is at most $\sum k_j$.
The two ideal posterior values differ by
$(1-2b_j)r(1-r)/[q(1-q)]$ with $q=b_j+(1-2b_j)r$, uniformly bounded
below here. Conditional variance given $F_j,I$ and Pinsker imply
$\sum E x(1-x)=o(m)$, hence $\sum E h(x)=o(m)$.
Finally $P_j\le h(r)\le h(q)$ and $E[V_j|F_j]$ is within total squared
error $\sigma/2$ of $q$. Uniform continuity on total mass $O(m)$ gives
$\sum(P_j-Q_j)\le o(m)$ on these states. This proves AR6.2.

**Mixed order on the short word.** Take any $D$-specified order. Set
$$
 F_i=(I_{<i},U_{>i}),\quad r=E[I_i|F_i],\quad u=E[U_i|F_i],
 \quad\bar x=E[U_i|F_i,T],\quad x=E[U_i|U_{>i},T],\quad q_r=b+cr .
$$
The following estimates use only that $T$ is generated from $U$
with independent coins, and will also be used in AR9:

<a id="ar6-3"></a>

$$
 \begin{split}
 \sum E D(P_{U_i|F_i,I_i}\Vert\mathrm{Ber}(b+cI_i))&\le k_U,\qquad
 \sum I(I_i;T|F_i,U_i)\le k_U,\\
 \sum I(I_i;U|F_i,T)&\le I(I;U|T),\qquad
 \sum E D(\bar x\Vert x)\le I(I;U|T).
 \end{split}\tag{AR6.3}
$$
For the first give all of $V$ then expand backwards. For the second,
$\sum H(I_i|F_i,U_i)=H(I)-H(U)+\sum H(U_i|F_i,I_i) \le H(I|U)+k_U$ by telescoping and comparison to the same flip
cross-entropy. After adding $T$ the sum is at least $H(I|U,T)=H(I|U)$.
For the last two move $U_{>i}$ onto the right of the information in the
first case, and expand $U$ backwards retaining only $I_{<i}$ in the second.

The second bound genuinely charges the full flip cost. A tempting stronger
bound by $I(U;V|I)$ is false: take two-bit words uniform on the pairs with
$(|U|+2|V|+U_1V_2)\bmod4\ne3$, $I=(V_1\oplus V_2,V_2)$,
$T=(U_2,U_1U_2)$. Here $I$ determines $V$, yet the sum
$\sum I(I_i;T|F_i,U_i)$ exceeds $.04$ nats in either order, by enumerating
the permitted pairs in the finite certificate. This stronger shortcut is
not used.

By AR6.2, $I(I;U|T)=o(m)$. Write
$Z_i=E[I_i|U,I_{<i}]$, $\eta_r(1)=Mr/q_r$, $\eta_r(0)=br/(1-q_r)$.
Interchange the first KL order in AR6.3, add $T$ at the second cost,
then add the rest of $U$ or remove $U_i$ using the third. Pinsker gives
$$
 \sum E[(u-q_r)^2+(Z_i-\eta_r(U_i))^2+
        (E[I_i|F_i,T]-\eta_r(U_i))^2]=o(m).
$$
Taking conditional variances shows
$\sum E r^2(1-r)^2\bar x(1-\bar x)=o(m)$.
Also the mixed-order entropy telescope yields
$$
 \sum E[h(u)-h(r)-h(\bar x)]
 =I(U;T)-H(I)+\sum I(U_i;I_{<i}|T,U_{>i})\le o(m).
$$
Take any row-law weak limit. Then $u=q_r$. For $0<r<1$ we have
$\bar x\in\{0,1\}$, so the integrand is nonnegative and zero only
at $r=1/2$. At $r=0,1$, $E[\bar x|r,u]=u$ (pass the identity with
continuous test functions), and strict concavity gives nonnegative
conditional average, zero only if $\bar x=u$. Thus all these equalities
hold. Also $E[U_i|\bar x,r,u]=\bar x$, so $\bar x=U_i$ at interior
$r$. By AR6.3, $x-\bar x$ has vanishing mean square.

Take the nearest of $0,1,1/2$ to $r$ as the state $0,1,*$ and,
independently, the nearest of $b,1-b,\{0,1\}$ to $x$ as a second
estimate. They agree except on $o(m)$ rows in expectation. Mapping the
second estimate to $0,1,b+cU_i$ respectively approximates $Z_i$ in
total squared error $o(m)$. It uses only $U,T$, and
$E[Z_i|U,T]=E[I_i|U]$. Therefore taking $C_i$ to be the nearest
state by comparing $E[I_i|U]$ to those same three values makes it
deterministic from $D,U$ and preserves agreement (the alternatives are
separated). In particular the fixed-center errors are $o(m)$.
The conclusion holds uniformly over orders by choosing worst orders
if not. Since the first state uses $I,U_{>i}$,
$\sum H(C_i|D,I,U_{>i})=o(m)$ by reporting mistakes and then one of
two alternatives.

Choose a uniform random order. Each suffix size is uniform from zero
to $m_D-1$ with a uniform subset at that size. Reveal a random subset
of $\lfloor\gamma m_D\rfloor$ short bits, $0<\gamma<1$. After removing
$i$ at least $\lfloor\gamma m_D\rfloor-1$ bits remain, so the expected
conditional entropy per site is at most the average over the shortest
$\max(1,\lfloor\gamma m_D\rfloor)$ suffix sizes by monotonicity.
This costs a factor at most $2/\gamma$ against the full order average.
Empty batches do not contribute. The independent mask itself conveys
no information, hence $H(C|D,I)\le\gamma m\ln2+o_\gamma(m)$; take
$\gamma\downarrow0$.

Giving $C$ increases $k_U$ by at most $H(C|D,I)=o(m)$. Put
$L_1=\sum I(I_i;C|F_i)$ and $L_2=\sum I(U_i;C|F_i)$.
Then $L_1-L_2=I(I;C)-I(U;C)=o(m)$. Replacing $U_i$ in $L_2$ by
an independent $b$ flip of $I_i$ changes the sum by $o(m)$ by the
before/after conditional KLs and binary entropy continuity. This kernel
retains with probability $c$ and otherwise draws a fair bit, so
$L_2\le cL_1+o(m)$. Both are $o(m)$. Now
$$
 \begin{split}
 H(I|D,C)&\ge\sum H(I_i|D,F_i,C)=E|*|\ln2+o(m),\\
 H(U|D,C)&\ge\sum H(U_i|D,F_i,C)
 =E|*|\ln2+(m-E|*|)h(b)+o(m).
 \end{split}
$$
These evaluations use the three limiting $r$ values and $u=q_r$.
Fixed positions of $I$ have entropy $o(m)$; fixed positions of $U$
have entropy at most $(m-E|*|)h(b)+o(m)$ by comparison with flips of
the fixed states, since $C_i$ agrees with the first state and $u$
approximates $q_r$. The two fair-product KL assertions follow, proving
AR6.1.

<a id="ar6b"></a>

#### AR6b. Converting the marks to decision error

Suppose over background $D$ a target batch $U$ has $o(m)$ marginal
KL to independent $a$ bits, and there are a full center $I$ and states
$C$ as in AR6.1 (fixed accuracy and both active fair-product properties).
Suppose $U$ given $D,C,I$ and the observed word $X$ has $o(m)$ KL
to independent $b$ flips of $I$. Define
$T_i=1_{\{C_i=1\}}+1_{\{C_i=*\}} U_i$. If these marks are functions
of $D,Y$ in AR5, they satisfy AR5.2. Indeed any small record increases
all these costs by $o(m)$; the marginal and flip comparisons imply
$E[I_i|D,L]\to\theta$ in row mean square by Pinsker and Jensen.
After also giving $C$, active $U_i,I_i$ both have conditional means
near $1/2$ in that sense and the inactive marks agree with $I_i$ except
for negligible mass. Thus the mark means have the same limit. For any
visible $f_i\in[0,1]$ the error identity is

<a id="ar6-4"></a>

$$
 \langle|U-f|\rangle-e_*=
 \frac{2c}{M}\left[G+b\left\langle
   1_{\{C_i=1\}} f_i+1_{\{C_i=*\}}(1-I_i)f_i\right\rangle\right]+o(1).
 \tag{AR6.4}
$$
Replace conditional target means by $b+cI_i$ and use
$\langle Tf\rangle-M\langle If\rangle$ equal to the displayed $b$ term
up to $o(1)$. With AR5.1 this gives the lower bound $e_*-o(1)$;
equality implies the column recovery of AR5.

<a id="ar6c"></a>

#### AR6c. Eliminating small records at selected rows

Here is the setup for moving the reader's input to a perturbed endpoint.
Both directions are used, the forward target being $U$, survivor $V$.
Given $W,U,V$, draw $Z$ near $V$ and $Z'$ near $U$ independently,
possibly with auxiliary centers $J^+,I^+$ on their own sides.
Let $D_*>0$ be a cost scale, possibly tending to zero. Assume:

1. Each endpoint kernel has average KL $o(D_*)$ to a product refresh
   of its own survivor with bias $P$ and deterministic strength $o(1)$.
   Consequently $I(U;Z|W,V)+I(V;Z'|W,U)=o(D_*)$.
2. The AR5.1 costs are $o(D_*)$ for $Z$ with background $W$, hidden
   $Y_0=(U,J^+,Z')$, centers $J^+$ and some allowed ideal table; and
   symmetrically for $Z'$. Each $J^+_j$ differs from $J_j$ with
   probability uniformly $o(1)$ given $W,U,V,Z$, and similarly in reverse.
3. The clipped costs of AR4.2 are $o(D_*)$.

By AR5.6, using only its cost argument (no row marks required),
$I(Y_0;H_V|W)\le .592 I(Z;H_V|W)+o(D_*)$ uniformly over visible
reports. Maximize $I(Y_0;H_V|W)-.594 I(Z;H_V|W)$, and take the
symmetric maximizing $H_U$ from $Z'$ by independent coins. The maximum
exists: for each $W$ take the convex hull of posterior $Z$ vectors
together with their continuous entropy-difference coordinate and fix
the mean vector; affine dependence removes all but dimension plus one
terms, giving compactness. The constant report is feasible, so the
two report informations are $o(D_*)$. Their joint information given
$W$ with all pre-report data is at most their sum by conditional
independence of their coins. Denote both by $\mathcal H$ collectively.

Given any positive-mass $D_0=(W,H_V)$, any further randomized visible
report $N$ satisfies $I(Y_0;N)\le .594 I(Z;N)$ in that state by
optimality under refinement. For any centered visible $d(Z)$ use a coin
of mean $(1+xd)/2$ and take $x\to0$ to obtain
$\operatorname{Var}(E[d|Y_0])\le .594 E d^2$. Thus for a visible
label $l$ and any guess $\hat l$ from $Y_0$ and independent coins,

<a id="ar6-5"></a>

$$
 1-\max_h\Pr(l=h|D_0)
 \le 2\Pr(l\ne\hat l|D_0)/(1-.594).
 \tag{AR6.5}
$$
Apply the variance inequality to all one-hot coordinates; the squared
error of a one-hot guess is twice the mismatch indicator.
Also, for any fixed $\xi>0$, for a visible event $E$ with sufficiently
small conditional probability and a hidden event $F$ measurable from
$Y_0$ plus independent coins,

<a id="ar6-6"></a>

$$
 \Pr(E,F|D_0)\le .596\Pr(E|D_0)+\xi\Pr(F|D_0).
 \tag{AR6.6}
$$
Mark $E$ by a fresh rare coin of probability $x$ on $E$ and zero
elsewhere. The information inequality divided by $x\Pr(E)$ as $x\to0$
gives $D(P_{Y_0|E}\Vert P_{Y_0})\le .594\ln(1/\Pr(E))$ (the unmarked
posterior costs $O(x^2)$ in each finite state). If
$\Pr(F)<\Pr(E)/\xi$, project to $F$ to lower bound the divergence by
$\Pr(F|E)\ln(\xi/\Pr(E))-\ln2$; otherwise the claim is immediate.

Suppose also that, given $W,\mathcal H,U$, the long word $V$ has
$o(D_*)$ KL against flips of $J$ at rates
$\alpha_{U_{\pi(j)}}$, for a bijection $\pi$ fixed by $W,\mathcal H$.
Select any target set $S$ by $D_0$ with $m=E|S|=O(D_*)$.
For any deterministic binary $f_i(D_0,Z)$,

<a id="ar6-7"></a>

$$
 E\sum_{i\in S}[e_*-\Pr(f_i\ne U_i|D_0)]_+=o(D_*).
 \tag{AR6.7}
$$
If total mean errors equal $m e_*+o(D_*)$, then also

<a id="ar6-8"></a>

$$
 E\sum_{i\in S}\min_j\Pr(f_i\ne Z_j|D_0)=o(D_*).
 \tag{AR6.8}
$$
To prove this it suffices to consider $m\asymp D_*$ and average errors;
one can reselect the positive-gain rows if the positive part is not
negligible. For AR6a take the larger background
$D_1=(D_0,H_U,U_{S^c})$, short word $U_S$, long word $V$.
Give $V$ and the omitted bits first in the short-word clipped KL,
then change the $|S|$ remaining rates to $b$, costing $o(m)$ by
AR4.2. In the long-word comparison change to $b$ only the rates paired
to $S$; all other rates are fixed by $D_1$. This is why the argument
does not incur $n\varepsilon$ on a small batch. AR6a gives $C$.
Given $D_0$, the marginal of $U_S$ is within $o(m)$ KL of independent
$a$ bits by projection and a rate change on $S$. The conditional flip
comparison persists when adding $C,Z$ since
$$
 I(U_S;Z,C|D_1,V)\le
 I(U;Z,\mathcal H|W,V)+H(C|D_1,I_S)=o(m).
$$
Here first give the reports, which determine $S$, then $U_{S^c}$ in
the information chain. Forgetting excess conditioning preserves the
requirements of AR6b. The marks are determined by $D_0,Y_0,H_U$.
With this hidden variable and visible $Z$, AR5.1 persists: the two
product costs increase negligibly and the center posterior given $W,Z$
does not change on adding the visible report. Thus AR6.4 gives AR6.7
and in the equality case the small record and list $l$ of AR5.

For AR6.8 first discard column multiplicities above a fixed cap, sent
to infinity last. Given $D_0,Y_0,H_U$, independently redraw the
small record and hence the list $l'$. Both lists fit the same marks
and selected centers $J^+$ up to the indicated losses. Given both
records their combined entropy cost is at most twice the original record
entropy. On unequal, nonabstained columns the two-site marginal and
conditional product costs hence sum to $o(m)$ by bounded multiplicity.
Averaging the conditional comparison and comparing to the marginal one
shows that the selected center pair has approximately the product prior
in total row TV: invert the tensor product of the two binary channel
matrices, whose determinants tend uniformly to $c>0$.
Thus the expected number of mismatched centers there is
$2\theta(1-\theta)$ times the expected number of such unequal pairs,
up to $o(m)$. This forces negligible unequal pairs. The redrawn list
is guessable using $Y_0$ and fresh coins since $H_U$ uses only $W,Z'$
and independent coins. Apply AR6.5 row by row and use the visible
conditional modes, paying also the discarded tail. Let the cap grow
to prove AR6.8. No low-information report was presumed to have
low entropy.

<a id="ar7"></a>

### AR7. A two-sided transfer at the scale of rare beneficial changes

Let $\varepsilon\downarrow0$, $g_n\le\varepsilon$, $p=E_1-D_{\rm dec}>0$.
The decoder is deterministic given $W$, with functions $f_i$ of each
surviving word. A summation $\Sigma$ takes both directions, expectations
and rows where applicable. For any bijection $\pi$ from targets to survivor
columns put, with $j=\pi(i)$,
$$
 a_{\pi,i}(x)=1_{\{x_j\ne f_i(x)\}},\qquad
 h_{\pi,i}(x)=|U_i-x_j|-|U_i-f_i(x)|,\qquad
 F_{\pi,i}=\{U_i=0,J_j=1\}.
$$
Write $\Sigma F_\pi$ for the sum of event probabilities.
Use a **hidden** bijection $\pi$ minimizing expected $\sum_i a_{\pi,i}(Z)$
given $W,U$ (swap banks for the other direction). It is a deterministic
function of $W,U$. Define
$$
 B_0=np+\mathcal K/\sqrt\varepsilon,\qquad
 C_0=B_0+\Sigma a_\pi(Z)>0.
$$
We prove that the three assumptions of AR6c with $D_*=C_0$ are
**incompatible** with

<a id="ar7-1"></a>

$$
 \Sigma[h_\pi(Z)-h_\pi(V)]\ge-o(C_0).
 \tag{AR7.1}
$$
In particular the scale need not dominate the expected Hamming distance
of an entire word from its perturbed version.

Use the reports of AR6c. Given $W,H_V$, try the column minimizing
$\Pr(f_i(Z)\ne Z_j|W,H_V)$; accept provisionally when this probability
is at most $10^{-4}$, the conditional target bias is within $.001$ of
$a$ and the conditional error is below $e_*+.001$. Keep one of each
duplicate and mark all others and failures as abstentions. Complete
to a bijection $\sigma$, using a deterministic function of $(W,H_V)$
alone for all tie-breaking, retention and completion. Repeat in the
reverse direction conditional on its own data. Write $A_0$ for the
total expected abstention count, $Q_z=\Sigma a_\sigma(Z)$,
$D_*=C_0+A_0+Q_z$. Costs $o(C_0)$ are $o(D_*)$ even if both vanish.

Given $W,\mathcal H,U$, compare $(V,Z)$ to clipped independent flips
of $J$ followed by the product refresh. The joint cost is $o(D_*)$
by the chain rule. Hence the following two rules hold, and also their
reversals:

* On $O(D_*)$ expected positions specified by these conditioning
  variables, of bounded multiplicity, replace either bit's conditional
  mean by $b+cJ_j$ with total error $o(D_*)$. On batches specified by
  $W,\mathcal H$ the marginal means of raw bits may be replaced by $a$.
* On events of total mass $O(D_*)$ specified from those conditioning
  variables and **either** $V$ or $Z$, the mass that also has
  $V_j\ne Z_j$ is $o(D_*)$. Use the two orders of KL disintegration:
  in each order the conditional reference is a product and its single-site
  mismatch probabilities are uniformly $o(1)$, including backwards
  because the parameters are interior. The error of the comparison
  costs $O(\sqrt{D_*\,o(D_*)})$ by Pinsker and Cauchy.
  The opposite endpoint $Z'$ can first be given, since
  $I(V,Z;Z'|W,U)=I(V;Z'|W,U)=o(C_0)$ and the reports add negligible
  information. Bounded multiplicity is used throughout.

If $L_0$ is the expected number of disagreements of $\pi$ and $\sigma$,
the two different $Z$ bits have disagreement probability bounded below
under the product comparison, and each column occurs at most twice.
Hence $c'L_0\le\Sigma a_\pi(Z)+Q_z+O(\sqrt{L_0\,o(D_*)})$, so
$L_0=O(D_*)$. Use
$|U_i-Z_j|=U_i-Z_j+2(1-U_i)Z_j$. Linear sums cancel by bijectivity;
replace $Z_j$ in the last term only on the differing pairs. This gives

<a id="ar7-2"></a>

$$
 \Sigma(h_\pi(Z)-2c1_{F_\pi})=
 \Sigma(h_\sigma(Z)-2c1_{F_\sigma})+o(D_*).
 \tag{AR7.2}
$$

On the original words the inverse of $\pi$ is a legal **reverse**
survivor-specified pairing in AR4.2. Expand the same identity first
conditioning on $W,U$ with $V_j$ mean $z_j+(1-2z_j)J_j$ and use
$\sum_i(1-U_i)z_{\pi(i)}=\sum_j(1-U_{\pi^{-1}(j)})z_j$.
The two-direction linear terms cancel. Replacing $1-2z_j$ by $c$
only on $F_\pi$ costs
$O(\sqrt\varepsilon\,\Sigma F_\pi+\sqrt{\mathcal K\Sigma F_\pi})$
by comparison to the clipped parameters. Consequently

<a id="ar7-3"></a>

$$
 \Sigma h_\pi(V)\ge
 2np+2\mathcal K'/\Delta+2c\Sigma F_\pi
 -O(\sqrt\varepsilon\,\Sigma F_\pi+\sqrt{\mathcal K\Sigma F_\pi}).
 \tag{AR7.3}
$$
By AR7.1 and $|h|\le a_{\pi,i}$ for this pairing,
$\Sigma F_\pi=O(C_0)$ and $\mathcal K'=O(\sqrt\varepsilon C_0)$.
Combining with AR7.2 gives some $c_1>0$ with

<a id="ar7-4"></a>

$$
 \Sigma(h_\sigma(Z)-2c1_{F_\sigma})\ge c_1 B_0-o(D_*),
 \qquad \Sigma F_\sigma=O(Q_z)+o(D_*).
 \tag{AR7.4}
$$
The long-side comparison required for AR6.7–8 now holds with $\sigma^{-1}$
in place of $\pi^{-1}$. Indeed $\mathcal K'$ controls the squared rate
error via Pinsker, changing pairing costs an extra $O(\varepsilon L_0)$
plus a constant times that error, and the reports increase the original
clipped costs by $o(D_*)$. Use the quadratic comparison of AR4.2.

Write $j=\sigma(i)$, $R_i=\{I_i=1,V_j=0\}$ and $F_i=F_{\sigma,i}$.
For any batch of $O(D_*)$ expected edges chosen by $W,\mathcal H$,

<a id="ar7-5"></a>

$$
 \sum \Pr(R_i)=\sum\Pr(F_i)+o(D_*).
 \tag{AR7.5}
$$
Compute the same copy cost from both ends using the first rule: it
equals $e_*$ times the expected count plus $2c$ times the respective
event masses up to $o(D_*)$. Also the number of nonreciprocal edges
is $O(D_*)$ in expectation. To see this, except on $o(D_*)$ edges
the marginal biases and conditional single-site mean errors given
$W,\mathcal H$ are within any fixed positive tolerance (take the
conditional average of the absolute deviation from the clipped
reference, squared and summed via Jensen). Thus a small conditional
$F_i$ probability gives copy error at most $e_*+.005$ by the same
expansion. For consecutive edges $i\to j\to l$ both with this accuracy,
$i\ne l$ would force $\Pr(U_i=U_l=1|W,\mathcal H) \ge a-e_*-.01>a^2+.02$ by the triangle inequality, contradicting
the two-bit marginal comparison except for $o(D_*)$ rows. Each column
appears at most twice. Use AR7.4 on the remaining edges with non-small
$F_i$ probability. On reciprocal edges $R_i$ is exactly the reverse
$F_j$, so $\Sigma R_i=O(D_*)$ as well.

The same conflict test on disjoint pairs of provisional duplicates
(before arbitrary completion) shows only $o(D_*)$ rows were discarded
as duplicates: both targets are close to the same $Z_j$ and have
the specified biases, so their simultaneous-one probability exceeds
$a^2+.02$ given $W,H_V$. Bias exceptions are $o(D_*)$ by the marginal
cost. For a fixed $0<t_1<10^{-4}$, call a nonabstention small if its
own-report mismatch $\bar q_i=\Pr(f_i(Z)\ne Z_j|W,H_V)$ is at most
$t_1$. All other rows are direct, at most $A_0+Q_z/t_1$ in expectation.
Their contribution to the left side of AR7.4 equals
$\sum_{\rm direct} E(e_*-|U_i-f_i(Z)|)+o_{t_1}(D_*)\le o_{t_1}(D_*)$
by the first rule and AR6.7. If abstentions or rows with $\bar q_i$
above some fixed $z_0>t_1$ have positive limiting fraction on scale
$D_*$, there is a strictly negative fixed multiple of $D_*$ on this
subbatch, independently of $t_1$: otherwise apply AR6.8 there and use
the provisional selection rule, the negligible bias exceptions and
duplicates, and AR6.7 for the error threshold.

For the small rows of both directions write
$$
 A^-=\{Z_j=1,f_i(Z)=0\},\qquad A^+=\{Z_j=0,f_i(Z)=1\}.
$$
Let $x,y,w,z$ be the total masses of $A^-,A^+,\{R_i,f_i(Z)=0\}$,
and $F_i\cap A^-$ respectively. Let $N_i$ denote failure of the reverse
small row to point back. This is a $W,\mathcal H$-specified batch of
size $O_{t_1}(D_*)$ in expectation, by the nonreciprocal bound and
the direct count. Use AR7.5 on it, and cancel the other small rows in
reciprocal pairs: the total small $F,R$ masses differ by $o_{t_1}(D_*)$.
Then, with $p_1=\theta M/a$,

<a id="ar7-6"></a>

$$
 \sum_{\rm small} E(h_{\sigma,i}(Z)-2c1_{F_i})
 \le -(2p_1-1)x-cy-2cw+2z+o_{t_1}(D_*).
 \tag{AR7.6}
$$
Indeed a negative change scores $1-2U_i$ with
$U_i\ge J_j-1_{F_i}$. Replace $J_j$ by $J_j^+$ then by its ideal
posterior, since the event uses only $W,Z,H_V$ and its total mass is
$O(D_*)$ with distinct columns. For a positive change the score is
$2U_i-1$; given $W,V,Z,H_V$ replace the mean of $U_i$ by $b+cI_i$
on these events using the short-side clipped KL and
$I(U;Z|W,V)=o(C_0)$. The part $I_i=1,A^+$ agrees up to $o(D_*)$
with $R_i,f_i(Z)=1$ by the second rule separately on $A^+$ and $R_i$.
Subtracting the $F$ term now leaves $-2cw$.

The hidden event $G_i=N_i\cup(N_i^c\cap A^-_{j,{\rm rev}})$ uses
only $U,Z'$ and reverse coins given the own report. We have
$$
 z\le w+\sum_{\rm small}\Pr(A^+,G_i)+o_{t_1}(D_*).
$$
For reciprocal small rows $F_i$ is reverse $R_j$; a reverse zero
answer enters $w$, and a reverse one implies reverse $A^+$ except
for $o(D_*)$ using the second rule on the raw event $F_i$ in reverse.
Relabeling the two directions gives the intersection with reverse
$A^-$. On $N_i$ drop the $A^-$ constraint, replace $F$ mass by $R$
mass by AR7.5 and split by answer, using the second rule on $R_i$.
The two contributions do not overlap.

To choose thresholds rigorously, pass to limiting $A_0/D_*$ and a weak
limit $\nu$ of $D_*^{-1}\sum E[\bar q_i\,\delta_{\bar q_i}]$ over
nonabstentions. If $A_0+Q_z$ is not negligible, the limiting abstention
ratio plus $\nu([0,10^{-4}])$ can be taken positive. Given $\omega>0$
choose $t_1$ a continuity point with $\nu((0,t_1])<\omega$, below a
fixed positive-mass direct cutoff if one exists. The total $F_i,G_i$
masses are at most $C_{t_1}D_*$. Choose $\xi C_{t_1}<\omega$ and then
a continuity point $t_2<t_1$ sufficiently small for AR6.6. Apply it
where $\bar q_i\le t_2$ and pay the intermediate visible mass directly.
Thus
$$
 z\le .596x+2\omega D_*+o(D_*),\qquad
 z\le w+.596y+2\omega D_*+o(D_*).
$$
Weight these inequalities by $.57,1.43$. Since
$2p_1-1-.57\cdot.596>.027,\ c-1.43\cdot.596>.022,\ 2c-1.43>.32$, AR7.6 is bounded above by
$-.02(x+y+w)+4\omega D_*+o(D_*)$.
If there is a positive direct subbatch take $\omega$ smaller than its
fixed gap permits; otherwise $\nu(\{0\})>0$ gives a fixed lower bound
for $(x+y)/D_*$. Either contradicts AR7.4. Hence $A_0+Q_z=o(D_*)$,
$D_*\sim C_0$, and AR7.4 gives $B_0+\Sigma F_\sigma=o(C_0)$.

Finally redraw $\sigma^0$ independently given $W,U$ from the conditional
law of $\sigma$. This preserves the **forward** $F$ mass; its extra
information with the preexisting data given $W$ is at most
$I(U;\sigma|W)\le I(Z;H_V|W)=o(C_0)$. Given this draw and the reports,
two distinct columns for the same target in $\sigma,\sigma^0$ would
again violate the conflict test by their small $F$ probabilities,
except on $o(C_0)$ rows. Thus this admissible hidden random pairing
has mismatch $o(C_0)$, and the minimizing $\pi$ can only improve it.
This contradicts $C_0=B_0+\Sigma a_\pi(Z)>0$, proving the incompatibility.

<a id="ar8"></a>

### AR8. Obtaining the endpoint kernels for arbitrary adaptive overlap

<a id="ar8a"></a>

#### AR8a. A posterior-capped thinning lemma

Given a finite background $L$ and a random subset $E\subseteq[n]$
with average KL $J_0$ to a conditionally independent subset with all
inclusion probabilities at most $d_0/4$, $0<d_0<1$, there exist
$r\in[1/4,1/2]$ and a kernel producing $A\subseteq E$ such that

<a id="ar8-1"></a>

$$
 \Pr(j\in E\setminus A|L,A)\le d_0,\qquad
 E D(P_{A|L,E}\Vert{\rm Thin}_r(E))\le12J_0 .
 \tag{AR8.1}
$$
The reference retains each member independently. One $r$ can serve
finitely many problems with the summed cost bound.

Take an integer $N>2n$ and give each true member an independent uniform
time in $\{1,\ldots,4N\}$. At round $h\le2N$, repeatedly inspect the
least unprocessed index whose *true posterior*, given $L$ and the
complete history, exceeds $d_0$. Record membership and remove it.
Then record and remove all natural arrivals at $h$. Under the independent
reference use the same history function. Unprocessed reference members
remain conditionally independent, with posteriors $y\le d_0/4$ since
nonarrival only decreases them. Each inspection of posterior $x>d_0$
costs $D(x\Vert y)\ge(\sqrt x-\sqrt y)^2\ge x/4$, using
$-\ln t\ge2(1-\sqrt t)$ on the probability vectors. The history costs
at most $J_0$ by the chain rule. Thus the expected total number of
inspected true members, with counts $M_h$ per round, is at most $4J_0$.

Stop at any deterministic $m'\in[N,2N]$ and report only the found
members $A$. At the end of the last inspection phase the remaining
posterior is at most $d_0$ per site. A natural arrival in the last round
has conditional probability at most $n/(2N)$; given none, posteriors
increase by a factor at most $1/(1-n/(2N))$. Thus the expected positive
part of excess over $d_0$ given the coarser report is at most
$d_0 n/(2N-n)+n/(2N)$ by Jensen.

Condition instead on $L,E$ and use deferred sampling of times. On finding
a true member by inspection at $h$, its unused time is uniform on
$\{h,\ldots,4N\}$ and never affects future history. Redraw only these
times uniformly on $\{h,\ldots,m'\}$. The members whose resulting
times are at most $m'$ are exactly $A$. Without the redraw, all final
times have the independent original law. Chain KL on these time choices
therefore bounds the thinning cost at $r=m'/(4N)$ by
$\sum_{h\le m'} E M_h\ln((4N-h+1)/(m'-h+1))$.
Average over $m'$; each coefficient averages to at most
$(N+1)^{-1}\sum_{i=1}^{N+1}\ln(4N/i)\le1+\ln4<3$
by an integral. Choose a round at or below the average, jointly for
all problems. At fixed finite alphabets take a convergent subsequence
of kernels and rates as $N\to\infty$; the weighted positive parts
are continuous and KL lower semicontinuous. This proves AR8.1.

<a id="ar8a-plus"></a>

**AR8a+ (finite thinning with cost 10).** Alternatively, stop after
the last inspections but **before** natural arrivals at $m'$. The
posterior cap holds exactly given the full history and hence, for
membership in $E\setminus A$, given $(L,A)$. Redraw the unused times of
inspected true members as above. Additionally redraw the times of the
remaining unprocessed true members from uniform on $[m',4N]$ to
uniform on $[m'+1,4N]$ in integers. Conditional on $(L,E)$ and the
stopped history these unused times are independent with the indicated
original laws by deferred sampling: neither modification changes
the history, which never consults the removed members again or the
final arrivals. Times at most $m'$ now give exactly $A$, with extra
KL cost at most
$n\ln[(4N-m'+1)/(4N-m')]\le n/(2N)$. For finitely many problems
of summed cost $0<J<\infty$ take $NJ\ge2\sum n$, $N>2\max n$.
Averaging the preceding inspection bound and the extra cost gives
$[4(1+\ln4)+1/4]J<10J$ at some common cutoff. For $J=0$ the original
independent thinning works: each unreported site's posterior is at
most its prior inclusion probability. For $J=\infty$ report $A=E$.

<a id="ar8b"></a>

#### AR8b. The basic depth barrier, including vanishing improvement

We prove $k\mathcal K\gtrsim B_0$ whenever $p>0$.
Otherwise take a sequence $k\mathcal K=o(B_0)$ and $\alpha\downarrow0$
so slowly that $k\mathcal K/\alpha=o(B_0)$. Set
$d_0=\alpha/k$, $t_0=d_0/128$. Refresh $V$ independently at rate
$t_0$ from bias $P$ to obtain $Z^0$. Given $L=(W,U,Z^0)$, under
the clipped product comparison the set $E$ of mismatches is independent
sitewise with probabilities at most $t_0/((1-t_0)u)\le d_0/4$ for
small $\varepsilon$. Its true conditional KL is at most $\mathcal K$
on average. Restore the original bits on $A$ from AR8.1, leaving the
rest as $Z^0$, to obtain $Z$. Do the reverse independently conditional
on the raw pair. With $s_0=t_0(1-r)\asymp\alpha/k$,

<a id="ar8-2"></a>

$$
 \Pr(V_j\ne Z_j|W,U,Z)\le d_0,\quad
 \Pr(V_j\ne Z_j|W,U,V)\le t_0,\quad
 E D(P_{Z|W,U,V}\Vert N_{s_0}(\cdot|V))=O(\mathcal K),
 \tag{AR8.2}
$$
where $N_s$ independently refreshes from $P$. First condition on $Z^0,A$
for the backward inequality; the forward bound uses that only mismatches
were restored. The cost follows by projecting the thinning experiment,
whose reference gives exactly the stated refresh.

To handle nonconstant clipped rates $\widehat z_j$, under the reference
first flip $J_j$ into $J_j^+$ with probability
$(\widehat z_j-u)/(1-2u)$ then flip with probability $u$ to obtain $V_j$.
In truth augment by the reference posterior of $J^+$ given the original
data using independent coins. This leaves the original KL unchanged
and changes each center with conditional probability $O(v-u)=o(1)$,
also given $Z$, since reference single-bit probabilities are bounded
below. Thus $(V,Z)$ given $W,U,J^+,Z'$ costs $O(\mathcal K)$ against
independent priors $r_y=u+(1-2u)y$ for $y=J_j^+$ followed by the
$s_0$ refresh. Giving $Z'$ costs at most $I(V;Z'|W,U)=O(\mathcal K)$
by conditional independence and the reverse kernel comparison.
The analogous marginal comparison given $W$ starts at bias $P$ and
costs $O(\mathcal K)$.

For bit probabilities write $P_z$ for the mass at $z$ under bias $P$
and similarly with a second subscript for other biases. Set
$d_y=(1-s_0)r_y+s_0P$. Given final bit $z$ the two reverse mismatch
probabilities in the references are
$$
 m_z=s_0 P_{1-z},\qquad l_{y,z}=s_0 P_z r_{y,1-z}/d_{y,z}.
$$
Both are $O(s_0)$, their mixture under the ideal center posterior
$\zeta(z)$ with prior $(P-u)/(1-2u)$ equals $m_z$, and
$|l_{1,z}-l_{0,z}|\gtrsim s_0$ by direct subtraction
(the numerator is $s_0P_z(1-s_0+s_0P_z)(1-2u)$ over $d_{1,z}d_{0,z}$).
Let $x_j=\Pr(V_j\ne Z_j|W,Z)$, $\bar l_j=E[l_{J_j^+,Z_j}|W,Z]$.
By reversing the chain, projecting and using joint convexity,
$\sum E[D(x_j\Vert m_{Z_j})+D(x_j\Vert\bar l_j)]=O(\mathcal K)$.
Insert $\sqrt{x_j}$ between the two square roots and multiply back
by their sum to obtain
$$
 \sum_j E(E[J_j^+|W,Z]-\zeta(Z_j))^2
 =O(\mathcal K/s_0)=o(B_0).
$$
The remaining AR5.1 costs follow by the preceding projections, with
the correct ideal endpoint biases $d_y$. Thus AR6c applies at scale
$C_0$ for the three kernel assumptions.

Given either endpoint, $W,U$ and the hidden minimizing pairing, if
the other endpoint agrees on the actual path of a row and its paired
column, both $a_{\pi,i}$ and $h_{\pi,i}$ agree. The conditional failure
probability is at most $(k+1)d_0\le2\alpha$ from either end by AR8.2.
Charge failure only at an endpoint with nonzero $a_{\pi,i}$:
$$
 |\Sigma(a_\pi(V)-a_\pi(Z))|+
 |\Sigma(h_\pi(V)-h_\pi(Z))|
 \le4\alpha\Sigma(a_\pi(V)+a_\pi(Z)).
$$
Each nonzero value has absolute size one. The first term absorbs the
original mismatch count into $O(C_0)$, so AR7.1 holds, a contradiction.
This proves the basic barrier. As
$\mathcal K\le2n\Lambda\varepsilon$, it forces
$k\gtrsim\varepsilon^{-1/2}+p/\varepsilon$.
In particular one read cannot strictly beat $E_1$ at any finite length
for all sufficiently small slack, completing the proof of the plateau.

<a id="ar8c"></a>

#### AR8c. A common conditional and marginal tilted flow

The logarithmic barrier needs a different perturbation. In one direction
let $V$ have marginal and conditional KL costs $K_m,K_c$ given $W$
and $W,U$ against a product $\pi$ of common bias $p_0\to a$ and a
product $Q$ of $q_0\to b$ flips of $J(W,U)$. Set $k\to\infty$.
Let $0<p\le1$ with $p\ln k\to\infty$ and
$k(K_m+K_c)/n=o(p^2\ln k)$. Choose
$$
 1+\frac{k(K_m+K_c)}{np}\ll T\ll p\ln k,\quad
 \mu=T/k,\quad r=k^{-1+1/16},\quad t_*=k^{-1/2-1/16}
$$
with $\ll$ denoting little-oh. For two directions use the sum of the
costs in choosing $T$. For the $i$-th depth-$k$ tree define
$h_i(x)=1_{\{f_i(x)=U_i\}}$, and let $T_i(x)$ be the set of distinct
visited columns, not a multiset (repeated probes can be pruned).
Rows are sampled independently at rate $r$ into $S$.
Given $W,U,S$ evolve from $V$ by refreshing each site $j$ from
$\pi_1=\mathrm{Ber}(p_0)$ at rate $w_j(x)$, with
$$
 F(x)=(\mu/r)\sum_{i\in S}h_i(x),\quad
 L_j(x)=(\mu/r)\sum_{i\in S:j\in T_i(x)}h_i(x),\quad
 w_j(x)=e^{-L_j(x)}.
$$
The same rates and potential are visible given $D=(W,S,U_S)$ and the
current word, without the unsampled labels. A flip of $j$ affects
only trees that read it, and their visiting list for that column is
the same at the two ends: until the first visit both paths coincide.
Thus $w_j(x)e^{F(x)}=w_j(x^j)e^{F(x^j)}$ for a single-bit flip $x^j$.
This chain can be implemented by independent rate-one Poisson clocks
and thinning. Its finite transition equations follow by conditioning
on zero or one clock in a small interval, and it has full support at
positive times by the positive rates. The expected Hamming displacement
up to $t_*$ is at most $nt_*$.

Denote the current word by $X^t$. Given the larger background $W,U,S$
use reference $Q^t$, product of biases
$e^{-t}Q_j+(1-e^{-t})p_0$, where $Q_j$ here denotes the initial single-site
one probability. Given $D$ use the static $\pi$. Write $K(t),M(t)$ for
the respective average KLs. Initially $K(0)=K_c$,
$M(0)\le K_m+nr\ln2$. For either background write $p_x,q_x$ for the
current and reference probabilities, $y=x^j$, and
$$
 A_{xj}=p_xw_j(x)\pi_1(1-x_j),\quad
 B_{xj}=p_yw_j(y)\pi_1(1-x_j)q_x/q_y,
 \quad \mathcal D=E_{\rm bg}\sum_{x,j}
 [A_{xj}\ln(A_{xj}/B_{xj})-A_{xj}+B_{xj}].
$$
The last quantity is nonnegative. Put
$c_j(x)=\pi_1(x_j)/Q^t_j(x_j)-1$. Direct differentiation gives

<a id="ar8-3"></a>

$$
 (EF-K)'=\mathcal D_c-E\sum_j(w_j-1)c_j,\qquad
 (EF-M)'=\mathcal D_m.
 \tag{AR8.3}
$$
Indeed the moving-mass terms in $(K-EF)'$ sum to
$\sum A\ln(B/A)$ by the single-flip identity. Reindexing gives
$\sum(B-A)=E\sum w_j c_j$, and the moving-reference contribution
is $-E\sum c_j$; in the marginal equation these corrections vanish.
Integrate from positive times and take the starting time to zero
by continuity. This is the same potential in the two disintegrations.

For the drift, at the current word replay a subset of the sampled rows,
conditionally independently with probabilities $1-e^{-\mu h_i/r}$.
Their probability of hitting $j$ is $1-w_j$. Compare to replay
independently at probabilities $1-e^{-\mu/r}$, with the current word
drawn from $Q^t$. The joint cost given the larger background averages
at most $K(t)+n\mu$ (a zero replay probability costs $\mu/r$).
Under this reference, execute the selected trees in fixed order and
count $c_j$ only at first visits. Every such increment is bounded and
centered given the previous history, since no unvisited bit has been
revealed. There are at most $n$ increments, padding by zeros.
The logarithmic moment of the sum is at most $Cns^2$ at every real
$s$ by iterating the bound for a centered bounded variable (the second
log-moment derivative is a tilted variance). Tilting in either direction
and optimizing yields

<a id="ar8-4"></a>

$$
 |E\sum_j(w_j-1)c_j|\le C\sqrt{n(K(t)+n\mu)}.
 \tag{AR8.4}
$$
Since $0\le EF\le n\mu$ and $t_*/(p\sqrt\mu)\to0$, before a first
crossing of $K(0)+2n\mu$ the integrated drift is $o(np\mu)$, precluding
that crossing by AR8.3. Thus throughout,
$$
 K(t)=O(n\mu),\quad M(t)=O(nr),\quad
 EF(X^t)\ge EF(V)-o(np\mu),\quad
 \int_0^{t_*}(\mathcal D_c+\mathcal D_m)\,dt=O(nr).
$$
Correct the sampling bias: $I(S;X^t|W,U)\le K(t)$ since the reference
does not depend on $S$. Under independent sampling given $W,U,x$,
$\sum_i(1_{\{i\in S\}}-r)h_i(x)$ has log moment at most
$Cs^2nr$ for $|s|\le1$ by $1+y\le e^y$ and expansion at zero.
Use $s=\pm\sqrt{\mu/r}$ in the KL comparison to independence. Then
$|EF(X^t)-\mu E\sum h_i(X^t)|\le C n\mu\sqrt{\mu/r}=o(np\mu)$.
This does not assume the evolving word independent of its own mask.

Take a deterministic time in $[t_*/2,t_*]$ with
$\mathcal D_c+\mathcal D_m=O(nr/t_*)$. Project both arrays of directed
flows onto the smaller background. The forward arrays agree. The
squared-root distances squared from each projected backward array to
this common forward array sum to at most $\mathcal D_c+\mathcal D_m$
by log-sum and
$(\sqrt x-\sqrt y)^2\le x\ln(x/y)-x+y$.
Thus the two backward arrays have squared-root distance squared at most
twice this. Written from site value $y_j$ of the current word $y$,
factor out its probability given $D$ times $w_j(y)\pi_1(y_j)$.
The remaining quantities are
$$
 E[Q^t_j(1-y_j)/Q^t_j(y_j)\mid D,X^t=y],\qquad
 \pi_1(1-y_j)/\pi_1(y_j).
$$
The first is affine in the posterior mean of $J_j$ with absolute slope
bounded below, both ratios are uniformly bounded above and below, and
they agree at the ideal posterior for the product table with marginal
$p_0$ and conditional biases $Q^t_j$. Thus the posterior squared errors
weighted by $w_j$ sum to $O(nr/t_*)$ on average. The number with
$L_j>\frac14\ln k$ averages at most $4nT/\ln k=o(np)$ since
$\sum E L_j\le kn\mu$. Elsewhere removing the weight costs a factor
$k^{1/4}$, and $n k^{1/4}r/t_*=o(np)$.

Hide the masks and labels again and put $Z=X^t$. Jensen preserves this
calibration given $W,Z$. The marginal and conditional comparisons are
$o(np)$ by projection. The reverse direction may use its own time;
give the other endpoint $Z'$ at extra cost at most
$H(Z'|W,U)\le n h(t_*)=o(np)$ by coordinatewise displacement and
concavity. Also the conditional KL of the endpoint kernel to refreshing
the original survivor at strength $t_*$ and any bias near $a$ is
$o(np)$: its very cross-entropy is $O(nt_*\ln k)$ by the same mismatch
bound. Hence the two motion and calibration hypotheses of AR6c hold on
scale $np$, taking $J^+=J$; the original clipped-cost requirement,
when needed, is checked separately.
The total expected correct score at $Z$ is at least its original value
minus $o(np)$.

<a id="ar8d"></a>

#### AR8d. The two converses and their quantifiers

For AR1f, if the second bound failed along a sequence, then
$k\varepsilon=o(p^2\ln(e k))$. AR8b implies $k\to\infty$ and
$p\ln k\to\infty$. Apply AR8c with $(a,b)$ using AR4.1 and
$\mathcal K\le2n\Lambda\varepsilon=o(np)$.
The change in total copy score for any hidden bijection is bounded
by the two Hamming displacements, hence $o(np)$. The actual decoder's
score loses at most $o(np)$, giving AR7.1 and the contradiction.
For fixed $\varepsilon,\tau,k$ with $\eta>0$ and $L_k\le\tau$, choose
a length subsequence with $p\ge\eta/2$; AR8b also gives
$\ln(ek)\gtrsim\ln(1/\varepsilon)$. Combining the two finite bounds
proves the lower side of AR1. The upper side and plateau were already
constructed.

For AR1K, if there were no such neighborhood and constant, take
$(p_0,q_0)\to(a,b)$ with $k\mathscr L/n=o(\ln(e k))$ and the fixed
improvement $\gamma$. If needed enlarge a bounded depth to a sufficiently
slowly diverging one, keeping that small-order condition (a bound larger
than $n$ poses no problem). Apply AR8c with its scale parameter $p=1$.
On the original words the four costs at $(a,b)$ are $o(n)$ by the
quadratic rate-change bound. Use AR6a on each whole target bank given
$W$, and AR6b with its perturbed survivor $Z$; giving the endpoint
costs $I(U;Z|W,V)=o(n)$ and giving the states costs $H(C|W,I)=o(n)$
in the conditional comparison. The hidden data include $U$, hence
the marks. This forces error at least $e_*-o(1)$ in both directions,
contradicting preservation of the total score. No fiber, length-limit
coding assumption or bound on shared column usage entered this argument.

<a id="ar9"></a>

### AR9. Proof of AR2: finite fibers and a two-stage code

<a id="ar9a"></a>

#### AR9a. A marker from the reverse conditional law

Let $\xi=\ln n$. For the lower bound we may take $\xi\ge64$ and
$n\Lambda g_n<\xi$ by AR4.1. Write $\sigma=k_U+k_V$ for the two
conditional costs at $b$, so $\mathscr L<2\xi$ and $\sigma>0$.
In one direction denote the residual by $X=U$ and its full center by
$Y=I(W,V)$. Apply the mixed order of AR6.3 with $T=J(W,U)$
**without** extra flips. Keep its $r,u,x,\bar x,q_r,Z_i,\eta_r$
notation and let $S=\min(r,1-r)$. Then
$I(I;U|W,J)\le k_V$ by the reverse conditional comparison.
In this paragraph sums include both directions. The squared Euclidean
distance $H_s^2$ of probability square-root vectors is at most KL
by $-\ln t\ge2(1-\sqrt t)$; it also bounds squared binary parameter
difference by Cauchy. The posterior
$E[Y_i|W,F_i,X_i,J]$ has total KL to $\eta_r(X_i)$ at most
$2\sigma$ by the first two costs in AR6.3. Its comparison to
$E[Y_i|W,F_i,J]$, and the comparison from $Z_i$ to this intermediate
posterior, each cost at most $\sigma$ by AR6.3. Thus by the squared
triangle bound each of $Z_i,E[Y_i|W,F_i,J]$ has total $H_s^2$ to
$\eta_r(X_i)$ at most $6\sigma$. For $r\le1/2$,
$\eta_r(1)\le16r,\ \eta_r(0)\le r$, and their difference is
$cr(1-r)/(q_r(1-q_r))\ge2cr$. Taking square roots gives squared
distance at least $4c^2r/25>r/10$; use complements otherwise.
Take conditional variance of the ideal square-root vector given the
mixed background and $J$. Together with the mixed telescope this gives

<a id="ar9-1"></a>

$$
 \begin{split}
 \sum E S\bar x(1-\bar x)&\le100\sigma,\qquad
 \sum E[(x-\bar x)^2+(u-q_r)^2]\le\sigma,\\
 \sum E[h(u)-h(r)-h(\bar x)]&\le\sigma .
 \end{split}\tag{AR9.1}
$$
For the last inequality sum the AR6a mixed entropy identity: the two
differences $H(J|W)-H(I|W)$ cancel and the remaining conditional
informations are bounded by $\sigma$.

We give explicit, coarse estimates. Set $w=b(1-b)$,
$L=\ln(2en/\sigma)$. For at most $2n$ terms in $[0,1]$ of expected
sum $\le C\sigma$, $C\ge1$, their expected entropy sum is at most
$C\sigma L$ by concavity and $h(z)\le z\ln(e/z)$ (trivial if
$C\sigma>2n$). Call $S>.0005$ interior. There
$\sum E\bar x(1-\bar x)\le200000\sigma$ and
$\sum E h(\bar x)\le400000\sigma L$ by using the smaller of the two
probabilities. Moreover
$$
 h(u)-h(r)\ge \tfrac14(r-\tfrac12)^2-340(u-q_r)^2 .
$$
Indeed $h(q_r)-h(r)\ge2(1-c^2)(r-1/2)^2$ by $-h''\ge4$,
$|h'(q_r)|\le16|r-1/2|$ by the derivative bound on $[b,M]$.
Expand $h(u)$ via $D(u\Vert q_r)\le(u-q_r)^2/w$ and apply
$16xy\le x^2/5+320y^2$.

On exterior states put $t=E[\bar x(1-\bar x)|W,F_i]$,
$V_*=\operatorname{Var}(\bar x|W,F_i)=u(1-u)-t$.
The conditional entropy gap in AR9.1 is at least $2V_*-h(S)$.
Where $t\ge w/4$ or $|u-q_r|>w/4$, the sum of $ES$ is at most
$(400/w+8/w^2)\sigma<10000\sigma$. Else $V_*\ge w/2>h(.0005)$.
Consequently
$$
 \tfrac14\sum_{\rm int} E(r-1/2)^2+\sum_{\rm ext} E V_*
 \le500000\sigma L\le10^6\xi^2,
$$
since $\sigma\ln(2en/\sigma)\le2\xi^2$.
It follows that $\sum_{\rm ext} ES\le3\cdot10^4\xi^2$
(use $S\le.001 V_*/w$ off the exceptional states),
$\sum_{\rm ext} E(x-q_r)^2\le4\cdot10^6\xi^2$ by inserting
$\bar x,u$, and $\sum_{\rm int}E(x-X_i)^2\le10^6\xi^2$ by inserting
$\bar x$. These restricted sums always include state indicators.

For each $i$ select the nearest of $b,M,\{0,1\}$ to $x$, and set
$\tilde z_i=0,1,b+cX_i$ respectively. This is determined by $W,X$.
A wrong classification relative to the closer endpoint $r=0,1$ on
exterior states or the active class on interior states requires a
corresponding absolute error at least $.03$ in the last two bounds.
On correctly classified states compare $\eta_r(X_i)$ with the limiting
value at the nearest endpoint or at $1/2$, using the derivative bound
$16$ in $r$. Hence

<a id="ar9-2"></a>

$$
 \sum E(Z_i-\tilde z_i)^2\le10^{11}\xi^2 .
 \tag{AR9.2}
$$
For example the classification count is at most
$5\cdot10^6\xi^2/.03^2$; add $16^2(4\cdot10^6+3\cdot10^4)\xi^2$
for the correct states, add $6\sigma$ for the true posterior and double.

Now in one direction mark the zeros of $X$ with $\tilde z_i>0$.
Let $n_{xy}$ count pairs $(X_i,Y_i)=(x,y)$, $n_0$ count zeros of
$X$. Call a point good if each cell frequency is within $\delta=.0001$
of its ideal value ($Y$ bias $\theta$, $X$ a $b$ flip), at most $.18 n_0$
zeros are marked, and at least $.96 n_{01}$ of the $01$ cells are
marked. We have

<a id="ar9-3"></a>

$$
 \Pr(\text{bad})\le4\cdot10^{10}(1+2\xi)/n
                 +2\cdot10^9\xi/\sqrt n,\qquad
 \xi\Pr(\text{bad})<1.
 \tag{AR9.3}
$$
Indeed $T_0=|X|-na$ and $R_y=\sum_{i:Y_i=y}(X_i-b-cy)$ have
second moments at most $2n(1+K_X)$ and $2n(1+\sigma)$ with $K_X$
the marginal KL of $X$: expand in physical order given $W$ or $W,V$,
subtract the conditional means for a martingale sum, bound the bias
sum by Pinsker and Cauchy. Since
$c(|Y|-n\theta)=T_0-R_0-R_1$, the center count has centered second
moment at most $24n(1+K_X+\sigma)$ around $n\theta$, and each cell
at most $100n(1+K_X+\sigma)$ around its ideal count.
On good frequencies excessive marking implies
$\sum_{X_i=0}\tilde z_i-n_{01}>.001 n$
since $b\cdot.18(1-a-2\delta)-\theta b-\delta>.001$.
The expected absolute difference is at most
$\sqrt{10^{11} n}\xi+\sqrt n$ by AR9.2 and the martingale differences
$Y_i-Z_i$ given $W,X$. Too many missing marks require more than
$.0003 n$ unmarked $01$ cells, whose expected count is at most
$\sqrt{10^{11} n}\xi$ by conditioning on $W,X$.
Union and Markov bounds give AR9.3; the displayed bound times $\xi$
decreases from $\xi=64$.

<a id="ar9b"></a>

#### AR9b. Counting same-distance successors without a second marginal charge

Put $\lambda(X)=\ln(P_{X|W}/\pi_a^n)$ and
$\ell(X)=\ln(P_{X|W,V}/Q_Y)$ on the actual support, where $Q_Y$ is
the independent $b$-flip law. Given $W,V$ after encoder-tape exposure,
the actual $X$ is uniform
on its fiber. Thus $\ell=\ell_r$ depends only on $r=d_H(X,Y)$,
with increment $B$ per unit of distance (extend through empty layers).
At fixed $r$ choose independent uniform permutations on the zero and
one positions of $Y$. For each feasible $j$, set the first $j$ of
its zeros and first $|Y|-r+j$ of its ones to one in $X^j$, all else
zero. Each $X^j$ is uniform over its count class. Call a hit a good
point of the true fiber. At each hit put
$$
 t_j=\max(0,\lambda(X^j)),\qquad
 R_j=\sum_{i>j:\ {\rm hit}}\min(1,e^{t_j-t_i}).
$$
When starting from a true point, use permutations conditional on that
point at its own $j$ and put $R=R_j$ there, or zero off hits. This
is equivalent to summing over unconditional chains with each hit
weighted by $e^{\ell_r}Q_Y(\text{count class})$, since the count-class
conditional law under $Q_Y$ is uniform.

We claim $ER<1000$. A step of size $g$ uniformly flips $g$ zeros in
each of the $00,01$ cells to ones. Two good endpoints force
$g\le2\delta n$. Except with probability $e^{-.007g}$ at least $.90g$
of the $01$ choices were marked. Of all size-$2g$ subsets of the zeros
of $X$, the fraction having at least $.90g$ marks is at most
$e^{-4(.27)^2g}$. Both statements follow by the without-replacement
Chernoff bound: expand $E(1+t)^S$ for $t\ge0$ and a success count $S$;
each factorial moment is bounded by that of independent draws, and
minimizing the exponential upper bound gives the Bernoulli KL exponent
(use failures for a lower tail), then Pinsker.

Fix $W,X$ and such a size-$2g$ set giving $X'$. For any admissible
opposite word with both endpoints in the fiber the two conditional
masses are identical. Summing the actual joint masses over these
opposite words therefore gives at most $P(X'|W)$. Weighting by
$e^{t(X)-t(X')}$ and dividing by $P(X|W)$ gives at most
$\max(1,e^{-\lambda(X)})e^{-2Ag}$. The sampling denominators depend
on the opposite word; use their uniform lower bounds over hits:
$$
 e^{-2Ag}\frac{\binom{n_0}{2g}}{\binom{n_{00}}g\binom{n_{01}}g}
 \le(2g+1)
 \left[\frac{a^2(1+2\delta/(1-a))^2}
 {4((1-\theta)M-3\delta)(\theta b-3\delta)}\right]^g .
$$
Use $\binom zg\ge(z-g)^g/g!$ and
$\binom{2g}g\ge4^g/(2g+1)$. The log of the bracket minus
$4(.27)^2$ is less than $-.1$, and $E\max(1,e^{-\lambda})\le2$.
Consequently $ER\le\sum_{g\ge1}[e^{-.007g}+2(2g+1)e^{-.1g}]<1000$.

On **any** one chain, the number of hits with $t_j+R_j/1000\le v$
is zero for $v<0$, and at most $(1+v)(1+1000e v)$ otherwise.
Group by $\lfloor t_j\rfloor$: the earliest qualifying hit in a group
counts every later qualifying hit there with weight at least $e^{-1}$.
For a good count class its $Q_Y$ probability is at most $10^4/n$.
Indeed both groups have length $\ge.1n$, and a binomial of length
$m'$ and parameter $b$ has every mass at most $2/\sqrt{2m'w}$.
Integrate its generating polynomial on the unit circle against the
corresponding negative frequency to isolate the coefficient. The modulus
is bounded by $e^{-2m'w t^2/\pi_{\rm circ}^2}$ for
$|t|\le\pi_{\rm circ}$, using $\sin(|t|/2)\ge |t|/\pi_{\rm circ}$
and $\int_0^\infty e^{-x^2}dx<2$.

At $s_0\ge0$ put $v=\xi-\ell_r-s_0$. Weighting the count bound by
$10^4 e^{\ell_r}/n$ and summing over $r$ gives
$$
 \Pr(\xi-\ell-t_j-R_j/1000\ge s_0,\ {\rm good})
 \le10^{10} e^{-s_0}.
$$
Indeed nonnegative $v$ are spaced by $B>2$, and
$(1+v)^2 e^{-v/2}\le4$. Integrate the minimum of this bound and one.
On bad points use the trivial $\xi$ plus negative log parts.
Since $E(-\lambda)_+,E(-\ell)_+\le1$ by their inverse densities,
AR9.3 and the $R$ bound give
$E(\xi-\ell-\lambda)\le 1+10\ln10+1+1+2<64$.
Average the two directions and use AR4.1 to conclude the lower bound.
The marker and the same-distance count are essential here: uniformity
of a single conditional fiber alone would account for only a half-log.

<a id="ar9c"></a>

#### AR9c. Independent tables with an inner index sum

Choose $M_0$ independent fair centers on $2n$ bits. Select a nearest
one by **total** distance $J_0$ and XOR it out. For each outer index
and side use $N_0$ further independent centers with bias $\theta$ per
bit. Choose the nearest inner center to that side's residual, using
fixed tie order throughout. Store the outer index and the sum of the
two inner indices modulo $N_0$, with $M_0N_0\le2^n$. Zero reads use
the outer center, and full reads recompute the surviving index to infer
the missing one. These are public tables chosen before the source.
Given $J_0$ the chosen residual is uniform on its total-weight layer
by permutation symmetry. Its first half has hypergeometric weight $j$;
write $R_0$ for that half's inner minimum distance. Thus
$nD_0\le EJ_0/2,\ nD_n\le ER_0$ by symmetry.

For $n<128$ just use $M_0=2^n$, predicting the outer center at both
budgets. The integer check for all 127 lengths verifies
$$
 \Lambda\left[\tfrac12\sum_{r=0}^{2n-1}
 \left(1+2^{-n}\sum_{i\le r}\binom{2n}i\right)^{-1}-nb\right]<32 .
$$
This suffices by the upper tail sum and $(1-x)^m\le1/(1+mx)$.

For $n\ge128$ we need a lower tail estimate for an independent Bernoulli
sum $D$ of length $m'$ with interior probabilities:

<a id="ar9-4"></a>

$$
 \Pr(D\le r)\ge(8\sqrt{m'})^{-1}\exp[-I_D(r)],\quad
 I_D(r)=\sup_{\beta\ge0}\{-\beta r-\ln E e^{-\beta D}\}
 \tag{AR9.4}
$$
at integer $0\le r\le m'$. At integer mean $r$ minimize point mass at
$r$ allowing endpoints and, among minimizers, maximize the sum of squares
of the parameters. Two unequal interior probabilities at fixed sum
enter the mass affinely through their product; this product is interior
in its possible interval, so its coefficient would vanish and pushing
one to an endpoint would increase the squares. Thus the minimizing
sum is a binomial plus deterministic shift; its integer mean is a mode
by the mass ratio. Chebyshev gives mass $\ge3/4$ within $\sqrt{m'}$,
so the mode is at least $1/(8\sqrt{m'})$. For $0<r<ED$, tilt by
$e^{-\beta D}$ to mean $r$, possible by monotone continuity and
giving the supremum by differentiation. The likelihood change at $r$
gives AR9.4. The zero endpoint follows directly. For $r\ge ED$, increase
parameters to mean $r$ and use monotone coupling; $I_D(r)=0$.

Put $t=A/B$, $I_0=h(a)-h(b)$, $H_*=\frac12-2A/\Lambda<0$,
$$
 M_0=\lfloor e^{2nh(b)+H_*\ln n}\rfloor,\quad
 N_0=\lfloor 2^n/M_0\rfloor,\qquad
 L_c=(\tfrac12-H_*)\ln n+\ln(8\sqrt2)+1,\quad
 L_i=(\tfrac12+H_*)\ln n+\ln8+1 .
$$
The logs of the table sizes are at least
$2nh(b)+H_*\ln n-1,\ nI_0-H_*\ln n-1$, since each pre-floor quantity
exceeds two. Define
$$
 J_*=2na+(L_c+1)/A,\qquad
 R_*=nb+t(j-na)+(L_i+2+32(j-na)^2/n)/B.
$$
Both thresholds are positive by completing the square. For
$0\le z\le.025n$ and every integer $r\ge J_*+z$ or $r\ge R_*+z$
respectively we claim

<a id="ar9-5"></a>

$$
 \Pr(J_0>r)\le e^{-e^z},\qquad \Pr(R_0>r|j)\le e^{-e^z}.
 \tag{AR9.5}
$$
If beyond the maximum distance this is trivial. Otherwise by AR9.4
it suffices to give a lower bound $e^z$ for the expected number of
successes; the independent opportunities then prove the claim.

For the outer sum this amounts to proving for all $\beta\ge0$
$$
 2nD_c(\beta)+L_c(\beta/A-1)+\beta/A+z(\beta-1)\ge0,\quad
 D_c(\beta)=h(b)+a\beta+\ln[(1+e^{-\beta})/2].
$$
The convex $D_c$ and its derivative vanish at $A$. Up to $A$,
$D_c(\beta)\ge s(A-\beta)^2/2$ by its second derivative.
For $1\le\beta\le A$ complete the square using
$L_c^2/(4ns A)<1$. Below one write $y=A-\beta$ and use the same
quadratic lower bound, subtracting $.025n(y-(A-1))$ for the $z$
term. This lower bound increases for $y\ge A-1$ since
$2s(A-1)>(L_c+1)/(nA)+.025$. Above $A$ all terms are nonnegative.

For the inner sum let
$$
 \begin{split}
 U_\beta&=1-\theta+\theta e^{-\beta},\quad
 V_\beta=\theta+(1-\theta)e^{-\beta},\\
 L_*(\beta)&=I_0+b\beta+(1-a)\ln U_\beta+a\ln V_\beta,\quad
 h_*(\beta)=\ln(U_\beta/V_\beta)-t\beta,\\
 D_i(\beta)&=L_*(\beta)-B h_*(\beta)^2/(128\beta)
 \end{split}
$$
with the limiting extension at zero. The inner candidate distance is
the sum of $n-j$ trials of bias $\theta$ and $j$ of bias $1-\theta$.
The terms in $u=j-na$ in the conjugate bound are
$32\beta u^2/(Bn)-h_*(\beta)u$, bounded below by
$-nB h_*^2/(128\beta)$ on completing the square. It thus suffices that
$$
 n D_i(\beta)+L_i(\beta/B-1)+2\beta/B+z(\beta-1)\ge0 .
$$
We have $L_*(B)=L_*'(B)=h_*(B)=0$ by
$U_B=(1-a)/(1-b),\ V_B=a/(1-b)$.
With $u_\beta=\theta/(\theta+(1-\theta)e^\beta)$ and
$r_\beta=(1-\theta)/(1-\theta+\theta e^\beta)$,
$L_*''=(1-a)u_\beta(1-u_\beta)+a r_\beta(1-r_\beta)$ and
$h_*'=r_\beta-u_\beta-t$. Thus $|h_*'|\le t$ since $0\le r_\beta-u_\beta \le1<2t$, and $h_*(0)=0$. The following bounds use only endpoint
values; each term in $L_*''$ attains its minimum on each stated interval
at one endpoint:
$$
 L_*(1)>.081,\quad L_*(4)>.029,\quad L_*'(4)>.04,\quad
 L_*''|_{[1,B]}>.042,\quad L_*''|_{[B,4]}>.019,\qquad
 Bt^2/128<.0072 .
$$
Up to one, $D_i>.073$ by convexity and $|h_*|\le t\beta$, enough
since $L_i/n+.025<.06$. On $[1,B]$ use $|h_*|\le t|B-\beta|$
to get $D_i\ge.012(B-\beta)^2$ and complete the square using
$L_i^2/(4\cdot.012n B)<2$. On $[B,4]$ the same bound on $h_*$
gives $D_i\ge0$; above four the tangent there dominates $.0072\beta$.
This proves AR9.5. All inequalities involving decreasing functions
$L_i/n,L_c/n,L_i^2/n,L_c^2/n$ were checked at 128; decrease follows
because each log-affine numerator before squaring exceeds twice its
log coefficient already there.

For either minimum $T_0$ and threshold $T_*$ (conditioning on $j$
for the inner one), integrate the upper tail from $T_*+1$.
Rounding down still leaves the required integer threshold. Use
$e^{-e^z}\le e^{-1-z}$ and bound the unexamined tail by
$2n e^{-e^{.025n}}$ to obtain $ET_0\le T_*+1.5$.
For the outer lower tail, Markov at $\beta=A$ and the union bound
give $\Pr(J_0-2na\le-z)\le e^{-Az}$ for $z\ge0$ because $H_*<0$.
Writing $Z_*=(L_c+1)/A$, integration of the two squared tails gives
$$
 E(J_0-2na)^2\le Q_*=(Z_*+1)^2+2(Z_*+1)/e+2/e+.001+2/A^2 ,
$$
where $(2n)^2e^{-e^{.025n}}<.001$ at 128 and decreases.
The hypergeometric mean is $J_0/2$ and variance at most
$n^2/[4(2n-1)]$ (sum the one- and two-site moments). Hence
$$
 n^{-1}E(j-na)^2\le n/[4(2n-1)]+Q_* /(4n)<.21
$$
again by decrease from 128. Put
$P_0=\ln(8\sqrt2)+2+1.5 A,\quad P_1=\ln8+3+1.5 B+32\cdot.21$.
Substituting the two mean bounds and $E j=EJ_0/2$ yields
$$
 \Lambda(EJ_0/2-na)\le\ln n+\Lambda P_0/(2A),\qquad
 \Lambda(ER_0-nb)\le\ln n+\Lambda(P_0/2+P_1)/B .
$$
Both constants are below $32$. This proves AR2. As an immediate
coupling consequence of AR1f, on any archives with $ng_n=O(\ln n)$,
all $k=o(n)$ satisfy $\liminf D_k\ge e_*$: a fixed improvement would
require $k\ln n/\ln(e k)\gtrsim n$, impossible by splitting at
$k=\sqrt n$.

<a id="ar10"></a>

### AR10. Proof of AR3 and a stopping-time consequence

For the upper bound simulate the optimal trees for depths $1,2,4,\ldots$,
truncating the last to $n$, reusing all known bits. On completion of
the first simulation with budget at least $k$ the total probes are
less than $4k$ or all $n$ bits are known. Report the conditional Bayes
decision upon interruption, including at zero reads. Extra information
cannot worsen the mean risk since the completed rule may be imitated.

For the lower bound we need a single archive, not unrelated test laws
for different budgets. Start with any finite experiment of a fair bit
$T$ and $m$ evidence bits $X$, and write $e_j$ for the least error
with $j$ probes of $X$. For $\pi_a^m$ the independent bias-$a$ law set
$$
 \varphi(x)=\frac{\Pr(T=1,X=x)-\Pr(T=0,X=x)}{\pi_a^m(x)}.
$$
Then $E_{\pi_a^m}\varphi(1-2r)=2e(r)-1$ for any rule $r$ including
private coins; this follows by subtracting the two error masses.
Introduce center bits $Y_{0:m}$ independent of one another of bias
$\theta$ and $V$ obtained by independent $b$ flips. The operator
$\mathcal B h=E[h(Y_{1:m})|V_{1:m}]$ is a tensor power of the binary
posterior matrix with one-probabilities
$p_0=\theta b/(1-a),\ p_1=\theta M/a$ and
$p_0<\theta<1/2<p_1$. Thus it is invertible. Take
$h=\mathcal B^{-1}\varphi$; its center-product mean is zero.
Another group of centers $Z_{0:m}$ has
$$
 \Pr(Z_0=1|Y)=\theta+\lambda(Y_0-\theta)+\alpha h(Y_{1:m}),
 \qquad \lambda=(1/2-\theta)/(p_1-\theta).
$$
The other $Z$ bits are independent bias-$\theta$ bits independent of
everything so far. The $Z$ marginal is product, and $0<\lambda<1$,
so a sufficiently small $\alpha>0$ makes all probabilities interior.
Generate $U$ by independent $b$ flips of $Z$ with independent noise
on the two sides. At $V_0=1,V_{1:m}=x$, the posterior of $U_0$ is
$1/2+c\alpha\varphi(x)$; if $V_0=0$ or unobserved the full-evidence
posterior stays strictly below $1/2$ for small $\alpha$, by finite
continuity from $\alpha=0$.

In independent copies of this group the special target $U_0$ has risk
$$
 a+ac\alpha(2e_{k-1}-1)\qquad(k\ge1).
$$
One can first probe $V_0$ and on one use the optimal evidence rule.
Conversely branches not probing the selector or seeing zero may report
zero, and on fixing $V_0=1$ one can simulate with $k-1$ evidence
probes: if the final probe is reached with no selector yet probed and
would still not read it, report zero. Other groups supply at most
independent randomization. For an interruptible tree keep the original
clock when substituting $V_0=1$, allowing idle steps. This gives one
common evidence tree with rules $r_s$ whose special-target risk at
each time $s$ lower bounds the original special-target risk in the
following precise sense: the original risk is at least
$a+ac\alpha(2e(r_s)-1)$, since the branch $V_0=0$ can only benefit
by replacement with zero. All other $U$ targets have constant optimal
decisions and each $V$ target can gain only from $U_0$, so their
positive-budget optima are flat.

**Realization inside near-optimal deterministic archives.** Fix a maximum
test depth $K$. Let $d$ be a multiple of $m+1$, and for each of
$N_d=\lfloor\exp(d(h(a)-h(b)-\beta))\rfloor$ labels draw independent
center groups of the preceding law across $d/(m+1)$ groups. Here
$\beta>0$ is small. Choose a label uniformly and flip center bits
independently on each side at rate $b$. Both sides can identify the
label with error $o(1)$ as $d$ grows by the log-likelihood threshold
test at $d(h(a)-h(b)-\beta/2)$ against the bias-$a$ marginal:
the true score under the random-table law is a sum of independent
bounded terms with mean $d(h(a)-h(b))$, and a wrong score has
exponential mean one. Also every local residual assignment on at most
$2^K+1$ sites has table-averaged probability within $o(1)$ of its
independent-group value, simultaneously: variance over labels is at
most $1/N_d$ and there are polynomially many such assignments for
fixed $K$. Use a union bound and choose a deterministic table with
both properties. A depth-$K$ tree uses at most $2^K-1$ possible
addresses across **all** its branches. Thus this local comparison is
uniform over the trees.

The joint entropy of the two residuals is at least
$\ln N_d+2dh(b)-o(d)$ by giving the error indicator and, on error, the
label to bound its posterior entropy. This is at least
$d(\ln2-\beta-o(1))$. Mix in mass $3\beta/\ln2$ of a uniform residual
pair to make the entropy strictly greater than $d\ln2$ for large $d$;
every risk changes by at most the mixture weight. Call this fixed law
$P$. Take $n=td$ with integer $t\to\infty$.

We need preservation of the local **law**, not just some errors.
Draw $2^n$ independent uniform translations of $2n$ bits. In an ideal
experiment translate a $P^{\otimes t}$ residual by one uniform index.
The expected TV of the resulting source marginal to uniform tends
to zero. Indeed delete residual atoms larger than $2^{-n}e^{-t\zeta}$
with $\zeta>0$ smaller than the block entropy surplus; deleted mass is
$o(1)$ by the variance bound for the sum of negative log masses.
For each fixed source value the remaining mixture mass has variance
at most $2^{-n}(2^{-n}e^{-t\zeta})2^{-2n}$ by independence of
translations. Summing standard deviations and restoring deleted mass
proves the claim. Fix good translations. Replace the marginal by the
uniform source and draw the index from its ideal posterior (arbitrary
at zero denominators). The joint TV changes by the same small amount.

For each source value independently draw this posterior index once
and freeze it as a deterministic encoder. For any *fixed* local set of
at most $2^K+1$ residual sites, the variances of all index-and-assignment
probabilities summed over their atoms are at most $2^{-2n}$:
each uniform source value contributes weight $2^{-2n}$ times a random
one-hot vector and the draws are independent. Expected summed absolute
deviation is at most $O_K(2^{-n/2})$ by Cauchy over at most
$2^{n+2^K+1}$ atoms. Summing over the polynomially many possible local
sets still gives $o(1)$. Hence choosing a different set for every
index is allowed, since the sum already controls all choices. The
preceding posterior replacement's joint TV is charged only once, not
once per set. The prescribed full-read average error, a single bounded
function, also has freezing variance at most $2^{-2n}$; choose a
deterministic draw with both properties.

Under the block product law, local patterns meet only boundedly many
blocks, so their TV error from independent groups is $O_K(\beta)+o_d(1)$
by successive replacement. In the ideal experiment the index is
independent of the residuals. The zero-read translation prediction has
error at most $a+O(\beta)+o_d(1)$ and full reading with label recovery
at most $b+O(\beta)+o_d(1)$. Thus on a diagonal in order
$t\to\infty,d\to\infty,\beta\downarrow0$, $g_n\to0$ and all depth
$\le K$ risk comparisons hold uniformly with vanishing error, allowing
policies to depend on the index, side and target.

**Deadline obstruction.** Fix $1\le C<4$. Use groups indexed
$j=2,\ldots,L$ in the evidence word, each of length $j$. Conditional
on $T$ the groups are independent; each has parity equal to a $p_j$
flip of $T$, uniform subject to that parity. Choose successively
$$
 r_j=\left(1+\prod_{h=2}^{j-1}(1-p_h)/p_h\right)^{-1},
 \qquad 0<p_j<r_j/(4L).
$$
Then $e_j\le p_j$ by reading that group. Any proper subset of a group
is fair independently of the label, and choices based on previous
answers add no likelihood after fixing the tape. Thus if no group of
length $\ge j$ is complete, conditional error is at least $r_j$.

For sufficiently large $L$ every path misses some deadline
$\lceil C(j+1)\rceil$ for completing a group of length at least $j$.
Otherwise let $s_i$ be the successive records for largest completed
length and $S_i=\sum_{h\le i}s_h$. Disjointness gives
$s_1\le3C+1$ and $S_{i+1}\le C(s_i+2)+1$ by taking $j=s_i+1$.
Fix $C<C'<4$. Once $s_i\ge(2C+1)/(C'-C)$,
$S_{i+1}\le C'(S_i-S_{i-1})$. The next ratio is at most $C'$, and
successive ratios then decrease by at least
$2\sqrt{C'}-C'>0$ since $u-C'(1-1/u)\ge2\sqrt{C'}-C'$.
All ratios exceed one, so the number of further steps is bounded.
Earlier records increase in integer steps, and the first value crossing
the threshold is bounded by the same deadline inequality. Thus the final
record cannot reach arbitrarily large $L$.

Mix the trees of all special targets and all auxiliary randomness into
a randomized evidence tree. Some common deadline $j$ has miss probability
at least $1/(L-1)$. Set $K=\lceil C(L+1)\rceil$ in the realization.
In the limiting comparison the special targets have fraction
$1/[2(m+1)]$. Every interruptible tree therefore has, at some such
deadline, error above $D_{j+1}$ by at least
$$
 \frac{ac\alpha}{m+1}
 \min_{2\le j\le L}\left(\frac{r_j}{L-1}-p_j\right)-o(1)>0
$$
eventually. This proves sharpness; $C<1$ is excluded by monotonicity.
The optimality of the factor concerns interruption, not joint optimality
of a single archive at all budgets. This simultaneous comparison is at every fixed
depth. It is not a bound on error conditional on the event that a
data-dependent interrupter selected that particular depth.

<a id="ar10s"></a>

**AR10S (expected paid reads).** In the AR1K setting suppose a stopping
tree has a stopping time adapted to the free data, independent reader
coins and acquired transcript, with no uncharged external stopping
signal. Suppose it has mean reads $\bar k$ and
error $\le e_*-\gamma$ with $0<\gamma<e_*$. Put $s_0=\mathscr L/(2n)$.
For all sufficiently small $s_0>0$, at parameters sufficiently near
$(a,b)$ depending on $\gamma$,
$$
 \bar k\gtrsim_\gamma s_0^{-1}\ln(1/s_0).
$$
Indeed truncate after $l=\max(1,\lceil 2\bar k/\gamma\rceil)$ reads,
reporting any bit if still running. The error increases by at most
$\gamma/2$ by Markov. AR1K gives $l s_0\ge c_{\gamma/2}\ln(e l)$,
first $l\gtrsim_\gamma1/s_0$ and then the stated logarithm. Under
the original archive constraints AR4.1 gives $s_0\le\Lambda\varepsilon$
at $(a,b)$; the standalone wide blocks give the matching order for
fixed $0<\gamma<\delta_*$, including zero excess over $b$. A positive
price per read multiplies this unavoidable expected resource in an
additive decision objective. Merely changing the stopping rule to a
variable-depth one cannot remove this logarithm.

---

<a id="fibers"></a>

## Finite-length refinement. Why an inner distribution and an archive differ

The four-KL converse can also be made sharp at **full** depth without requiring a code. It has half the logarithmic charge of a uniform-fiber construction. This distinction matters when a joint label mixes primary and secondary information. Here we use AR's notation; $a,b$ are allowed to vary in a displayed rectangle **only** inside the finite marker and counting arguments.

<a id="ra0"></a>

### RA0. Conditioning, tiling and a finite thinning refinement

Refine $W$ by a pre-request report $C$, keeping the same two center maps and residuals. Subtract the four costs before and after refinement. Cross-entropies cancel, and the other terms pair by the two entropy chain rules. Thus exactly
$$
 \mathscr L(W,C)-\mathscr L(W)=2I(U,V;C\mid W).
 \tag{RA0}
$$
This prices common information, not a free report chosen *after* seeing the query.

In the original fixed-budget problem $b+L_k(\varepsilon)$ is in fact a limit and the infimum over individual lengths for each fixed $\varepsilon>0,k$. Write $f_m$ for the feasible infimum at length $m$. AR4b gives a feasible code at **every** sufficiently large length $b'\ge b_0$. Repeat any feasible length-$m$ code using independent blocks and fill the remainder with a single block of length in $[b_0,b_0+m-1]$. Label counts multiply, the same side is erased in every block, and a query uses only its block. Both endpoint bounds survive averaging and the last block costs at most $(b_0+m)/n$ in mean error. Thus $\limsup f_n\le f_m$ by arbitrarily close approximations. The reverse inequality for the infimum and liminf is immediate. Repetition to common length and mixing by public tape also prove convexity in $\varepsilon>0$; there is no assertion of finite attainment.

<a id="ra0a"></a>

**RA0a (summed thinning cost at most three times the initial KL).**

Use the same inspection and stopping history as in AR8a+, stopping **after** the inspections and **before** the last natural arrivals. Keep its time redraw for the inspected and unprocessed members. Conditional on the original set and stopped history, the unused times are independent uniforms on their surviving integer intervals: every constraint on a time not yet used is simply nonarrival up to the last round in which that site could have been seen. The inspections depend only on the preceding history. Hence neither redraw changes the history and the extra unprocessed-member cost is at most $n/(2N)$. The full-history posterior cap passes to the coarser report by averaging the indicators of membership in $E\setminus A$.

At an inspection the reference posterior $y\le d_0/4<x/4$ gives
$$
 D(x\Vert y)\ge x\ln(x/y)+y-x
 \ge x(\ln4-3/4)>.63x.
$$
The first inequality follows from $z\ln(z/u)\ge z-u$ on the complementary cell. For finitely many instances of total initial cost $0<J<\infty$, the expected number of inspected true members is at most $J/.63$ by the history chain rule. Take $N>2\max n$ and $NJ\ge10\sum n$.

Average over the common deterministic cutoffs $m'=N+1,\ldots,2N$ with weights
$$
 \omega_{m'}=\left[\tfrac12+(m'-N-\tfrac12)/N\right]/N.
$$
They sum to one. An inspection at $h$ contributes coefficient
$\mathbf1_{m'\ge h}\ln[(4N-h+1)/(m'-h+1)]$. For $h\le N+1$ it is pointwise bounded by the coefficient at $N+1$. For $h\ge N+1$ let $s=2N-h+1$ and $d=s/N$. Use the cells with right endpoints $i/N$, $i=m'-h+1=1,\ldots,s$. The weights are exactly the integrals of $3/2-d+t$ on these cells; the logarithm decreases. Thus the weighted average is at most
$$
 \int_0^d(3/2-d+t)\ln((2+d)/t)\,dt
 =\tfrac12d(3-d)\ln(1+2/d)+3d/2-3d^2/4.
$$
The tangent at 3 gives $\ln(1+2/d)\le\ln3+2(1-d)/(3d)$, with $\ln3<1.1$. The last expression is at most
$$
 1+109d/60-29d^2/30\le1+11881/13920.
$$
Consequently some **single** cutoff has total thinning cost at most
$[(1+11881/13920)/.63+.05]J<3J$. Its retention rate $m'/(4N)$ is in the required interval. For $J=0$ use independent thinning and for $J=\infty$ report all true members, as in AR8a+. The result is a constant improvement, not a claim of optimality.

<a id="ra1"></a>

### RA1. A sharper finite marker and the uniform-fiber bound

Work first with arbitrary joint laws, arbitrary deterministic centers, and the four costs at $(a,b)$. In fact the marker and the next section work **uniformly** for
$$
 p_0\in[.17240,.17241],\qquad q_0\in[.06237,.06239],
$$
using $a=p_0,\ b=q_0$ as local placeholders in the definitions of $c,M,\theta,w,A,B$. No entropy root identity is used until translating to archive slack. Write $\xi=\ln n$ and take $\xi\ge40$, $\mathscr L<2\xi$; in the converse statements outside these restrictions the bounds follow at once. Set $\sigma=k_U+k_V$. The marker calculations through AR9.2 do not need uniformity: AR6.3, the Hellinger comparison, and the entropy telescope use only the two conditional KLs. If $\sigma=0$ one may majorize it by $\max(1,\sigma)$ in the entropy estimates only, avoiding division by zero.

For clarity, the bounds used below are
$$
 \begin{split}
 \sum E H_s^2(Z_i,\eta_r(X_i))&\le6\sigma,\\
 \sum_{\rm int} E(r-1/2)^2&\le4\cdot10^6\xi^2,\qquad
 \sum_{\rm ext} E S\le3\cdot10^4\xi^2,\\
 \sum_{\rm int} E(x-X_i)^2+\sum_{\rm ext} E(x-q_r)^2&\le5\cdot10^6\xi^2.
 \end{split}
$$
Here $H_s^2$ means the squared Euclidean distance between binary square-root probability vectors, and all row symbols are from AR9a. The entropy estimates remain valid from $\xi=40$: for $0<v\le2\xi$, $v\ln(2en/v)\le2\xi^2$ by monotonicity. The interior entropy sum uses $400000\,\sigma\ln(2en/\sigma)$; the exterior exceptional $ES$ sum costs $(400/w+8/w^2)\sigma<10000\sigma$. The remaining $\sum V_*$ on the exterior is bounded by $10^6\xi^2$, and the off-exception $S$ charge adds at most $.001\sum V_*/w$. The gate $b/2-.0005c>.03$ ensures that a wrong three-state classification costs at least $.03^2$ in the last line above. Thus the expected number of misclassifications is at most $5\cdot10^6\xi^2/.03^2$. All these strict parameter gates are checked on the full rectangle. For the cell-frequency estimate the centered second moment of the center count uses $18/c^2<24$; retain the actual $K_X+\sigma<2\xi$ here.

The two marked-count tests can avoid a square-root loss.

* The expected number of **unmarked $01$ cells** is the expected sum of $Z_i$ over unmarked zeros because the marker depends only on $W,X$. On correctly classified such rows $r=S$ is exterior and $\eta_r(0)\le S$. Using $Z_i\le2\eta_r(0)+2H_s^2(Z_i,\eta_r(0))$ and charging all classification failures gives an expected count at most $6\cdot10^9\xi^2$.
* The expected number of **marked zeros with $Z_i<.056$** is at most $1.7\cdot10^{10}\xi^2$. Besides misclassifications, pay $4\cdot10^6\xi^2/.02^2$ for interior $r<.48$. Every other marked zero has $\eta_r(0)\ge\eta_{.48}(0)>.057$, so pay at most $6\sigma/.001^2$ for the remaining deviations. On good frequencies, excessive marking therefore forces more than $.003n$ deficient marks or
  $|\sum_{X_i=0}(Y_i-Z_i)|>.0002n$ since
$$
 .056[.18(1-a-.0002)-.003]-\theta b-.0001>.0002.
$$
  The latter sum is a martingale sum given $W,X$ of variance at most $n$.

On good frequencies the missing-mark threshold is greater than $.0003n$. With the original four-cell estimate and Markov and Chebyshev bounds,
$$
 \xi\Pr(\mathrm{bad})\le
 \xi e^{-\xi}\left[
  4\cdot10^{10}(1+2\xi)+
  \frac{6\cdot10^9\xi^2}{.0003}+
  \frac{1.7\cdot10^{10}\xi^2}{.003}+
  \frac1{.0002^2}\right]<7.
 \tag{RA1}
$$
The right side is below 7 already at 40 and decreases thereafter.

When the two conditional fibers are uniform, the AR9b proof is now unchanged except for $7$ instead of $1$ in the bad-point contribution. Each directional deficit $E(\xi-\ell-\lambda)$ is at most $1+10\ln10+1+7+2<40$. Thus $\mathscr L/2\ge\ln n-40$ on these fibers. AR4.1 implies $n\Lambda g_n\ge\ln n-40$ in the original model. The reduced cutoff in this paragraph is $40$, not a claim that the numerical constant is optimal.

<a id="ra2"></a>

### RA2. A matching arbitrary-law converse to AR1C

**Claim (RA2).** Under the AR1K conventions, for all $n\ge1$, all laws and deterministic centers, on the whole rectangle of RA1, irrespective of any reader,
$$
 \mathscr L\ \ge\ \ln n-40.
 \tag{RA2}
$$
In particular for parameters in a sufficiently small common neighborhood of $(a,b)$,
$$
 \inf_{W,U,V,I,J} \mathscr L = \ln n+O(1).
$$
The infimum here has **no uniform-fiber or coding constraint**. Near these biases the maximum conditional joint entropy subject to the two *average* one-count and center-error upper bounds $np_0,nq_0$ per word is

<a id="ra3"></a>

$$
 n[h(p_0)+h(q_0)]-\tfrac12\ln n+O(1).
 \tag{RA3}
$$
This applies even without exchangeability in the upper bound on entropy. AR1C supplies the construction. The lower bound in RA2 is half the leading cost forced by the two uniform conditional fibers. It is not the missing sharp adaptive small-depth constant.

**Proof.** Coarsen a general background to the two center maps as in AR1K. The four costs cannot increase, so it suffices to work with finite backgrounds. The reductions and marker in RA1 apply. Fix the direction $X=U,\ Y=I(W,V)$, suppress $W$ when convenient and use
$$
 \lambda(X)=\ln[P(X\mid W)/\pi_a^n(X)],\qquad
 \ell(X)=\ln[P(X\mid W,V)/Q_Y(X)].
$$
These are defined on the actual support. For each $W,V$, fixed distance $r$, and independent uniform permutations of the two position groups of $Y$, use exactly the AR9b chain $X^j$. A hit means a good point with positive conditional probability. Put
$$
 t_j=\max(0,\lambda(X^j)),\qquad u_j=t_j-\ell(X^j),\qquad
 R_j=\sum_{i>j:\ {\rm hit}}\min(1,e^{u_j-u_i}).
$$
On a true hit of class $j$ sample the chain conditional on that point, and put $R=R_j$; otherwise $R=0$. Under unconditional chain sampling the weight of a hit is now
$$
 e^{\ell(X^j)} Q_Y(\text{class }j\text{ at distance }r),
$$
not a constant likelihood on an entire distance layer. Indeed multiplying this by the reciprocal class size gives exactly its true conditional probability. This change lets the counting argument work on nonuniform laws.

For two hits $X,X'$ on a common chain, $Q_Y(X)=Q_Y(X')$ and **exactly**

<a id="ra4"></a>

$$
 P(X,V\mid W)e^{u(X)-u(X')}
   =P(X',V\mid W)e^{t(X)-t(X')}.
 \tag{RA4}
$$
This identity is the reason for the minus sign in $u$. After summing over the compatible opposite words and dividing by $P(X\mid W)$, the untruncated weighted mass is at most
$$
 \frac{P(X'\mid W)}{P(X\mid W)}e^{t(X)-t(X')}
 \le\max(1,e^{-\lambda(X)})e^{-2Ag}
$$
for a step of size $g$, exactly the marginal factor in AR9b. The marker is a function of $W,X$; the sampling denominator may still depend on $V$. More explicitly, a step adds $g$ ones from each of the $00,01$ cells. If both endpoints are good, $g\le2\delta n$, $\delta=.0001$. The chance of fewer than $.90g$ marked choices from the $01$ cells is at most $e^{-.007g}$ by the without-replacement bound in AR9b. Otherwise the subset of $2g$ zeros contains at least $.90g$ marks, so its fraction among all size-$2g$ sets is at most $e^{-4(.27)^2g}$. Taking the **uniform lower bound** on the two sampling denominators over compatible good points yields the factor
$$
 (2g+1)
 \left[
 \frac{a^2(1+2\delta/(1-a))^2}
 {4((1-\theta)M-3\delta)(\theta b-3\delta)}
 \right]^g .
$$
The log of the bracket minus $4(.27)^2$ is below $-.1$ throughout the parameter rectangle. Since $E\max(1,e^{-\lambda})\le2$,
$$
 ER\le\sum_{g\ge1}\big[e^{-.007g}+2(2g+1)e^{-.1g}\big]<603.
$$
For the numerical upper bound use $e^x\ge1+x$ and monotonicity of $y/(y-1)^2$ for $y>1$.

Now take $s_0\ge0$, $v=\xi/2-s_0$. On a single chain a qualifying hit has
$\ell_j+t_j+R_j/1000\le v$, where $\ell_j=\ell(X^j)$. Group such hits by $h=\lfloor v-\ell_j\rfloor\ge0$. Then
$$
 0\le t_j<h+1,\quad R_j<1000(h+1),\qquad
 h\le u_j+v<2h+2.
$$
Within any one of the at most $h+2$ unit bins of $u_j+v$ the earliest qualifying hit counts each later qualifying hit in that bin with weight at least $e^{-1}$. Consequently, on **every** such chain,

<a id="ra5"></a>

$$
 \sum_{\rm qualifying} e^{\ell_j}
 \le e^v\sum_{h\ge0}e^{-h}(h+2)[1+1000e(h+1)]
 \le e^v\frac{2(1+1000e)}{(1-e^{-1})^3}<22000 e^v.
 \tag{RA5}
$$

The factor replacing the geometric spacing of the uniform-fiber proof is a **modal path**. Let $m$ be the number of zeros of $Y$, and $f_j,g_k$ the mass functions of binomials of lengths $m,n-m$ and common probability $b$. The reference class probability at $(r,j)$ is $f_jg_{r-j}$. If any point is good, both lengths are at least $.1n$. A maximizing pair at distance $r$ is
$$
 j_r=\left\lfloor\frac{(m+1)(r+1)}{n+2}\right\rfloor,\qquad
 k_r=r-j_r .
$$
Indeed the ratio of successive feasible masses is at least one precisely when $(n+2)(j+1)\le(m+1)(r+1)$. The displayed floor is feasible by $0\le r\le n$, and ties are harmless. From $(0,0)$ to $(m,n-m)$ each step increments exactly one coordinate. Charge the origin and steps increasing $j$ to distinct $f_j$ times $\max g$, and the remaining steps to distinct $g_k$ times $\max f$. The single-binomial bound of AR9b gives

<a id="ra6"></a>

$$
 \sum_{r=0}^n\max_j f_j g_{r-j}
 \le \max f+\max g
 \le\frac{4}{\sqrt{.2 n b(1-b)}}<\frac{40}{\sqrt n}.
 \tag{RA6}
$$
If there are no good points, no modal estimate is needed. Multiplying RA5 by the maximum class mass for each $r$, averaging its chain and summing with RA6 gives
$$
 \Pr\big(\xi/2-\ell-t-R/1000\ge s_0,\ {\rm good}\big)
 \le10^6 e^{-s_0}.
$$
Each of $E(-\lambda)_+,E(-\ell)_+$ is at most $1/e$: integrate $z\ln(1/z)\le1/e$ for $0<z<1$ under the respective reference laws. Integrating the capped tail, using RA1 on bad points, and undoing the truncation of $\lambda$ gives
$$
 E[\xi/2-\ell-\lambda]
 \le1+6\ln10+.603+7/2+2/e<20.
$$
Add the two directions to obtain RA2.

For RA3, expanding the four costs gives
$$
 \mathscr L=2n[h(p_0)+h(q_0)]-2H(U,V\mid W)
 +h'(p_0)[E(|U|+|V|)-2np_0]
 +h'(q_0)[E(d_H(U,I)+d_H(V,J))-2nq_0].
$$
The last two contributions are nonpositive under the indicated constraints. Thus the entropy upper bound follows from RA2 with explicit additive constant $20$. Take $W$ constant and $I=C(V), J=C(U)$ from AR1C for the other direction. Its exchangeability and entropy bound also give $\mathscr L\le\ln n+O(1)$. This proves the two matching assertions. The construction is an inner law, not a standalone two-bank archive.

<a id="ra6a"></a>

**RA6a (full-depth implication for AR1K).** At the exact root rates and $k=n$, the infimum of $k\mathscr L/(2n)$ under $D_{\rm dec}\le e_*-\gamma$ is $\tfrac12\ln n+O(1)$ for $0<\gamma\le\delta_*$. Indeed AR1C's center reader already achieves error $\le b$, and RA2 is unconditional. For $\delta_*<\gamma\le e_*$ the order instead is $\Theta_\gamma(n)$. Write $z_i$ for the actual conditional flip probability about its specified center. The full-information Bayes error is the mean of $\min(z_i,1-z_i)$, hence at least $b-\operatorname{mean}|z_i-b|$ by the unit Lipschitz bound. Any such reader forces $\operatorname{mean}|z_i-b|\ge\gamma-\delta_*$. Projection onto single sites and Pinsker give $\mathscr L\ge4n(\gamma-\delta_*)^2$; deterministic zero words and zero centers give the linear upper bound. This conclusion is about arbitrary laws at full depth, not the leading constant of the $k=o(n)$ obstruction.

<a id="ra7"></a>

### RA7. An interpolation by superlevel sets
 For a finite background $W$ with nonuniform conditional joint densities, let $s_1>\cdots>s_d>0$ be the distinct positive atom masses at a fixed $W$, and set $s_{d+1}=0$. From an atom of mass $s_i$ draw a label $L=j\ge i$ with probability $(s_j-s_{j+1})/s_i$. Given $L=j$ the law is uniform on the superlevel set of mass at least $s_j$. Let $Z=\sum_{j=1}^d(s_j-s_{j+1})/s_j$. Against the probability vector proportional to those summands, the conditional label likelihood ratio is at most $Z$. Thus
$$
 I(U,V;L\mid W)\le E\ln Z
 \le E\ln\big(1+\ln(s_1/s_d)\big),
$$
the second inequality following by integrating $1/x$ on the intervals between positive masses. Applying the uniform-fiber bound after this refinement, retaining the old center maps, and using the exact information charge in RA0 gives
$$
 \mathscr L/2\ge \ln n-40-E\ln Z.
$$
This may improve RA2 on nearly uniform fibers. It is not needed for RA2 and cannot replace the nonuniform successor argument on arbitrary supports.

<a id="ra8"></a>

### RA8. A finite joint law: the location of calibration information matters

Take two independent fair primary words $S$, an independent iid fair calibration word $Z^n$, an independent public tape $R$, a label $M$ of rate $r$, and true pre-panel records $V_i$ containing $W=(M,R)$. Let $R^+$ include $R$ and any source-independent presentation randomness needed to simulate the primary observations from $S$, with $R^+$ jointly independent of $S,Z^n$. Let $W^+=(M,R^+)$. Require $Z_i-(S,W^+)-V_i$, as in GE1. Define
$$
 J=\frac1n\sum_i I(Z_i;V_i),\qquad
 J_0=\frac1n\sum_i I(Z_i;W),\qquad
 J-J_0=\frac1n\sum_i I(Z_i;V_i\mid W)\ge0 .
$$
Here $J_0$ is what the archive alone tells the deployed reader, not what a simulator could reconstruct with an exposed seed. For the bank endpoints $D_0^+,D_n^+$ at $W^+$ and references $p,q$ in the RA1 rectangle, put
$$
 B_0=h'(p)(p-D_0^+)+h'(q)(q-D_n^+),\qquad
 r_{\rm pair}=2\ln2-h(p)-h(q).
$$
Then every stochastic joint encoder satisfies
$$
 \boxed{\quad
 r-r_{\rm pair}-B_0-J
 \ge\max\left\{0,\ \frac{\ln n-40}{2n},\
                    \frac{\ln n-40}{n}-(J-J_0)\right\}.
 \quad}\tag{RA8}
$$
If $(p,q)$ lie **also** in AR1K's $\gamma$-dependent neighborhood, and the primary reader is simulable from $W^+$ with only the permitted opposite-word probes, independent reader coins, independent side and index and meets AR1K's pathwise depth and error conditions, one can include $c_\gamma\ln(e k_0)/k_0$ in this maximum for $k_0=\min(n,\max(1,k))$. No such condition is needed for the displayed formula. A short record of primary probes may disclose calibration information as well: it is the **additional** information of these records, not the nominal length of the calibration field, that weakens the full-logarithm cut.

**Proof.** Put $\mathscr L^+=\mathscr L(W^+)$ on the residuals of the two words with zero-read predictions and full centers at that background. The two cross-entropy chain rules of GE1 give exactly
$$
 n(r-r_{\rm pair}-B_0)
 =\mathscr L^+/2+H(M\mid S,R^+)+nr-H(M\mid R^+).
$$
Now $H(M\mid S,R^+)\ge nJ$ by the record Markov cut and independence as in GE1. The first two terms of the maximum follow from nonnegativity and RA2, and the depth term from AR1K. To get the third, realize the encoder by a deterministic function of the declared data and independent private noise $E$ (partition a uniform interval by the finite output probabilities). Set $C=(Z^n,E)$. Conditional on $W^+,C$, the primary word pair is uniform on its fiber. Keep the **old** predictions, not new ones. RA0 and RA1 give
$$
 \mathscr L^+/2\ge\ln n-40-I(S;C\mid W^+).
$$
Since $S,C$ are independent given $R^+$ and $M$ is determined given $S,R^+,C$,
$$
 H(M\mid S,R^+)-I(S;C\mid W^+)
 =I(M;C\mid R^+)\ge I(M;Z^n\mid R^+)\ge nJ_0 .
$$
The last step uses independence of the signs, conditional subadditivity, and forgetting the extra tape. Substitute to finish. No actual calibration policy sees this refinement. $\square$

In particular for label-only calibration ($J=J_0$) the full logarithm survives even on a joint stochastic archive. Neither the half nor full converse is a claim of an exact second-order coefficient for every joint service. In the examples that follow, (RA8) complements the depth obstruction, and the new information lower bounds on $J$ can be substituted without charging it twice.

<a id="ra9"></a>

### RA9. A two-sided finite calculation with both moments exact

We strengthen the constructive side of RA3 to the entire RA1 rectangle with explicit constants. The assertion concerns an inner law with specified centers, not a physical archive of the same cardinality.

For every $n\ge2^{16}$ and every $(p,q)$ in the full RA1 rectangle there is a word-swap exchangeable pair $(X,Y)$, with $W$ constant and a deterministic nearest-center map $C$, such that
$$
 E|X|=np,\quad E d_H(X,C(Y))=nq,\quad
 H(X,Y)\ge n[h(p)+h(q)]-\tfrac12\ln n-70. \tag{RA9}
$$
The symmetric statements hold for $Y$. These are specified-center moment equalities, not a claim that the optimal Bayes errors must equal those moments.

**Construction.** Set $R=h(p)-h(q)>.1$ by $h'(p)>1$ and $p-q>.1$, and write $\theta=(p-q)/(1-2q)\in(.12,.13)$, $\alpha=h'(p)$, $\beta=h'(q)$. Take $N=\lfloor2^{-18}\sqrt n\,e^{nR}\rfloor$ independent center words of bias $\theta$. A center $z$ is typical if $m_1=|z|$ satisfies $|m_1-n\theta|\le\sqrt n/2$. Its probability exceeds $1/2$ by Chebyshev since $4\theta(1-\theta)<1/2$. Then $m_0=n-m_1>.8n$ and $m_1>.1n$.

Draw $X$ as a $q$ flip of $z$. Use the two signed bands $\sqrt n/32\le |j-np|\le\sqrt n/16$ for $j=|X|$. For each $j$ let $l^-$ be the greatest integer of parity $j-m_1$ at most $nq+\alpha(j-np)/\beta$ and set $l^+=l^-+2$. In each band take two strips according as the distance $l=d_H(X,z)$ is $l^-$ or $l^+$. In either case the two flip counts are
$$
 d_0=(l+j-m_1)/2,\qquad d_1=(l-j+m_1)/2.
$$
Their deviations from $m_iq$ are bounded by
$$
 \frac{|l-nq|+|j-np|+(1-2q)|m_1-n\theta|}{2}
 \le 5\sqrt n/16+1<.32\sqrt n.
$$
This uses $\alpha/\beta<1$ and $p=q+(1-2q)\theta$; the counts are feasible. For a binomial of length $m$ and count $d$, changing the parameter from $d/m$ to $q$ multiplies its mass by $e^{-mD(d/m\Vert q)}$. At $d/m$ that count is a mode, with mass $\ge1/(4\sqrt m)$ by the variance bound on a radius-$\sqrt m$ interval. The total exponent loss of the independent counts is at most
$$
 \frac{.32^2}{q(1-q)}\left(\frac1{.8}+\frac1{.1}\right)<20
$$
by the Bernoulli quadratic KL upper bound. Thus each $j$ contributes at least $e^{-20}/(16n)$, and each of the four strips has mass at least $e^{-20}/(1024\sqrt n)$ since each band contains at least $\sqrt n/64$ integers.

For a fixed strip word $x$, the ideal posterior of a fresh iid center given the $q$-flip output $x$ has independent coordinates. At the $j>.1n$ ones its error probability $(1-\theta)q/p$ lies in $(.25,.4)$, so the posterior distance mass is at most $11/\sqrt n$ by the single-binomial bound and convolution. At distance $d$ the unconditional center mass relative to that posterior is $e^{-nR+\beta(d-nq)-\alpha(j-np)}$ by Bayes. Summing through $l^+$ gives a rival probability at most
$$
 \frac{11}{\sqrt n}\,e^{-nR}\,\frac{e^{2\beta}}{1-e^{-\beta}}
 < 2^{13}e^{-nR}/\sqrt n
$$
using $e^\beta<16$ and $e^{-\beta}<1/2$. Multiplying by $N$ gives at most $1/32$. Thus, for any fixed typical row, the expected lost fraction of each strip on requiring unique nearest decoding is at most $1/32$. The chance any of its four strips loses more than half is at most $1/4$ by Markov and the union bound. Some deterministic table has at least $N/4$ typical rows retaining all four half-masses.

Choose a uniform row among these rows. For its two lower strips mix their normalized retained laws to set $E[j\mid z]=np$; do the same separately for the two upper strips. The resulting mean distances bracket $nq$, because $l^-\le nq+\alpha(j-np)/\beta<l^+$. Mix these two laws again to obtain exact mean distance $nq$ without changing $E[j\mid z]$. Draw the two words independently from this mixture given the same row. The fixed nearest-center map recovers that row from either word alone. A normalized retained strip of original mass $P_{\rm ret}$ has conditional entropy
$$
 nh(q)+\beta E[l-nq\mid z,\text{retained strip}]+\ln P_{\rm ret}.
$$
Concavity and the two moment equalities give each conditional word entropy at least $nh(q)-20-11\ln2-\tfrac12\ln n$. The row contributes at least $\ln(N/4)\ge nR+\tfrac12\ln n-21\ln2$ **once**. The joint loss is thus at most $\tfrac12\ln n+40+43\ln2<\tfrac12\ln n+70$.

Combining this with RA2 gives
$$
 \ln n-40\le \inf \mathscr L_{p,q}\le\ln n+140,\qquad
 -70\le \max H(X,Y\mid W)-n[h(p)+h(q)]+\tfrac12\ln n\le20
$$
for these lengths, uniformly. The entropy sandwich holds for the original upper constraints or for exact prescribed moments. No simultaneous coordinate-permutation invariance is asserted. These claims concern unrestricted inner laws and do not weaken the larger uniform-fiber charge.

**Full-depth consequence at the entropy roots.** For $d=e_*-\gamma\ge b$, RA2 and the moment construction at $(a,b)$ give RA6a's half-log for $\mathscr L/2$. For $0\le d<b$, first replace the specified centers by Bayes centers, decreasing the costs. Projecting the conditional KLs to single sites, summing by the product comparison and using convexity gives $\mathscr L\ge 2nD(d\Vert b)\ge4n(b-d)^2$, since the mean Bayes error is at most $d$. For fixed $d<b$ this is linear and the all-zero law gives a linear upper bound. Even the endpoint $d=0$ is feasible; $U=V$ equal to one iid bias-$a$ word with identity centers attains $2nD(0\Vert b)$ exactly.

<a id="ra9a"></a>

**RA9a (local full-depth consequence).** For a full-depth error cap $d$ let $t=\min(d,q)$ and suppose $(p,t),(p,q)$ are both in the RA1 rectangle. In the AR1K model take the infimum over laws and specified centers admitting some full-depth reader of mean error at most $d$. Then for $n\ge2^{16}$,
$$
 \ln n-40\le \inf \mathscr L_{p,q}-2nD(t\Vert q)\le\ln n+140 . \tag{RA9a}
$$
Indeed, replacing the given centers by full-information Bayes centers cannot increase the cost at $q<1/2$. For these centers let $e$ be the mean error. Changing the reference from $t$ to $q$ changes the cost by exactly $2nD(t\Vert q)+2n[h'(q)-h'(t)](e-t)$. The correction is nonnegative: either $t=q$ or $e\le d=t<q$. Invoke RA2 at $(p,t)$ for the lower side. The exact-moment construction at $(p,t)$ gives the upper side by using its prescribed centers and their reader. This is a full-depth statement; no leading adaptive constant for $k=o(n)$ follows.

---

<a id="cushion"></a>

## Theorem II-B. A four-way law with a computable cushion

The universal claim ruled out by ED0 has a useful replacement. It is the **conditional entropy available to an edit**, not the nominal size of a parameter table, that competes with local readability. We give an exact boundary to first order in label rate, finite-length converse and construction of matching order above that boundary, and strict positivity criteria. The decoder, stopping rule and edit use the same record. In the converse the encoder is entirely unrestricted: there is no assumption that it allocates a separate field to the correction.

<a id="fw1"></a>

### FW1. The experiment

Use the independent fair banks of AR1, here denoted by $S=(X^n,Y^n)$. In addition the archive-time source contains $n$ independent fair signs $Z^n$, independent of $S$. They are directions of calibration of the old decisions. $M$ is one joint label of rate $r=\ln|\mathcal M|/n$ per pair of positions, public tape $R$ as in M1, $W=(R,M)$. At a uniformly selected position $i$ and erased side:

1. The **frozen service** estimates the erased bit from $W$ and at most $k$ adaptive survivor-bit probes. The zero-read and full-read Bayes errors of the same archive satisfy $D_0\le p,D_n\le q$, and the deployed error $D_{\rm dec}\le b+\tau$. Use
$$
 p=a+\xi,\qquad q=b+\min(\xi,\tau),\qquad \xi,\tau\ge0.
$$
These are exactly the endpoint constraints at $g_n\le\xi$ together with the implied full-read improvement. A predictor with access to the whole survivor can simulate the deployed bit reader. Its optimal action need not be the deployed action. The constants $a,b,e_*,\delta_*$ are from AR1.
2. The **calibration service** sees the actual first transcript including its signed vote $B_i\in\{-1,1\}$. Before seeing a new request it makes a protected prediction of $Z_i$. No other survivor data may be acquired. It may read up to $\ell$ of $d\ge2$ new signs $Y'_1,\ldots,Y'_d$, each at most once, drawn freshly according to
$$
 P(y'|Z_i=z)=2^{-d}(1+\beta z\prod_j y'_j),\qquad 0<\beta<1.
 \tag{FW1}
$$
These signs are not available at encoding or to the original bit reader. The two hard caps give total budget $K=k+\min(\ell,d)$. They are deterministic allocations, fixed independently of the tape and held constant for all runs. There is no public lottery over caps and no reallocation of unused probes. The bank tree can depend on everything in the label, not on the future panel. This ordering formalizes preservation of a service that must run even before the panel arrives.
3. The protected calibration prediction minimizes bit error plus paid reads. For $0<t<\beta$ put $w=(\beta-t)/2$ and pay $w/d$ per sign in risk units. The target mean paid loss is $D$. Specify an $H$-step test: optimize through the next $\min(H,\text{remaining budget})$ signs with a forced terminal answer there and repeat on actual histories. At $H=0$ stop. It must be sound for the **true remaining** paid problem almost surely for the law of reached records at each depth, using regular conditional kernels; for finite records this means every positive-mass history. All actually accessible context is included. Ties may choose either maximizing action. We use a matched information certificate below. This is a precise restriction on lookahead, not a lower bound against a solver given an extra analytic joint-policy witness.
4. After deployment a new polarity $y=\pm1$ is requested, not the truth $Z_i$. The revised score beside the old vote should approximate $y B_i Z_i$. No new observations are made. At each final transcript the allowed response is $y B_i v$, $v=A u$, $Hu=0$ in the notation of ED1 (here the protection matrix is distinct from the horizon $H$). Use a **scalar** target row $A$; $\|u\|\le\rho_{\rm edit}$ per transcript, equivalently one common table with maximum row norm. A structurally frozen branch preserves the entire old tree, vote and protected outputs, including bytes if required. The worst over the two requests of the mean squared error must be $\le T$. Thus the accessible scalar interval after harmless clipping is $[-\lambda,\lambda]$ with
$$
 \lambda=\min(1,\rho_{\rm edit}\sigma)
$$
by ED1. This is a table **indexed by accessible transcripts**, not by unobserved $Z_i$. More restrictive architectures inherit the converse if each response has this bound; they need not inherit the construction.

This is also a pathwise $G$-invariant model. For $C_M$ ($M\ge2$) or $U(1)$ any stored or probed sign may be presented as a cell $(u,u z)$ with $z$ one of two distinct group elements, group acting by common multiplication, $u$ drawn independently of all source variables. The invariant relative product recovers the sign. If the encoder can use a bank or archive presentation tape $U$, assume $(R,U)$ jointly independent of $(S,Z^n)$. For the bank converse use $R^+=(R,U)$ and $W^+=(R^+,M)$, including everything needed to simulate its presentation. Fresh independent reader coins need no such exposure. Conditional on the entire initial experiment (including the signs $Z^n$, label, transcripts and initial tapes), the new panel and any presentation marks have joint law $P_\beta(y'|Z_i)P_{U'}(du')$ with fresh independent marks, not keys shared with the encoder. Stopping and editing refer to the **actual** accessible context, not a background enlarged for a converse. For an absolute frame task add the explicit ports of EQ5–EQ6 instead.

Let $\Phi(x)=\ln2-h((1+x)/2)$ for $-1\le x\le1$. Then $\Phi'(x)=\operatorname{atanh}x=\tfrac12\ln((1+x)/(1-x))$ and $\Phi''(x)=1/(1-x^2)$ inside. The panel has conditional total correlation exactly
$$
 \delta=\Phi(\beta)
$$
given $Z_i$ and the pre-panel record: all single signs are uniform, and the full row has KL $\Phi(\beta)$ from uniform by its two parity masses. Every strict subpanel is uniform, independent of the target. Thus single-column diameter is zero even when the full sign is useful. A bound on $\delta$ alone does **not** assert that the panel has (FW1); here the equality specifies a family attaining that budget.

<a id="fw2"></a>

### FW2. The posterior menu and a sound information certificate

Let $m=|E[Z_i|\text{pre-panel record}]|$. Denote stopping by mode $0$ and reading the full panel by $1$. Define conditional paid losses $d_j(m)$ and minimal edit distortions $e_j(m)$ by
$$
\begin{aligned}
 d_0(m)&=(1-m)/2, & d_1(m)&=(1-t)/2\quad(0\le m\le t),\\
 \psi(x)&=1-x^2+(|x|-\lambda)_+^2,& e_0(m)&=\psi(m),\\
 e_1(m)&=\sum_{\nu=\pm1}\frac{1+\nu\beta m}{2}
                 \psi\left(\frac{m+\nu\beta}{1+\nu\beta m}\right).
\end{aligned} \tag{FW2}
$$
The closed menu $\mathcal A_{\ell H}$ of sound pairs $(m,j)$ is

<a id="fw2a"></a>

$$
 \begin{array}{c|c|c}
 & j=0& j=1\\ \hline
 \ell<d & [0,1]&\varnothing\\
 \ell\ge d,\ H<d &[t,1]&\varnothing\\
 \ell\ge d,\ H\ge d &[t,1]&[0,t].
 \end{array} \tag{FW2a}
$$
In particular a limited *ability* to read is not the same as a short test for whether to read.

**Proof.** The only informative statistic of a full panel is its product, a binary symmetric measurement of correlation $\beta$. Orient the prior to have mean $m$. Bayes' rule gives the two conditional means in (FW2), whose expected absolute value is $(|m+\beta|+|m-\beta|)/2=\max(m,\beta)$. The full gross reduction is $(\beta-m)_+/2$. Until the last sign the posterior is unchanged and all orders are equivalent after a known sign flip. Positive costs make a strict partial read worse than stopping; backward induction gives the best of immediate stop and completion. With $r'$ signs left and enough budget, completion is strictly profitable precisely at $m<t_{r'}=\beta-2r'w/d$. At a root tie, having paid one sign makes the remaining completion strictly profitable. A truncated test cannot begin with fewer than $d$ steps of lookahead. This proves the menu. Given any posterior signed mean $x$, minimizing $1-2vx+v^2$ over the interval clips $x$ and gives $\psi(x)$. ED1 implements the clipped responses for both requests. Thus the *same* transcript determines both loss terms.

The full information gain in nats at any unfinished prefix is
$$
 J(m)=\Phi(\beta)-\Phi(\beta m).
$$
Indeed the remaining product has entropy $h((1+\beta m)/2)$ and conditional entropy $h((1+\beta)/2)$, with the other remaining signs independent uniforms after the change to product coordinates. Set $C_0=0$, $C_{r'}=J(t_{r'})$ for $1\le r'\le d$ and charge $C_{r'}-C_{r'-1}$ nats for the next sign. These charges are strictly positive, since $J$ is strictly decreasing on $[0,1]$. Comparing $J(m)$ to remaining price $C_{r'}$ gives exactly the same stop and continue sets, including ties, as the paid bit loss. With too few remaining reads both criteria stop. Hence an exact lookahead information certificate works **with these prices**. We have not converted nats to classification units by a constant. $\square$

<a id="fw3"></a>

### FW3. The computable correction rate and its dual

Define, in nats per position,
$$
 \mathsf R_{\ell H}(D,T;\lambda)
   =\min_\mu\left\{\int\Phi(m)\,d\mu:
     \int d_j(m)\,d\mu\le D,\quad\int e_j(m)\,d\mu\le T\right\},
 \quad \mu\in\mathcal P(\mathcal A_{\ell H}).
 \tag{FW3}
$$
An empty minimum means $+\infty$. Assume $D\ge0$ and $T\ge(1-\lambda)^2$ so $(1,0)$ is feasible. Neither tolerance can be reduced below these endpoints. Only **three** atoms are needed. Equivalently

<a id="fw3a"></a>

$$
 \mathsf R_{\ell H}
 =\sup_{\alpha,\chi\ge0}
 \min_{(m,j)\in\mathcal A_{\ell H}}
 [\Phi(m)+\alpha(d_j(m)-D)+\chi(e_j(m)-T)] . \tag{FW3a}
$$
Indeed M2 gives compactness of the convex hull in three coordinates. Preserve mass and the two attained constraints while reducing a four-atom optimum along a dependence; the objective cannot decrease and both small perturbation signs are possible, so the objective stays fixed. For duality take the upward extension of that hull, separate $(D,T,\mathsf R_{\ell H}-\epsilon)$ from it, and note that the nonnegative cost coefficient on the rate must be positive by comparison with the optimum. Normalize and let $\epsilon\downarrow0$. The reverse inequality is integration. If $D>0$, $T>(1-\lambda)^2$, evaluating the dual at the exact-record atom bounds the nonnegative multipliers of any nonnegative dual value by
$$
 \alpha D+\chi[T-(1-\lambda)^2]\le\ln2 .
$$
Thus there is a maximizing pair. At $D=0$ only $m=1$ works; at $T=(1-\lambda)^2$ and $\lambda>0$ the same holds because $\beta<1$. If $\lambda=0$, edit distortion is identically one, and the feasible edit constraint can be dropped.

These formulas are computable to arbitrary accuracy for computable parameters in the indicated strict regimes, with threshold equalities handled as the stated cases. For example, grid each closed menu interval including its endpoints, and grid the bounded multiplier rectangle. The inner functions are uniformly continuous: $|\Phi(x)-\Phi(y)|\le h(|x-y|/2)$ by the binary entropy increment bound (concavity and symmetry), $d_j$ is $1/2$-Lipschitz within a mode, and $e_j$ is at most $2$-Lipschitz there. For the last assertion use the infimum over fixed clipped predictions of expectations of a loss in $[0,4]$ under two priors of TV $|x-y|/2$, with a fixed observation channel. A multiplier mesh of size $s$ changes each affine value by at most $s(1+D+4+T)$. These moduli give two-sided enclosures, not a reliance on floating-point optimization. Boundary cases are supplied promises, not an algorithm for equality of computable reals. For example at $T=(1-\lambda)^2$, $D=1/2$ the full-menu value jumps from zero at $\lambda=0$ to $\ln2$ for every $\lambda>0$. The constructions below are existential given optimal atoms. With strict headroom, inner rational tolerances and a positive exact-record reserve permit searching for integer tables satisfying strict inequalities without deciding real equality.

<a id="fw4"></a>

### FW4. The coupled converse, including failed certificates

Define the two-bank entropy rate and the residual rate
$$
 r_{\rm pair}(p,q)=2\ln2-h(p)-h(q),\qquad
 s=r-r_{\rm pair}(p,q)-\mathsf R_{\ell H}(D,T;\lambda).
$$
For $0<\gamma<\delta_*$, all sufficiently small $\xi\ge0$ depending on $\gamma$, $0\le\tau\le\delta_*-\gamma$, **every** length $n$ and **every** joint architecture satisfying FW1–FW2, put $k_0=\min(n,\max(1,k))$. Then
$$
 \boxed{\qquad
 s\ \ge\ \frac{\mathscr L}{2n}
       +h'(p)(p-D_0)+h'(q)(q-D_n)
 \ \ge\ c_\gamma\frac{\ln(e k_0)}{k_0}.
 \qquad} \tag{FW4}
$$
Here $\mathscr L$ is exactly the four KL costs of AR1K at $(p,q)$ on the bank residuals. **Exposure convention for FW4–FW4b:** in a marked implementation use $R^+,W^+$ above in all bank and entropy formulas, including $H(M|S,R^+)$, and use the corresponding Bayes errors $D_0^+,D_n^+$ and costs $\mathscr L^+$. We suppress the superscripts in the proof. The same deployed reader is simulable with unchanged cost. Since $D_j^+\le D_j$, using the original errors with $\mathscr L^+$ weakens the final lower bound. Do not mix original and exposed contexts in an identity or change the actual calibration posterior. The scalar entropy bound (the first inequality) holds whenever $0<p,q<1/2$ without a noncritical-band requirement. The last bound uses unrestricted overlapping trees; it is not derived by treating the survivor as a product. Below we give an explicit finite construction matching its order.

There is a quantitative version for devices which miss their specification. Write $\bar D,\bar T$ for their actual paid calibration loss and squared edit error (use the worse request), and $P_{\rm bad}$ for the probability of a pre-panel case whose behavior is not a sound mode of FW2, including violation of the specified test. A random choice of modes visible to the reader can be split into cases using independent coins. More generally count a record as bad if its conditional policy is not a mixture of those modes with the stated actions. Edits are required to respect the response bound and information restriction; a violating edit is already a failure of the protected architecture. At any dual maximizer in FW3a,

<a id="fw4a"></a>

$$
\begin{aligned}
 r-r_{\rm pair}-\mathsf R_{\ell H}
 &+\alpha(\bar D-D)+\chi(\bar T-T)\\
 &+(\mathsf R_{\ell H}+\alpha D+\chi T)P_{\rm bad}\\
 &\ \ge\ \frac{\mathscr L}{2n}
     +h'(p)(p-D_0)+h'(q)(q-D_n).
\end{aligned} \tag{FW4a}
$$
Without attainment use any dual pair and its lower value in place of $\mathsf R_{\ell H}$. If the $H<d\le\ell$ rule is run literally with Bayes predictions, every bad case here is a **strictly premature stop** at $m<t$. The bound counts probability, not the number of off-path histories. The parameters $\delta=\Phi(\beta)$, $\lambda=\min(1,\rho_{\rm edit}\sigma)$ and the two read caps all enter the same inequality.

**Proof.** Keep the full joint label; there is no decoupling assumption. For each $i$ and side, the calibration pre-panel record $V_i$ is a randomized function of $(S,M,R)$ and the public question, with any reader randomness independent conditional on the declared inputs. In particular the complete banks can be given to a *converse* without giving their contents to the stopping rule. By the independence of the calibration signs and conditional subadditivity,

<a id="fw4b"></a>

$$
\begin{aligned}
 H(M|S,R)
 &\ge I(Z^n;M|S,R)\\
 &\ge\sum_i I(Z_i;M,S,R)
 \ \ge\ \sum_i I(Z_i;V_i)
 \ = n E\Phi(m).
\end{aligned} \tag{FW4b}
$$
Here $V_i$ includes the independently randomized side and the equality averages over the uniform index; $H(Z_i)=\ln2$. This is precisely the posterior cost in FW3. On each good case $\Phi(m)+\alpha d_j+\chi e_j\ge\mathsf R_{\ell H}+\alpha D+\chi T$. Actual protected policies cannot have smaller optimal losses for the specified mode. Use the same request, say $+1$, to lower-bound the worst edit loss on average. On other cases the uncentered terms are nonnegative; the last loss is even at least $(1-\lambda)^2$. Thus the bad-mass coefficient in FW4a can also be reduced by $\chi(1-\lambda)^2$. Integration gives the required lower bound on $H(M|S,R)/n$, with the bad mass subtracted.

On the primary side,
$$
 H(S|W)=2n\ln2-H(M|R)+H(M|S,R)\ge 2n\ln2-nr+H(M|S,R).
$$
The two marginal cross entropies about the zero-read predictions sum to $2n[h(p)+h'(p)(D_0-p)]$ and the conditional ones about the full predictions sum to $2n[h(q)+h'(q)(D_n-q)]$. By two entropy chain rules,
$$
 \frac{\mathscr L}{2n}=h(p)+h(q)+h'(p)(D_0-p)+h'(q)(D_n-q)-H(S|W)/n.
$$
Substitution proves FW4a and the first bound in FW4. This is why charging the edit and charging the tree by two separate cardinality estimates and then taking their maximum would lose information. Lastly AR1K applies to this **same** background and decoder at the moving reference $(p,q)$, because $D_{\rm dec}\le e_*-\gamma$. Extra independent reader coins can be included for that lemma without changing the KL. This proves the second inequality. $\square$

<a id="fw4r"></a>

**FW4r (failures at boundary parameters).** Without dual attainment we also have
$$
 r-r_{\rm pair}-\mathsf R_{\ell H}(\bar D,\bar T;\lambda)
    +(\ln 2)P_{\rm bad}
 \ \ge\ \mathscr L/(2n)+h'(p)(p-D_0)+h'(q)(q-D_n).
 \tag{FW4r}
$$
Indeed replace each bad record **in the relaxation only** by $(1,0)$, whose losses are no greater than the actual ones and whose extra information charge is at most $\ln 2$. On good records use their modes, whose minimal errors are simultaneous lower bounds. FW4b and the same chain rule apply. In particular when both targets hold, $(\ln 2)P_{\rm bad}\ge -s+c_\gamma\ln(e k_0)/k_0$ including at nonattained dual endpoints. The coefficient need not be sharp; see FW8.

A direct consequence at fixed $r=\ln2+u$ is

<a id="fw4c"></a>

$$
 u+h(a+\xi)-h(a)+h(b+\min(\xi,\tau))-h(b)
 \ \ge\ \mathsf R_{\ell H}+c_\gamma\frac{\ln(e k_0)}{k_0}.
 \tag{FW4c}
$$
In particular $u+\Lambda\xi$ bounds the left side from above. At $u=0,\tau=0$ its leading allowance is $h'(a)\xi$, not $\Lambda\xi$. The finite-length charge is at least $c_\gamma\ln(e n)/n$ since $\ln(e x)/x$ decreases for $x\ge1$. This order bound does not claim the sharp AR2 coefficient for the larger experiment.

<a id="fw5"></a>

### FW5. Finite construction I: two banks at independently chosen endpoints

For all $(p,q)$ in a fixed small closed neighborhood of $(a,b)$ and all sufficiently large $k_0\le n$, there is a deterministic archive of the two banks at rate
$$
 r_{\rm pair}(p,q)+O(\ln(e k_0)/k_0)
$$
or less, with $D_0\le p$, and error $\le q$ at depth $k_0$. The constants are uniform there. We give a self-contained construction that does not need equality in any leading-constant conjecture.

Use a block of length $l$. Choose $q'=q-2/l,\ p'=p-3/l$ and $c=\lfloor l(p'-q')/(1-2q')\rfloor$. A center is a binary word of weight $c$. A satellite flips exactly $\lfloor cq'\rfloor$ ones to zero and $\lfloor(l-c)q'\rfloor$ zeros to one. Its distance is at most $lq$ and its common weight is at most $lp$: before flip-count rounding the weight is $lq'+c(1-2q')\le lp'$, and rounding changes it by at most one. Write $V$ for the number of satellites of one center and $U$ for the number of words of that common weight. The type bound in M4 gives
$$
 \ln V=l h(q)+O(\ln l),\qquad
 \ln U=l h(p)+O(\ln l)
$$
uniformly: both center counts grow linearly, and all interior parameters shift by $O(1/l)$ with entropy derivatives bounded. By permutation symmetry any word of the satellite type belongs to a uniform random center's list with probability $V/U$.

Draw $N=\lfloor U/(4V)\rfloor$ centers independently, positive and exponentially many for large $l$ since $h(p)>h(q)$. For each sampled center, look at all its $V^2$ ordered satellite pairs. Conditional on this center, for either member the probability of a second center index containing it is at most $(N-1)V/U$. Thus the expected total number of pairs for which **both** members have unique center index is at least $NV^2/2$. Such pairs cannot be counted twice. Freeze a list with at least this many and denote its good set by $\mathcal G$. On this set the zero-read predictors are zero; from either word **alone** we can find the common center and predict the other within distance $lq$.

Each uniform translation by XOR of a pair of $l$-words hits a given input from $\mathcal G$ with probability $|\mathcal G|/4^l$. Take $\lceil(1+l\ln4)4^l/|\mathcal G|\rceil$ independent translations. Expected uncovered count is at most $e^{-1}$, so some list covers every input. Store the first covering index, undo the known translation on the survivor, apply the rule on $\mathcal G$, and restore the target translation. The log count is at most $l r_{\rm pair}+O(\ln l)$. Both decoder guarantees hold as within-word fractions. This is a finite coding algorithm: lists can be selected by lexicographic search and cardinality tests; no efficient search claim is made.

Partition the banks into $\lceil n/k_0\rceil$ corresponding blocks of lengths differing by at most one. They are at most $k_0$ and at least $\lfloor k_0/2\rfloor$. Store the tuple of indices. Probe only the target block. Summing log counts proves FW5. In particular the unrestricted full-read two-bank asymptotic rate at these endpoints alone really is $r_{\rm pair}$ by the entropy calculation in FW4, not merely its tangent-plane lower bound.

<a id="fw6"></a>

### FW6. Finite construction II: posterior control at every label

An ordinary rate-distortion cover is **not** enough for a stopping theorem. A fitted center can be accurate on average while a rare label has the wrong actual posterior, invalidating the certificate. The following balancing lemma prevents that failure.

**Balanced shells.** For length $l$ and integer $j$ with $j/l$ in a fixed closed subinterval of $(0,1)$, all large $l$ admit a deterministic partition of the uniform sign cube into at most
$$
 \left\lceil l^8 2^l/\binom lj\right\rceil
$$
labeled cells with centers. Every member is at Hamming distance $j$ from its cell center. For every cell and every coordinate the conditional mismatch probability differs from $j/l$ by at most $10/l^2$.

**Proof.** We use the elementary concentration inequality for a sum of independent indicators of mean $a$:
$$
 P(|N-a|\ge ua)\le 2e^{-a u^2/3}\qquad (0<u<1,\ a>0).
$$
Indeed $E e^{sN}\le\exp(a(e^s-1))$ by $1+x\le e^x$; testing at $s=\ln(1\pm u)$ gives exponents $-a[(1\pm u)\ln(1\pm u)\mp u]$. For the lower tail integrate $-\ln(1-u)\ge u$; for the upper integrate $\ln(1+u)\ge u-u^2/2$ to get the bound.

Let $V=\binom lj$, $N$ the stated number of independent uniformly sampled centers and $a=NV/2^l\in[l^8,l^8+1]$. Each word has incidence count in $[(1-u)a,(1+u)a]$ with $u=l^{-2}$ simultaneously for all words on some list: union bound $2^{l+1}\exp(-l^4/3)<1$ for large $l$. Fix it, and independently for each word choose one incident center index uniformly. The expected size of each cell lies between $V/((1+u)a)$ and $V/((1-u)a)$; the bounds for the expected mismatch count at each coordinate are these endpoints times $j/l$, since $\binom{l-1}{j-1}=Vj/l$. These expectations are exponentially large by the type bound. The same inequality and a union bound over at most $N(l+1)$ counts give simultaneous relative error at most $u$ with positive probability. Their ratios differ from $j/l$ by at most $((1+u)/(1-u))^2-1\le10u$ for large $l$. Fix such an assignment. It is now deterministic and all cells are nonempty. $\square$

**Calibration code.** For fixed feasible parameters of FW3, for all large $n$ there is a deterministic code of rate at most $\mathsf R_{\ell H}+O(\ln(e n)/n)$ with the two actual loss inequalities satisfied, sound at **every** reached record. The constant may depend on the fixed parameters. In particular there are only three menu types as $(d,\ell,H)$ vary with fixed $(\beta,t)$.

Take an optimizing mixture of at most three atoms. On a block assigned to a stop or read mode of prescribed bias $m<1$, choose shell distance $j$ with $1-2j/l$ within $O(1/l)$ of $m$ on the permitted side of the boundary $t$. If $m=t$ move the intended bias at least $2/l$ into the selected side before rounding, for instance round the bias $t\pm4/l$ to the nearest attainable grid value. Near $m=0$ use $\lfloor l/2\rfloor$; the absolute posterior bias then still tends to zero. Each nontrivial fixed atom has $j/l$ bounded away from zero and one for all large $l$. The balancing lemma puts **all actual absolute biases** within $O(1/l)$ of $m$ in the required menu interval, since the posterior signed mean relative to the center is one minus twice the mismatch fraction. At $m=1$ transmit the block exactly. Permuting input signs between $0,1$ and $\pm1$ is fixed in advance.

For a nontrivial block the rate cost in nats is at most
$$
 l\ln2-l h(j/l)+O(\ln l)=l\Phi(m)+O(\ln l).
$$
Both losses change in total by at most a constant per block by FW3's continuity bound. Multiply label sets across the blocks. The prior is independent between them, so conditioning on the other labels cannot change the current posterior. In the final construction use these labels together with the **independent** bank code of FW5, whose first transcript is computed without calibration data. Thus the stopping rule still sees exactly the balanced-cell posterior, not a product approximation to a mixed archive.

For strict interior tolerances reserve $\lceil\ln(e n)\rceil$ positions for exact transmission and divide the rest according to the mixture weights, rounding each length within a bounded number of positions. A zero weight needs no block. On the nonreserved portion the two total losses are bounded by its length times $D,T$, respectively, plus a fixed constant. Each reserved position costs zero in the first constraint and $(1-\lambda)^2$ in the second. Hence both bounds hold for large $n$ with rate overhead $O(\ln(e n)/n)$. A vacuous edit constraint at $\lambda=0$ needs no reserve for that constraint. At the binding extreme cases in FW3 transmit all positions exactly. The decoder uses the true posterior, the prices of FW2, and ED1 on the clipped estimate, so this is an actual sound implementation, not an approximate classification of ties. The finite partitions in the proof can be found by searching centers and assignments with the integer count tests. No side randomness needs to be stored.

<a id="fw7"></a>

### FW7. The minimum safe-evolution cushion and its inversion

Write $\mathsf R_0(D)$ for the full-panel, full-lookahead rate in FW3 with the edit constraint deleted. Let
$$
 r_0=r_{\rm pair}+\mathsf R_0(D),\quad
 \epsilon_{\rm lab}=r-r_0,\quad
 \boxed{\epsilon_{\min}=\mathsf R_{\ell H}(D,T;\lambda)-\mathsf R_0(D).}
 \tag{FW7}
$$
The reference system protects the bank endpoints, deployed error and calibration paid loss, with unrestricted reads and no new revision request. In particular it does not get to pretend that an old protected task costs nothing. The quantity $\epsilon_{\min}$ depends on the specified experiment, its prices and the demand for an edit, not on an architecture name.

**Law.** Fix the noncritical assumptions of FW4 and feasible fixed calibration parameters. Then $r_0$ is the exact asymptotic baseline infimum. The correction is nonnegative and, for all sufficiently large $n$ and $k_0$ with $k_0\le n$, the minimum label rate $r^*$ under all four requirements satisfies

<a id="fw7a"></a>

$$
 c_\gamma\frac{\ln(e k_0)}{k_0}
 \ \le\ r^*-r_0-\epsilon_{\min}
 \ \le\ C\frac{\ln(e k_0)}{k_0}. \tag{FW7a}
$$
Use an infimum if the implementation class is not closed. This is a finite-length statement, with an asymptotically exact intercept but not a leading coefficient for the tree term. If a total hard allowance $K$ may be divided into two deterministic caps fixed for all tapes and runs, take the minimum over the allocations $k+\ell\le K$, $0\le\ell\le d$. The lower bound applies separately to every allocation; the upper bound applies for sufficiently large $k_0$ in that allocation. With an enlarged upper constant this order comparison extends to bounded $k_0$: exact storage of all three words costs $3\ln2$ and works at every cap. Only $\ell=0$ and, if affordable, $\ell=d$ need comparison, since all strict partial panels have the same menu. There is no assertion here about borrowing contingent on realized outcomes or random cap allocations.

**Proof.** Apply FW4 and FW5–FW6 with the same endpoint pair. The order of the calibration overhead is absorbed since $\ln(e n)/n\le\ln(e k_0)/k_0$. A single label is the pair of the two constructed indices; it is not changed when the budget or request is revealed. For the baseline use $k=n$, $\ell,H\ge d$ and drop the edit constraint. The same converse and construction converge to $r_0$. The full menu can simulate every short sound outcome with no greater paid loss when there is no edit constraint: at $m<t$ it may strictly improve on stopping. Thus $\mathsf R_{\ell H}\ge\mathsf R_0$. $\square$

For a real-valued allowance $r$ read the cardinality cap as $\lfloor e^{nr}\rfloor$, not exact equality. Keep the tolerances and calibration law fixed; no uniformity as a strict tolerance approaches a binding endpoint is implied. Equivalently put $s=\epsilon_{\rm lab}-\epsilon_{\min}$. For $s\downarrow0$ with $n$ freely large, the minimum bank read cap is
$$
 \Theta_\gamma\big(s^{-1}\ln(1/s)\big)
$$
with dependence also on the fixed calibration parameters. Indeed for $x=A\ln(1/s)/s$, $\ln(e x)/x$ divided by $s$ tends to $1/A$; monotonicity gives both implications. For finite length the construction needs $n$ large enough for this cap, and $s\gtrsim\ln(e n)/n$ is necessary. The lower bound holds even when the archive is a joint stochastic code using arbitrary overlaps. At **negative** $s$ increasing read depth alone cannot save the system. If the protected targets are met and the hard $H$-step test is in force with $H<d\le\ell$, FW4a quantifies the forced premature-stop mass or edit miss:
$$
 (\mathsf R_{\ell H}+\alpha D+\chi T) P_{\rm bad}
   +\chi(\bar T-T)_+ \ \ge\ -s+c_\gamma\ln(e k_0)/k_0 .
$$
This uses a dual maximizer and the preconditions of FW4a. If $s>0$ the same bound expresses how too short a read cap can force a failure. If the protected tasks were infeasible already there would be no baseline to evolve; the law is conditional on retaining them. Protection cannot be dropped and silently replaced by a new archive. The structure also distinguishes a failed edit **within** an allowed response interval from failure of equivariance or preservation caused by leaving it.

**When is the intercept positive?** Set $z=1-2D$. For the full panel let $x_t\in(t,1)$ be the unique root
$$
 (x_t-t)\Phi'(x_t)=\Phi(x_t).
$$
The left minus right side starts negative at $t$, has derivative $(x-t)\Phi''(x)>0$ thereafter and tends to infinity. The exact baseline is

<a id="fw7b"></a>

$$
 \mathsf R_0(D)=
 \begin{cases}
 0& z\le t,\\
 (z-t)\Phi(x_t)/(x_t-t)& t<z<x_t,\\
 \Phi(z)& x_t\le z\le1 .
 \end{cases} \tag{FW7b}
$$
Indeed the paid reliability $1-2d_j$ equals $t$ on a read and $m$ on a stop. A read at $m>0$ is dominated for this objective by $m=0$. The lower convex boundary of $(t,0)$ and $(m,\Phi(m))$ for $m\ge t$ is the tangent segment followed by the strictly convex graph: the derivative equation makes the slopes match, and the corresponding line lies below the graph by convexity. Jensen supplies the converse and a two-point mixture attains it. The boundary is strictly increasing above $t$.

For $z\le t$ equality requires $m=0$ almost surely; for $t<z<x_t$ it requires precisely the mixture of read at zero and stop at $x_t$ with stop weight $(z-t)/(x_t-t)$; for $z\ge x_t$ it requires stop at $z$. This follows from strict convexity and the unique contact, with the endpoints understood by continuity. To test $\epsilon_{\min}=0$, simply check whether these bias laws admit the allowed modes, paid bound and edit bound. For $\ell<d$ a bias zero can only stop, so check the **actual** cost in that menu. Necessity follows by improving any short-menu vote to the full menu without raising its rate; sufficiency is substitution. Compactness gives a strictly positive cushion in every other feasible case.

<a id="fw8"></a>

### FW8. An exact, strictly positive, two-constraint example

Choose
$$
 \beta=3/5,\quad t=2/5,\quad \lambda=1/4,\quad D=1/5,\quad T=57/80,
 \quad d\ge2 .
$$
One implementation is $H_{\rm prot}=(1,0)$, $A=(1,1)$, $\rho_{\rm edit}=1/4$: exact protection forces $u_1=0$ and $\sigma=1$. The primary task uses any FW4 noncritical parameters; the panel has zero single-column information and $\delta=\Phi(3/5)$ independent of $d$. For every $\ell,H\ge d$,
$$
 \mathsf R_{\ell H}=\tfrac12\Phi(4/5),\qquad
 \epsilon_{\min}=\tfrac12\Phi(4/5)-\tfrac15\operatorname{atanh}(x_{2/5})>0 .
$$
For either shallow or unavailable panels the required calibration rate is instead $\Phi(7/10)$, strictly larger. These are nats per pair, not bits.

**Proof.** On a read the smaller absolute posterior mean is at least $(\beta-t)/(1-\beta t)=5/19>1/4$. Thus both leaf estimates clip and $e_1=17/16-\beta/2$. At a full-menu stop $m\ge t$, $e_0=17/16-m/2$. All reads may be moved to $m=0$ and all stops to their mean by convexity of $\Phi$. For stop fraction $v$ and common stop bias $m$, the requirements are
$$
 v(m-2/5)\ge1/5,\qquad v(m-3/5)\ge1/10.
$$
Consequently $m\ge7/10$ and the objective is $\Phi(m)$ times the larger of $(1/5)/(m-2/5)$ and $(1/10)/(m-3/5)$. Below $4/5$ the second is active and the product decreases; above it the first is active and the product increases. Indeed $(m-t')\Phi'(m)-\Phi(m)$ is increasing above $t'$, negative at $4/5$ for $t'=3/5$ and positive there for $t'=2/5$. The signs follow by using $\Phi(4/5)=(9\ln9-10\ln5)/10$, $\Phi'(4/5)=\ln3$ (equivalently $3^{14}<5^{10}<3^{16}$). The optimum $m=4/5,v=1/2$ binds **both** constraints. The baseline contact lies strictly between $3/5$ and $4/5$: at $3/5$ the derivative expression for $t'=2/5$ is negative since $5^5<2^{12}$, and the upper endpoint was just proved. Hence the full-menu optimum is not the baseline optimum.

If no reading is allowed, including the short-test sound regime, $\psi(m)$ as a function of $\Phi(m)$ is decreasing and convex. Its slope is $-2\min(m,\lambda)/\operatorname{atanh}m$, increasing because $\operatorname{atanh}m/m$ increases (integrate $1/(1-m^2)$); take one-sided limits at the endpoints. Therefore Jensen forces $\int\Phi\ge\Phi(7/10)$ from the edit constraint; that single bias suffices for the paid constraint and is a sound stop. Strict comparison with $\Phi(4/5)/2$ follows, for example, from
$0.270<\Phi(7/10)<0.271$ and $0.184<\Phi(4/5)/2<0.185$ by the log series below. $\square$

Here the split rate can be smaller than the no-read rate even when $d$ is arbitrarily large. Conversely an allowed calibration rate strictly between these two rates, with a sufficiently small bank overhead, forces **both** $\ell\ge d$ and $H\ge d$ for this protocol. This is a lookahead blowup at fixed total correlation, not a claim that full knowledge of the parity model is intrinsically expensive to reason about.

A complementary sharp probability test isolates premature stopping. Take $\ell\ge d$, $H<d$, allow $D=1/2,T=1$ and insist on the literal truncated rule. Then $P_{\rm early}=P(m<t)$. The entropy argument gives
$$
 P_{\rm early}\ge\left[1-\frac{r-r_{\rm pair}-\mathscr L/(2n)}{\Phi(t)}\right]_+
$$
whenever the endpoints hold, since the other records cost at least $\Phi(t)$. Mixtures at biases zero and just above $t$ attain the linear boundary asymptotically with bank overhead tending to zero, by FW5–FW6 (the zero-bias block is left unencoded). On every such zero-bias record the missed paid gain is $t/2$. On arbitrary early records the missed gain is $(t-m)/2$; there is no uniform positive gain per early event near the tie.

There is also an explicit dual certificate for this contact. With $u=4/5$ choose
$$
 \alpha=10\Phi(u)-2\Phi'(u),\qquad
 \chi=4\Phi'(u)-10\Phi(u).
$$
Both are positive by the derivative signs. On the stop interval the derivative of the dual integrand is $\Phi'(m)-(\alpha+\chi)/2$, zero at $u$ and increasing. On the read interval only $\Phi(m)$ varies. The two minima at $(u,0)$ and $(0,1)$ both equal $\Phi(u)/2$. No discretization is needed for optimality.

For scale, outward rational enclosures (nats per position, displayed lower endpoints with interval width $10^{-13}$) are
$$
 \begin{array}{c|c}
 \mathsf R_0 &0.1801071775388\\
 \mathsf R_{d,d}&0.1840321035842\\
 \epsilon_{\min}\text{ with full lookahead}&0.0039249260453\\
 \text{short-test calibration rate}&0.2704380927539
 \end{array}
$$
Use $x=2^k z$, $1\le z<2$, and $r=(z-1)/(z+1)$; $\ln z=2\sum_{j=0}^{N-1}r^{2j+1}/(2j+1)$ plus a remainder in $[0,2r^{2N+1}/((2N+1)(1-r^2))]$ by integration of a geometric series. Apply also at $z=2$ for $\ln2$. The certificate bisects the unique tangent root, enclosing every evaluation with this rule. The logarithms in these intervals are illustrations of the analytic contact, not a numerical minimization.

<a id="fw9"></a>

### FW9. No second source: a positive threshold on the very bit being read

The preceding rate theorem charges missing calibration information. A different obstruction persists with **no** independent calibration source or panel. Take exactly AR1 at $2^n$ labels. A single stopped transcript must give the Bayes prediction of the erased sign $S_i$ and, via the ED3a protected table on that transcript, a reachable **mean signed** request ball of radius $y\ge0$. Freeze the prediction branch. Require paid error $D_\pi+c E N\le d_{\rm tar}=b+\tau$, where $D_\pi$ is the Bayes terminal error, $c\ge0$ and $N$ the number of survivor reads. Put $L=\rho_{\rm edit}\sigma>0$, $g_n\le\xi$ and
$$
 d_*=\min\{d_{\rm tar},(1-y/L)/2\},\qquad
 p=a+\xi,\quad q=\min(b+\xi,d_*),\qquad
 s=h(p)+h(q)-\ln2.
$$
For $L=0$ only $y=0$ is possible; then omit the second entry of $d_*$. A negative $d_*$ is impossible. Suppose $d_*\le e_*-\gamma$ for fixed $\gamma>0$, $\xi\ge0$, and $(p,q)$ sufficiently near $(a,b)$ as in AR1K and FW5. The endpoint threshold for zero price, as an infimum over growing lengths and budgets, is
$$
 \boxed{\qquad \xi_*=[h^{-1}(\ln2-h(d_*))-a]_+ .\qquad} \tag{FW9}
$$
Here if $d_*<b$ assume also that the threshold point lies in the stated neighborhood; $h^{-1}$ is on $[0,1/2]$. In particular $\xi_*>0$ for an edit demanding $1-2b<y/L<1$ sufficiently close to $1-2b$. This is an *error-slack* threshold at fixed storage, not a label-rate increment.

As $s\downarrow0$ from above, writing $k_s=s^{-1}\ln(1/s)$, we have, for sufficiently large available $n$:
* both minimum worst depth and minimum expected length at zero price are $\Theta_\gamma(k_s)$;
* the largest admissible per-read price has order
$$
 \Theta_\gamma\big((d_{\rm tar}-q+s)/k_s\big);
$$
* at depth $K$, any feasible finite implementation needs $s\gtrsim_\gamma\ln(eK')/K'$ with $K'=\min(n,\max(1,K))$, and in particular $s\gtrsim_\gamma\ln(e n)/n$.

The constants are uniform on sufficiently small reference neighborhoods. In the threshold limit with the request fixed, $s\asymp \xi-\xi_*$ on the right: the derivative in $p$ stays positive and finite, and the $q$ term is nondecreasing and Lipschitz there.

**Proof.** By ED3a the extra constraint is exactly $D_\pi\le(1-y/L)/2$. Consequently $D_n\le q$. The four-KL identity gives

<a id="fw9a"></a>

$$
 s\ge\mathscr L/(2n)+h'(p)(p-D_0)+h'(q)(q-D_n).
 \tag{FW9a}
$$
It rules out $s<0$ and AR1K gives the finite-depth assertion, excluding $s=0$. Monotonicity yields precisely the infimum in (FW9) once right-hand feasibility is proved. The same identity gives $D_\pi\ge D_n\ge q-s/h'(q)$.

Take $l=\lfloor a_\gamma k_s\rfloor$ for a sufficiently small positive $a_\gamma$. If the decoder truncated at $l$ with optimal answers had error $\le e_*-\gamma/2$, AR1K would require $s\ge c_{\gamma/2}\ln(e l)/l$, impossible for small $s$. Shrink the reference neighborhood for $\gamma/2$ here and throughout. So the improvement after $l$ is at least $\gamma/2$. Truncating changes nothing on already stopped histories and can lose at most $1/2$ in conditional error on a continuing history. Hence
$$
 P(N>l)\ge\gamma,\quad EN\ge\gamma l,\quad
 c\,EN\le d_{\rm tar}-q+s/h'(q).
$$
The number of reads is therefore large on a positive mass of actual paths, not just on a worst branch.

For the reverse bounds choose $q'=q-\kappa s$ for a small fixed $\kappa>0$. By bounded entropy derivative $h(p)+h(q')-\ln2\ge s/2$ for sufficiently small $s$. Take $K=\lceil C_\gamma k_s\rceil$ and $n\ge K$. FW5 with $p,q'$ fits in exactly the allowed label cap (its overhead is at most $s/2$ for large enough $C_\gamma$). The decoder can use Bayes actions on the block transcript, which only improves error, and the ED3a edit on that same transcript. It meets both endpoint and response targets. Every price up to $(d_{\rm tar}-q+\kappa s)/K$ is feasible. This proves all assertions, including $d_{\rm tar}=q$ where the price scale is smaller by a factor of order $s$ than for fixed positive headroom. $\square$

In the special case $\tau\ge0$ and $y=0$, $s=h(a+\xi)+h(b+\min(\xi,\tau))-\ln2$. At small $\xi$ this equals $A\xi+B\min(\xi,\tau)+O(\xi^2)$ with AR's slopes. The AR1 noncritical order follows. For $d_{\rm tar}>e_*$ a **response demand alone** can put the same service back in the noncritical regime.

<a id="fw10"></a>

### FW10. A correlation and lookahead obstruction on the same transcript

Return to any finite binary target $T$, free context $W_0$, correlated ports and a fixed strategy of hard depth $K$ without repeated ports. Include all independent reader coins in the context. Let $D_l^\pi$ be the error using the optimal reply on the transcript cut at $l$, and put $\Delta=D_l^\pi-D_K^\pi$, $p_l=P(N>l)$. Define
$$
 \delta_0=E D(P_{Y|T,W_0}\Vert\prod_i W_i^T),\qquad
 W_i^t=P(Y_i\in\cdot|T=t,W_0),\quad
 b_i=\ln\sum_z\max_{t} W_i^t(z),
$$
using only supported target states at that context. Thus $0\le b_i\le\ln2$; a two-sided row diameter $B$ also gives $b_i\le B$ by comparison with any one row. If $p_l>0$,
$$
 \boxed{\quad
 p_l\,\Phi(2\Delta/p_l)
 \ \le\ I_{\rm tail}
 \ \le\ \delta_0+ E\sum_{r=l+1}^{N} b_{i_r},
 \qquad
 \mathfrak r_K-\mathfrak r_l=2L\Delta .
 \quad} \tag{FW10}
$$
Here $I_{\rm tail}$ is conditional mutual information of the remaining transcript given the prefix and context, and the last equality uses ED3a. All terms associated to improvements are zero for $p_l=0$. In particular if $b_i\le B_0$ then the exposure term is at most $p_l(K-l)B_0$ for $0\le l\le K$.

**Proof.** At a continuing history with current bias $m$ and risk improvement $u$ from the tail, concavity of binary entropy or DR3 gives information at least $\Phi(m+2u)-\Phi(m)\ge\Phi(2u)$ by increasing derivative. Average over continuing histories and apply Jensen. The decision to take the next read is measurable at the prefix. For the upper bound, at each read use the normalized row envelope $Q_i(z)=e^{-b_i}\max_t W_i^t(z)$ as an output predictor. The conditional information cannot exceed the expected conditional KL to this predictor: the difference is the output mixture's KL to it. For the actual conditional input row $P_i^t$ at this history,
$$
 D(P_i^t\Vert Q_i)\le D(P_i^t\Vert W_i^t)+b_i .
$$
The summed expected first terms are at most $\delta_0$ by the chain rule applied to the full transcript under the actual and the conditionally product experiments; conditioning on $T,W_0$ makes each unused reference row unchanged, and earlier costs are nonnegative. This proves the bound. At a fair root with FW1, full completion and $l=0$ we have $p_l=1$, $2\Delta=\beta$, all $b_i=0$ and both inequalities are equalities. To get a nontrivial continuation mass, first read a fair gate independent of the target. On $+$ let the next pair have law FW1, on $-$ two independent uniform signs; only read them on $+$. At $l=1$, $p_l=1/2$, $\Delta=\beta/4$, all exposures vanish and $I_{\rm tail}=\delta_0=\Phi(\beta)/2$. Both bounds are again equalities: the correlation charge cannot be multiplied by $p_l$. $\square$

For the actual bank in FW9 take $W_0$ to contain archive, tape, side and position. Then $\delta_0\le\mathscr L/2+\ln2\le ns+\ln2$. Indeed conditioning the survivor $V$ on the erased bit increases its total correlation by $I(V;T|W_0)-\sum_i I(V_i;T|W_0)\le\ln2$. Before this conditioning, total correlation is at most KL to any product law by adding the marginal divergences. XOR by the known predictions is harmless, and averaging the two sides uses half the sum of marginal costs. This is a bound for the whole bank, not a free constant per visited leaf.

For example in FW9 take $l$ as in its proof. Any prospective certificate asserting the service can finish by $l$ on mass $1-p_l$ must permit $p_l\ge\gamma$ and
$$
 p_l\,\Phi(\gamma/p_l)\le\delta_0+p_l(K-l)B_0 .
$$
This constrains *actual continuation depth*. It does not confuse depth with how many levels a mathematical proof of optimal stopping must expand. On a panel whose strict subpanels are blind, FW2 and BK8 give the distinct lookahead obstruction. That distinction is essential: a supplied joint witness can decide to continue without expanding the future tree numerically.

---

<a id="faces"></a>

## Theorem II-C. A positivity test and the local price of revising an optimal experiment

How does an old optimal archive begin to lose feasibility as a protected revision becomes harder? A zero threshold, a positive threshold and the rate of departure from zero are three different questions. They can be distinguished by tests on the same posterior menu, before any particular bank construction. In this chapter the costs are per symbol.

<a id="ge5"></a>

### GE5. The old optimal face, and an exact positive-cushion criterion

Use a nonempty compact metric menu $\Omega$ of local strategies, with continuous posterior $x(\omega)$ and cost $C(\omega)=D(x(\omega)\Vert\pi)$ as in GE2. The prior is strictly positive. Include an independent set of posterior-mean equations in the old specifications. In general these specifications on a probability mixture $\mu$ are
$$
 E_\mu h=0,\qquad E_\mu d\le0 ,
$$
for finite vectors of continuous functions. They include protected tasks and any conditions on the proportions of actions, centered at their targets. Assume feasibility. Each menu entry includes the actual permitted experiments, prices, reports, stopping and protection. It carries a further continuous **achievable** benefit $b_\rho(\omega)$ for revision at radius $\rho$. Choose its maximum over admissible responses when that is the specification, or include the responses in the menu. The old service can ignore this benefit. Requiring one editor for all questions must already be encoded; an arbitrary unmodeled cross-label coupling would invalidate this formulation. For example ED1's realizable response disk with pointwise protection gives $b_\rho=h_\lambda(m)$ for a sign posterior of magnitude $m$, $\lambda=\min(1,\rho\sigma)$, and a posterior experiment gives its conditional expectation.

Let $\mathcal P$ be the old feasible mixtures, $R_0$ their minimum mean $C$, and define
$$
 \Psi(\rho)=\max_{\mu\in\mathcal P:E_\mu C=R_0}E_\mu b_\rho,\qquad
 H_\rho(v)=\max_{\mu\in\mathcal P}\{v E_\mu b_\rho-(E_\mu C-R_0)\}.
$$
For a benefit threshold $B$ the least increment and the zero-increment test are
$$
 \boxed{\begin{aligned}
 E_{\min}(\rho,B)
 &=\min_{\mu\in\mathcal P:E_\mu b_\rho\ge B} E_\mu C-R_0
   =\sup_{v\ge0}\{vB-H_\rho(v)\},\\
 E_{\min}(\rho,B)=0 &\quad\Longleftrightarrow\quad B\le\Psi(\rho),\\
 \Psi(\rho)&=\lim_{v\downarrow0} H_\rho(v)/v .
 \end{aligned}}\tag{GE5}
$$
The minimum over an empty set is infinite. If $b_\rho$ increases with $\rho$, the zero-price set is an upper interval; joint continuity makes it relatively closed. When GE2–GE4 give the coding match for both frontiers, GE5 is an **operational** label-rate statement. In particular this holds with a private kernel and full-support optimizing mixtures. If not, GE5 concerns the variational relaxation; a cardinality restriction can be stronger. Adding independent primary banks in GE2's joint setting changes both unrestricted intercepts by the same $r_{\rm pair}$, leaving the difference unchanged. At finite reads the four-KL lower cost is still additional.

**Proof.** Work with the compact convex hull of $(h,d,C,b_\rho)$ using M2. Intersect with the old specifications and project to benefit and excess rate. This compact convex set proves attainment, a finite support bound of $\dim h+\dim d+3$, and the zero criterion. Extend it towards lower benefit and higher rate. For any point $(B,r)$ below the lower boundary at $B$ separate strictly, with nonnegative benefit price and nonnegative rate coefficient by the two free directions. When $B$ is feasible the rate coefficient must be positive, so normalization gives $r<vB-H_\rho(v)$. Let $r$ increase to the boundary; weak duality follows by testing feasible pairs. For infeasible $B$, $v(B-\max_{\mathcal P}E b_\rho)\to\infty$ is a lower bound. A maximizing old optimum gives $H_\rho(v)\ge v\Psi(\rho)$. Maximizers at $v\downarrow0$ have excess cost $O(v)$ since the benefits are bounded. Their limit moment vectors belong to the old optimal set and their benefits bound $H_\rho(v)/v$ from above. This proves the last identity. Uniform continuity in $\rho$ locally on a compact interval gives continuity of $\Psi$ when claimed. $\square$

<a id="ge6"></a>

### GE6. A linear versus quadratic law, and its geometric coefficient

Here is a regular-contact theorem for GE5. The hypotheses are local and verifiable from a dual price and a finite list of actions. The benefit need not be measured in nats. For notation write $a=(h,d_{\rm act})$ for all equalities and a chosen set of active old inequalities, and $\nu$ for corresponding prices, unrestricted on $h$ and **strictly positive** on $d_{\rm act}$. Assume:

1. $\ell=C-R_0+\nu\cdot a\ge0$ on $\Omega$, with precisely $k$ zeros $\omega_i$. Positive weights $w_i$ with $\sum w_i=1,\sum w_i a_i=0$, $a_i=a(\omega_i)$, meet all other inequalities strictly. The columns $(1,a_i)$ are independent.
2. Use separate relatively open charts about the zeros with coordinates $y\in\mathbb R^{d_i}$ centered at zero, containing an open ball there. A singleton chart ($d_i=0$) is permitted. The functions $C,a$ are twice continuously differentiable there and $H_i=\nabla^2\ell_i(0)$ is positive definite on each nonzero chart. The benefit is continuously differentiable there. Subscripts on functions indicate their chart.
3. For infinitesimal weight changes $p_i$ and displacements $u_i$, assume the linear map
$$
 \mathsf A(p,u)=
 \left(\sum_i p_i,\ \sum_i[p_i a_i+w_i Da_i(0)u_i]\right)
$$
is onto. Write $\mathcal T=\ker\mathsf A$,
$$
 Q(p,u)=\sum_i w_i u_i^\top H_i u_i,\qquad
 g_\rho(p,u)=\sum_i[p_i b_{\rho,i}(0)+w_i Db_{\rho,i}(0)u_i],
 \qquad
 \mathcal C_\rho=\max_{h'\in\mathcal T:Q(h')\le1}g_\rho(h')^2 .
$$
In these formulas $Da_i$ differentiates the chart function, not just its value at the contact. The quadratic form is positive definite on $\mathcal T$: if all displacements vanish, independence forces all $p_i=0$. Thus the maximum is finite, computable from a restricted positive matrix. The only old optimum is the stated law by nonnegativity of $\ell$, positive prices and independence. In particular $\Psi(\rho)=\sum w_i b_{\rho,i}(0)$.

If $\mathcal C_\rho>0$, then as $t\downarrow0$,
$$
 \boxed{\quad E_{\min}(\rho,\Psi(\rho)+t)
      =\frac{t^2}{2\mathcal C_\rho}+o(t^2).\quad} \tag{GE6}
$$
This result also holds along $\rho\to\rho_0$ with denominator $\mathcal C_{\rho_0}>0$, if the benefits are jointly continuous on the compact menu near $\rho_0$ and the chart derivatives jointly continuous near the contacts. The old constraints and contacts are fixed. Thus a deficit of order $|\rho-\rho_0|^j$ in achievable benefit can have a price of order $|\rho-\rho_0|^{2j}$.

**Upper bound.** Take $h'\in\mathcal T$ with $Q=1$ and positive $g=\sqrt{\mathcal C_\rho}$ (at the limiting radius if it moves). Move the contact weights and points by $\epsilon h'$ and correct by $O(\epsilon^2)$ to keep mass and mean $a$ exact. Explicitly write $F$ for the deviations of mass and these means as a function of weight and coordinate changes, $F(0)=0$, and take a right inverse $L$ of $\mathsf A$. Solve for a vector $z$ by iteration of
$$
 z\ \longmapsto\ z-F(\epsilon h'+Lz).
$$
The derivative in $z$ has norm below $1/2$ on a small ball by continuity; the image of zero is $O(\epsilon^2)$ by the tangent equation. The ball of twice this latter bound is invariant, and successive differences shrink geometrically, giving the solution. Weights remain positive and the other inequalities remain strict. Since $D\ell_i(0)=0$, the excess cost is $\epsilon^2/2+o(\epsilon^2)$ and the benefit increase is $\epsilon g+o(\epsilon)$. Taking $\epsilon=(1+\eta)t/g$ and then $\eta\downarrow0$ proves the upper bound also in the moving regime.

**Lower bound for all mixtures.** Take any sequence of feasible mixtures with $t\downarrow0$ and excess cost $s=O(t^2)$; it suffices to consider such sequences by the upper bound. The identity
$$
 s=E\ell+\sum_{\rm act}\nu_j(-E d_j)
$$
gives $E\ell=O(t^2)$ and $E a=O(t^2)$. Fix disjoint small open balls in the charts with compact closures therein. Mass outside is $O(t^2)$ by compactness and the strict zero set. The integral of $|y|^2$ inside is $O(t^2)$ by the Hessians. Let $w_i'$ be the masses in these balls and $v_i$ the **unnormalized** first moments of $y$ there. They satisfy $v_i=O(t)$ by Cauchy–Schwarz. Expanding $a$ to first order and using column independence yields $p_i=w_i'-w_i=O(t)$, then
$$
 \mathsf A(p,(v_i/w_i)_i)=O(t^2).
$$
The benefit excess is $g_\rho(p,(v_i/w_i)_i)+o(t)$. To see this last remainder with only continuous derivatives, in a smaller fixed ball the error is bounded by an arbitrarily small constant times $|y|$; outside the smaller balls the mass is $O(t^2)$ with a constant depending on them. The same argument is uniform at the moving radius.

Pass to a convergent subsequence of $(p,v_i/w_i)/t$ with limit $h'\in\mathcal T$. Its limiting benefit derivative is at least one. Shrinking any of the fixed balls does not change the limit, since the discarded annuli have mass $O(t^2)$. On sufficiently small balls $\ell_i(y)\ge(1-\eta)y^\top H_i y/2$. Jensen there gives
$$
 \liminf s/t^2\ge (1-\eta)Q(h')/2
 \ge (1-\eta)/(2\mathcal C_{\rho_0})
$$
in the moving case and likewise at fixed $\rho$. Apply the argument on a subsequence attaining the lower limit, then let $\eta\downarrow0$. In particular a tiny amount of arbitrary new off-contact strategies cannot lower the quadratic coefficient. $\square$

<a id="ge6a"></a>

**GE6a (the zero-tangent case).** At fixed radius let $\mathcal C_\rho=0$ and assume the chart benefits have first-order Taylor remainder $O(|y|^2)$. Either no improvement at all is feasible, or with
$$
 L_*=\sup_{\mu\in\mathcal P:E_\mu C>R_0}
       \frac{E_\mu b_\rho-\Psi(\rho)}{E_\mu C-R_0}
$$
we have $0<L_*<\infty$ and
$$
 E_{\min}(\rho,\Psi(\rho)+t)\ \sim\ t/L_*.
 \tag{GE6a}
$$
Indeed $g_\rho$ annihilates $\ker\mathsf A$, so it is a linear functional of $\mathsf A$. Comparing weight and displacement coefficients gives $b_{\rho,i}(0)=b_0+v\cdot a_i$ and $Db_{\rho,i}(0)=v\cdot Da_i(0)$ for the same $b_0,v$ at all contacts. Averaging gives $b_0=\Psi(\rho)$. The absolute residual $|b_\rho-b_0-v\cdot a|$ is bounded by a constant times $\ell$ near the contacts by the Taylor remainders and globally by compactness off them. On feasible mixtures $|E a|$ is bounded by a constant times excess cost by the positive old prices. This proves finiteness. A single better mixture gives positive slope. The definition gives the lower bound, and mixing the old optimum with any better mixture in precisely the proportion required for gain $t$ gives the upper bound by taking slopes approaching $L_*$. Neither this case nor GE6 claims a dichotomy for degenerate contacts or actions at nonsmooth boundaries without the stated hypotheses. $\square$

<a id="ge7"></a>

### GE7. A one-sided protected correction changes the exponent

Let a fair sign have a delayed classification task with mean error at most $(1-r)/2$, $0<r<1$. Its signed posterior mean is $m\in[-1,1]$. Take the GE2 menu with $C=\Phi(m)$, $E m=0$, $E(r-|m|)\le0$. Add an immutable old vote and a scalar response, initially zero, to predict the same sign in squared loss. Improvement relative to the initial score is the benefit. The action is a per-record table with maximum radius $\lambda$, $0<\lambda\le1$. The old optimum has masses $1/2$ at $\pm r$ and rate $\Phi(r)$ by strict convexity in $|m|$. Both atoms have full support.

* With the usual symmetric interval, benefit is $h_\lambda(|m|)$. Requiring benefit $B$ near and above $h_\lambda(r)$ costs exactly $\Phi(h_\lambda^{-1}(B))-\Phi(r)$: by Jensen applied first to the concave $y\mapsto h_\lambda(\sqrt y)$ and then to the convex $y\mapsto\Phi(\sqrt y)$, $E m^2\ge h_\lambda^{-1}(B)^2$ and $E C\ge\Phi(\sqrt{E m^2})$. Equal masses at the two opposite larger amplitudes attain it. This is linear to first order in $B-h_\lambda(r)$.
* Suppose the protected response cone permits only $[0,\lambda]$, for example because a preserved zero coordinate may not decrease. The optimal response now clips $m$ on that interval and $b_\lambda(m)=h_\lambda(m_+)$. Hence $\Psi(\lambda)=h_\lambda(r)/2$. The old price is $\Phi'(r)>0$ on the error constraint and zero on the mean. In the charts of the **magnitudes** at $+r,-r$ the Hessians are $\Phi''(r)$, the mass and mean columns are independent and the old constraints have full row rank (vary total mass, relative mass and common magnitude). The tangent displacements are $u,-u$ and the weight changes $-u/(2r),u/(2r)$, so
$$
 Q=\Phi''(r)u^2,\qquad
 g_\lambda=\tfrac12[h_\lambda'(r)-h_\lambda(r)/r]u
            =\frac{\min(r,\lambda)^2}{2r}\,u .
$$
The benefit and derivative are continuous even through $\lambda=r$. For the fixed request $B=r^2/2$ this gives
$$
 \boxed{\quad
 E_{\min}(\lambda,r^2/2)
 \ \sim\ \frac{(r-\lambda)^4}{2r^2(1-r^2)}
 \quad (\lambda\uparrow r),\qquad
 E_{\min}=0\quad(\lambda\ge r).
 \quad}\tag{GE7}
$$
In fact the benefit deficit is $(r-\lambda)^2/2$ from below and GE6 applies. With the **symmetric** interval at its own contact $B=r^2$, the corresponding price is instead asymptotic to $\Phi'(r)(r-\lambda)^2/(2r)$ by the exact formula above.

These rates are operational asymptotic increments, taking blocklength to infinity first. Use GE1 for the converse and GE4 for the old code and the finitely many moving full-support atoms in GE6's upper proof (or the symmetric pair). No coding theorem with a uniform finite-length error at a moving radius is invoked by this comparison. The next application will give a different, genuinely joint quartic law with a deterministic finite-length construction and a two-sided edit disk.

<a id="ge7a"></a>

**GE7a (a closed form for the one-sided price).** At $B=r^2/2$ and $\lambda<r$ sufficiently close to $r$, no search over mixtures is needed. Put
$$
 p=\frac{\lambda^2}{2\lambda-r},\quad
 q=\frac{rp}{2p-r},\quad v=\frac{r}{2p}.
$$
Then
$$
 E_{\min}(\lambda,B)=v\Phi(p)+(1-v)\Phi(q)-\Phi(r). \tag{GE7a}
$$
Here $0<q<r<p<1$ and $p>\lambda$. Use posteriors $p,-q$ in signed-mean coordinates with weights $v,1-v$. Indeed $vp=(1-v)q=r/2$ and $v(2\lambda p-\lambda^2)=B$. For a converse minimize $\Phi(m)-\alpha |m|-\chi h_\lambda(m_+)+\nu m$ on both half intervals, where
$$
 J(t)=t\Phi'(t)-\Phi(t),\quad
 \chi=\frac{J(p)-J(q)}{\lambda^2},\quad
 \alpha=\frac{\Phi'(p)+\Phi'(q)-2\lambda\chi}{2},\quad
 \nu=\Phi'(q)-\alpha .
$$
Since $J'(t)=t\Phi''(t)>0$ for positive $t$, $\chi>0$ and tends to zero at contact. Thus $\alpha>0$ and both half-interval objectives are strictly convex. The derivatives vanish at the two indicated posteriors and both minimum values are $-J(q)$. Integration proves GE7a. Also $p-r=(r-\lambda)^2/(2\lambda-r)$, directly explaining why a nonzero benefit change at second order can produce a fourth-order rate. The use of the letter $p$ for a signed amplitude here is local.

<a id="ge8"></a>

### GE8. Exact phase diagram for the entire GE7a problem

We keep the GE7 one-sided interval and the fixed request $B=r^2/2$. Put
$$
 \lambda_0=1-\sqrt{1-r^2},\qquad
 \lambda_1=1-\sqrt{1-r},\qquad
 L(p,q)=\frac{2[J(p)-J(q)]}{\Phi'(p)+\Phi'(q)},
 \quad J(t)=-\tfrac12\ln(1-t^2).
$$
Here $0<\lambda_0<\lambda_1<r$, and $J$ is the same function as in GE7a. For $\lambda_1<\lambda<r$ use
$$
 p_0=\lambda^2/(2\lambda-r),\qquad q_0=r p_0/(2p_0-r).
$$
There is a unique $\lambda_c\in(\lambda_1,r)$ solving $L(p_0,q_0)=\lambda_c$ at that radius. The optimal **total** label rate $R$ (subtract $\Phi(r)$ to get the increment) is as follows:

* $\lambda<\lambda_0$: infeasible. At equality $R=\ln2$. For $\lambda\ge r$, $R=\Phi(r)$.
* For $\lambda_c\le\lambda<r$, put $(p,q)=(p_0,q_0)$.
* For $\lambda_0<\lambda<\lambda_c$, take the unique root with
$$
 \frac{r^2+\lambda^2}{2\lambda}<p<1,\qquad
 q=\frac{B p}{2\lambda p-\lambda^2-B},\qquad L(p,q)=\lambda .
$$
In the last two cases $R=[q\Phi(p)+p\Phi(q)]/(p+q)$. The optimal signed-mean law is supported on $p,-q$. The old posterior Bayes reliability inequality has slack precisely in the low-radius interior branch and at the feasible endpoint $\lambda=\lambda_0$ for this optimum.

**Proof.** For every posterior mean $m$, $h_\lambda(m_+)\le h_\lambda(1)m_+$ and $E m_+\le1/2$. Thus feasibility is equivalent to $h_\lambda(1)\ge r^2$ by perfect revelation, and equality forces $|m|=1$ a.s. For $\lambda\ge r$ use the old optimum.

For $0<q<p<1$ write $P=\Phi'(p), Q=\Phi'(q)$. Then
$$
 L(p,q)=\frac{2\int_Q^P \tanh v\,dv}{P+Q}.
$$
It increases strictly in $p$ and decreases strictly in $q$ since the upper-end value times $P+Q$ exceeds the integral and the lower-end value is positive. With $q$ fixed in $(0,1)$ the limit as $p\uparrow1$ is 2. As $\lambda$ rises from $\lambda_1$ to $r$, $p_0$ decreases from 1 to $r$, $q_0$ increases from $r/(2-r)$ to $r$ and $L(p_0,q_0)$ goes from 2 to zero. This proves existence and uniqueness of the transition.

For $\lambda_0<\lambda<r$ put $p_d=(r^2+\lambda^2)/(2\lambda)$, so $r<p_d<1$ and $h_\lambda(p_d)=r^2$. On $p_d\le p\le1$ the stated formula $q=q_\lambda(p)$ decreases strictly from $p_d$ to a positive number below one. Thus $L(p,q_\lambda(p))$ varies from zero to 2. The solution at $\lambda<\lambda_c$ has $p>q$ and $p>\lambda$. Give mass $q/(p+q)$ to $p$, the rest to $-q$. Its edit benefit is exactly $B$. Its reliability $2Bp/h_\lambda(p)$ is strictly greater than $r$: for $\lambda\le\lambda_1$, $h_\lambda(p)/p<h_\lambda(1)\le r$. For $\lambda_1<\lambda<\lambda_c$ note $h_\lambda(p_0)=rp_0>r^2$ and $q_\lambda(p_0)=q_0$. Since $L(p_0,q_0)>\lambda$, the root is below $p_0$ and again $h_\lambda(p)/p<r$. At $\lambda\ge\lambda_c$ in the remaining branch, the GE7a split meets both targets with equality.

For optimality use the same multipliers as GE7a. In both branches $\chi>0$ and
$$
 \alpha=\tfrac12[\Phi'(p)+\Phi'(q)](1-L(p,q)/\lambda)\ge0.
$$
The price $\alpha$ vanishes whenever the old constraint is slack. The negative half has a strictly convex objective with minimum at $-q$. The positive half has derivative zero at $p$ and equal value $-J(q)<0$ there. Even if $\chi>1/2$, this remains the unique minimum: on $[0,\lambda]$ the second derivative $\Phi''-2\chi$ is increasing, and above $\lambda$ the derivative of the objective is strictly increasing with zero at $p>\lambda$. Thus it decreases then increases in derivative (possibly just increases); the only competing minimum is at 0, worth zero. This checks global support without incorrectly extending strict convexity to very small radii. Integration proves the formula. The limiting coding statement follows from GE4 at the two full-support posteriors and from exact storage at the endpoint. $\square$

<a id="ge9"></a>

### GE9. A sharp finite correction for GE7a, with no private coins

Let $r\in(0,1)$ be fixed and $\lambda$ range over **any compact subset of $(\lambda_0,1]$**. Let $N_n^*$ be the minimum label count for the GE7 one-sided problem at $B=r^2/2$ on iid fair signs, blocklength $n$, uniform independent query, pointwise edit bound and mean performance constraints. There is no auxiliary observation. The following law holds uniformly, even as $\lambda$ crosses $\lambda_c$ or $r$:
$$
 \boxed{\qquad \ln N_n^*=nR+\tfrac12\ln n+O(1).\qquad}\tag{GE9}
$$
Here $R$ is the total rate of GE8. The lower bound admits stochastic encoders and public tapes; the upper bound uses just deterministic encoding. It is not valid at $\lambda_0$, where the exact count is $2^n$. Near $r$ this yields a joint finite-length and moving-radius expansion using GE7a or GE7, not just an iterated coding limit.

**Uniformity.** Use $p=q=r,\chi=\nu=0,\alpha=\Phi'(r)$ at $\lambda\ge r$. Elsewhere take GE8's solution. The roots vary continuously by strict monotonicity and the defining equations: on the inactive branch the denominator of $q_\lambda$ is at least $B$, the diagonal and the $p=1$ limit exclude endpoint escape in the open interval, and the two branches agree at $\lambda_c$. Thus $p,q$ are bounded away from 0 and 1, the weights are bounded away from zero, all prices are bounded, and $J(q)$ is bounded below by a positive constant.

**Converse.** Fix the public tape. Given a label, denote the command at position $i$ by vote $a_i=\pm1$ and edit $b_i\in[0,\lambda]$. One may optimize both conditionally and deterministically, because these two reports do not compete for another resource. For the sign word $X$ set
$$
 S=\sum_i[t_i X_i-\chi b_i^2],\qquad
 t_i=\alpha a_i+2\chi b_i-\nu,\qquad \mu=\alpha r+\chi B.
$$
The unconditional expected score of the executed commands, averaged over the tape, is at least $n\mu$ by the reliability and edit specifications and the fair prior. From the two supporting contacts,
$$
 \mu-J(q)=R,\qquad \ln\cosh t_i-\chi b_i^2\le J(q).
$$
Indeed $\ln\cosh t=\max_{|m|\le1}(tm-\Phi(m))$ by differentiation, and $a_i m\le|m|,\ 2b_i m-b_i^2\le h_\lambda(m_+)$. The contact equality for $R$ follows by complementarity, including the branch with slack.

Under the uniform word law tilt by $e^S/E e^S$ for this **fixed command vector**. There are constants $c,C>0$ such that for every real $x$,
$$
            \Pr(S\ge x)\le C n^{-1/2} e^{nJ(q)-x}.
$$
To see this, choose $c$ so small that $c^2/2\le J(q)/2$ uniformly. If fewer than $n/2$ coefficients have $|t_i|\ge c$, the log-moment bound gains at least $nJ(q)/4$ by $\ln\cosh t\le t^2/2$, which suffices. Otherwise under the tilt these independent signs still have both probabilities bounded below by some $\epsilon>0$ because the coefficients are bounded. Flip their orientations if needed. Each such sign is a mixture of an independent fair sign with probability $2\epsilon$ and a residual sign otherwise. Except on probability $O(1/n)$ by the variance bound, there are at least $\epsilon n/2$ active fair signs. Condition on their indices and all other signs. In any half-open interval of length $c$, their possible plus sets form an antichain since adding a plus increases the score by at least $2c$. With $l$ active signs this has probability at most $\binom l{\lfloor l/2\rfloor}/2^l=O(1/\sqrt l)$: a uniform random ordering's chain meets at most one such set and hits each prescribed size-$j$ set with probability $1/\binom lj$. The central mass for $l=2m$ is $\prod_{j=1}^m(1-1/(2j))\le1/\sqrt{m+1}$, and the odd case is no larger. Undo the tilt on the successive intervals $[x+kc,x+(k+1)c)$, $k\ge0$, and sum the geometric weights. This proves the tail bound.

No encoder can score above the maximum over its $N$ label vectors. Union bound on that maximum, integrate its excess over $n\mu-1$ and average over the tape. This gives
$$
 n\mu\le n\mu-1+C e\,N n^{-1/2}e^{-nR},
$$
as required. No independence between the scores of different labels is used.

**Upper bound: two strips of opposite error.** The old and new constraints need not have the same units, and controlling only their priced sum is insufficient here. Use the two contact commands: predict the sign of the contact, and on its positive branch edit by $\min(p,\lambda)$, otherwise by zero. With $v=q/(p+q)$ the forward probabilities of the positive command at source $+1,-1$ are
$$
     a=v(1+p),\qquad b=v(1-p).
$$
Both and their complements are bounded away from zero. Let $D_+,D_-$ denote the KL of these two Bernoulli rows from $\operatorname{Bern}(v)$. Then $R=(D_++D_-)/2$. For a fixed input word with $j$ positive signs and a command sequence, let $e,d$ count the positive commands on the positive and negative source positions respectively. Under the forward product law they are independent binomials. The log density from the iid command law of marginal $v$ is
$$
 \imath=jD_++(n-j)D_-+c_+(e-ja)+c_-(d-(n-j)b),\quad
 c_+=\ln\frac{1+p}{1-q}>0,\qquad c_-=\ln\frac{1-p}{1+q}<0.
$$
These coefficients are uniformly bounded and $c_+$ is bounded below. Set
$$
 T=j-n/2,\quad d_0=(n-j)b,\quad e_0=ja-T(D_+-D_-)/c_+.
$$
Then $\imath=nR+c_+(e-e_0)+c_-(d-d_0)$ and the unconditional means of $e_0,d_0$ are $na/2,nb/2$.

Draw $\lceil \sqrt n\,e^{nR}\rceil$ iid command vectors with independent entries of positive probability $v$, the same list for the whole cube. For $|T|\le n^{2/3}$, $0\le g\le \lfloor n^{1/3}\rfloor$ integer and a fixed large constant $A$, set $l=A(1+T^2/n)+g$. Use two strips, one on each side of $d_0$, each containing all integers with $\sqrt n/8\le |d-d_0|\le\sqrt n/4$ on that side, setting
$$
 e=\left\lfloor e_0+\frac{-l-c_-(d-d_0)}{c_+}\right\rfloor .
$$
These counts are admissible for large $n$. Every pair has $nR-l-c_+<\imath\le nR-l$. Under the forward law the mass of **each** strip is at least
$$
 c n^{-1/2}\exp[-C(1+T^2/n+l^2/n)]
$$
for constants independent of $A$ (the threshold length may depend on $A$). In fact a binomial of length $m$ at count $i$ is a mode at parameter $i/m$ and has mass at least $1/(4\sqrt m)$ there by the variance bound in a radius-$\sqrt m$ interval. Changing to parameter $a$ multiplies mass by $e^{-mD(i/m\Vert a)}$, at least $\exp[-(i-ma)^2/(ma(1-a))]$ by $\ln x\le x-1$, and similarly for $b$. Here both lengths are at least $n/3$, deviations are $O(|T|+\sqrt n+l)$ and there are order $\sqrt n$ distinct pairs per strip. This proves the stated bound.

Undoing the density ratio now gives expected list occupancy per strip at least $c\exp[l-C(1+T^2/n+l^2/n)]$. First choose $A>2C$ and then take $n$ large, so $l^2/n=O_A(n^{-1/3})$ uniformly. Both strips are occupied except with probability at most $2\exp(-c' e^g)$ by independence over list entries. Use the first $g$ with both occupied; choose any one available vector from each strip. The successful $g$, set to zero on failure, has expectation $O(1)$ uniformly by summing the bounds for failure at each individual $g$; independence between strips or different $g$ is not needed. Failure for all $g$ has probability at most the bound at the last one. Also $\Pr(|T|>n^{2/3})\le2e^{-2n^{1/3}}$ by $E e^{sT}=\cosh(s/2)^n\le e^{ns^2/8}$ and optimization. Since $E T^2=n/4$, averaging over list and input gives a fixed list for which the mean of $1+l$ on success plus $n$ times the combined exceptional probability is $O(1)$. Use an arbitrary index on exceptions.

On all successful words choose between the two stored candidates **deterministically** in any fixed order over the input cube. If the cumulative deviation $d-d_0$ is positive choose the lower strip, otherwise the upper one. Absolute cumulative deviation stays at most $\sqrt n/4$. The word law is uniform, so the mean deviation on successes (without renormalization) is $O(\sqrt n\,2^{-n})$. Since $|c_+(e-e_0)+c_-(d-d_0)|\le l+c_+$ and exceptions contribute $O(1)$ to either mean, both $E d-nb/2$ and $E e-na/2$ are $O(1)$. Each total expected service score is linear in $n,j,e,d$ at the two commands, so both targets are missed by at most a fixed constant in **total**, not per-coordinate, units. Exact storage on a fixed number of reserved coordinates suffices: apply the list argument to the rest. It improves reliability by $1-r>0$ and benefit by $h_\lambda(1)/2-B>0$ per reserved coordinate uniformly on the specified compact set. The log label cost is $nR+\tfrac12\ln n+O(1)$. If desired use the true posterior for the final vote and edit separately; neither modification worsens its own constraint. There is no demand here that each label realize the ideal posterior exactly. This proves the sharp finite correction. $\square$

**A finite cushion relative to the old finite optimum.** The same proof with $p=q=r$, $\alpha=\Phi'(r)$, $\chi=\nu=0$ and no edit gives $\ln N_n^{\rm old}=n\Phi(r)+\tfrac12\ln n+O(1)$. Thus
$$
 \ln N_n^*-\ln N_n^{\rm old}=n[R-\Phi(r)]+O(1).
$$
In particular along $\lambda\uparrow r$ the additional total log-cardinality is asymptotic to $n(r-\lambda)^4/[2r^2(1-r^2)]$ if $n^{1/4}(r-\lambda)\to\infty$. If $n^{1/4}(r-\lambda)$ remains bounded, only a bounded additive overhead is needed; this does not prove it is exactly zero.

**Why compactness above the endpoint matters.** At $\lambda_n=\lambda_0+n^{-2}$ for large $n$, any feasible posterior has $r^2\le h_{\lambda_n}(1)E|m|$ by GE8, hence $(1-E|m|)/2\le 1/(r^2n^2)$. Concavity of binary entropy gives $nR(\lambda_n)\ge n\ln2-n h(1/(r^2 n^2))=n\ln2-O(\ln n/n)$. Since $\ln N_n^*\le n\ln2$, the half-log lower gap cannot have a uniform bounded remainder on the whole open range even if $\lambda_0$ itself is excluded.

**Interface with the primary bank theorem.** In GE2's independent joint setting, append these deterministic labels to FW5. For $(p_{\rm bank},q_{\rm bank})$ in the noncritical FW4 neighborhood, both endpoint requirements and a deployed error cap $q_{\rm bank}\le D_{\rm target}\le e_*-\gamma$, the joint optimum is $r_{\rm pair}+R+\Theta_\gamma(f_n(k))$ under the corresponding fixed bank cap, with constants also depending on $r$ and the specified compact set. The lower order uses GE1 and AR1K, not the half-logarithm just proved for the isolated sign word. Giving the editor an additional observation of the sign not simulable from the full bank and label, or controlling one global norm across hidden coordinates instead of the pointwise response interval, would be a different problem.

---

<a id="quotient"></a>

## Theorem III. Quotient reads, gauge acquisition and the circle limit

Throughout this chapter the additive noises are mutually independent proper complex standard Gaussians, jointly independent of all latent signs, phases, offsets, private symbols, queries and initial algorithmic tapes. Each new pilot has fresh such noise. Statements about shifted Gaussian segments are conditional on the actual carrier and frequency. Each finite experiment uses finitely many windows. A shift or unknown frequency shared by windows is not independent noise.

The answer depends on **what a port returns**. In EQ1–EQ4 the delayed loss is on an invariant bit. In EQ5–EQ6 it also tests an absolute frame. In EQ7–EQ9 it tests a private symbol relative to a shared noisy reference. The three experiments differ even though all use phase symmetry. In particular, the sample length in EQ9 is not the read depth in AR1.

Here $C_M=\{\exp(2\pi i j/M):0\le j<M\}$, $M\ge2$, and $\mathbb T=U(1)$. Haar measure means uniform probability. A proper complex standard Gaussian $W$ has density $\pi^{-1}\exp(-|w|^2)$; independent real components have variance $1/2$. Thus $\Pr(|W|\ge r)=e^{-r^2}$ by polar integration. In this chapter $M$ is a group order, not an archive message. Write $a,b,\Lambda,\delta_*,g_n,K^*$ as in AR1. Bit costs and logarithms in nats are not interchanged.

<a id="eq1"></a>

### EQ1. Local simulation and exact transfer at a noisy quotient

**Experiment.** There are two length-$n$ banks of fair independent signs $Z_i$ (one index $i$ ranges over both banks). In the lift the cells are $O_i=f_i(Z_i,T)$, where the tape $T$ is independent of all signs and may be common across cells. Each $Z_i=\pi_i(O_i)$ almost surely, by a measurable invariant of a single cell under the specified group action. The encoder sees the cells, and one read returns one cell of the surviving bank, the *same* draw as at encoding. The erased side, row, cardinality restriction per public tape, and worst-path budgets are those of AR1. The sign requested is $S_i=Z_i F_i$, where $\Pr(F_i=-1)=\beta\in[0,1/2)$ and the flip vector is independent of the joint tuple of $Z,T$, algorithmic randomness and the independent side/row query. Mutual independence between flips is not needed. Set $\kappa=1-2\beta$. In particular the requested sign can be the quotient itself.

**Claim.** The region of simultaneous **upper bounds** on bit errors at any list of depths for one archive is the ordinary binary region transformed coordinatewise by
$$
                 D\longmapsto \beta+\kappa D.                 \tag{EQ1}
$$
This holds with arbitrary overlap and adaptation, including if the physical architecture must have invariant archive, addresses and sign outputs. For $2^n$ labels, relative to endpoints $a_\beta=\beta+\kappa a,\ b_\beta=\beta+\kappa b$ one has
$$
 \inf g_{n,\beta}=\kappa\inf g_n,\qquad
 K_\beta^*(\varepsilon,\tau)=K^*(\varepsilon/\kappa,\tau/\kappa).
$$
Thus both critical bounds, the noncritical law and the finite-length theorem transfer with their own quantifiers. Each fixed binary interruption tree lifts path by path. In particular an AR3 schedule on a binary archive gives the same overhead on its canonical lift: there the extra marks supply no information beyond the queried signs, even conditionally on the stored index and the binary public tape.

**Proof.** A physical reader can project at each address and use any binary algorithm. Conversely a binary encoder and all its readers may share $T$ for free, synthesizing $O_i$ only when they know $Z_i$. A simulated path never requests more signs than physical cells. The simulated algorithms can ignore any extra information on the tape. For every prediction $\widehat Z_i$, condition only on the full sign word, cell tape, algorithmic coins, side and row. The index and prediction are measurable there, while the requested flip still has probability $\beta$ of being negative. Averaging gives $\Pr(\widehat Z_i\ne S_i)=\beta+\kappa\Pr(\widehat Z_i\ne Z_i)$. This proves both inclusions without assuming conditional independence of cells given the message. Source-independent analog randomness does not enlarge a finite list of binary strategy types at fixed length. If a whole cell costs $l$ scalar probes and partial probes are allowed, the scalar minimum lies between the cell minimum and $l$ times it: simulate one whole cell at the first partial probe, or buy all $l$. Full access for the endpoint then means $l\cdot n$ scalar probes.

For either group, take a pair $(u,u z)$ with $u$ uniform in the group and $z$ one of two distinct group elements carrying the bit. The relative product is exact and phase-free. This does **not** reduce a general quotient of an entire stream to single-port invariants. For instance with cells $U,UZ$, independent fair $Z\in C_2$ and Haar $U$, neither individual orbit contains any bit, but the joint orbit contains it perfectly. A group and a dimension alone give no universal read law.

**Risk, evidence and editing on the canonical lift.** At any reached history let $p$ be the chance the requested $Z_i$ is $+1$. The chance for $S_i$ is $T_\beta(p)=\beta+\kappa p$. The decrease in Bayes bit risk for every continuation is multiplied by $\kappa$; so are the net gains if the read costs are also so scaled. For a posterior $q$ after a further transcript, the pointwise information comparison is instead
$$
 r_l D(q\Vert p)\le D(T_\beta(q)\Vert T_\beta(p))
       \le\kappa^2 D(q\Vert p),\qquad
 r_l=\frac{\kappa^2 l(1-l)}{\beta(1-\beta)+\kappa^2 l(1-l)}
 \quad(p,q\in[l,1-l],\ 0<l<1/2).
$$
Indeed the divergences as functions of $q$ vanish with first derivative at $p$, and their second-derivative ratio is $r_q$, largest at $1/2$. Integrate twice. The upper bound extends to the boundary by limits; if $p$ is deterministic the posterior is unchanged almost surely. Averaging gives the conditional mutual-information bounds. The factors are sharp by symmetric small posterior splits about interior points tending to the indicated extrema (each split is realized by taking the indicated conditional Bernoulli laws). Thus a common linear price conversion for *both* losses is not automatic.

If the editable parameters are exactly those of the binary rule, with the front end and tape law fixed, every preserved and target mean-error difference scales by $\kappa$. Scaling the corresponding tolerances by $\kappa$ leaves the feasible parameter changes, and hence the minimum norm for the edit, identical. The same pointwise action constraints pull back through a surjective quotient. Equality of serialized data requires a specified unchanged serialization; it does not follow from equality of mean errors. These claims concern the actual lifted architecture, not arbitrary edits of a front end.

The EQ1 affine edit comparison is between fixed rules evaluated under the specified flip law, or edits preserving that law conditional on the editor's information. It is not a guarantee on a reference slice selected by revealing the flip itself.

<a id="eq2"></a>

### EQ2. Gaussian quotient cells, including a carrier-frequency ramp

For each independent latent fair sign $S$ use $l=2$ or $4$ complex measurements
$$
 Y_j=\sqrt{\gamma}\,s_j e^{i(\theta+t_j\Omega)}+W_j,\qquad
 s_0=S,\quad s_j=1\ (j>0),\quad \gamma>0 .
$$
All noises are independent; the phases and frequencies may be shared or random, independent of signs and noise. For a pair take simultaneous branches $t_0=t_1=0$ and $c=(1,-1)$. For four equally spaced times $0,1,2,3$ take $c=(1,-1,-1,1)$. Define
$$
 Z=\operatorname{sgn}\operatorname{Re}
 \left(\prod_{c_j=1}Y_j\prod_{c_j=-1}\overline{Y_j}\right)
$$
with fixed tie rule. Both $\sum c_j$ and $\sum c_jt_j$ vanish. Thus this is exactly invariant even under an unknown linear phase ramp, hence also under the finite subgroup. It is a hard quotient statistic, not a claim that one bit parametrizes the whole orbit.

**Claim and proof.** The statistic is a binary symmetric channel with independent flips across cells, even after averaging the common nuisance. Indeed rotating the noises separately to the signal frames leaves their joint law unchanged, and the product acquires just the factor $S$. Ties have probability zero since, given the other nonzero samples, the remaining projection has a density. The output signs are fair and independent of the flip pattern, so for a front end exposing **only** $Z$ to storage and reads, EQ1 applies to the *latent* targets. For a raw front end with the *statistic* as target, EQ1 applies with $\beta=0$: sample the common nuisance first, and for each sign value pre-sample a cell from its conditional law given that value and the nuisance. The sign law does not depend on the nuisance, and conditional cells factor. Such independent tables can for example be obtained by rejection until the prescribed fair sign occurs. No claim of a hard-statistic reduction is made for **raw** access and **latent** loss together.

For the pair,
$$
                       \beta_2=\tfrac12 e^{-\gamma}.             \tag{EQ2}
$$
Under $S=1$, the sum and difference divided by $\sqrt2$ are independent complex Gaussians with means $\sqrt{2\gamma}e^{i\theta},0$ and unit noise variance (unitary change of variables). Error means the central squared magnitude exceeds the other. Its probability is $\mathbb E e^{-|\sqrt{2\gamma}+W|^2}=e^{-\gamma}/2$ by completing the square. If each pair has an independent Haar circle carrier, this statistic is also the raw MAP rule. The two likelihoods after integrating the carrier are proportional to $I_0(2\sqrt\gamma\,|y_0\pm y_1|)$ with common prefactor; $I_0$ is strictly increasing on positive arguments. Here and below
$$
 I_j(x)=\frac1{2\pi}\int_{-\pi}^{\pi}e^{x\cos t}e^{-ijt}\,dt
 =\sum_{h\ge0}\frac{(x/2)^{2h+j}}{h!(h+j)!},\qquad j\ge0 ,
$$
by multiplying the two exponential power series in $e^{it}$ and $e^{-it}$, absolutely summable for fixed $x$.

For both choices of $l$, if $f(t)=\int_0^\infty \pi^{-1}r e^{-r^2-\gamma+2\sqrt\gamma r\cos t}\,dr$ is the angle density of $\sqrt\gamma+W$, then
$$
 \beta_l=1-\int_{-\pi/2}^{\pi/2}f^{*l}(t)\,dt
 \ \le\ l e^{-\gamma\sin^2(\pi/(2l))},\qquad 0<\beta_l<1/2,
$$
where convolution is circular with ordinary angle measure. Indeed $f$ is positive, even and strictly decreasing on $[0,\pi]$. Convolution preserves these properties: write one density as an integral of indicators of centered arcs by integrating its level sets. For the other density $g$, the integral over $[x-a,x+a]$ has derivative $g(x+a)-g(x-a)<0$ when $0<x,a<\pi$, because $\cos(x+a)<\cos(x-a)$. This proves the strict inequalities. To err, some phase perturbation must have absolute size at least $\pi/(2l)$; the distance from $\sqrt\gamma$ to that boundary ray is $\sqrt\gamma\sin(\pi/(2l))$. Take the Gaussian tail and a union bound.

<a id="eq3"></a>

### EQ3. A sharp reverse information contraction from sensor error

Let $S$ be a fair sign, $Y$ any observation, $\beta$ its optimal prediction error, and
$$
 \alpha=1-2\beta=\mathbb E|\mathbb E[S\mid Y]|,\qquad
 c(\alpha)=\max\{\alpha,\ln2/\ln(2/\alpha)\},\quad c(0)=0.
$$
For every finite message $L$ formed from $Y$ by a kernel independent of $S$ given $Y$,
$$
                   I(S;L)\le c(\alpha) I(Y;L).                 \tag{EQ3}
$$
The factor is the best possible given only $\beta$, not necessarily the best for a particular sensor. For independent pairs $(S_i,Y_i)$ with the same or smaller $\alpha$ it holds for the full vectors and **any joint encoder**, also conditionally on an independent public tape. All observation spaces here can be taken standard Borel.

**Proof.** Set $X=\mathbb E[S\mid Y]$. Chords of the exponential on $[-1,0],[0,1]$ and $\mathbb E X=0$ give
$$
 \mathbb E e^{tX}\le 1-\alpha+\alpha\cosh t
              \le(\cosh(ct))^{1/c},\qquad c=c(\alpha)>0 .
$$
For the second inequality the right minus left **logarithm** vanishes at zero, is even, and its derivative for $t>0$ has the sign of
$$
 (1-\alpha)\sinh(ct)-\alpha\sinh((1-c)t).
$$
If $c\ge1/2$ this is nonnegative by $c\ge\alpha$ and increase of $\sinh x/x$ (its series has positive coefficients). If $c<1/2$ the ratio of the two hyperbolic sines decreases from $c/(1-c)$ to zero: $x\coth x$ increases since $\sinh x\cosh x>x$. Thus the log difference has its infimum at zero or infinity; its limit at infinity is $\ln(2/\alpha)-(\ln2)/c\ge0$. This includes equality at the crossover $\alpha=1/2$. At $\alpha=0$ the posterior is constant, and at $\alpha=1$ the claim is ordinary data processing.

For a law $Q$ of $Y$ absolutely continuous with respect to its true law $P$, keep the posterior kernel $S\mid Y$ fixed. Exponential tilting gives $D(Q\Vert P)\ge t\mathbb E_Q X-\ln\mathbb E_P e^{tX}$ by nonnegativity of KL against the tilted law. Multiplying by $c$ and optimizing $ct$ proves
$$
 D\big((1+\mathbb E_Q X)/2\ \Vert\ 1/2\big)\le c D(Q\Vert P).
$$
Indeed the supremum of $u x-\ln\cosh u$ is attained at $\tanh u=x$ for $|x|<1$ and tends to $\ln2$ at either endpoint. Apply this to $P_{Y\mid L}$ and average.

For the vector case, conditional on $Y_{<i}$ the previous signs are independent of $(S_i,L)$. Independence across pairs, data processing and the one-cell inequality give
$$
 \begin{aligned}
 I(S^N;L)&=\sum_i I(S_i;L,S_{<i})
 \le\sum_i I(S_i;L,Y_{<i})\\
 &=\sum_i I(S_i;L\mid Y_{<i})
 \le c\sum_i I(Y_i;L\mid Y_{<i})=c I(Y^N;L).
 \end{aligned}
$$
Conditioning on the previous observations leaves the current pair law unchanged and the remaining randomness is a channel from $Y_i$. This argument also applies separately for each tape.

For sharpness take $Y$ equal to the sign with probability $\alpha$, otherwise a marked erasure independent of it. Tilt the two revealed masses to $\alpha(1\pm t)/2$ leaving the erasure mass unchanged. With $J(t)=D((1+t)/2\Vert1/2)$, the divergence ratio is $J(\alpha t)/(\alpha J(t))\to\alpha$ as $t\to0$ since $J''(0)=1$. Concentrating instead on a revealed plus gives $\ln2/\ln(2/\alpha)$. Each ratio is approached by mutual informations: assign a rare flag with probability $s\,dQ/dP$ given $Y$, $s\downarrow0$. The unflagged conditional law differs from $P$ by $O(s)$, so its divergence is $O(s^2)$ both before and after the kernel (use $\ln x\le x-1$ on the finite support). The flagged contributions are exactly $s$ times the indicated divergences. At $\alpha=0$ the numerator is zero for all channels, and at $1$ the sign itself realizes equality.

<a id="eq4"></a>

### EQ4. A sensor-dependent redundancy cushion with matching active reads

For the constructive invariant claim, a symmetric hard statistic here and below means a **pathwise invariant per-cell** binary statistic giving a binary symmetric channel. If it is not MAP, use its actual crossover in the construction and the MAP error in the converse. Distributional symmetry alone would not imply invariance of a realization.

There are two independent banks of $n$ independent copies of $(S,Y)$ as in EQ3. The encoder and reads have **raw** access to $Y$, never to $S$; one probe reveals one cell of the surviving raw bank, and the target is the erased latent sign. Independent public randomization is allowed. Let $m=n+\lfloor un\rfloor$ bits be available, $u\ge0$. Use the **clean** AR1 thresholds $a,b$ for $g_n$ and the same length-limit definition of $K^*$ with this experiment, writing $K_{\rm raw}^*(\varepsilon,\tau;u)$. Here $u$ counts added bits per bank position and $\varepsilon$ is endpoint distortion slack. Put $s=\varepsilon+u$.

**Converse.** Every archive satisfies, with $c=c(1-2\beta)$ from EQ3,

<a id="eq4a"></a>

$$
 \Lambda g_n\ge \ln2\,(1-cm/n),\qquad
 \frac{n g_n+(m-n)/2}{m}\ \ge\ \inf g_m^{\rm clean}.            \tag{EQ4a}
$$
Consequently $g_n\le\varepsilon$ requires $\Lambda\varepsilon/\ln2+c u\ge1-c$. In particular for $\beta\le1/4$ one has $c=1-2\beta$: the concave function $\alpha\ln(2/\alpha)$ equals $\ln2$ at both $1/2$ and $1$. For $0<\beta\le1/4$, zero endpoint slack requires $u\ge 2\beta/(1-2\beta)$. Also $D_k\ge\beta$ at every depth, even with unlimited storage, by access to the entire raw observation vector as a comparison.

**Matching regime.** Suppose a hard decision of Bayes error $\beta$ is an invariant binary symmetric channel, as for the independent Haar-pair sensor in EQ2. For every fixed $0<\xi<\delta_*$, uniformly for sufficiently small $s>0$ and $0\le\tau\le\delta_*-\xi$,

<a id="eq4b"></a>

$$
 \begin{array}{ll}
 K_{\rm raw}^*(\varepsilon,\tau;u)\gtrsim_\xi s^{-1}\ln(1/s)
      &\text{for every sensor as above},\\
 K_{\rm raw}^*(\varepsilon,\tau;u)\lesssim_\xi s^{-1}\ln(1/s)
      &\text{if }\beta\le bs/8\text{ and the symmetric hard decision exists}.
 \end{array}                                                       \tag{EQ4b}
$$
The upper bound only needs a symmetric statistic of error $\le bs/8$, whether or not MAP. The lower bound allows all algorithms, even nonequivariant ones. The upper bound uses a pathwise invariant archive and reader. Thus the extra rate for zero clean slack is $\Theta(\beta)$ as $\beta\downarrow0$, in the sense of constants that suffice for finite asymptotic read depth and constants below which even endpoint feasibility fails. For independent Haar Gaussian pairs, the SNR threshold is $\gamma=\ln(1/s)+O(1)$ in **linear** SNR units. This is a model-dependent positive cushion, not a universal one.

**Proof of the converse.** Condition throughout on the public tape, or average the following conditional bounds over it. With $L$ the message and subscripts naming the two banks, EQ3 in triangular order gives
$$
 I(S_1;L)+I(S_2;L\mid Y_1)
 \ \le\ c[I(Y_1;L)+I(Y_2;L\mid Y_1)]\ \le\ c m\ln2 .
$$
The same holds exchanging the banks. In particular the left entropy cost is $2n\ln2-H(S_1\mid L)-H(S_2\mid L,Y_1)$, **not** the expression with $S_1$ substituted for $Y_1$ after conditioning on $L$. Side information and the archive need not be conditionally independent. For each binary prediction of error $p$, the corresponding conditional entropy is at most $h(p)$ by writing the error bit given the prediction. Sum over bits, average over directions, use concavity and the tangents at $a,b$:
$$
 (2n-cm)\ln2\le n[h(D_0)+h(D_n)]
             \le n[\ln2+\Lambda g_n].
$$
If measurable infima are used, take arbitrarily close decision rules before passing to the bound.

For the second inequality of (EQ4a), simulate the raw cells given the clean signs by public random tables independent of the signs, one draw for either possible sign in each cell. The clean reader can reproduce each requested $Y$ by probing just its own sign. Append $m-n$ ignored fair signs to each bank and guess them arbitrarily. The index fits exactly the clean $m$-bit budget and the weighted distortion bound follows for every depth. For a sequence with $g_n\le\varepsilon$ and limiting depth-$k$ error $\le b+\tau$, this gives a clean subsequence at slack $\le s$ and excess $\le\tau+u/2$. The integer $k$ is fixed before this subsequence, and $m\to\infty$. Apply AR1 with gap at least $\xi/2$. This proves the read converse, including if no raw solution exists.

**Proof of achievability.** Use the hard signs, which are independent fair signs. Their latent distortion is $\beta+(1-2\beta)D$. If $\varepsilon\ge u$, take an AR1 archive with endpoint slack $\varepsilon/2$ and depth $O(\varepsilon^{-1}\ln(1/\varepsilon))$ giving limiting depth error $\le b$. With probability $\lambda=\beta/b$ instead encode coordinatewise XOR of the two hard words. This uses $n$ bits, has zero-read error $1/2$, and one read suffices for exact hard recovery. Use a public coin independent of the data. For all large lengths on the chosen subsequence the mixed zero-read error is at most
$$
 \beta+a+\varepsilon/2+\lambda/2\le a+\varepsilon,
$$
and the full-read error is at most $\beta+(1-\lambda)(b+\varepsilon/2)\le b+\varepsilon$. The limiting depth error is at most $\beta+(1-\lambda)b=b$. Here $\beta\le b\varepsilon/4$; the XOR mix matters when $\tau=0$.

If $u>\varepsilon$, choose an AR1 subsequence of lengths $n'$ at slack $bu/4$ and depth $O(u^{-1}\ln(1/u))$ with limiting error $\le b$. Set $n=\lfloor n'/(1-u)\rfloor$. Store **both** hard signs at each of the $n-n'$ additional positions. This uses $n+(n-n')\le n+\lfloor un\rfloor$ bits. The added fraction $\lambda=1-n'/n$ is at least $u/2$ for large $n$. For $z=a,b$ the corresponding endpoint is at most
$$
             \beta+(1-\lambda)(z+bu/4)\le z
$$
since $\beta\le bu/4$. The limiting depth error is $\le b$ as well. The constructions use no rate or error credit from the unknown raw posterior confidence.

**Finite length.** At $u=0$ and with the symmetric MAP hypothesis,

<a id="eq4c"></a>

$$
 \max\{\inf g_n^{\rm clean},(1-c)\ln2/\Lambda\}
 \le\inf g_n^{\rm raw}\le \inf g_n^{\rm clean}+\beta.             \tag{EQ4c}
$$
The upper bound uses any clean archive on the hard signs. In particular for $\beta=O(1/n)$ the leading $\ln n+O(1)$ law after multiplication by $n\Lambda$ is unchanged. For $n\to\infty$, $\beta\to0$, the minimum extra rate at $\varepsilon=0$ for the **two endpoints** is
$$
                  \Theta\big(\beta+(\ln n)/n\big).
$$
Indeed (EQ4a) and AR2 give both lower orders (if $u\ge1$ the bound is immediate). For the upper bound choose $C$ such that for every $n'\in[n/2,n]$ a clean archive has $g_{n'}\le C\ln n/n$ by AR2, and store both hard signs at $t=\lceil(n\beta+C\ln n)/b\rceil$ positions. Eventually $t\le n/2$. On the rest use that clean archive; each endpoint $z$ is at most $\beta+(1-t/n)(z+C\ln n/n)\le z$. This last construction asserts no finite-$n$ optimal adaptive constant.

<a id="eq5"></a>

### EQ5. What a finite label can and cannot store about a frame

For a compact abelian phase group here take $G=C_M$ or $\mathbb T$, and $d\ge1$ independent frame coordinates. An **exactly equivariant** finite label for $\mathbb T^d$ has trivial group action. Indeed any element has an $N!$-th root, and any permutation of $N$ labels raised to $N!$ is identity. Consequently an absolute phase in a free orbit cannot be returned equivariantly from that label alone. The statement assumes the decoder has no transforming side input, including no transforming random tape. With an equivariant randomized output kernel on the invariant labels its output law is translation-invariant, hence uniform: equal translates give equal probabilities to congruent grid boxes and approximation by boxes fixes the law. A fixed refusal symbol is of course possible.

For a Haar frame jointly independent of the entire free side experiment and the initial tapes, drop exact equivariance and require coordinatewise angular errors at most $r<\pi$ on $\mathbb T^d$. The probability of success from $N$ labels is at most $\min(1,N(r/\pi)^d)$, as each decoded point covers that Haar volume. Fix independent tapes first. A grid of $\lceil\pi/r\rceil^d$ labels suffices for sure success when $r>0$. At $r=\pi/B$, integer $B\ge2$, the bound is attained for every $N$ by using any $\min(N,B^d)$ grid boxes. This grid is **not** a finite equivariant representation of the continuous group. On $C_M^d$ with exact recovery the corresponding volume is $M^{-d}$ and the full $M^d$-label action is equivariant. If each of $J$ different invariant symbols must also be recovered without error for every frame, $JM^d$ labels are necessary and sufficient by injectivity on these pairs. These are storage statements, not pilot counts.

<a id="eq6"></a>

### EQ6. Adaptive alignment tax and an additive cut with quotient reads

Let a frame $v\in G^d$ be Haar, independent of all quotient-side data, archive and tapes. Only after archiving, each pilot read at a chosen $j$ returns $\sqrt\lambda\,v_j+W$ with fresh noise, $\lambda>0$. A joint policy may interleave these reads and other independent-of-frame ports adaptively, with path cap $K$. Equivalently all nonpilot data and randomness can be pre-sampled independently of $v$ and pilot noise. This independence holds, for example, if a common frame multiplies payloads whose individual unknown Haar phases already absorb it. It need not hold when an absolute reference was archived. Success means exact recovery on $C_M^d$, or every angular error $\le r$ on $\mathbb T^d$ with $0<r\le\pi/3$. Let failure probability be at most $\eta\in(0,1/4]$, either Haar-averaged or worst-frame. Define
$$
 (r_0,h,w)=
 \begin{cases}
 (\pi/M,2\pi/M,1/M),&G=C_M,\\
 (r,3r,r/\pi),&G=\mathbb T,
 \end{cases}
 \qquad C=4\lambda\sin^2(h/2).
$$
Here $w$ is the one-coordinate coverage of a single guess. Write $N_j$ for the number of pilot reads of coordinate $j$, $N=\sum_j N_j$.

**Pilot-only theorem.** Every joint policy satisfies
$$
 \mathbb E N\ge d\max\{1-\eta/(1-w),\ D(1-\eta\Vert\eta/d)/C\}.
$$
A pilot-only policy suffices with
$$
 N=d\left\lceil\frac{\ln(d/\eta)}{\lambda\sin^2 r_0}\right\rceil .
$$
In particular the optimal worst-path pilot-only cap has order
$d(1+\ln(d/\eta)/(\lambda\sin^2 r_0))$ with absolute comparison constants. For exact $C_M$ this is a quadratic resolution cost at fixed SNR, not a dimension-only rule.

**Proof.** A coordinate not sampled is still Haar given the history: couple the entire randomness first and vary only that coordinate up to the first use. Thus $\Pr(N_j=0)(1-w)\le\eta$. For the information bound write $v^{(j)}$ for the frame with coordinate $j$ rotated by $h$. With $P_v$ the law of the experiment including the pre-sampled nonpilot data,
$$
                    D(P_{v^{(j)}}\Vert P_v)=C\,\mathbb E_{v^{(j)}} N_j.
$$
Indeed the conditional density ratios multiply up to the cap, padding stopped paths with fixed symbols. A pilot contributes only at $j$, where expanding the squared Gaussian residual and taking expectations gives squared mean displacement $C$. Consider the event of success for $v^{(j)}$. Averaging over uniform $j$ and Haar $v$, its probability under the shifted laws is at least $1-\eta$, and under the base laws at most $\eta/d$: the $d$ success regions are pairwise disjoint and all exclude the base success region. Retain the random $(v,j)$ for the divergence calculation, then project to this event. Change variables by Haar translation in the expectation on the right. Binary KL increases in its larger argument and decreases in its smaller one, proving the bound. Since $D(1-\eta\Vert\eta/d)\ge(1-\eta)\ln(d/\eta)-\ln2\ge\ln(d/\eta)/4$, this is the claimed order.

For the upper bound average the stated number of pilots per coordinate and take the phase, rounding to the nearest root for $C_M$. Error requires noise magnitude at least $\sqrt\lambda\sin r_0$ in an averaged observation. Use the radial tail and a union bound. One-sided ties in circular order and refusal at zero sum make the estimator equivariant even on exceptional observations, with refusal counted as failure. At zero reads a deterministic equivariant phase output is not needed.

For $d=1$ the exact minimum cap is the smallest positive $p$ with
$$
 \Pr\{|\arg(\sqrt{p\lambda}+W)|>r_0\}\le\eta.
$$
Giving all $p$ observations dominates stopping earlier. Conditional on their sum the Haar posterior is proportional to the exponential of a cosine centered at its angle. A centered arc maximizes its probability by the decreasing-density argument of EQ2; on a finite group a nearest root is MAP. The resulting risk is constant over the frame, so also minimax. This probability lies between the real standard normal upper tail at $\sqrt{2p\lambda}\sin r_0$ and $e^{-p\lambda\sin^2 r_0}$: crossing one bounding half-plane suffices for error. For fixed $r_0,\lambda$ the minimum is asymptotic to $\ln(1/\eta)/(\lambda\sin^2 r_0)$ as $\eta\downarrow0$, since integrating the normal density on $[x,x+1/(1+x)]$ gives a lower bound of order $e^{-x^2/2}/(1+x)$. Exact continuous recovery ($r=0$) has zero success at any finite cap by absolute continuity of the posterior.

**Truncation theorem.** For $0<q<1$ set $U_q(t)=\max\{x\in[q,1]:D(x\Vert q)\le t\}$. For every integer $p\ge0$,
$$
 \Pr(N\le p)\le \zeta_p :=
 \min\{1,\ \eta+\min(w^{(d-p)_+}, U_{\eta/d}(Cp/d))\}.            \tag{EQ6}
$$
To see this, stop a copy immediately *before* it would request its $(p+1)$-st pilot and emit a failure flag there. The event used above is now success for the shifted frame **without** the flag. Its base probability is still at most $\eta/d$ on averaging. The projected divergence is at most $Cp/d$. Even when the shifted probability is smaller than $\eta/d$, it is bounded by $U_{\eta/d}(Cp/d)$. On every completed history using $\le p$ pilots at least $(d-p)_+$ coordinates remain independent Haar, giving the other upper bound on success without the flag. Add the original failure probability.

Apply this to EQ4 when the $K$ operations are quotient cells or pilots, the endpoint constraints concern the same bit archive, and a phase report is required **in addition** to the bit error bound. Put $D_{\rm joint}$ for its mean latent bit error. Then at the same finite length and for the same archive, for $0\le p<K$,
$$
                 D_{K-p-1}\le D_{\rm joint}+\tfrac12\zeta_p .
$$
Simulate the frame and pilots with an independent tape and answer by a fair guess if a further quotient probe would exceed $K-p-1$. Such an abort occurs only on a path originally using $\le p$ pilots. It adds at most $1/2$ conditional error there. In EQ1 this penalty improves to $\kappa\zeta_p/2$ by the independent flip. Pilot simulation without truncation already gives the ordinary quotient converse. The truncation statement uses worst-path budgets and does not subtract an **average** pilot count from a worst-case quotient budget.

In particular fix $0<\xi<\delta_*$, $\eta\le\xi/4$ and $\tau\le\delta_*-\xi$. Take
$$
 p_1=\left\lfloor d D(\xi/2\Vert\eta/d)/C\right\rfloor,\qquad
 p_2=d-\left\lceil\ln(2/\xi)/\ln(1/w)\right\rceil,\qquad
 p=\max(p_1,p_2).
$$
Then $p<K$ for every admissible policy: for $p_1$ use the strict larger binary divergence at $1-\eta$, and for nonnegative $p_2$ use the unseen-coordinate bound on success. Also $\zeta_p\le3\xi/4$ by the corresponding term in (EQ6). Thus with the same asymptotic convention as EQ4 the joint cap obeys
$$
 K\ \ge\ p+1+\Omega_\xi(s^{-1}\ln(1/s)).
$$
Indeed truncation still leaves a fixed positive gap in (EQ4b); zero residual probes would also allow one, impossible for small $s$. Now $p+1\gtrsim_\xi d(1+\ln(d/\eta)/(\lambda\sin^2r_0))$: $p_2+1$ gives the linear term for large $d$ and $p_1+1\ge1$ covers bounded $d$; the positive ratio $D(\xi/2\Vert q)/\ln(1/q)$ has positive limit $\xi/2$ at zero and positive minimum for $0<q\le\xi/4$. Conversely concatenate the EQ4 upper construction and the pilot policy. Hence under the stated symmetric-sensor small-noise hypothesis the **sum** of the two read scales is achievable and necessary in order, with an explicit additive converse even for interleaving. This conclusion is not a pilot tax on invariant-only tasks.

<a id="eq7"></a>

### EQ7. Harmonic visibility is a property of the observation experiment

We now give the encoder the complete collection of noisy old windows, and give the delayed decoder **only** a cache index and the query. Let the carrier $e^{i\Theta}$ be Haar on $G_0=\mathbb T$ or $C_L$, private symbols $S_i$ be Haar on $G_i=\mathbb T$ or $C_{M_i}$, and the real carrier-frequency offset (CFO) $\Omega$ have characteristic function $\chi(u)=\mathbb E e^{iu\Omega}$. All are independent. The pilots and payloads, at arbitrary real times, are
$$
 Y_l=\sqrt{\Gamma_l}e^{i(\Theta+t_l\Omega)}+W_l,\qquad
 Z_i=\sqrt{\gamma_i}e^{i(\Theta+\tau_i\Omega)}S_i+W'_i
$$
with positive finite energies and independent standard complex noises. Assume at least one pilot. Put $H(\mathbb T)=\{0\},\ H(C_M)=M\mathbb Z$ and $x_i=\tau_i-t_1$. Use the additive subgroup of the reals
$$
 \mathcal L=\sum_l(t_l-t_1)\mathbb Z
           +\sum_i x_i H(G_i)+t_1H(G_0).
$$
There is no topological closure in this definition.

**Harmonic criterion.** For every positive integer $h$, the posterior moment $\mathbb E[S_j^h\mid Y,Z]$ vanishes almost surely if and only if
$$
                    \chi(u)=0\quad\text{for every }u\in h x_j+\mathcal L.       \tag{EQ7}
$$
For $h=1$ this characterizes zero optimal full-observation cosine utility with arbitrary unit actions. If actions are the same finite alphabet as the symbol, optimizing cosine has positive gain whenever the moment is not almost surely zero: the best projection is positive for $M_j>2$, and for $C_2$ the posterior moment is real. For exact $M_j$-way classification the full-observation gain over a uniform guess is zero iff **all** tests for $h=1,\ldots,M_j-1$ vanish.

**Proof.** In the likelihood for each observed angle $\beta$ and radius $r$, drop the positive factor independent of the state. The remaining exponential at noiseless phase $\psi$ has series
$$
 e^{2\sqrt\gamma r\cos(\psi-\beta)}
 =\sum_{k\in\mathbb Z} I_{|k|}(2\sqrt\gamma r)e^{ik(\psi-\beta)}.
$$
It is absolutely summable by EQ2. In the numerator for the conjugate moment, let $n_l$ be pilot orders, $v_i$ payload orders. Haar averaging retains exactly
$$
 v_i\in h\,\mathbf1_{i=j}+H(G_i),\qquad
 \sum_l n_l+\sum_i v_i\in H(G_0).
$$
After eliminating $n_1$ the CFO arguments $\sum n_l t_l+\sum v_i\tau_i$ are exactly the indicated coset, since every remaining integer choice is free. At strictly positive radii the other factors in each coefficient are strictly positive. Different index tuples have different angle monomials, whose coefficients can be extracted by multiplying by their conjugates and integrating over independent uniform angles. The denominator and observation density are strictly positive. Thus a single nonzero coefficient precludes almost-sure vanishing; conversely all zero coefficients give zero. Unit action optimization returns the modulus, and finite Fourier inversion by the geometric sum characterizes the uniform posterior. The maximal posterior class probability is at least $1/M_j$, with equality only at uniformity.

For $\Omega$ uniform on $[-\omega,\omega]$, $\omega>0$, the zero set is $(\pi/\omega)(\mathbb Z\setminus\{0\})$. With circle carrier, pilot time zero, local $C_M$ and payload times $\pi/\omega,M\pi/\omega$, both isolated first-harmonic sinc factors vanish. Yet only the first target is blind: the second has the bridge
$$
 \mathbb E\,[\overline S_2 Z_2\overline Z_1^{\,M}Y_1^{M-1}]
 =\sqrt{\gamma_2}\gamma_1^{M/2}\Gamma_1^{(M-1)/2}>0 .
$$
Independence and circular symmetry kill all positive analytic noise powers. With pilots at $0,2\pi/\omega$ and one $C_4$ target at $\pi/\omega$, the first harmonic is blind but the second is visible. Exact classification can improve while cosine cannot. Also a finite **carrier** group need not behave like a circle: a $C_2$ carrier, one pilot at $\pi/(2\omega)$ and one continuous target at that time plus $\pi/\omega$ let the coset reach zero, whereas a circle carrier would not.

**Posterior cache envelope and stability.** For query probabilities $\pi_j$ independent of the experiment write $u_j=\mathbb E[S_j\mid Y,Z]$. An $N$-label cache with actions $a_{kj}$ constrained to the stated compact unit alphabets has optimal cosine gain
$$
 \max_a\ \mathbb E\max_{k\le N}
       \sum_j\pi_j\operatorname{Re}(\overline a_{kj}u_j).
$$
Choose the smallest maximizing row, measurable by finitely many comparisons; conditioning shows no randomized encoder can exceed it. The maximum exists by compactness and bounded convergence. The posterior is invariant under the common carrier action by change of variables. For an estimated posterior $\widehat u$, every fixed score changes by at most $E=\sum\pi_j|\widehat u_j-u_j|$. Comparing the maximizing rows twice bounds true score regret by $2E$; if the best-to-second margin exceeds $2E$ the selected row is unchanged. These are pointwise inequalities, not solely expected ones. A visible first moment with unit-circle actions has positive gain from one bit for that query alone: one of its real or imaginary projections has positive expected absolute value, and two antipodal actions realize it. The bounded loss here is $1-\operatorname{Re}(\bar a S)$.

**Raw-window distinction.** A related synchronization identity concerns a *known candidate slot*, not the posterior sieve. For unit-modulus known preamble $p_j$ and samples $\sqrt\gamma\,p_j e^{i(\theta+j\Omega)}+W_j$, multiply by $\overline p_j$ and sum over each of $B$ disjoint length-$l$ segments, dividing each sum by $\sqrt l$. Each resulting noise is independently standard complex Gaussian; the squared mean moduli sum to
$$
 \gamma Bl\left|\frac1l\sum_{j=0}^{l-1}e^{ij\Omega}\right|^2
 =\gamma Bl\left|\frac{\sin(l\Omega/2)}{l\sin(\Omega/2)}\right|^2 ,
$$
using the geometric sum and continuous extension. Twice the total squared magnitude is the sum of squares of $2B$ independent variance-one shifted real normals, with total squared shift twice the displayed quantity. At a zero the statistic has exactly its noise-only law. For $|\Omega|l\le\pi$ the retained fraction is at least $4/\pi^2$ by concavity of sine on $[0,\pi/2]$ and $|\sin t|\le|t|$. This recovers the coherent-null and segmented-energy calculation without extrapolating to an entire overlapping search or to real-time latency.

<a id="eq8"></a>

### EQ8. Exact rate on private phase alphabets and a uniform circle comparison

Set $\Omega=0$, $G_0=\mathbb T$, one pilot of energy $\Gamma>0$ and $m$ equal-prior targets with common energy $\gamma>0$, independent symbols and actions in $C_M$ or all in $\mathbb T$ (subscript $\infty$). The requested index is uniform and jointly independent of the source, observations and all algorithmic randomness. Denote the EQ7 gain by $G^0_{M,m,N}$ or $G^0_{\infty,m,N}$. Write
$$
 d_{M,g}(z)=
 \frac{\sum_{u\in C_M}u e^{2\sqrt g\,\operatorname{Re}(\bar u z)}}
      {\sum_{u\in C_M} e^{2\sqrt g\,\operatorname{Re}(\bar u z)}},
 \qquad
 d_{\infty,g}(z)=e^{i\arg z}\frac{I_1(2\sqrt g |z|)}{I_0(2\sqrt g |z|)}
$$
with zero value at the origin. These are the posterior means in a single noisy alphabet experiment by expanding the Gaussian likelihood and using EQ2. Both are equivariant under the corresponding alphabet. Write $\mu_g=\mathbb E |d_{\infty,g}(\sqrt g+W)|$.

**Circle formulas.** The absolute private phases $e^{i\Theta}S_j$ are independent uniform and independent of the pilot phase by conditional translation. Thus
$$
 u_j=\overline{d_{\infty,\Gamma}(Y_1)}d_{\infty,\gamma}(Z_j).
$$
With one pilot at zero but general independent CFO, the same change of variables introduces just the factor $\overline{\chi(\tau_j)}$. At zero CFO the full gain is $\mu_\Gamma\mu_\gamma$. With $A_j=|d_{\infty,\gamma}(Z_j)|$ and independent uniform angles $T_j$ independent of the amplitudes,
$$
 G^0_{\infty,m,2}=\mu_\Gamma\mathbb E\left|m^{-1}\sum_j A_j\cos T_j\right|,
 \qquad
 G^0_{\infty,1,N}=\mu_\Gamma\mu_\gamma\,\frac N\pi\sin(\pi/N).
$$
Indeed conditional on the pilot its phase can be absorbed into the independent uniform angles. For two rows use $\max(x,y)=(x+y+|x-y|)/2$; both mean scores vanish. The coefficient of each independent symmetric projection inside the absolute difference can be increased to $2$, since averaging over its sign gives $\max(|x|,c|t|)$ at coefficient $c\ge0$. Antipodal rows attain this. For one target the integral of the best cosine over a gap of size $h$ between successive actions is $2\sin(h/2)$. Concavity and total gap $2\pi$ give equal spacing.

**Finite alphabet: an axis oracle costs asymptotically nothing at fixed $M$.** Give the encoder the line $e^{iM\Theta}$, choose any measurable $M$-th root $T$ of it, and put $H=e^{i\Theta}/T$. Conditional on the line, $H$ and the products $H S_j$ are independent uniform $C_M$ variables. The oracle moments are
$$
                  \overline q D_j,\qquad
 q=d_{M,\Gamma}(\bar T Y_1),\quad D_j=d_{M,\gamma}(\bar T Z_j).
$$
The marks $D_j$ are iid, independent of $q$. Root choice cancels in the product. To attain the oracle gain up to $o(1)$ as $m\to\infty$ for fixed $M$, substitute a root of the phase of $\sum Z_j^M$. The average tends to $\gamma^{M/2}e^{iM\Theta}$ in mean square by conditional independence, circular noise and finite $2M$-th moments. The root closest to the true one therefore converges in probability, and the product is unchanged by picking any root. Each $d_{M,g}$ is $2\sqrt g$-Lipschitz: its real two-dimensional derivative is $2\sqrt g$ times a covariance matrix of unit vectors, of operator norm at most one. Hence the average score-mark error is bounded by twice the root error times $\sqrt\Gamma |Y_1|+\sqrt\gamma\,m^{-1}\sum |Z_j|$. The latter has bounded second moment, and bounded root error tends to zero in mean square. Apply EQ7 stability to any codebook size. If the sum vanishes choose invariant fallback marks zero. This argument makes no uniform claim in $M$.

**Exact linear-rate envelope.** For $N=N_m$ with $(\ln N_m)/m\to R\in[0,\infty)$ the limiting gain is
$$
 \begin{aligned}
 \lim_m G^0_{M,m,N_m}
   &=\mathbb E_q F_q(R),&
 F_q(R)&=\inf_{\lambda>0}\frac{R+L_q(\lambda)}{\lambda},\\
 L_q(\lambda)&=\mathbb E_D\ln\left[\frac1M\sum_{a\in C_M}
        e^{\lambda\operatorname{Re}(\bar a\bar qD)}\right] ,
 \end{aligned}                                                    \tag{EQ8}
$$
for finite fixed $M$, with $q,D$ as in the oracle. For the circle, use the same infimum with $L_q(\lambda)=\mathbb E\ln I_0(\lambda |q| A_1)$ and $q=d_{\infty,\Gamma}(Y_1)$. By scaling $\lambda$, the circle limit equals
$$
      F_\infty(R):=\mu_\Gamma\inf_{\lambda>0}
             \frac{R+\mathbb E\ln I_0(\lambda A_1)}{\lambda}.
$$
For $M=2$ the real posterior is $\tanh(2\sqrt g\,\operatorname{Re} z)$, and the same scaling gives the factor $\mathbb E|q|$ times the infimum with $\mathbb E\ln\cosh(\lambda D)$. For a binary good/bad routing error gap $\Delta$, signed gain converts to error reduction by multiplication by $\Delta/2$.

**Proof of the envelope.** Condition on $q$. For a mark $D_j$, the exponential moment $Z_j(\lambda)$ inside the logarithm is obtained by averaging its action over Haar measure. For any *fixed* action the same moment results by multiplying the mark by a random group element. Independent such multipliers preserve the joint mark law. Conditional on the original marks the log of a sum of exponentials bounds the largest score times $\lambda$, and Jensen applied to the multipliers gives expected score per target at most
$$
            \frac{\ln N+\sum_j\ln Z_j(\lambda)}{m\lambda}.
$$
Average and take the infimum after the limit (or use the resulting bound for each $q$). For achievability draw all $N$ rows independently with independent uniform actions. Given marks, tilt the law of one row by the product of exponentials divided by their $Z_j(\lambda)$. The tilted mean per target tends in probability over the marks to $L'_q(\lambda)$, and $m^{-1}\sum\ln Z_j\to L_q(\lambda)$, by independence and boundedness for fixed $\lambda$. The conditional variance of the average score is at most $1/m$. On typical marks, a fixed small interval about $L'_q(\lambda)$ thus has untilted probability at least
$$
 \tfrac12\exp\{-m[\lambda L'_q(\lambda)-L_q(\lambda)+e]\}
$$
for any $e>0$ by choosing the interval and typicality errors sufficiently small. If $\lambda L'_q-L_q<R$, the chance that none of the rows succeeds tends to zero by $(1-x)^N\le e^{-Nx}$. The conditional lower limit is therefore at least $L'_q(\lambda)$ for each such $\lambda$.

To verify optimization, $L_q(0)=L'_q(0)=0$, and $L_q''$ is an expected tilted variance, strictly positive at every finite argument unless the projection is almost surely constant over the actions, in which case all scores vanish. Thus $\lambda L'_q-L_q$ increases continuously from zero. At a crossing with $R>0$ the infimum is $L'_q$ there, approached from below. Without a crossing it is the limiting derivative at infinity, since $L_q(\lambda)/\lambda$ is the average of the derivative. For $R=0$ let $\lambda\downarrow0$ and use the zero expected score of a fixed row. All normalized rewards are bounded, so the conditional comparison integrates over $q$. The **same** random codebook experiment works without decoder knowledge of $q$; some deterministic codebook does at least as well in expectation. This proves (EQ8); in particular $F_\infty(R)>0$ for $R>0$ by the strict variance argument.

**Uniform no-CFO limit.** For all $m,N$ and $M\ge2$,

<a id="eq8u"></a>

$$
 \left|G^0_{M,m,N}-G^0_{\infty,m,N}\right|
 \le \frac\pi M\left[3+2\sqrt{\Gamma(1+\Gamma)}
              +2\sqrt{\gamma(1+\gamma)}+2\gamma\right].          \tag{EQ8u}
$$
To see this, couple a Haar unit vector $U$ to its nearest root $U_M$ with displacement $\le\pi/M$. In the normalized tilted mean defining $d$, interpolate $U_t=(1-t)U+t U_M$ both in the numerator and the exponent $2\sqrt g\operatorname{Re}(\overline U_t z)$. Its derivative is the tilted mean displacement plus a covariance of $U_t$ with the derivative of the exponent. Cauchy–Schwarz gives
$$
 |d_{M,g}(z)-d_{\infty,g}(z)|\le (\pi/M)(1+2\sqrt g |z|).
$$
The circle map is also $2\sqrt g$-Lipschitz by the same covariance proof. Replacing both oracle factors by circle maps yields the observable product $\overline{d_{\infty,\Gamma}(Y_1)}d_{\infty,\gamma}(Z_j)$; its expected discrepancy is at most $(\pi/M)(2+2\sqrt{\Gamma(1+\Gamma)}+2\sqrt{\gamma(1+\gamma)})$ by second moments. This also bounds the distance to the true unassisted posterior by conditioning. Next couple the actual private symbols by nearest roots using the same carrier, pilot and noises. The circle proxy changes by at most $2\gamma\pi/M$. Finally rounding actions costs at most $\pi/M$. Take maxima using EQ7; each comparison is uniform in the codebook. The same comparison holds for the oracle. Thus the joint limit $m,M\to\infty$ here needs no growth condition relating them.

<a id="eq9"></a>

### EQ9. A noncommuting circle limit: a sharp acquisition scale with CFO

For the **iterated** limits in this section take $N=N_m$ independent of $M$ with $\ln N_m/m\to R\in(0,\infty)$. The simultaneous limit theorem allows the broader joint rate condition stated in it; that condition alone would not fix the rate along a row with $M$ held constant.

This is a different experiment from EQ8u. The pilot of energy $\Gamma>0$ is at time $0$. For each $t=0,1,\sqrt2$ there are $m$ independent private symbols in $C_M$ observed at that time, with common energy $\gamma>0$. The carrier is circle Haar, $\Omega$ uniform on $[-\pi,\pi]$, and all independence conventions are as in EQ7. The query index is independent of the source, observations and algorithmic randomness and uniform among the $m$ symbols at **time 1 only**; the other two groups are available to the encoder, not extra pilots. Actions are in $C_M$. Denote the optimal $N$-label gain by $G_{M,m,N}$. In the all-circle experiment the gain is identically zero for every $m,N$ by (EQ7).

Put $R_\gamma=|\sqrt\gamma+W|$ and define the harmonic power and normalized acquisition budget
$$
 v_k=\mathbb E\left[\left(\frac{I_k(2\sqrt\gamma R_\gamma)}
                              {I_0(2\sqrt\gamma R_\gamma)}\right)^2\right],
 \qquad A_{M,m}=\frac{m v_M}{M^2}.
$$
As $k\to\infty$ at fixed $\gamma$,

<a id="eq9a"></a>

$$
 v_k\ \sim\ 2\sqrt\pi\,(\gamma k)^{1/4}
       e^{3\gamma/2-2\sqrt{\gamma k}}\,\frac{\gamma^k}{k!}.       \tag{EQ9a}
$$

**Theorem.** Along every sequence $M,m\to\infty$ with $\ln N/m\to R\in(0,\infty)$ and fixed positive energies,

<a id="eq9b"></a>

$$
 \begin{aligned}
 G_{M,m,N}\longrightarrow0
        &\quad\Longleftrightarrow\quad A_{M,m}\longrightarrow0,\\
 G_{M,m,N}\longrightarrow F_\infty(R)
        &\quad\Longleftrightarrow\quad A_{M,m}\longrightarrow\infty .
 \end{aligned}                                                     \tag{EQ9b}
$$
On any compact subinterval of $0<A_{M,m}<\infty$, the gain stays bounded away from both zero and $F_\infty(R)$ for large $M,m$. EQ9 alone does not identify the interior profile; see [CL3](#cl3) and [CL7](#cl7). Constants below may depend on $\Gamma,\gamma$ and, for the positive-rate lower bound, on $R$. The factor $M^2$ beyond the inverse harmonic power is an alias-resolution cost for this particular time geometry.

#### Harmonic power and a uniform angular comparison

For a single group of private symbols at noiseless common phase $\phi$, averaging the symbol makes the radius law independent of $\phi$, with squared radius density $e^{-x-\gamma}I_0(2\sqrt{\gamma x})$ for $x>0$ by polar integration. Write $a_k(r)=I_k(2\sqrt\gamma r)/I_0(2\sqrt\gamma r)$. Relative to this radius law times a uniform angle $\theta$, the observation density is
$$
 p_\alpha(r,\theta)=1+2\sum_{l\ge1}a_{lM}(r)\cos(l(M\theta-\alpha)),
 \qquad \alpha=M\phi .
$$
In particular $B(Z)=a_M(|Z|)e^{iM\arg Z}$ has mean $v_M e^{i\alpha}$ and second absolute moment $v_M$. All $0\le a_k\le1$ by their integral formulas.

We prove (EQ9a). Let $X$ have density $e^{-x}x^k/k!$ on $x>0$, and put
$$
 B_k(x)=\sum_{j\ge0}\frac{(\gamma x)^j k!}{j!(k+j)!}.
$$
Then $1\le B_k(x)\le e^{\gamma x/(k+1)}$ and
$$
 v_k=e^{-\gamma}\frac{\gamma^k}{k!}
       \mathbb E\left[\frac{B_k(X)^2}{I_0(2\sqrt{\gamma X})}\right].
$$
By integration $X$ has mean and variance $k+1$ and moment generating function $(1-t)^{-(k+1)}$ for $t<1$. Hence $X/k\to1$ in probability, $(X-k)/\sqrt k$ is bounded in probability, and $B_k(X)\to e^\gamma$ in probability by the series bounded on $X\le2k$ by the summable series for $e^{2\gamma}$. Further $I_0(t)\sim e^t/\sqrt{2\pi t}$ by substituting $z=\sqrt t\,\theta$ in the integral: $1-\cos\theta\ge2\theta^2/\pi^2$ on $[-\pi,\pi]$ gives an integrable Gaussian majorant, and the limit integrand is $e^{-z^2/2}$. The Gaussian integral follows by squaring and polar integration.

Divide $B_k(X)^2/I_0(2\sqrt{\gamma X})$ by $2\sqrt\pi(\gamma k)^{1/4}e^{-2\sqrt{\gamma k}}$. The result differs from
$$
             e^{2\gamma}\exp[-\sqrt\gamma(X-k)/\sqrt k]
$$
by a term tending to zero in probability: use $\sqrt X-\sqrt k=(X-k)/(\sqrt X+\sqrt k)$. This convergence of the difference holds in mean as well. Indeed the normalized quantity is bounded by a constant times
$$
 ((1+X)/k)^{1/4}\exp(2\gamma X/(k+1))
                      \exp(2\sqrt\gamma\,|X-k|/\sqrt k).
$$
Each factor has bounded sixth moments for large $k$: the first by the second moment of $X/k$, the others by the displayed moment generating function and $-\ln(1-z)=z+O(z^2)$, splitting the absolute value into two signs. Hölder thus bounds the second moment of the product and likewise that of the comparison expression. Cauchy–Schwarz on the small exceptional event proves convergence in mean. Finally $\mathbb E\exp[-\sqrt\gamma(X-k)/\sqrt k]\to e^{\gamma/2}$ by the second-order expansion of the same generating function. This proves (EQ9a).

For all sufficiently large $M$, uniformly in $\alpha$ and real $u$,

<a id="eq9c"></a>

$$
 \int\big(\sqrt{p_{\alpha+u}}-\sqrt{p_\alpha}\big)^2
                   \le C_\gamma v_M u^2 .                       \tag{EQ9c}
$$
All integrals here use the reference radius-angle law. On $r\le M/(12\sqrt\gamma)$ the series in EQ2 gives $a_k(r)\le(\sqrt\gamma r)^k/k!$, and $k!\ge(k/e)^k$ by summing $\ln j$ against its integral. Thus $a_{lM}\le(1/4)^{lM}$ and $p_\alpha\ge1/2$. Squaring the derivative in $\alpha$ of $\sqrt p$ and integrating over the angle by orthogonality bounds the contribution by $C\sum_{l\ge1}l^2 v_{lM}\le C'v_M$. The last comparison follows from (EQ9a): the ratio of consecutive $v_k$ tends to zero, so the tail from $2M$ even after a factor $k^2$ is $o(v_M)$. On the remaining radii use the original positive Gaussian mixture: each component log derivative in $\alpha$ has absolute value at most $2\sqrt\gamma\,r/M$, and so does their mixture. Its contribution to the squared root-density derivative is bounded by $\gamma M^{-2}\mathbb E[R_\gamma^2\mathbf1_{R_\gamma>M/(12\sqrt\gamma)}]$. This is $O(e^{-c_\gamma M^2})$ by the Gaussian tail and Cauchy–Schwarz, hence $o(v_M)$ by (EQ9a) and $M!\le M^M$. Integrate the derivative along the shift and use Cauchy–Schwarz. This proves (EQ9c) without dividing by a uniformly positive density in the tails.

For densities $f,g$ let $H^2=\int(\sqrt f-\sqrt g)^2$ and affinity $J=\int\sqrt{fg}=1-H^2/2$. Affinities multiply for products, so $m$ observations have squared distance at most $m H^2$. Moreover $\int|f-g|\le2H$ by Cauchy–Schwarz. We use both comparisons.

#### Aliases force blindness below the scale

Let $P_j+Q_j\sqrt2=(1+\sqrt2)^j$, $j\ge1$. These are positive integers by expansion; $Q_1=1,\ Q_2=2,\ Q_{j+2}=2Q_{j+1}+Q_j$, so consecutive denominators have ratio at most $3$, and $|P_j-\sqrt2 Q_j|=(1+\sqrt2)^{-j}\le1/Q_j$. Write $A=A_{M,m}$. If $A\to0$, choose one such $Q$ within a factor three below $M\max(M^{-1}, A^{1/6})$. Put $h=2\pi Q/M\to0$.

For any decision rule and a specified target at time 1, let $g(v)$ be the conditional expected complex score $\mathbb E[\bar a S\mid\Omega=v]$, defined by the channel for all real $v$; $|g|\le1$. Compare $v+h$ with $v$ by rotating every time-1 symbol by $e^{-ih}\in C_M$. All observations outside the $\sqrt2$ group then have the same law, and the target itself picks up $e^{-ih}$. Conditional on the carrier, the $\sqrt2$ group changes its normalized phase by $2\pi(\sqrt2 Q-P)$ modulo $2\pi$. By (EQ9c) and the product comparison,
$$
              |g(v+h)-e^{-ih}g(v)|
                      \le C\sqrt{m v_M}/Q .
$$
This holds for every rule, without a cache restriction. Partition $[-\pi,\pi]$ into $L=\lfloor 2\pi/h\rfloor$ successive intervals of length $h$ and a remainder. On the $l$-th full interval, iterating the inequality gives the first interval's score times $e^{-ilh}$ with error at most $l C\sqrt{m v_M}/Q$ (number from zero). Since $|\sum_{l=0}^{L-1}e^{-ilh}|\le\pi/2$ for $0<h\le\pi$ by the geometric sum and $2\pi-Lh<h$, the averaged absolute complex **mean** is bounded by
$$
 C'\left(Q/M+\sqrt{m v_M}\,M/Q^2\right)
             \le C''(M^{-1}+A^{1/6}).
$$
This proves the zero-gain implication and also covers fixed $m$ as $M\to\infty$. The estimate bounds the modulus *after* averaging $v$, not the mean modulus.

#### A harmonic product obtains strictly positive gain

Suppose $A\ge a_0>0$. Choose $j$ with $(1+\sqrt2)^{j-1}< M\le(1+\sqrt2)^j$. With signs chosen from the conjugate identity above there are integers $p,q$ of absolute size at most $C M$ satisfying
$$
           \lambda_M=M(p+\sqrt2 q)\in[1/(1+\sqrt2),1].
$$
Use respectively $r_0=-p-q,\ r_1=p,\ r_{\sqrt2}=q$ as powers. From at most the first $\lfloor m/2\rfloor$ observations of each group with $r_t\ne0$, make $|r_t|$ disjoint equal batches of size $\lfloor\lfloor m/2\rfloor/|r_t|\rfloor$, discarding leftovers. The size is at least $m/(4|r_t|)$ for large $M$, since $m\ge a_0 M^2$. In each batch average $B(Z)/v_M$, conjugating if $r_t<0$. Conditional on carrier and frequency, every factor has unit-modulus mean and second absolute moment at most $1+4|r_t|/(m v_M)$. Their independent product $B_*$ therefore satisfies
$$
 \mathbb E[B_*\mid\Theta,\Omega]=e^{i\lambda_M\Omega},\qquad
 \mathbb E[|B_*|^2\mid\Theta,\Omega]\le
        \exp(4\sum_t r_t^2/(m v_M))\le e^{C/A}.
$$
For each unused time-1 target the observable $T_j=Z_{1,j}\overline{Y_1}\overline{B_*}$ obeys
$$
 \mathbb E[\overline S_{1,j}T_j]
 =\sqrt{\gamma\Gamma}\,\frac{\sin(\pi(1-\lambda_M))}{\pi(1-\lambda_M)}
 \ge c_{\gamma,\Gamma}>0,\qquad
 \mathbb E|T_j|^2\le (1+\gamma)(1+\Gamma)e^{C/A},
$$
using the continuous value at zero. By conditional expectation and Cauchy–Schwarz the posterior satisfies $\mathbb E|u_j|\ge\mathbb E|u_j|^2\ge c' e^{-C/A}$. Choose four actions nearest the four cardinal directions. For $M\ge8$ the best projection is at least $\cos(3\pi/8)|u_j|$. Store the best action for each of $\min(\lfloor m/2\rfloor,\lfloor\log_4 N\rfloor)$ unused targets; take a fixed action elsewhere. This fits the label constraint and covers a positive asymptotic fraction for $R>0$. The posterior rule is invariant; the harmonic product is a witness to observability, not an additional stored real variable. We obtain $G_{M,m,N}\ge c_R e^{-C/A}$ on such sequences, proving the converse of the zero-gain assertion.

#### Alignment above the scale and a strict deficit at bounded budget

Give an oracle the line $e^{iM\Theta}$ and the frequency. After derotation the target marks are exactly those in EQ8, and auxiliary groups add no information about the residual sign or root $H$: multiplication by $H$ preserves their product-uniform alphabets independently. The oracle gain differs from $G^0_{\infty,m,N}$ by $O(1/M)$ by EQ8u. To approach it without the oracle, average $B(Z)/v_M$ in each group and normalize to unit modulus. Conditional on the nuisance each estimate of $e^{iM(\Theta+t\Omega)}$ has expected chord error $\le2/\sqrt{m v_M}$, since projection to the unit circle at most doubles distance to a unit target. Use ratios with the group at zero and fit $\widehat\Omega\in[-\pi,\pi]$ by minimizing maximum chord error to
$$
              v\longmapsto (e^{iMv}, e^{i\sqrt2 M v}).
$$
The smallest minimizer is measurable: minima over compact subintervals are limits of countable dense evaluations, and equality of such a minimum with the overall minimum tests whether a minimizer lies there. Use a fixed invariant fallback if a group sum is zero, a null event since each summand has a continuous angle and positive modulus almost surely. The fitted pair differs from the true pair in expected maximum chord distance by at most $C/\sqrt{m v_M}$ by triangle inequality.

For $v,v'\in[-\pi,\pi]$ let $x=M|v-v'|/(2\pi)\le M$ and $\delta$ the pair distance. Distances of $x,\sqrt2 x$ to integers are $\le\delta/4$ by the sine chord bound. If the nearest integer $k$ to $x$ is zero then $|v-v'|\le\pi\delta/(2M)$. Otherwise $1\le k\le M$, and for the integer $l$ nearest $\sqrt2 k$,
$$
 \frac1{4M}\le\frac{|2k^2-l^2|}{\sqrt2 k+l}
       =|\sqrt2 k-l|\le(1+\sqrt2)\delta/4 .
$$
Here $2k^2=l^2$ is impossible by repeatedly dividing both integers by two. It follows that $|v-v'|\le C M\delta$ in all cases. Consequently $\mathbb E|\widehat\Omega-\Omega|\le C/\sqrt A$. Use the EQ8u observable circle product on the target after derotation by $\widehat\Omega$. Relative to true derotation the mark changes by at most $|\widehat\Omega-\Omega|$ by exact equivariance of the circle map. Relative to the oracle this adds to the previous $O(1/M)$ approximation. Selecting the best row under these marks therefore gives
$$
             G_{M,m,N}\ge G^0_{\infty,m,N}-C/M-C/\sqrt A
$$
by EQ7. The same argument with the estimated line as well as frequency gives convergence to the finite-$M$ oracle for each fixed $M$ as $m\to\infty$: use a root of the normalized group-zero estimate, then the bounded second-moment and Lipschitz proof in EQ8 with the angle error also tending to zero. Hence taking $m\to\infty$ first at fixed $M$ and then $M\to\infty$ gives $F_\infty(R)$, whereas the reverse order gives zero.

For strict loss at bounded $A$, take the largest Pell denominator $Q\le M/2$ and $h=2\pi Q/M\in[\pi/3,\pi]$. Reveal the line to the encoder. Pair the prior intervals $[-\pi,-\pi+h)$ and $[-\pi+h,-\pi+2h)$ by translation by $h$, revealing the lower member $v$ but not the branch within each pair; reveal the exact frequency elsewhere. The paired mass is $h/\pi$. Given a pair and line, the pilot and the groups at 0 and 1 have the same distribution under the two branches. Indeed, with branch $b'\in\{0,1\}$ the target symbols in the signal frame are $H e^{ib'h} S_j$, again iid uniform independent of $H,b'$. Only the $\sqrt2$ group distinguishes the branches, with densities $f,g$ conditional on the line and pair, independent of these other observations. By (EQ9c) its affinity satisfies
$$
 J(f,g)\ge (1-C v_M/M^2)^m\ge e^{-C' A}
$$
for large $M$. For posterior branch probability $z=g/(f+g)$ under their equal mixture,
$$
 \mathbb E[z(1-z)]=\tfrac12\int\frac{fg}{f+g}
                 \ge J(f,g)^2/4,\qquad
 1-|1-z+ze^{-ih}|\ge2\sin^2(h/2)z(1-z),
$$
the first by Cauchy–Schwarz and the second by squaring.

In the oracle posterior $\bar qD_j$ of EQ8, using the lower member to derotate, the branch uncertainty multiplies **every** target mark by $1-z+ze^{-ih}$. Conditional on the line, pair, pilot and $z$, the $D_j$ are iid with the same law as in EQ8. Couple each to a circle mark by nearest-root coupling and the tilted-mean bound of EQ8u; the mean absolute discrepancy per mark is $O(1/M)$. For circle marks a common phase is irrelevant by rotational invariance. Thus for any $N$-row codebook the conditional expected maximal score is at most
$$
       |q|\,|1-z+ze^{-ih}|\,G^0_{\infty,m,N}/\mu_\Gamma+O(1/M).
$$
Here $\mu_\Gamma>0$ by the positive Bessel series, and division removes the independent mean pilot amplitude in the circle formula. The marks are independent of the pilot and branch data in this frame, $\mathbb E|q|=\mu_\Gamma+O(1/M)$ by the same coupling, and off the paired set the multiplier is one. Averaging gives
$$
               G_{M,m,N}\le (1-c e^{-C A})G^0_{\infty,m,N}+O(1/M)
$$
with $c,C>0$. Together with the alignment lower bound and the positive-rate limit in EQ8 this proves (EQ9b), including its converse implications by subsequences. No inference here gives a universal continuum law for arbitrary pilot times, common clocks, channel memory, hard quantizers or additive phase noise.

#### A finite-scale check

At $\gamma=1$ the outward enclosures include
$$
  0.00608<v_4<0.00627,\qquad
  1.007\cdot10^{-6}<v_8<1.035\cdot10^{-6},\qquad
  2.67\cdot10^{-16}<v_{16}<2.74\cdot10^{-16}.
$$
These are powers, not gains or critical constants. For $b_k(x)=\sum_{j\ge0}x^j/[j!(j+k)!]$ the integrand defining $v_k$ is $e^{-1-x}x^k b_k(x)^2/b_0(x)$. On $[0,100]$ the certificate uses width $1/64$ bins, evaluating increasing factors at opposite ends for numerator and denominator. The exponential mass is differenced at endpoints. After term 42 each series tail is no larger than its last retained term since the ratio is below $1/2$. Beyond the bins the original squared ratio is at most one, and $\Pr(|1+W|>10)\le e^{-81}$. As a cross-check, for $Z=1+W$, $1=\mathbb E Z^k=\mathbb E[R_1^k a_k(R_1)]$ by circular noise and the conditional angle law. Thus $v_k\mathbb E R_1^{2k}\ge1$ by Cauchy–Schwarz; expanding $(1+W)^k(1+\bar W)^k$ and using $\mathbb E|W|^{2j}=j!$ gives $\mathbb E R_1^{2k}=k!\sum_{j=0}^k\binom{k}{j}/j!$.

**Verification boundary.** The exact and interval checks in `repro/check_quotient.py` exercise finite instances of the quotient transform, information contraction, coding budgets, gauge comparison, harmonic classes, cache and phase calculations, moment identities and alias controls. They are not asymptotic proofs, a receiver implementation or a formalization in a theorem prover.

<a id="eq10"></a>

### EQ10. A uniform Gaussian affinity and a resolved error window

Use the EQ9 experiment. Write $H^2$ with the unhalved convention in EQ9, and $J_1$ for the one-observation affinity. At fixed $\gamma>0$ we have, **uniformly in $\alpha,u$** as $M\to\infty$,
$$
 H^2(p_{\alpha+u},p_\alpha)=(2+o(1))v_M\sin^2(u/2),\qquad
 J_1^m=\exp\{-(1+o(1))m v_M\sin^2(u/2)\}. \tag{EQ10}
$$
At multiples of $2\pi$ both identities are read exactly, not as a ratio. The second error is relative in the exponent and does not assert additive convergence of the exponent when $m$ is large.

**Proof.** In the central region $r\le M/(12\sqrt\gamma)$ used in EQ9, both densities relative to the fixed reference equal $1+O(4^{-M})$ uniformly. Thus the denominator $(\sqrt p+\sqrt{p'})^2$ in the squared-root difference identity is $4(1+O(4^{-M}))$. Angle orthogonality gives the exact angular average
$$
 E_\theta (p'-p)^2=8\sum_{l\ge1}a_{lM}(r)^2\sin^2(lu/2).
$$
The $l=1$ term integrates over this region to $8(v_M-o(v_M))\sin^2(u/2)$ by the radial tail bound. The rest is $o(v_M)\sin^2(u/2)$ since $|\sin(lu/2)|\le l|\sin(u/2)|$ and $\sum_{l\ge2}l^2v_{lM}=o(v_M)$ by the consecutive ratio in EQ9a. On the discarded radii reduce $u$ to $[-\pi,\pi]$. The same mixture derivative calculation bounds their contribution by
$$
 \pi^2\gamma M^{-2}\,E[R_\gamma^2 1_{\{R_\gamma>M/(12\sqrt\gamma)\}}]\sin^2(u/2)
 =o(v_M)\sin^2(u/2),
$$
since $u^2\le\pi^2\sin^2(u/2)$ there. This proves the first equivalent. Substitute $J_1=1-H^2/2$ and expand its logarithm for the second. As a separate check, for *every* $M$ testing the mean difference of the mark $B$ against $\sqrt{p'}-\sqrt p$ by Cauchy–Schwarz gives $v_M\sin^2(u/2)\le H^2$, since $\int |B|^2(\sqrt{p'}+\sqrt p)^2\le4v_M$.

<a id="eq10a"></a>

**EQ10a (exponential window).** Under EQ9's positive-rate hypothesis, if $A\to\infty$ but $A=o(\ln M)$, then
$$
       G^0_{\infty,m,N}-G_{M,m,N}=\exp(-\Theta(A)). \tag{EQ10a}
$$
The comparator is the **same finite $m,N$ no-CFO circle gain**, not its limiting value. Here is a proof with constants.

For the paired oracle take the largest Pell $Q\le M/2$ with numerator $P$. Then $Q\ge M/6$, and $|P-\sqrt2 Q|=1/(P+\sqrt2 Q)$ implies
$M|P-\sqrt2 Q|\le 6/(2\sqrt2)+o(1)$.
At shift $u=2\pi(\sqrt2 Q-P)$ the squared product affinity is at least $\exp[-(9\pi^2+o(1))A]$. The paired mass is at least $1/3$, $\sin^2(h/2)\ge1/4$, and the expected posterior variance is at least the squared affinity divided by four. Thus the deficit comparison in EQ9 yields
$$
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \ge\ G^0_{\infty,m,N}\exp[-(9\pi^2+o(1))A]/24-O(1/M).
$$
This lower bound also verifies the strict gap for each bounded range of $A$.

For the other direction, condition on the carrier and frequency. Each centered real or imaginary part $X$ of $B$ has $|X|\le2$, $EX^2\le v_M$. For $|t|\le1/2$, $E e^{tX}\le\exp(t^2v_M)$ by $e^x\le1+x+x^2$ on $[-1,1]$ (sum the absolute remainder from the quadratic term). For each of the six means use the two signs of $t=1/(64M)$ to bound deviations exceeding $v_M/(32M)$. By independence within each group and a union bound, all six pass except with probability at most $12e^{-A/4096}$. On the good event normalization, taking ratios, and least-maximum-error fitting give maximum fitted chord discrepancy $\delta\le8\sqrt2/(32M)$. As $8\sqrt2(1+\sqrt2)<32$, this excludes the nonzero-nearest-integer case in EQ9's inverse. Thus $|\widehat\Omega-\Omega|\le\pi\delta/(2M)$ there. The unconditional bound $E\delta=O((mv_M)^{-1/2})$ still holds by the mean-square estimate. On the exceptional set use $2\pi$ instead. The proxy and codebook comparison now gives
$$
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \le\ O(1/M)+O(1/(M\sqrt{m v_M}))+O(e^{-A/4096}).
$$
In the stated window the polynomial remainders are negligible, and the comparator tends to the strictly positive $F_\infty(R)$. This proves the claim. The $O(1/M)$ comparison alone cannot resolve very small deficits. The sharper Gaussian reduction of [CL1](#cl1) gives access both to the interior window and to the two contributions in [CL5](#cl5), under the growth assumptions stated there.

---

<a id="physical"></a>

## Theorem III-B. A joint physical law: pilots alter the rate needed for a protected edit

Here a frame is not a separate accuracy checkbox. It multiplies the very score that is revised. The pilot posterior therefore enters the **minimum label rate**, even though the pilots are taken after archiving. We first prove the general transformation and then solve a contact where both protected classification and revision bind.

<a id="gx1"></a>

### GX1. Editing in an unknown output frame

Keep FW1–FW3 with the following changes.

* The two primary banks are observed and accessed through independent raw cells as in EQ4. The MAP crossover is denoted by $\vartheta$ to distinguish it from the calibration correlation $\beta$. Assume a pathwise invariant binary symmetric MAP statistic only for the upper bound. A noiseless observable quotient is included by $\vartheta=0$. Given the raw banks no side tape additionally reveals the latent signs or sensor noises. Such information would have to be included in the declared experiment.
* The calibration signs are still observed at encoding, iid and independent of the banks and sensor randomness. As in FW1 the primary transcript is frozen before the calibration panel, and the protected paid vote cannot see a new frame. After both decisions, a fresh frame $g$ is uniform on $G=C_M$ or $U(1)$ and independent of everything so far. Up to $P$ pilots are available **only for the revision**, each $\sqrt{\Gamma}\,g+W$ with independent proper complex standard noise. Use integer $P\ge0$ and $\Gamma>0$.
* The revised target for the polarity request is now the complex number $yB_i Z_i g$. The scalar unit response in FW1 is replaced by a disk $|v|\le\lambda$ in the complex plane, $0\le\lambda\le1$. The unedited service is frozen exactly. A concrete linear implementation uses a protected coordinate fixed at zero and two orthogonal free real components with Euclidean output and shared radius $\rho_{\rm edit}=\lambda$. The admissible ideal reader supports a fixed measurable rule of the accessible transcript, including pilots, with that pointwise cap. The editor selects the response law for the requested polarity, not an offset indexed by any unobserved variables. For $\lambda=1$ this is ordinary estimation of a unit phasor under squared error. No extra amplitude can help. Only the output and its pilot input transform with this fresh frame. The old raw cells may independently carry their own nuisance action.

Put $s_g=P\Gamma$ and, for $P>0$, let $U$ be the pilot sum divided by $\sqrt P$. Given $g$, $U$ has law $\sqrt{s_g}g+W$. Write
$$
 Q_g=E(g\mid U),\qquad V=|Q_g|,\qquad \Delta_g=1-E V^2 .
$$
Take $Q_g=0$ at zero pilots. For the circle, $Q_g$ has the phase of $U$ and magnitude $I_1(2\sqrt{s_g}|U|)/I_0(2\sqrt{s_g}|U|)$. For finite $G$ it is the mean of the roots weighted by $\exp(2\sqrt{s_g}\operatorname{Re}(\overline U g))$. Both follow by expanding the joint Gaussian log density, which depends on $g$ only through this sum. The posterior mean transforms pathwise, including zero, since the prior is uniform.

In FW2 replace each $\psi(x)$ by
$$
 \psi_G(x)=E\,\psi(|x|V). \tag{GX1}
$$
There are no other changes to the posterior menu. **Proof.** For any rule stopped earlier, providing all $P$ pilots permits simulating it. The full posterior mean of the target is $yB_i\, E(Z_i\mid\text{panel transcript})\,Q_g$ by independence. Radially project this vector to the allowed disk; this minimizes $1-2\operatorname{Re}(\overline v\,E[\mathrm{target}\mid\mathrm{data}])+|v|^2$ and gives GX1. The rule is equivariant and its frame-conditional loss is constant, so the Haar Bayes value also solves the worst-frame problem. It can be implemented with a fixed radial map, a measurable function of the record returning its posterior coefficient and a common polarity switch. In the FW5–FW6 construction the coefficient table before pilots is finite; arbitrary raw records need not have finitely many posterior values. The pilots neither identify an old nuisance nor retroactively improve the protected vote. $\square$

For all $|x|\le1$,
$$
 \lambda x^2\Delta_g\le\psi_G(x)-\psi(x)\le x^2\Delta_g .
$$
Indeed the negative derivative of $\psi(\sqrt{u})$ in $u\in(0,1)$ is $\min(1,\lambda/\sqrt{u})\in[\lambda,1]$. In particular at $\lambda=1$ and $P>0$,

<a id="gx1a"></a>

$$
 \psi_G(x)=1-(1-\Delta_g)x^2,\qquad
 T_{\rm eff}=1-\frac{1-T}{1-\Delta_g}.
 \tag{GX1a}
$$
The entire calibration rate formula is exactly FW3 with tolerance $T_{\rm eff}$ instead of $T$. With no frame information the conditional expected squared target loss is at least one; at $s_g=0$ use $\Delta_g=1$ directly. Even a perfect calibration record cannot meet $T<\psi_G(1)$. For $P>0$ the correlation $E[g\overline U]=\sqrt{s_g}$ implies $E V^2>0$.

<a id="gx2"></a>

### GX2. Frame loss in both resolution regimes

Let $\mathsf Q(z)$ be the upper tail of a real standard normal. For $G=U(1)$,
$$
 \Delta_g\asymp(1+s_g)^{-1},\qquad
 s_g\Delta_g\longrightarrow\tfrac12 \quad(s_g\to\infty).
 \tag{GX2}
$$
For $G=C_M$, $M\ge2$, put $u=\sin(\pi/M)$, $x=s_g u^2$. With **absolute** comparison constants,

<a id="gx2a"></a>

$$
 \Delta_g\asymp
 \begin{cases}
 (1+s_g)^{-1},&x\le1,\\
 u^2 e^{-x}/(1+\sqrt x),&x\ge1 .
 \end{cases} \tag{GX2a}
$$
The formulas agree in order at the interface. They concern posterior squared error, not probability of a wrong phase cell.

**Proof.** The posterior mean has risk $\Delta_g$ by expanding the square, constant for all frames. Compare two possible frames at chord separation $2v$. Classifying by which is closer to the estimate incurs loss at least $v^2$ on a misclassification. The smallest equal-prior classification error is $\mathsf Q(\sqrt{2s_g}\,v)$: compare the two Gaussian densities by projection on their mean difference, whose real noise variance is $1/2$. Thus $\Delta_g\ge v^2\mathsf Q(\sqrt{2s_g}\,v)$ for every available chord. An upper bound is $\min(1,1/s_g)$ by using zero or $U/\sqrt{s_g}$.

On the circle take $v=1/\sqrt{1+s_g}$. For $C_M$ at $x\le1$, if $u\ge1/(2\sqrt{1+s_g})$ take $v=u$; otherwise take the first $\sin(j\pi/M)$ reaching $1/(2\sqrt{1+s_g})$ on the increasing half. This is possible since the largest sine there is at least $1/2$ and each increment is at most $u$, by subtraction of the sine values. In either case $s_g v^2\le1$, giving the claimed lower order.

At $x\ge1$ take the adjacent pair for the lower bound. A nearest-root decision gives an upper bound
$$
 8\sum_{j=1}^{\lfloor M/2\rfloor}
        v_j^2 \mathsf Q(\sqrt{2s_g}\,v_j),\quad v_j=\sin(j\pi/M),
$$
since choosing a wrong candidate requires it to beat the truth in their pair comparison, with at most two candidates per distance. For $z\ge0$, $\mathsf Q(z)\asymp e^{-z^2/2}/(1+z)$: integrate over the next $1/(1+z)$ for the lower bound and use the first tail moment divided by $z$ at $z\ge1$ for the upper bound. The first term has the asserted order. For $j\ge2$, $(2/\pi)ju\le v_j\le ju$ by the chord bound for sine and the increment inequality. Relative to the first term, the remaining sum is at most an absolute constant times $\sum_{j\ge2} j^2 \exp[-(4j^2/\pi^2-1)]$, which converges.

Finally on the circle let $\hat g=U/|U|$ except at zero. At true frame one, $\sqrt{s_g}(\hat g-1)\to i\operatorname{Im}W$ pointwise, bounded in modulus by $2|W|$ by nearest-point projection onto the circle. Integrating the square (or truncating the Gaussian tail first) gives limiting scaled risk $1/2$. The excess over posterior mean risk is $E(1-V)^2$ by orthogonality. Since $1-V=E(|g-\hat g|^2|U)/2$, its squared mean in this expression is at most $E|g-\hat g|^4/4=O(s_g^{-2})$. This proves the exact constant. $\square$

<a id="gx3"></a>

### GX3. The sensor and the correction compete for a single archive

In entropy expressions below $M$ is the label and $W=(M,R)$ the free record as in FW1; the subscript in $C_M$ denotes a group order and the noise in GX1 is a fresh Gaussian, not that record. Use $p,q,k_0,\gamma$ in the range of FW4, and let $\mathsf R_G$ be FW3 with the edit function GX1. For **every** feasible joint code, with $c_s=c(1-2\vartheta)$ as in EQ3,
$$
 r\ \ge\ \mathsf R_G+
 \max\left\{\frac{r_{\rm pair}(p,q)}{c_s},\
     r_{\rm pair}(p,q)+c_\gamma\frac{\ln(e k_0)}{k_0}\right\}.
 \tag{GX3}
$$
Zero $c_s$ gives impossibility since $r_{\rm pair}>0$. If $\vartheta$ is sufficiently small, a matching upper bound for the invariant symmetric MAP case at large $n,k_0$ (denote the infimum rate by $r^*$) is

<a id="gx3a"></a>

$$
 r^*\le \mathsf R_G+
 r_{\rm pair}\left(\frac{p-\vartheta}{1-2\vartheta},
                   \frac{q-\vartheta}{1-2\vartheta}\right)
 +O(\ln(e k_0)/k_0).
 \tag{GX3a}
$$
For this upper bound take fixed feasible menu parameters, with $D>0$ and $T>\psi_G(1)$; the uniform moving regime of GX4 is stated separately. In particular the excess over $r_{\rm pair}(p,q)+\mathsf R_G$ is of order $\vartheta+\ln(e k_0)/k_0$. A fixed-action impossibility or a failure to observe the calibration signs at encoding is not covered by this construction.

**Proof.** Write $O=(O_1,O_2)$ for the raw banks and $S=(S_1,S_2)$ for their latent signs. Given $O,W$, a pre-panel record can be simulated without the calibration signs, so FW4b applied with $O$ in place of the primary data proves $H(M|O,R)\ge n\mathsf R_G$. Hence
$$
 I(O;M|R)\le n(r-\mathsf R_G).
$$
Conditional on $O$, the encoder is still a channel independent of $S$, since the calibration signs and coins are independent of the primary experiment. Use the two triangular applications of EQ3 from EQ4, now retaining the actual mutual-information cost. This gives
$$
 n[2\ln2-h(D_0)-h(D_n)]\le c_s I(O;M|R).
$$
Here $D_0,D_n$ are evaluated on the latent targets using zero or all raw survivor cells. This proves the first term. Replacing the conditional cost $I(O;M|R)$ by the nominal label cap at this step would erase the correction charge.

For the second term pre-sample a table $T'$ of all cells for the two possible signs independently of $S,Z^n,R$, as in EQ4. Simulate the same code and readers. Conditional on $S,T',W$ the actual pre-panel record can still be simulated; importantly the **reader need not see** the table. Thus $H(M|S,T',R)\ge n\mathsf R_G$ by the same information argument evaluated at the original posterior. For a lower bound only, give the table to the primary comparator; the optimal endpoint errors can only improve and the deployed raw tree is simulable from the same number of clean probes. Now use GE1 with this enlarged independent tape and the two normalized bank references, or repeat the entropy argument of FW4 using the last conditional charge. AR1K gives the second term, with no need to assume that a decision certificate valid before revealing the table is valid afterwards.

Conversely use FW5 on the independent hard signs at the two transformed endpoints; $\vartheta$ is small enough that they are still in its interior neighborhood. The independent-flip identity gives the required latent errors including that of the local decoder. Append FW6's control of the true calibration posteriors. The map $\psi_G$ has the same Lipschitz bound and $\psi_G(1)$ is the exact-record edit loss. The reserved exact positions therefore cover the rounding errors as before. GX1 realizes each edit, leaving the service and all reference outputs untouched. Finally $c_s=1-2\vartheta$ near zero and the endpoint derivatives stay bounded, giving the asserted order. $\square$

<a id="gx4"></a>

### GX4. A solved contact with a gauge-dependent minimum cushion

Take $\beta=3/5$, $t=2/5$, $D=1/5$ as in FW8, but now take $\lambda=1$, $T=1/2$. The two priors, prices, and panel remain fixed while $P,\Gamma,G$ may vary. Write
$$
 U_*=\frac{1}{2(1-\Delta_g)} .
$$
If $\Delta_g>1/2$ the edit is impossible even with a perfect archive (interpret $U_*=\infty$ at $\Delta_g=1$). For $0\le\Delta_g\le1/50$, the following formulas are exact:
$$
 \boxed{
 \mathsf R_G=
 \begin{cases}
 \dfrac{\Phi(m)}{5(m-t)},& \ell,H\ge d,\\[2mm]
 \Phi(\sqrt{U_*}),& \ell<d\ \text{or}\ H<d,
 \end{cases}\qquad
 \beta^2+\frac{m^2-\beta^2}{5(m-t)}=U_*,\quad
 \frac45\le m\le \frac{17}{20}.} \tag{GX4}
$$
At the endpoint $\Delta_g=0$ interpret the edit as having a known frame. The finite-order comparison in GX3 is uniform in this interval, including over $M\ge2$ and the panel length $d\ge2$.

**Proof.** The required expected squared terminal calibration mean is at least $U_*$ by GX1a. In the stop mode the squared mean equals the squared pre-panel bias $z^2$. On a read, using the two posterior means of FW2 gives
$$
 g_1(z)=\beta^2+\frac{(1-\beta^2)^2z^2}{1-\beta^2z^2}.
$$
If only stopping is available, $\Phi(\sqrt v)$ is increasing and convex in $v$, since $\operatorname{atanh}x/x$ is increasing. Jensen proves the lower bound and $\sqrt{U_*}>3/5>t$ is sufficient for the protected vote and sound stopping. With the full menu, mix read at zero with stop at $m$ of weight $1/[5(m-t)]$. This binds the reliability $1-2D=3/5$ and squared mean $U_*$ exactly. The left side of the root equation increases strictly on the displayed interval because its derivative is
$$
 \frac{(m-t)^2+\beta^2-t^2}{5(m-t)^2}.
$$
It starts at $1/2$, and its end exceeds $25/49$, proving the root assertion.

For a matching dual let
$$
 \chi=\frac{(m-t)\Phi'(m)-\Phi(m)}{(m-t)^2+\beta^2-t^2},
 \qquad \alpha=\Phi'(m)-2m\chi .
$$
Here $\alpha$ prices reliability rather than error; $\chi$ prices squared mean. Both are positive and $\chi<2/5$. Indeed the numerator is increasing and positive at $4/5$ by FW8. At $17/20$ it is less than $0.14$ (the log series after FW8), whereas the denominator is at least $9/25$ and $\Phi'(4/5)=\ln3>1$. Minimize $\Phi(z)-\alpha\,(\text{reliability})-\chi\,(\text{squared mean})$. On the stop interval its second derivative is at least $1-2\chi>0$ and its first derivative vanishes at $m$. On the read interval it is minimized at zero since $\Phi(z)\ge z^2/2$ and
$$
 \chi(1-\beta^2)^2/(1-\beta^2 t^2)<1/2 .
$$
The two minima agree by the formula for $\chi$. Integrating gives the converse for every competing posterior distribution. In FW6 the nontrivial stop and read biases here lie in compact subsets away from one and from the wrong decision regions. The exact-record slack in both constraints is bounded below. One common choice of the balancing and rounding constants therefore works throughout the interval. $\square$

<a id="gx4b"></a>

**GX4b (the complete frame-loss diagram).** The solution extends to every feasible $\Delta_g\in[0,1/2]$, not just the small-loss regime. Put $F(v)=\Phi(\sqrt v)$,
$$
 A(m)=\beta^2+\frac{m^2-\beta^2}{5(m-t)},\qquad
 (m_c^2-\beta^2)\Phi'(m_c)=2m_c\Phi(m_c),\qquad U_c=A(m_c).
$$
Here $m_c$ is the unique root in $(\beta,1)$ and $.96<m_c<.97$. For a short or unavailable panel the answer remains $F(U_*)$. For $\ell,H\ge d$ it is
$$
 \mathsf R_G=
 \begin{cases}
 \Phi(m)/(5(m-t)),\quad m=A^{-1}(U_*),& 1/2\le U_*\le U_c,\\
 F'(m_c^2)(U_*-\beta^2),& U_c\le U_*\le m_c^2,\\
 F(U_*),& m_c^2\le U_*\le1 .
 \end{cases} \tag{GX4b}
$$
Thus the rate has two transitions: first the reliability constraint ceases to bind, then using even a sound paid panel ceases to save archive rate. The transition values of $\Delta_g$ are respectively in $[.1118362691,.1118362692]$ and $[.4656527802,.4656527803]$, by bisecting the root and substituting into $1-1/(2U)$ at $U_c,m_c^2$.

**Proof.** The strictly increasing function $(v-\beta^2)F'(v)-F(v)$ on $v>\beta^2$ starts negative and diverges at one by the strict convexity of $F$ and the derivative of $\Phi$. Its signs at $.96^2,.97^2$ follow by the log bounds of FW8. On $4/5\le m\le m_c$, the numerator of $\chi$ in GX4 stays positive and
$$
 \alpha=\frac{(\beta^2-m^2)\Phi'(m)+2m\Phi(m)}{(m-t)^2+\beta^2-t^2}\ge0,\qquad
 \chi\le F'(m^2)\le F'(.97^2)<1.1 .
$$
Consequently with $\kappa=(1-\beta^2)^2/(1-\beta^2 t^2)$ we have $\chi\kappa<1/2$; the read minimum still occurs at zero. On stops the derivative $\operatorname{atanh}z-\alpha-2\chi z$ is strictly convex on $[0,1)$, nonpositive at zero and zero at $m$. It is negative between the two and positive beyond $m$ by strict convexity and the secant slopes. Thus the same support proof works up to $U_c$; the mixing weights are valid and $U_c<m_c^2$ since $5(m_c-t)>1$.

At $m_c$ we have $\alpha=0$ and $\chi=F'(m_c^2)$. Use the same line with stop weight $(U_*-\beta^2)/(m_c^2-\beta^2)$ at $m_c$, the rest reading at zero. Reliability increases from $3/5$, and the line proves optimality throughout the second interval. In the third interval stop at $\sqrt{U_*}$. The tangent of $F$ at $U_*<1$ supports all stops and prices the squared-mean constraint with a positive multiplier. All reads have second moment at most $\beta^2+\kappa t^2<m_c^2$, where this tangent lies below the tangent at $m_c^2$ (compare values there and slopes). Thus every read also lies above the newer line. At $U_*=1$ only exact records work. For the short or unavailable panel use the stopping-only argument of GX4. This proves the entire diagram. For fixed feasible points FW6 supplies achievability; the following one-sided refinement gives uniformity even near the endpoint. $\square$

**Uniform finite rates.** Every optimal law just used is either all stop, or a mixture of read at zero with a stop at $m\ge1/\sqrt2>\beta$ of weight $w\ge1/[5(1-t)]$. Allocate $l=\lceil nw\rceil$ stops and leave the read coordinates wholly unencoded (exact posterior zero before the panel). Put $j=\lfloor l(1-m)/2\rfloor-1$. For $j<20$ send the stops exactly: the extra rate per stop is at most $h(21/l)=O(\ln l/l)$ for large $l$. Otherwise $20\le j\le l/2$ so $\binom lj\ge\binom l{20}$. In FW6 even the expected number of coordinate mismatches is at least a constant times $l^{11}$ uniformly. Thus the concentration exponent with relative tolerance $l^{-2}$ dominates the log of the number of tests, and the same balancing lemma applies. Actual stop biases are at least $m$, by $1/l>10/l^2$, and rounding changes entropy by at most $h(2/l)$. Both reliability and squared mean can only improve with the stop bias and stop weight since $m>\beta>t$. This proves the rate overhead $O(\ln(e n)/n)$ uniformly throughout GX4b, for both menus.

Return to the small-loss range $0\le\Delta_g\le1/50$. Let $\chi_0$ denote this multiplier at $4/5$. Differentiating the optimal rate with respect to $U_*$ gives $\chi$ by dividing its $m$-derivative by the derivative of the root equation. Smoothness and a derivative bounded away from zero there give
$$
 \mathsf R_G=\tfrac12\Phi(4/5)+\tfrac12\chi_0\,\Delta_g+O(\Delta_g^2)
 \quad(\ell,H\ge d).
$$
Thus for a Haar-pair Gaussian primary sensor, for sufficiently large linear SNR $\gamma_s$, sufficiently large $n,k_0$, the noncritical parameters of FW4 and the indicated range of frame loss,

<a id="gx4a"></a>

$$
 \boxed{\quad r^*-r_{\rm pair}(p,q)-\tfrac12\Phi(4/5)
   \ \asymp_\gamma\
   e^{-\gamma_s}+\frac{\ln(e k_0)}{k_0}+\Delta_g
   \quad(\ell,H\ge d).\quad} \tag{GX4a}
$$
Here $\gamma$ is the **fixed gap** below $e_*$, not an SNR. This is a joint bound for raw storage, arbitrary overlapping primary reads, a correlated paid panel, an immutable reference branch and a frame-covariant new score. No separate perfect gauge decision is assumed. The no-read and short-test branch costs at least $\Phi(1/\sqrt2)>\Phi(4/5)/2$ (use $\Phi(x)\ge x^2/2$ and FW8). Thus to approach the known-frame intercept both sufficient panel capacity and sufficient lookahead are necessary under the specified test, even though its conditional total correlation stays fixed. The known-frame increment above the **clean protected** rate is the strictly positive number in FW8.

For instance, write $s>0$ for a small rate allowance above the left-hand intercept in GX4a. A circle requires $P\Gamma=\Omega(1/s)$ and $P\Gamma\gtrsim 1/s$ with a large enough constant suffices for its share. For fixed finite $M$, the analogous boundary for $P\Gamma\sin^2(\pi/M)$ is $\ln(1/s)-\tfrac12\ln\ln(1/s)+O_M(1)$ by GX2a, obtained by substituting into $x+\ln(1+\sqrt{x})$. This is a continuous energy threshold. Rounding up to an integer number of pilots adds less than $\Gamma\sin^2(\pi/M)$ in that energy coordinate, not uniformly bounded for arbitrary $\Gamma$. With a common hard cap the displayed construction uses $k+d+P$ reads. Within the fixed allocations each of these costs must fit; concatenation suffices with the corresponding constants. EQ6 gives a different interleaved protocol for an explicit frame-success objective. Neither assertion makes this pilot tax universal for invariant tasks.

**A computable circle example.** At $s_g=32$ the full-menu formula gives, in nats for the last coordinate,
$$
 \Delta_g\in[0.015743986,0.015760441],\quad
 m\in[0.818213826,0.818233638],\quad
 \mathsf R_G\in[0.185813051,0.185815158].
$$
Here is a way to certify these ranges without sampling phases or trusting floating-point Bessel functions. Put $s=s_g$, $X=|U|^2$ and $b_j(v)=\sum_{k\ge0}v^k/[k!(k+j)!]$. The density of $X$ is $e^{-s-x} b_0(sx)$: in polar coordinates the angular average of $e^{\sqrt{sx}e^{i\theta}}e^{\sqrt{sx}e^{-i\theta}}$ pairs exactly the equal powers. Pairing powers one apart gives $I_1/I_0=\sqrt{sx}\,b_1(sx)/b_0(sx)$. Thus $X$ has a mixture of gamma densities $e^{-x}x^k/k!$ with weights $e^{-s}s^k/k!$. Integration by parts gives survival at $x$ equal to
$$
 \sum_{k\ge0}\Pr\{\mathrm{Pois}(s)=k\}\Pr\{\mathrm{Pois}(x)\le k\}.
$$
The conditional loss $1-sx(b_1/b_0)^2$ decreases from one: differentiating the tilted cosine mean in its tilt gives a nonnegative variance. Use endpoint losses on each interval of length $1/16$ up to 128, and zero and the final endpoint loss beyond 128. In `repro/check_physical.py` the omitted mixture mass beyond 180 is bounded by one minus the sum of the lower weights; the two series for $b_j$ stop at 180 with tail at most the last term since subsequent ratios are below $1/2$. All exponential factors are powers of $e^{-1/16}$ bracketed by the alternating Taylor polynomials of degrees 89 and 88. Those sums and products are rounded outward on the $10^{-120}$ grid. Finally bisect the monotone rational root equation at both error endpoints and evaluate the increasing rate by the log enclosure in FW8. This calculation illustrates the contact, not its optimality proof.

---

<a id="shared"></a>

## Theorem III-C. One shared hard cap, with data-dependent allocation

The separation of acquisition costs is not automatic. A rare expensive service can be placed on an unusually cheap branch of another. The following result allows **adaptive reuse of the remaining budget** and prices all three read types together. It needs a demand large enough to force the panel on almost all paths. Its main device is a depth quantile on just those paths, not an assumed deterministic split.

<a id="sc1"></a>

### SC1. Ordered protocol and an exposed contact

Use GX1's raw banks, calibration and independent fresh frame. Choose the endpoint reference neighborhood small enough for FW4 at both gaps $\gamma,\gamma/4$. Take $\lambda=1$, $\beta=3/5$, $t=2/5$, and FW4's endpoints and deployed error with $\gamma=1/100$. One archive, possibly stochastic, is used for all tasks. The cap $K$ and lookahead $H$ are nonnegative integers. The letter $w$ below denotes a mixture weight, not the panel's total protected price $(\beta-t)/2=1/10$. In place of fixed allocations:

1. The protected primary reader stops at an adapted random depth $N\le K$ and outputs the frozen vote. Repeat probes are unnecessary and may be simulated from memory. The depth may depend on the question, label, coins and acquired values.
2. Before the fresh panel, its cap may be chosen by the actual record and independent coins, anywhere from zero to $\min(d,K-N)$; include the choice in the context. Apply the FW1 $H$-step test, requiring almost-sure soundness for this cap. A completed panel consumes $d\ge2$ units, a stop none. Write $A$ for the completion event. A tie can be split by independent coins. By FW2, $A$ is decided before the signs; no sound mode buys a strict partial panel. All unused capacity is available for pilots.
3. Only now is the frame used. Take any adapted number of pilots within the remaining pathwise budget, and produce the protected complex edit as in GX1. No further observation of the calibration sign is permitted after that decision. The old answers cannot be revised. In particular the panel is **not** available before the bank decision and the pilots are **not** information about the banks or the sign.

This permits public lotteries, arbitrary dependence of the allocation on the first transcript, and reserving no probes for a later service. It does not let an earlier predictor see the later service. Set
$$
 z=4/5,\quad w=1/1024,\qquad
 x=t+w(z-t),\qquad u=\beta^2+w(z^2-\beta^2),\qquad
 D=(1-x)/2,\quad T=1-u,\quad R_c=w\Phi(z).
$$
Let $m$ be the absolute calibration bias just before the panel, $b_f$ its absolute posterior bias after calibration and $a_f$ the conditional paid reliability (one minus twice the paid loss). Write $g_f=E[b_f^2|\text{pre-panel context}]$, including the choice of mode in that context. On a read $(a_f,g_f)=(t,g_1(m))$ and $m\le t$, on a stop $(a_f,g_f)=(m,m^2)$. A stop with $m<t$ is possible when capacity is withheld. Let $\alpha,\chi>0$ be the GX4 multipliers at $m=z$. Then
$$
 \Phi(m)\ \ge\ R_c+\alpha(a_f-x)+\chi(g_f-u).
 \tag{SC1}
$$
Indeed the proof at GX4 supports all read points and the stop graph on the **whole** interval $[0,1]$ (the stop function is strictly convex with minimum at $z$). The line is tight at read zero and stop $z$, with weights $1-w,w$. Thus even when the allocation is variable the clean known-frame intercept is $r_{\rm pair}(p,q)+R_c$. Its excess over the protected-only unrestricted clean rate is
$$
 \epsilon_c=w\{\Phi(z)-(z-t)\operatorname{atanh}(x_t)\}>0
$$
by FW7b and $x<x_t<z$ from FW8. This is a two-constraint contact with positive multipliers, not a free calibration branch.

<a id="sc2"></a>

### SC2. The shared-cap theorem

Let $f_n(j)=\ln(e l)/l$, $l=\min(n,\max(1,j))$, and write $\Delta(P)$ for GX1's frame loss at $P$ pilots with the specified $G,\Gamma$. For $K\ge d$ define the **integer** functional
$$
 \mathcal B_n(K)=
   \min_{0\le j\le K-d}\{f_n(j)+\Delta(K-d-j)\}.
$$
Let $r^*_{\rm pool}$ be the infimum label rate in SC1 and $\vartheta$ the raw-cell MAP error. Uniformly over $G=C_M$ ($M\ge2$) or $U(1)$, panel lengths, positive pilot SNRs, lengths and budgets in this protocol, the following conclusions hold.

* When $K<d$ or $H<d$, every feasible code has $r\ge r_{\rm pair}+\Phi(x)$, strictly above $r_{\rm pair}+R_c$. More generally the literal short test at $H<d$ incurs strictly premature stops on probability at least

<a id="sc2a"></a>

$$
 \left[\Pr\{\ell=d\}-\frac{r-r_{\rm pair}}{\Phi(t)}\right]_+ ,
 \tag{SC2a}
$$
where $\ell$ is the chosen cap. This last bound requires only the bank specifications, not the calibration or edit targets or soundness. Withholding capacity avoids this event but does not avoid the first rate bound under the targets.
* At $K,H\ge d$, there exist constants $c,C,\eta>0$ independent of the varying parameters above such that
$$
 \boxed{\quad
 c[\vartheta+\mathcal B_n(K)]\ \le\
 r^*_{\rm pool}-r_{\rm pair}-R_c\
 \le C[\vartheta+\mathcal B_n(K)] .
 \quad} \tag{SC2}
$$
The lower bound applies throughout the stated noncritical neighborhood, even without equivariance. The upper bound requires $\vartheta+\mathcal B_n(K)\le\eta$ and a pathwise invariant symmetric MAP statistic as in GX3. It is equivariant. The minimum inside $\mathcal B_n$ is not an assumption about the converse code. It arises **from** an arbitrary ordered policy.

**Proof, common accounting.** Put $J=E\Phi(m)$, $s=r-r_{\rm pair}-R_c$. The posterior before the panel includes the full decision context, not a simulator's latent tape. FW4b and GX3 with the actual information charge give

<a id="sc2b"></a>

$$
 r\ge J+r_{\rm pair}/c_s,\qquad
 r\ge J+r_{\rm pair}+\mathscr L^+/(2n),
 \tag{SC2b}
$$
where $c_s=c(1-2\vartheta)$ is EQ3's coefficient and the second bound uses the independent simulation table and four costs **on the same enlarged background**, dropping the nonnegative endpoint penalties. Neither argument requires a fixed allocation, since the extra conditioning is used only to simulate the primary record. For zero $c_s$ the first cut makes the task impossible. The sensor charge is bounded below by a constant times $\vartheta$: for $\vartheta\le1/4$ use $c_s=1-2\vartheta$; otherwise $c_s\le c(1/2)<1$ by the monotonicity in EQ3. The primary rate is bounded away from zero.

If there is no completion, the paid reliability target implies $E m\ge x$, and Jensen gives $J\ge\Phi(x)$. In a short literal test every case with cap $d$ and $m<t$ is premature relative to the true remaining paid optimum. Markov gives $\Pr(m\ge t)\le J/\Phi(t)$, proving SC2a. In every regime the achieved squared error is at least
$$
 1-E b_f^2+E[b_f^2\Delta(K-N-d1_A)] .
$$
Indeed after conditioning on the entire calibration transcript the hypothetical remaining frame experiment with all available pilots can simulate any adapted rule. Its best risk is given by GX1a. This argument applies to either polarity. Thus $E b_f^2\ge u+E[b_f^2\Delta(K-N-d1_A)]$ and $E a_f\ge x$. Integrating SC1 gives

<a id="sc2c"></a>

$$
 J\ge R_c+\chi\,E[b_f^2\Delta(K-N-d1_A)].
 \tag{SC2c}
$$
This is the charge for frame uncertainty in the *same* entropy budget as the depth obstruction.

**Proof, the quantile cut.** Work in a common FW4 reference neighborhood for gaps $\gamma$ and $\gamma/4$. If $1-\Pr(A)=v>0$, paid reliability implies
$$
 E[m\mid A^c]\ge t+(x-t)/v\ge t .
$$
Consequently $v\Phi(t)\le J\le R_c+s$ by convexity; this also holds at $v=0$. Now $R_c<\gamma\Phi(t)$ since $\Phi(z)<\ln 2<.7$, $w=1/1024$ and $\Phi(t)\ge t^2/2=.08$. If $s\ge\gamma\Phi(t)-R_c$, the lower bound in SC2 follows by reducing its constant, since $\vartheta+\mathcal B_n(K)\le 5/2$. Otherwise $v<\gamma$.

Choose the **largest** integer $0\le j\le K-d$ satisfying $\Pr(A,N\ge j)\ge\gamma/2$. It exists since $\Pr(A)>1-\gamma$. Then
$$
 \Pr(N>j)\le v+\Pr(A,N>j)<3\gamma/2.
$$
At the upper endpoint this uses $A\Rightarrow N\le K-d$. Truncate the primary reader at $j$, answering with a fair guess on unfinished paths. It loses at most half the probability of truncation. Its error is at most $e_*-\gamma/4$. In the clean simulation use one dummy depth if $j=0$, and if $j>n$ simulate after reading the whole survivor. The tape, centers and $\mathscr L^+$ are unchanged. AR1K applied to this **truncated** reader gives
$$
 \mathscr L^+/(2n)\ge c_{\gamma/4}f_n(j).
$$
On $A$ one has $b_f\ge(\beta-t)/(1-\beta t)=5/19$ for either sign product. On the subevent $A,N\ge j$ at most $K-d-j$ pilots remain. Frame MMSE decreases weakly with the number of pilots, by ignoring extra observations. SC2c therefore forces
$$
 J-R_c\ge \chi(5/19)^2(\gamma/2)\,\Delta(K-d-j).
$$
Combine with both bounds in SC2b and use $\max(b_1,b_2)\ge (b_1+b_2)/2$ for nonnegative charges. The same $j$ prices both the primary and the frame. Minimization gives the lower bound, even though the actual pilot budget can fluctuate from path to path.

**Proof, construction.** Take a minimizing integer $j$, use bank cap $\min(j,n)$, keep $d$ available for the panel and reserve $P=K-d-j$ for pilots. In the claimed small regime the primary construction of GX3 costs $r_{\rm pair}+O(\vartheta+f_n(j))$. Use the mixture in SC1, increasing the stop fraction from $w$ to
$$
 w'=w+\frac{u\,\Delta(P)}{(1-\Delta(P))(z^2-\beta^2)} .
$$
For small enough $\eta$ this is at most one. The new squared mean is $u/(1-\Delta(P))$, and reliability has only increased. Round the stop length up to $\lceil n w'\rceil$, achieving biases at least $z$ by the one-sided shell construction after GX4b. The rest are read at zero bias and need no calibration label. This use of the shell lemma is uniform since $w'\ge w>0$ and $z$ is fixed. The cost is $R_c+O(\Delta(P)+\ln(e n)/n)$. The two separate indices form one joint archive, the FW2 certificate is exact at every reached history and GX1 implements the protected response. The budget fits on every path. This proves SC2. $\square$

<a id="sc3"></a>

### SC3. Inverting the law and charging the edit radius

Write $k_s=s^{-1}\ln(1/s)$ and $P_g(a)=\min\{P\ge0:\Delta(P)\le a\}$ for a nonnegative integer pilot count. If the allowed rate is $r_{\rm pair}+R_c+s$ with $s\downarrow0$, SC2 implies, for positive comparison constants $c_i,C_i$ independent of the variable parameters,
$$
\begin{array}{ll}
 \text{necessary:}& H\ge d,\quad \vartheta\le C_1s,\quad
 n\ge c_1 k_s,\quad K\ge d+c_1 k_s+P_g(C_1s),\\
 \text{sufficient:}& H\ge d,\quad \vartheta\le c_2s,\quad
 n\ge\lceil C_2 k_s\rceil,\quad
 K\ge d+\lceil C_2 k_s\rceil+P_g(c_2s).
\end{array}\tag{SC3}
$$
The sufficient assertion uses the invariant symmetric statistic of SC2. Indeed invert $f_n$ as in FW7 and use the minimizing split in the necessary direction; conversely choose the indicated caps, taking the necessary rate safety factor for integer labels. The panel length $d$ may itself grow arbitrarily. For each fixed $h$, all panels with $d>h$ have the same uniform conditional laws on any selection of at most $h$ signs and the same $\delta=\Phi(3/5)$. Neither bounded-order observation laws nor that dependence budget provide a uniform sufficient lookahead, even if the port count is known. At fixed $\Gamma$ the circle cost is $P_g(s)\sim1/(2\Gamma s)$ by GX2, while for fixed finite $M$,
$$
 P_g(s)=\frac{\ln(1/s)-\tfrac12\ln\ln(1/s)+O_M(1)}
              {\Gamma\sin^2(\pi/M)}+O(1)
$$
by GX2a and integer rounding. These are frame-resource scales, not second-order expansions of the optimal total depth. The implicit integer minimization in SC2 applies also to moving $M,\Gamma$ where the separate fixed-parameter expressions are not uniform.

There is a further **explicit radius** version. Let $0\le\lambda=\min(1,\rho_{\rm edit}\sigma)\le1$ be the radius of an isotropic disk (two equal nonzero protected singular values $\sigma$ on the target plane). At an actual terminal posterior of magnitude $b_f$ for the sign, with all remaining pilots, the loss now includes $(b_f V-\lambda)_+^2$ in addition to $1-b_f^2 V^2$. Thus SC2c strengthens to

<a id="sc3a"></a>

$$
 J\ \ge\ R_c+\chi E\!\left[
 b_f^2\Delta(K-N-d1_A)+(b_f V-\lambda)_+^2\right].
 \tag{SC3a}
$$
Here $V$ is from the hypothetical full remaining pilot record. Independence conditional on the old record gives the first term as before. In particular the **sum** of the two terms in the expectation, after multiplication by $\chi$ and averaging, is at least $\chi E(b_f-\lambda)_+^2$: pointwise $b^2(1-v^2)+(bv-\lambda)_+^2\ge(b-\lambda)_+^2$ for $0\le b,v\le1$, since the left is decreasing in $v$. For every fixed $\lambda<z$ this creates a strictly positive lower separation, possibly infeasibility, not just a weakened construction. Indeed $\lambda<1-\sqrt{1-u}$ is impossible by the pointwise loss floor; at equality, finitely many positive-noise Gaussian pilots still give $V<1$ almost surely. For $\lambda\ge z$ the two-sided order in SC2 survives without change of scale, including at equality. The next argument gives matching dependence near the transition.

<a id="sc4"></a>

### SC4. The four-way scaling with a changing edit cone

Within the ordered protocol, $K,H\ge d$, the sharpened law is
$$
 \boxed{\quad
 r^*_{\rm pool}(\lambda)-r_{\rm pair}(p,q)-R_c
 \ \asymp\
 \vartheta+(z-\lambda)_+^2+
 \min_{0\le j\le K-d}\{f_n(j)+\Delta(K-d-j)\}.
 \quad} \tag{SC4}
$$
As in SC2, the lower estimate holds throughout; the upper is for sufficiently small right side and a symmetric invariant MAP statistic. For the upper bound the disk must be realizable equivariantly with the stated per-record norm and protection, for instance the two-coordinate frozen-head construction of GX1. For the converse a pointwise disk bound suffices. Thus approaching the clean known-frame intercept at additional allowance $s$ requires $(z-\rho_{\rm edit}\sigma)_+=O(\sqrt{s})$, and a sufficiently small constant times $\sqrt s$ suffices together with the other sufficient conditions of SC3.

**Proof.** At the SC1 contact, let $b_0=(1-2\chi)/2>0$. The slack in SC1 on each stop is at least $b_0(m-z)^2$ by integrating the second derivative of its stop objective from its interior minimizer. Retain this in SC3a. The stop mass $v$ satisfies $x\le(1-v)t+v$, so $v\ge(x-t)/(1-t)=2w/3$. Hence
$$
\begin{aligned}
 J-R_c
 &\ge E[1_{A^c}\{b_0(m-z)^2+\chi(m-\lambda)_+^2\}]\\
 &\ge \tfrac{w}{3}\min(b_0,\chi)(z-\lambda)_+^2,
\end{aligned}
$$
since $(z-\lambda)_+\le|z-m|+(m-\lambda)_+$. Combine this lower bound with SC2 by taking half their sum. This step does not charge the same loss twice.

Conversely put $h_\lambda=(z-\lambda)_+^2$. Use the minimizing split of SC2 but increase the stop weight to
$$
 w''=w+\frac{\Delta(P)+h_\lambda}{z^2-\beta^2}.
$$
In the small regime this lies in $[w,1]$. At ideal stop bias $z$ and read zero (terminal magnitude $\beta$), the extra squared losses over a perfect frame and full disk are each at most $\Delta(P)+h_\lambda$, by $V\le1$. The chosen weight exactly compensates this bound in squared mean, and increases paid reliability. Rounding up the weight and bias as in SC2 cannot worsen either constraint: the clipped Bayes loss is decreasing in the posterior magnitude, and $z>\beta>t$. The incremental rate is $O(\Delta(P)+h_\lambda+\ln(e n)/n)$, proving the claim. $\square$

For example a Haar-pair Gaussian primary observation makes $\vartheta=\tfrac12 e^{-\gamma_s}$ by EQ2. A choice of read depth, frame accuracy or parameter scale alone cannot remove the other nonnegative terms. Conversely the sum, together with the panel and stopping threshold, suffices up to constants for a single archive. This assertion uses **the same sign posterior** for the paid calibration vote, editing and pricing frame information. It is not a claim for arbitrary protocols that reveal frame or panel data to the frozen service, and it does not reverse the universal counterexample ED0.

<a id="sc5"></a>

### SC5. Exact radius dependence in the known-frame limit

First keep SC1's fixed contact. The stopped weight is itself rigid near optimality. Write $v=\Pr(A^c)$, $s=r-r_{\rm pair}-R_c$, $a'=E a_f-x$, $g'=E b_f^2-u$ and
$$
 E_0=E[1_{A^c}(m-z)^2+1_A(g_1(m)-\beta^2)].
$$
Expanding the two gains gives
$$
 [(z-t)^2+\beta^2-t^2](v-w)=2za'+E_0-g'.
$$
The left coefficient is positive. Both $a'$ and $g'$ are nonnegative. The stop slack in SC4 bounds the first component of $E_0$, and on reads the slack in SC1 is at least $(1/2-\chi\kappa)m^2$ with $\kappa=(1-\beta^2)^2/(1-\beta^2t^2)$ as in GX4b. Thus $E_0+\alpha a'+\chi g'=O(s)$ and $v=w+O(s)$. This is stronger than the mass estimate used for the quantile.

**Exact ideal intercept.**

In the ideal known-frame, clean-bank, unrestricted-depth limit with a usable panel, let $R(\lambda)$ denote just the calibration charge. Write $C=x-t$, $A_z=(z^2-\beta^2)/(z-t)=7/10$ and
$$
 h_\lambda(b)=b^2-(b-\lambda)_+^2 .
$$
The edit requirement is $E h_\lambda(b_f)\ge u$. The menu may include withheld stops on the entire interval. For $\lambda\ge z$, $R(\lambda)=R_c$ by the SC1 support and the same feasible atoms. For $\beta\le\lambda\le z$, the exact result is
$$
 m=z+\frac{(z-\lambda)^2}{2\lambda-A_z},\qquad
 v=\frac{C}{m-t},\qquad
 R(\lambda)=v\Phi(m). \tag{SC5}
$$
Indeed $z\le m\le22/25$, $5w/6\le v\le w$, and $h_\lambda(m)-\beta^2=A_z(m-t)$. Thus stop at $m$ with mass $v$, and read at zero otherwise: both constraints bind. The supporting prices are
$$
 \chi_\lambda=\frac{(m-t)\Phi'(m)-\Phi(m)}{\lambda^2-2\lambda t+\beta^2},
 \qquad \alpha_\lambda=\Phi'(m)-2\lambda\chi_\lambda .
$$
The numerator is positive increasing and at $22/25$ less than $2\beta(\beta-t)$, so $0<\chi_\lambda<1$. Positivity of $\alpha_\lambda$ follows from $2\lambda\Phi(m)/(m-t)>A_z\Phi'(m)$: the left side exceeds $2\beta\cdot .9$ by the increasing ratio on $[z,22/25]$, and the right side is below $.7\cdot1.4$. The stop derivative is strictly convex on $[0,\lambda]$, negative at zero and nonpositive at $\lambda$, and is $\Phi'(b)-\Phi'(m)$ above $\lambda$. Thus the stop minimum is at $m$ including over withheld stops. The read benefit is at most $g_1(b)$ with equality at zero; $\chi_\lambda\kappa<1/2$. The two minima coincide by the price formula. This proves the claim, and expanding the displayed ratio gives
$$
 R(\lambda)=R_c+w\chi(z-\lambda)^2+O((z-\lambda)^3)
 \quad(\lambda\uparrow z),\qquad
 .00019363256374<w\chi<.00019363256375 .
$$
Thus a proposed linear penalty at the radius transition would be wrong even in the ideal experiment. This is **not** a leading finite-depth coefficient.

**Continuation to small radii.** For $0<\lambda\le\beta$, a tempting but false shortcut is that read at zero always gives the largest read benefit. In fact at read prior $b\in[0,t]$ the bonus over read at zero is
$$
 B_\lambda(b)=\frac{[(1-\beta\lambda)b-(\beta-\lambda)]_+^2}{2(1-\beta b)}
 \ \le\ k_\lambda b^2,\qquad
 k_\lambda=\frac{[1-\beta\lambda-(\beta-\lambda)/t]_+^2}{2(1-\beta t)}.
$$
This follows from $h_\lambda(q)=2\lambda q-\lambda^2+(\lambda-q)_+^2$ and $E b_f=\beta$ on reads. At $\lambda=\beta,b=t$ the bonus is strictly positive. One must control it with a price.

For completeness put $D_\lambda=(u+\lambda^2)/(2\lambda)-\beta$, let $m_\beta$ solve $(m_\beta-\beta)\Phi'(m_\beta)=\Phi(m_\beta)$, and set $D_c=C(m_\beta-\beta)/(m_\beta-t)$. The increasing tangent expression brackets $m_\beta$ in $(.927561975482,.927561975483)$. The following ideal-frame witness gives the minimum $v\Phi(m)$:

| Range | Stop bias $m$ | Stop mass $v$ |
|---|---|---|
| $D_\lambda\le D_c$ | $(C\beta-D_\lambda t)/(C-D_\lambda)$ | $C/(m-t)$ |
| $D_c\le D_\lambda\le m_\beta-\beta$ | $m_\beta$ | $D_\lambda/(m_\beta-\beta)$ |
| $m_\beta-\beta\le D_\lambda\le1-\beta$ | $\beta+D_\lambda$ | $1$ |
| $D_\lambda>1-\beta$ | infeasible | — |

To check it, $D_\lambda$ increases as $\lambda$ decreases, beginning at $C A_z/(2\beta)$ at $\beta$, giving $m=22/25$ there. In the first range $(m-\beta)/(m-t)=D_\lambda/C$ increases to the tangent ratio. Both constraints bind. In the second range the reliability is no smaller than required, and in the third the stop exceeds $x$. In all feasible cases $m>\beta$, so the stop benefit is linear and $v(m-\beta)=D_\lambda$ gives exact edit equality.

For the first range the prices are
$$
 \chi'=\frac{(m-t)\Phi'(m)-\Phi(m)}{2\lambda(\beta-t)},\qquad
 \alpha'=\Phi'(m)-2\lambda\chi'=
 \frac{\Phi(m)-(m-\beta)\Phi'(m)}{\beta-t}\ge0 .
$$
The same derivative argument as above supports the stop at $m$, and these prices make the read-zero and stop minima agree. Indeed $\chi'\le\Phi'(m_\beta)/(2\lambda)$ and $k_\lambda/\lambda\le k_\beta/\beta$: on its positive branch the numerator in $k_\lambda$ is the square of a positive affine function with negative intercept. Hence $\chi'k_\lambda\le \Phi'(m_\beta)k_\beta/(2\beta)<1/2$, controlling the read bonus. At $m_\beta$, $\alpha'=0$ and the same support proves the second range. In the third use $\alpha'=0$, $\chi'=\Phi'(m)/(2\lambda)$. At fixed $\lambda$ every read benefit is below $h_\lambda(m_\beta)$ since $k_\lambda t^2<2\lambda(m_\beta-\beta)$. Increasing the contact from $m_\beta$ to $m$ lowers its tangent at every such smaller benefit (the derivative of the priced tangent there has sign of the benefit difference). Thus no read is below the new support. At $m=1$ exact stops are forced. For $\lambda=0$ the positive required benefit is impossible. The full-menu witnesses use only read at zero and stops strictly above $t$, compatible with FW6 or its one-sided variant. The proof concerns ideal known frame only, not attainment of endpoint equality at any finite positive-noise pilot count.

<a id="sc6"></a>

### SC6. Joint limit with vanishing conditional dependence

How much can a hidden interaction of size $\delta$ actually cost **in label rate**? There are two ways to handle the panel: buy enough depth to complete it, or encode a stronger vote and grant it no capacity. In this family their competition can be resolved uniformly even as the conditional dependence vanishes. This is an order result with simultaneous limits, not a fixed-parameter estimate whose constants can silently depend on the panel strength.

Use the ordered SC1 protocol, including its possibility of withholding the panel. Keep $\gamma=1/100$ and $w=1/1024$, but now set, for $0<\beta\le1/10$,
$$
 \delta=\Phi(\beta),\qquad t=3\beta/5,\qquad z=4\beta/3,
 \quad x=t+w(z-t),\quad u=\beta^2+w(z^2-\beta^2),\quad R_c=w\Phi(z).
$$
Set $D=(1-x)/2,\ T=1-u$ as before. The protected price per panel sign is $(\beta-t)/(2d)$ and the information prices are FW2's. Keep the noncritical endpoints in SC2's common neighborhood. Define
$$
 \mathcal B_n^\delta(K,H)=
 \begin{cases}
 \displaystyle\min_{0\le j\le K-d}\{f_n(j)+\delta\,\Delta(K-d-j)\},
       &K,H\ge d,\\
 +\infty,&\text{otherwise}.
 \end{cases}
$$
For $0\le\lambda=\min(1,\rho_{\rm edit}\sigma)\le1$ put
$$
 \mathcal S=\vartheta+f_n(K)+(z-\lambda)_+^2+
              \min\{\delta,\mathcal B_n^\delta(K,H)\}.
$$
There exist absolute $c,C,\eta>0$ (in the fixed primary neighborhood) such that
$$
 \boxed{\quad
 c\mathcal S\le r^*_{\rm pool}(\lambda)-r_{\rm pair}(p,q)-R_c
       \le C\mathcal S .
 \quad}\tag{SC6}
$$
The lower bound holds without further restriction. The upper bound assumes a realizable protected disk, symmetric invariant primary MAP as in SC4, $\vartheta+f_n(K)\le\eta$, $\lambda\ge\beta$, and $\Delta(\lceil K/2\rceil)\le1/8$. The last condition ensures sufficient frame accuracy for the strategy omitting the panel. If $\mathcal B_n^\delta\le\delta/64$ the panel construction below does not require that last condition. The comparison constants are independent of $\beta,d,K,H,n,\Gamma$ and the group order. The clean, known-frame **additional** rate relative to the protected-only service is

<a id="sc6a"></a>

$$
 \epsilon_c=w[\Phi(z)-(z-t)\operatorname{atanh} x_t]>0,\qquad
 \lim_{\beta\downarrow0}\epsilon_c/\delta=4w/225 .
 \tag{SC6a}
$$
Here the ideal radius for defining $\epsilon_c$ is at least $z$. In particular a positive cushion at every nonzero panel strength need not stay positive uniformly as $\delta$ tends to zero.

**Proof, contacts with uniform constants.** For $0\le v<1$,
$$
 v\le\Phi'(v)\le v/(1-v^2),\qquad
 v^2/2\le\Phi(v)\le v^2/[2(1-v^2)] .
$$
These follow by integrating $\Phi''$. At $v=\beta$ the FW7b tangent expression is negative by $2/(5\cdot .99)<1/2$. At $z$ it is positive; in fact the coefficients in GX4's common support formula satisfy
$$
 1/20<\chi<1/10,\qquad \alpha>\beta .
$$
Indeed its denominator is $(53/45)\beta^2$ and its numerator divided by $\beta^2$ is between $44/45-200/221$ and $220/221-8/9$, using $z^2\le4/225$. The stop slack is at least $(1-2\chi)(m-z)^2/2$, and the read minimum is still at zero since $\kappa\le1$ for $t<\beta$. Thus SC1 holds throughout. We have $x<\beta<x_t<z$, so FW7b gives the exact positive increment shown above. Expanding the tangent equation with $\beta<x_t<4\beta/3$ gives $x_t=2t+O(\beta^3)$ by $\Phi(v)=v^2/2+O(v^4)$ and $\Phi'(v)=v+O(v^3)$. The numerator in brackets in SC6a is $(z-2t)^2/2+O(\beta^4)$, giving the stated limit since $\delta\sim\beta^2/2$.

**Proof, lower bound.** Write $s=r-r_{\rm pair}-R_c$. SC2b and the support proof give $s\gtrsim\vartheta+f_n(K)$ by applying AR1K to the untruncated deployed reader. If $s\ge\beta^2/1200$ this suffices after reducing the lower constant, because $(z-\lambda)_+^2+\delta=O(\beta^2)$. Otherwise
$$
 J\le R_c+s<\gamma\Phi(t)\le\beta^2 ,
$$
since $\gamma\Phi(t)-R_c\ge[.01(9/50)-w(200/221)]\beta^2>\beta^2/1200$. The stop mass $v$ is below $\gamma$ by the Jensen bound of SC2. In particular $K,H\ge d$. To control the radius **uniformly**, the older estimate $(x-t)/(1-t)$ alone would vanish. Instead
$$
 w^2(z-t)^2\le (E[1_{A^c}m])^2\le v E m^2\le2vJ,
$$
so $v\ge w^2(11/15)^2/2$ independently of $\beta$. SC4's stop slack therefore gives $s\gtrsim(z-\lambda)_+^2$. Apply SC2's same quantile argument with the new terminal bound $b_f\ge(\beta-t)/(1-\beta t)\ge2\beta/5$ on every read. Now $s\gtrsim f_n(j)+\beta^2\Delta(K-d-j)$ at the selected integer, which dominates a constant times $\mathcal B_n^\delta$ since $\delta\le50\beta^2/99$. Combining by a fixed fraction of the sum proves the lower estimate. In particular this argument never lets the constants of a fixed-parameter rounding lemma diverge in the small-correlation limit.

**Proof, upper bound.** If $\mathcal B_n^\delta\le\delta/64$, use its minimizing split, $P=K-d-j$. Then $\Delta(P)\le1/64$ and $f_n(j)\le\delta/64$. As usual the bank construction applies for sufficiently large effective depth. Increase the stop weight to
$$
 w^+=w+\frac{z^2\Delta(P)+(z-\lambda)_+^2}{z^2-\beta^2}
 \ \le\ w+5/28<1 .
$$
At both intended bias magnitudes $b=z,\beta$ the extra loss is at most $z^2\Delta(P)+(z-\lambda)_+^2$, so this increase suffices. The extra rate $(w^+-w)\Phi(z)$ is $O(\delta\Delta(P)+(z-\lambda)_+^2)$. Assign $\lceil nw^+\rceil$ stop positions and round toward higher bias as in GX4b. This block has length at least $nw$, and the mismatch proportions stay uniformly inside $(0,1)$, even when $z\downarrow0$. Balanced conditional counts guarantee all stop biases at least $z>t$; the zero-bias read positions are exactly unencoded. Costs only improve. The overhead is uniformly $O(\ln(e n)/n)$. If the effective bank depth is below the fixed construction cutoff, store both raw MAP words exactly instead. Their errors are feasible for small $\vartheta$, and the extra constant cost is absorbed by $f_n(j)$ on that bounded range. This proves the desired rate upper bound for the first case, since $\min(\delta,\mathcal B_n^\delta)=\mathcal B_n^\delta$.

Otherwise grant zero panel capacity, take $\lfloor K/2\rfloor$ for the primary and $\lceil K/2\rceil$ for pilots. Freeze all calibration positions as stops with biases at least $z$ by the same shell code. The paid reliability is at least $z>x$ and the squared gain relative to loss one is at least
$$
 z^2(1-1/8)-(z-\beta)^2=(13/9)\beta^2>u .
$$
The calibration rate is at most $\Phi(z)+O(\ln(e n)/n)=O(\delta+f_n(K))$. Here $f_n(\lfloor K/2\rfloor)=O(f_n(K))$ and taking $\eta$ sufficiently small ensures primary applicability. Since the minimum term in $\mathcal S$ is at least $\delta/64$, this proves the remaining upper bound. In this branch stopping is sound because the assigned capacity is zero, **not** because a blind test proved the whole panel worthless. $\square$

<a id="sc7"></a>

### SC7. Full feasible range, including very weak frames and very short edit radii

Use either SC6's moving contacts or the fixed contact of SC1. In both cases take $\delta=\Phi(\beta)$, $z=4\beta/3$ and $\mathcal S$ from SC6 at the indicated parameters. The constants cover the union of these regimes. Put $V_P=|E(g\mid\text{first }P\text{ pilots})|$,
$$
 A_P=E V_P^2=1-\Delta(P),\qquad
 h_\lambda(b)=b^2-(b-\lambda)_+^2 \quad (b\ge0).
$$
The following conditions are necessary and, with a symmetric invariant MAP and a realizable disk, **sufficient for feasibility at some finite rate**:
$$
 \boxed{\qquad\vartheta\le q,\qquad E h_\lambda(V_K)\ge u.\qquad} \tag{SC7}
$$
Indeed even revealing all raw cells cannot beat their MAP error. Even revealing the true sign and all $K$ pilots cannot improve the second test. For sufficiency store both entire MAP words and the calibration word, withhold the panel and use all $K$ pilots. This costs $3\ln2$ and no bank reads. Here $q\le b+\tau$ and $q\le p$. Both the literal stopping constraint and non-regression are respected. The exact test uses the **expectation of the clipped gain**, not clipping at a root-mean-square amplitude.

On SC7, $A_K>0,\lambda>0$. Define
$$
 a_K=\frac{1}{\sqrt{A_K}}
 \begin{cases}
 \sqrt{u}, & \lambda\ge\sqrt{u},\\
 (u+\lambda^2)/(2\lambda), & \lambda<\sqrt{u}.
 \end{cases}
$$
Then with the same primary neighborhood as SC6,

<a id="sc7a"></a>

$$
 \boxed{\quad
 r^*_{\rm pool}(\lambda)-r_{\rm pair}-R_c
 \ \asymp\ \mathcal S+(a_K^2-z^2)_+ .
 \quad}\tag{SC7a}
$$
The lower bound needs neither symmetry nor realization of the disk. The upper bound uses both but no smallness restriction on the right side. At the fixed contact the SC6 lower order for $\mathcal S$ follows already from SC2–SC4: $\delta$ is then a positive constant and the no-panel separation is fixed. In SC6's small-error upper regime the new term vanishes: $A_K\ge7/8$ and $a_K^2\le(8/7)(1+7w/18)^2\beta^2<z^2$. The same conclusion holds if $\Delta(P)\le1/64$ for some $P\le K$ and $\lambda\ge\beta$.

**Proof of the additional lower bound.** The gain $h_\lambda$ is increasing and convex and $y\mapsto h_\lambda(\sqrt y)$ is increasing and concave, directly by its two pieces. Provide all $K$ pilots, independent of the pre-pilot sign bias $b_f$. Thus
$$
 u\le E h_\lambda(b_f V_K)\le h_\lambda\left(\sqrt{A_K E b_f^2}\right),
 \qquad a_K^2\le E b_f^2\le\beta^2+ E m^2\le\beta^2+2J .
$$
Here $g_1(m)-\beta^2\le m^2$, by GX4. Since $\Phi(z)\le z^2/[2(1-z^2)]\le25 z^2/18$,
$R_c\le (z^2-\beta^2)/2$. Hence $s=r-r_{\rm pair}-R_c\ge(a_K^2-z^2)/2$. Combine with the previous lower bound. Notice that $a_K\le1$ is implied by feasibility, not asserted to be sufficient for it.

**Why the last term matters.** Take clean banks, $K=n\to\infty$ with $f_n(K)=o(\beta^2)$, $H=0$, $d=2$, $\beta\downarrow0$. If $\lambda=\beta^2$ and $\Delta(\lceil K/2\rceil)\le1/8$, then $E h_\lambda(V_K)\ge (7/4)\beta^2-\beta^4>u$ since $E V_K\ge A_K$. Yet $a_K>1/2$. Alternatively take $\lambda=1$, $K\Gamma=2u$: then $u<2u/(1+2u)\le A_K\le4u$ and $a_K\ge1/2$. Both systems are feasible but require order-one additional rate even though $\mathcal S=O(\beta^2)$.

**Pilot comparison.** For $P=\lceil K/2\rceil$,

<a id="sc7b"></a>

$$
 \frac{K\Gamma}{1+K\Gamma}\le A_K\le \min(1,2K\Gamma),\qquad
 E V_P\ge\frac16\sqrt{A_K}. \tag{SC7b}
$$
The first inequality follows from $E[g\overline U]=\sqrt{K\Gamma}$ and Cauchy–Schwarz with $E[g\mid U]$. For the second, at each output orient a real projection along $Q_g$ and randomize to a sign of conditional mean equal to that projection of $g$. Under the uniform prior this sign is fair, while under the posterior its mean is $V_K$. Data processing bounds the posterior-to-prior KL below by $\Phi(V_K)\ge V_K^2/2$. Averaging gives $A_K\le2I(g;U)\le2K\Gamma$, the last inequality by comparing the translated complex Gaussian to the unshifted noise density and dropping output KL.

For the last inequality write $X=\operatorname{Re}g$ and $S=P\Gamma$. The sign of the real part of the normalized pilot sum has conditional mean $\operatorname{erf}(\sqrt S X)$, as real noise variance is $1/2$. Hence
$$
 E V_P\ge E[X\operatorname{erf}(\sqrt S X)]
 \ge \operatorname{erf}(1)\min(1,\sqrt S) E X^2
 \ge \tfrac13\min(1,\sqrt S).
$$
Use oddness, monotonicity and positive-half concavity, $\operatorname{erf}(1)>2/3$ by integrating $e^{-t^2}\ge1-t^2$ and $\pi<4$, and $E X^2\ge1/2$ for all listed groups. Since $K\le2P$, this implies SC7b.

**Construction.** If $\vartheta+f_n(K)$ exceeds a fixed sufficiently small threshold, use the exact construction of SC7; its cost is absorbed. If $\lambda\ge\beta$ and $\mathcal B_n^\delta\le\delta/64$, use SC6's panel construction. Otherwise either the radius term is at least $\beta^2/9$ or the minimum term is at least $\delta/64\ge\beta^2/128$. Thus $a_K^2\le z^2+(a_K^2-z^2)_+$ is bounded by a constant times the new right side. For $a_K>3/20$ use SC7 again.

In the remaining case use the usual small-error bank construction at $\lfloor K/2\rfloor$, no panel and $P=\lceil K/2\rceil$ pilots. Set every stop bias to at least $m=6a_K\le9/10$ with the uniform one-sided shells. Reliability holds since $a_K\ge\sqrt u>\beta>x$, and by convexity and SC7b,
$$
 E h_\lambda(m V_P)\ge h_\lambda(m E V_P)
 \ge h_\lambda(a_K\sqrt{A_K})=u.
$$
The calibration rate is $O(m^2+\ln(en)/n)$ by bounded curvature on $[0,9/10]$ and the shell bound, while halving the primary budget changes $f_n$ by at most a constant factor. This proves SC7a. More generally this **no-panel** construction works at additional rate $O(\vartheta+f_n(K)+a_K^2)$ on SC7, without requiring any specific value of the minimum. The cheap panel construction above also works for the fixed contact since $z/\beta=4/3$, $t<\beta$ and $\Phi(z)=O(\beta^2)$ in both regimes. The frame comparison uses the specified Gaussian experiment, not a claim for arbitrary pilot channels.

---

<a id="interleaving"></a>

## Theorem III-D. Free interleaving: an order separation at fixed path budget

Scheduling can change the small rate penalty by an **unbounded factor**. Here all three kinds of probes may arrive in any order, including calibration signals before the bank vote. A reader can devote disproportionately many pilots to a rare ambiguous case, but it cannot concentrate the need for a calibration panel on a vanishing set. We prove both assertions against one joint label. The key is to price the calibration posterior with **all raw bank information** and then remove its effect on the deployed bit reader by a total-variation argument. The posterior used for this proof need not be computable at a stopping node.

<a id="fi1"></a>

### FI1. Experiment and two relaxations

Use the fixed or moving contacts of SC7, the independent cell model of GX1, and the same full-transcript protection and equivariant edit specifications. Keep $\gamma=1/100$, and now explicitly take
$$
 \tau=\delta_*-\gamma,\qquad
 (p,q)=(a+\xi,b+\xi),\qquad
 D_{\rm dec}\le e_*-\gamma,\qquad 0\le\xi<.005
$$
in the common small neighborhood of SC2. Thus there is a **fixed reserve** $e_*-\gamma-q>.025$ for the deployed reader, by AR1. The two endpoint errors $D_0\le p,D_n\le q$ are still tested on the same label with no panels or pilots, with zero or all raw survivor data respectively. The new model does not use the auxiliary signals to relax either endpoint requirement. FI1 alone does not cover zero deployment reserve. [ZR1–ZR5](#zr1) give the different formula through zero reserve; the simplified FI1 price would in general be false there.

* A single adaptive policy may consume at most $K$ probes along every path. One probe reads one raw survivor cell, one previously unread fresh sign of FW1, or one independent new pilot of GX1. A fresh frame is uniform, independent of all priors, marks and archive variables, common to these pilots and to the edited target. Neither frame nor calibration panel is available at encoding. The policy delivers the bank vote $B_i$ and calibration vote and then freezes them. It can commit to either vote earlier. All observations, in any order, are counted. The cost for the calibration vote is its error plus $(\beta-t)/(2d)$ times the number of panel signs bought. Require this mean at most $(1-x)/2$, and the terminal edit loss at most $1-u$ for each polarity. The edit may use the whole actual transcript. No external stopping signal carries information.
* At a local paid panel decision the policy may assign, reduce or withhold capacity. A literal $H$ test uses the truncated remaining panel problem with forced answer at its horizon as in FW1. It must be sound for the true remaining paid problem of the declared service, at reached histories almost surely. In particular a **first** sign is not bought at $H<d$. Even if the local test allows other fresh probes interspersed with at most $H$ signs from scratch, a strict subpanel is independent of everything else. Replacing its outputs by independent uniforms leaves the other probes and votes simulable without buying a sign and strictly saves the first price. This argument requires the test to permit dropping the signs, without a constraint forcing purchases. It applies also to positive information prices. No claim is made against nonliteral tests supplied with full continuation witnesses.
* To avoid dependence on a particular definition of multichannel lookahead, the theorem **sandwiches** two classes. For the lower bound waive all stopping and equivariance constraints except no panel completion at $H<d$, and require only the pointwise disk upper bound, the stated observations, targets and budgets. For the upper bound the bank and pilot part finishes first and a sound FW2 test with the matched nats prices runs on the actual assigned panel capacity; this is enough even with exact Bayes and certificate requirements on the calibration vote. Thus any intermediate class allowing these constructions has the same order. Protection here freezes realized responses on the previous service, not its acquisition order relative to an external clock.

Write $r^*_{\rm free}$ for the infimum rate. On SC7 put $L=K-d$ and define
$$
 \mathcal F_n^\delta(K,H)=
 \begin{cases}
 f_n(L)+\delta\,\Delta(L),&K,H\ge d,\\
 +\infty,&\text{otherwise}.
 \end{cases}
$$
The feasibility criterion is still SC7. With the same uniformity and realization qualifications as SC7a we have
$$
 \boxed{\begin{aligned}
  r^*_{\rm free}(\lambda)-r_{\rm pair}-R_c
  \ \asymp\ &
  \vartheta+f_n(K)+(z-\lambda)_+^2+(a_K^2-z^2)_+\\
  &+\min\{\delta,\mathcal F_n^\delta(K,H)\}.
 \end{aligned}}\tag{FI1}
$$
The same $L$ appears **twice**, not split between bank and pilots. In particular it is not legitimate in this model to optimize two independent hard subcaps and assume their sum is necessary.

<a id="fi2"></a>

### FI2. Charging a hidden panel even when it can be used against the primary bound

Use $O$ for both whole raw banks and $M$ for the label. The encoder has just $(O,Z^n,R)$ and private independent coins. Latent truths are not additionally supplied through the tapes. The auxiliary posterior and cost are
$$
 m=\big|E(Z_i\mid O,M,R,i)\big|,\qquad
 J_*=\frac1n\sum_i I(Z_i;O,M,R)=E\Phi(m).
$$
The independently chosen side, fresh frame observations, independent coins and strict subpanels give no additional information at this auxiliary posterior. As in GX3,
$$
 r\ge J_*+r_{\rm pair}/c_s,\qquad
 r\ge J_*+r_{\rm pair}+\mathscr L^+/(2n).
 \tag{FI2}
$$
Indeed the first inequality uses $H(M|O,R)\ge nJ_*$. For the second pre-sample the independent cell simulation table before the primary entropy calculation. The raw inputs are determined by the latent banks and that table. Given $(O,R)$ the extra simulation data and latent truths have no further dependence on $(Z^n,M)$, by the encoding restriction. The same auxiliary posteriors and charge therefore apply. Only the endpoints and not the interleaved decoder have yet been used.

Let $A$ denote panel completion, $v=\Pr(A^c)$ and $P$ the number of pilots actually consumed. Given the raw banks, label, question and public and reader coins, the first $d-1$ distinct panel replies in their queried order can be generated by fresh fair coins, independent even of the whole pilot stream. The last reply, if bought, supplies a noisy product of correlation $\beta$ with $Z_i$. This representation follows successively from FW1, including when the queried order depends on earlier outcomes. Thus the event $A$ does not use the informative product itself. At a terminal history give the two whole raw banks to the predictor as well. Its sign bias magnitude $b'$ is $m$ on $A^c$ and on $A$ has FW2's two posterior values in absolute value. Conditional on this enlarged history, the frame posterior uses just the consumed pilots and the sign posterior just the observed panel with the auxiliary prior. In fact the likelihood of a fixed realized path factors into the observed pilot likelihood and the observed panel likelihood times a data-determined path indicator; no unobserved reply is conditioned on. This applies to adaptive $P$ and also when votes have been committed earlier.

For the two events define *upper* reliability and squared sign gain by
$$
 (a',g')=
 \begin{cases}
 (m,m^2),&A^c,\\
 (t+(m-\beta)_+,g_1(m)),&A .
 \end{cases}
$$
Their expectations bound from above the actual paid reliability and $E(b')^2$ respectively, with equality for the latter. Indeed the informative product yields mean absolute bias $\max(m,\beta)$ and the full price deducts $\beta-t$; we discard any partial price on $A^c$. This calculation averages over the product after the decision to complete, **not** after conditioning on the final pilot count. Denote the nonnegative target excesses by $a_+=E a'-x$, $g_+=E g'-u$ in this proof. The radial projection argument of GX1, applied now to the larger background and the actual path, gives
$$
 g_+\ \ge\ E[(b')^2(1-V_P^2)+(b'V_P-\lambda)_+^2].
$$
The signed vote $B_i$ is known on this path, not an extra unit of sign information at this background.

**The support does not need a sound reader.** In both regimes $1/20<\chi<1/5$ and $\alpha\ge\beta$ at the contacts of SC1 and SC6, by GX4's formula (at the fixed contact use $\Phi'(4/5)=\ln3$ and the enclosure in SC5). For every $m\in[0,1]$,

<a id="fi2a"></a>

$$
 \Phi(m)-R_c-\alpha(a'-x)-\chi(g'-u)
 \ \ge\ \tfrac1{32}(m-z1_{A^c})^2 .
 \tag{FI2a}
$$
For a stop the stronger coefficient $3/10$ follows from curvature. For a read at $m\le\beta$ use $g_1(m)-\beta^2\le m^2$, the contact at zero and $\Phi(m)\ge m^2/2$. For $m\ge\beta$ the read reliability is $m-(\beta-t)$ and $g_1(m)-m^2\le\beta^2$. Relative to the stop slack one therefore gains at least $\alpha(\beta-t)-\chi\beta^2\ge2\beta^2/15$. Apply $m^2\le2(m-z)^2+2z^2$. This proves FI2a outside the nominal sound menu as well.

Putting $s=r-r_{\rm pair}-R_c$, $E_2=E(m-z1_{A^c})^2$, we have

<a id="fi2b"></a>

$$
 s\ge J_*-R_c+\mathscr L^+/(2n)\ge
 E_2/32+\alpha a_++\chi g_++\mathscr L^+/(2n).
 \tag{FI2b}
$$
The first part of FI2 yields $s\gtrsim\vartheta$ as in SC2. Revealing **all** panel replies as well as all $K$ pilots yields a sign bias independent of the pilots with second moment $E g_1(m)\le\beta^2+2J_*$. Using this bias in SC7's Jensen argument gives $s\ge(a_K^2-z^2)/2$ even here. Using the actual selected sign bias as though independent of the pilots would not justify this step.

An additional consequence is near-uniqueness of the amount of panel service. Let $D_z=(z-t)^2+\beta^2-t^2\ge\beta^2$. Expanding the two excesses gives the identity
$$
 D_z(v-w)=2z a_+-g_++E[1_{A^c}(m-z)^2+1_A(g_1(m)-\beta^2)]
                     -2z E[1_A(m-\beta)_+].
$$
The square-bracket expectation lies between zero and $E_2$. Use $(m-\beta)_+\le m^2/(4\beta)$, $\alpha\ge\beta$, $\chi>1/20$ and FI2b to obtain

<a id="fi2c"></a>

$$
 |v-w|\le42s/\beta^2,\qquad E m\le zv+\sqrt{32s}.
 \tag{FI2c}
$$
The bound is independent of the amount of information in the pilot record or of how it is used to decide whether to read.

**A simulator for the bank and a cost for the frame.** In the original trajectory replace the panel by an independent uniform word. Conditional on $(O,M,R,i)$ and even on the latent primary truths and simulation table, this changes the entire panel law in total variation by $\beta m/2$ by FW1. Thus for bank error the replacement costs at most $\beta E m/2$, despite arbitrary reuse of information on the path. Simulate the fake panel, pilots and all fresh marks by independent coins. Each raw survivor probe now costs just one opposite-word probe using the simulation table. The untruncated reader costs at most $K$ bank probes. If $\beta\le.01$ the replacement costs at most $.005$, so AR1K at gap $\gamma/4$ gives $s\gtrsim f_n(K)$ (use a dummy read at zero and the whole survivor above $n$). For $\beta>.01$ and $s\ge10^{-5}\beta^2$ this order is automatic since $f_n(K)\le1$. In this large-$s$ regime for **either** range of $\beta$, the radius term and the minimum in FI1 are $O(\beta^2)$, which finishes the lower bound there.

Suppose then $s<10^{-5}\beta^2$. FI2c gives $.00055<v<.0014$ and $\beta E m/2<.0036$. In particular $K,H\ge d$. Truncate the actual tree when it would exceed $L=K-d$ bank probes and use a fair guess. This costs at most $v/2$, because such paths cannot complete. Now replace its panel by the independent word. The sum of the two costs is below $3\gamma/4$. This proves by AR1K at the **same background** that
$$
 s\gtrsim f_n(L).
$$
Also $s\gtrsim(z-\lambda)_+^2$ by restricting FI2b to noncompletion, where $b'=m$, using SC3a's monotonicity inequality and $v>.00055$ as in SC4.

Generate the pilot stream in advance. On $A$ at most $L$ pilots were taken, and $A$ is determined by the first $L$ potential pilots and the nonpilot data: requesting pilot $L+1$ would already preclude completion. Providing all $L$ on $A$ can only lower the weighted frame variance. Precisely, condition on the nonpilot primitives independent of the entire frame experiment, including the full panel word and the reader coins, but not the latent frame or a target containing it. On $\{A,P=p_0\}$ for $p_0\le L$ the event is determined by these variables and the first $p_0$ pilot observations. Conditional expectation of $1-V_L^2$ given this prefix is at most $1-V_{p_0}^2$, by Jensen for the posterior mean; $b'$ on $A$ depends only on the nonpilot data. Summing and then averaging over the informative product, which $A$ does not use, gives
$$
 g_+\ge E[1_A (b')^2(1-V_L^2)]
      =E[1_A g_1(m)(1-V_L^2)]\ge\beta^2 E[1_A(1-V_L^2)].
$$
One must still not treat $A$ as independent of $V_L$. Instead $m$ **is** independent of it and
$$
 \Pr(m>t)\le v+32s/t^2<.01,\qquad
 \Pr(A^c,m\le t)\le32s/(z-t)^2\le72s/\beta^2 .
$$
Consequently $s\ge\chi\beta^2[.99\Delta(L)-72s/\beta^2]$, giving $s\gtrsim\delta\Delta(L)$ since $\Phi(\beta)\asymp\beta^2$ uniformly here. Together these inequalities prove the lower bound in FI1. They show why selecting only easy frames for a short pilot count cannot erase the charge at the **entire** remaining budget. $\square$

<a id="fi3"></a>

### FI3. An early release rule with the risk of the full pilot order

For every $L\ge8$ integer there is an equivariant pilot rule with either $P_0=\lceil3L/4\rceil$ or $L$ pilots, depending only on the first $P_0$ replies, satisfying
$$
 \Pr(P=L)<.003,\qquad E(1-V_P^2)\le C_0\Delta(L)
 \tag{FI3}
$$
for an absolute $C_0\ge1$ uniform over $\Gamma$ and the groups in GX1. On $U(1)$ always use $P_0$ by GX2. On $C_M$ set $u_M=\sin(\pi/M)$, $x_L=L\Gamma u_M^2$. For $x_L\le128$ use $P_0$ as well: GX2a gives a bounded ratio when both energies lie below one, and on $1\le x_L\le128$ both bounds are comparable to $u_M^2$ up to absolute constants.

For $x_L>128$, put $s_0=P_0\Gamma$. Normalize the first sum as in GX1 and release at $P_0$ if it is within $u_M\sqrt{s_0}/4$ of some $\sqrt{s_0}\,g_0$, $g_0\in C_M$. Otherwise spend all $L$ pilots. A failure to release requires complex noise of magnitude greater than this threshold, of probability at most $e^{-3x_L/64}<.003$. On release the posterior likelihood of another root at distance $2v_j=2\sin(j\pi/M)$ from $g_0$, relative to $g_0$, is at most
$$
 \exp\{-4s_0v_j^2+s_0u_M v_j\}\le e^{-3s_0v_j^2}.
$$
Bounding posterior variance by the squared-error risk of $g_0$ gives
$$
 1-V_{P_0}^2\le 8\sum_{j=1}^{\lfloor M/2\rfloor}v_j^2e^{-3s_0v_j^2}
 \lesssim u_M^2 e^{-2x_L}\lesssim\Delta(L).
$$
Indeed the first term has exponent at most $-9x_L/4$, and for $j\ge2$ use $2j u_M/\pi\le v_j\le j u_M$ and $9j^2/\pi^2>2$ with a summable Gaussian tail. The nonrelease contribution is bounded by $E(1-V_L^2)=\Delta(L)$ since the hypothetical complete record always exists. This proves FI3. The rule tests only the observed sum, never the unknown true noise. Its output is the posterior, not a hard nearest-root declaration.

<a id="fi4"></a>

### FI4. Matching construction for free interleaving

Use SC7's exact scheme when the required additional rate is bounded below by a large enough fixed positive constant; in particular when $\vartheta+f_n(K)$ is not small. Fix a sufficiently small absolute $c_0>0$ with $C_0 c_0\le1/64$. If $\lambda<\beta$ or $\mathcal F_n^\delta>c_0\delta$, the radius or the minimum term in FI1 is at least a fixed multiple of $\beta^2$. Then $a_K^2\le z^2+(a_K^2-z^2)_+$ is absorbed and the no-panel construction of SC7 proves the upper bound. This includes $H<d$ and $K<d$.

Otherwise $K,H\ge d$, $\lambda\ge\beta$ and $f_n(L)\le c_0\delta$, so $n,L$ are large by reducing $c_0$. Start with FI3 using the $L$ slots. If released, the reader has $\lfloor L/4\rfloor$ probes for an ordinary bank construction at $(p,q)$ as in GX3a. If not released, use a fair bank guess. The same label without reference to these pilot outcomes still attains both endpoints; the deployed error is at most $q+.003/2<e_*-\gamma$ by independence. The cost above $r_{\rm pair}$ is $O(\vartheta+f_n(L))$. This is the step which spends the positive **deployment** reserve, not the archive slack.

Set $\bar\Delta=E(1-V_P^2)\le C_0\Delta(L)\le1/64$. Use the SC6 contact with stop biases at least $z$ on a fraction rounded up from
$$
 w'=w+\frac{z^2\bar\Delta+(z-\lambda)_+^2}{z^2-\beta^2}
       \le w+5/28.
$$
The other positions are unencoded calibration signs with read bias zero. All $d$ panel slots have been reserved and the FW2 paid predictions and log certificates agree on the **actual** context: the bank code and pilot selection are independent of the calibration word and of the phase of its sign product. At the design biases $z,\beta$ the increase in mean squared loss from clipping and frame uncertainty is at most $z^2\bar\Delta+(z-\lambda)_+^2$ by GX1; larger biases only help. The vote factor $B_i$ is known and cancels from squared error even on a nonrelease. Thus the new weight suffices. As before the shell cost above $R_c$ is
$$
 O\big(\delta\Delta(L)+(z-\lambda)_+^2+\ln(e n)/n\big).
$$
The posterior phasor and disk projection are equivariant, the frozen branch is unchanged under revision, and every path fits. SC7's full-information converse and exact code give feasibility in both directions for this protocol as well. This completes FI1. $\square$

<a id="fi5"></a>

### FI5. A strict scheduling separation

Let $G=C_2$, let the raw bank cells be clean, $H\ge d\ge2$ with $d$ fixed, $n=L=K-d\to\infty$, $\Gamma=(\ln L)/L$, $\lambda=1$ and use the fixed contact. Keep FI1's same endpoints and deployment target in the two protocols. Put $r_0=r_{\rm pair}+R_c$. Then
$$
 r^*_{\rm free}-r_0\asymp\frac{\ln L}{L},\qquad
 r^*_{\rm pool}-r_0\asymp\frac{(\ln L)^2}{L\ln\ln L}.
 \tag{FI5}
$$
Indeed $\Delta(L)\asymp1/(L\sqrt{\ln L})$ by GX2a, so FI1 gives the first claim. SC4 applies to the ordered experiment. Try $j=\lfloor L\ln\ln L/\ln L\rfloor$ in its minimum. The primary term has the second displayed order; the frame term is $O(\sqrt{\ln L}/L)$. Conversely, up to $j\le3L\ln\ln L/\ln L$ the primary term alone suffices by monotonicity. Above this cutoff the frame term is at least a constant times $(\ln L)^{5/2}/L$ by monotonicity and GX2a at the cutoff (rounding changes the exponent by $o(1)$). This proves the separation. It is an excess-rate comparison at the **same path cap**, not an unbounded ratio of total label rates or an exponent gain at every fixed pilot SNR. In this construction even the winning schedule never has to show a calibration sign to the primary reader. It suffices for the early pilot statistic to influence how many bank probes are taken.

---

<a id="tangent"></a>

## Theorem III-E. A different four-way law at the first binding edit

The positive multiplier in SC1 is consequential. If the old optimal service is **just sufficient** for the ideal edit, paying for a small deficiency is a second-order problem. Even a symmetric protected disk can now have a quartic rather than a quadratic price. Moreover the frame loss can enter squared. We give the exact local coefficient at a fixed pilot allocation, and a full-range uniform order theorem for both acquisition orders.

<a id="qc1"></a>

### QC1. Move the target to the old optimum

Take the same bank specifications, signs, fresh frame and realization assumptions as before, with either $(\beta,t)=(3/5,2/5)$ or $0<\beta\le1/10,t=3\beta/5$. In QC1–QC4a and the tangent case of QC5, **replace** the former stop contact $4\beta/3$ by the FW7b tangent:
$$
 z=x_t,\qquad w=1/1024,\qquad C=w(z-t),\qquad
 x=t+C,\quad u=\beta^2+w(z^2-\beta^2),\quad R_0=w\Phi(z).
$$
Keep the paid reliability requirement $x$, but require a squared gain of at least $U=u+\eta$, where $0\le\eta\le\beta^2/10$, i.e. both polarity losses at most $1-U$. Then
$$
  11\beta/10<z<4\beta/3,\qquad
 A=\frac{z^2-\beta^2}{z-t},\qquad
 D_* = 2z-A=\frac{(z-t)^2+\beta^2-t^2}{z-t}\asymp\beta .
$$
For small $\beta$ the lower comparison follows by testing the tangent function at $11\beta/10$: after division by $\beta^2$ it is at most $(.5)(1.1)/(1-.11^2)-1.1^2/2<0$. The upper comparison is SC6. At the fixed contact test $.66,.80$ by the FW8 log series. In particular $t<x<\beta<z$.

The protected-only clean intercept is $r_{\rm pair}+R_0$. The paid menu and FW7b give this for the ordered protocol. For FI1's enlarged lower class use the all-raw posterior there. At a read with $m>\beta$ the reliability $m-(\beta-t)$ is smaller than the stop reliability. At smaller $m$ it is $t$. Consequently the FW7b tangent still supports the enlarged set, and the same construction attains the unrestricted-depth intercept. An edit in a known frame costs **nothing extra** at $\eta=0,\lambda\ge z$. The statements below concern the excess above this protected-only rate.

<a id="qc2"></a>

### QC2. Exact near-contact solution and the mixed leading term

First let pilots come after the protected calibration and allocate a fixed $P$ to them, or supply a known frame ($V_P=1$). Retain full calibration capacity and lookahead. Set
$$
 \Delta=1-E V_P^2,\quad H(b)=E h_\lambda(bV_P),\quad
 A'=\frac{U-H(\beta)}{C}.
$$
Here $H(b)$ is a gain function, not the horizon. For $\eta/\beta^2+\Delta+(z-\lambda)_+/\beta$ sufficiently small uniformly in the stated regimes, the exact extra **calibration** rate over $R_0$ is
$$
 \boxed{\quad
 R_{\rm add}=\frac{C}{m-t}\Phi(m)-R_0,\qquad
 H(m)-H(\beta)=A'(m-t),\quad m\ge z
 \quad}\tag{QC2}
$$
using the unique root near $z$. This is an exact posterior-menu result, hence also the asymptotic clean excess with growing bank depth and length at fixed menu parameters. For $\eta/\beta^2+\Delta+(z-\lambda)_+/\beta\to0$, with the numerator below nonzero, uniformly

<a id="qc2a"></a>

$$
 \boxed{\quad
 R_{\rm add}\sim
 \frac{\Phi''(z)}{2w D_*^2}
       \left[\eta+u\Delta+w(z-\lambda)_+^2\right]^2 .
 \quad} \tag{QC2a}
$$
If the bracket vanishes, the extra rate is exactly zero. In particular a known frame at the old target gives $R_{\rm add}\sim w\Phi''(z)(z-\lambda)^4/(2D_*^2)$ as $\lambda\uparrow z$ at fixed $\beta$. At sufficient radius the pilot price is instead asymptotic to a constant times $\Delta^2$ at fixed $\beta$ and $\eta=0$. Losses add **before** squaring. These are not leading constants for the finite-bank correction.

**Proof.** For this neighborhood $\lambda>\beta$, so $H(\beta)=(1-\Delta)\beta^2$. We have $H'(b)=2E[V_P\min(b V_P,\lambda)]$ with Lipschitz constant at most two, by bounded differentiation. Thus $A'=A+o(\beta)$ and $H'(z)=2z+o(\beta)$. The negative of the root equation's left minus right side at $z$ is
$$
 d_0=\frac{\eta+u\Delta}{w}+E(zV_P-\lambda)_+^2\ge0 .
$$
The last expectation differs from $(z-\lambda)_+^2$ by at most $2z(z-\lambda)_+ E(1-V_P)\le2z(z-\lambda)_+\Delta$. Since $D_*\asymp\beta$ and $d_0=o(\beta^2)$, the slope is positive on a uniform small neighborhood on the scale $\beta$. There is a unique root there with $m-z=(1+o(1))d_0/D_*$ for positive deficit, or $m=z$ otherwise. All estimates follow by taking that neighborhood sufficiently small, and do not require a relation between the two limits $\Delta\to0$ and $\beta\to0$.

Stop with weight $v=C/(m-t)$ at bias $m$, and read at zero otherwise. This realizes both targets with equality. For the supporting lower bound use
$$
 \chi=\frac{(m-t)\Phi'(m)-\Phi(m)}
                {(m-t)H'(m)-H(m)+H(\beta)},\qquad
 \alpha=\Phi'(m)-\chi H'(m).
$$
The numerator is nonnegative and $o(\beta^2)$ by the tangent identity and the derivative $(m-t)\Phi''(m)$. The denominator is $(m-t)(H'(m)-A')\asymp\beta^2$. Thus $\chi=o(1)$ and $\alpha>0$. The stop graph $\Phi(b)-\alpha b-\chi H(b)$ is strictly convex with derivative zero at $m$ because $\Phi''\ge1$ and $H'$ is 2-Lipschitz. On a read at prior magnitude $b\le t$ the terminal benefit is at most $(1-\Delta)g_1(b)$ with equality at zero, so its excess over read zero is at most $b^2$. Since $\Phi(b)\ge b^2/2$ and paid reliability is constant on reads, the priced minimum is at zero. The price equations give identical minima on the two modes. Integration proves the lower bound, including withheld stops. The construction uses biases away from the wrong decision regions, with $v$ bounded below in this regime; FW6 or the one-sided rounding below gives the coding match. Finally
$$
 R_{\rm add}=v[\Phi(m)-\Phi(z)-\Phi'(z)(m-z)]
$$
by the tangent equation. Uniform continuity of $\Phi''$ on the compact bias range and $v\to w$ give QC2a. $\square$

**Finite values at the fixed contact.** For $\beta=3/5,t=2/5$, let $C_\lambda=w\Phi''(z)/(2D_*^2)$ and $C_g=u^2\Phi''(z)/(2wD_*^2)$. The respective open intervals for $z,C_\lambda,C_g$ have lower endpoints
$$
 (0.716558703073,\ 0.001115856038,\ 151.766032593999)
$$
and width $10^{-12}$ each. Bisect the increasing tangent expression from $.66$ to $.80$ for at most 83 steps using FW8's log enclosure, retaining the entire previous bracket if a sign is unresolved. Substitute in the rational expressions above using interval endpoints for each operation, including $\Phi''(z)=1/(1-z^2)$. The arithmetic is in `repro/check_tangent.py`. These are coefficients of different small parameters, not absolute estimates of a resource in a finite deployment.

<a id="qc3"></a>

### QC3. Uniform joint law for both acquisition orders

Restore $H$ for the stopping horizon and $d$ for the panel length. Let the ordered protocol have the SC7 bank specifications, and the interleaved protocol the fixed deployment reserve of FI1. Use $\delta=\Phi(\beta)$ and $L=K-d$. When $K,H\ge d$ put
$$
 \mathcal B_{\rm ord}=\min_{0\le j\le L}\{f_n(j)+\delta\,\Delta(L-j)^2\},
 \qquad
 \mathcal B_{\rm free}=f_n(L)+\delta\,\Delta(L)^2 ,
$$
with integer arguments. Otherwise set both to $+\infty$. Replace the target $u$ in the test SC7 and the definition of $a_K$ by $U$. That test remains necessary and sufficient for feasibility under the same realization conditions. On it the two optimal rates, with $i\in\{\mathrm{ord},\mathrm{free}\}$, satisfy
$$
 \boxed{\begin{aligned}
 r_i^*-r_{\rm pair}-R_0\asymp\
 &\vartheta+f_n(K)+(a_K^2-z^2)_+\\
 &+\frac{(\eta+(z-\lambda)_+^2)^2}{\beta^2}
   +\min\{\delta,\mathcal B_i\}.
 \end{aligned}} \tag{QC3}
$$
The comparison is uniform in $n,K,H,d,\Gamma$, the frame group/order, $\beta$ in the two regimes, $\lambda\in[0,1]$ and $\eta$ in the stated interval, throughout the indicated small primary neighborhoods. As in SC7 the lower bound does not require a realizable disk or an invariant symmetric MAP. For the upper bound both are required. In particular, at a fixed nonzero $\beta$, sufficient edit radius and $\eta=0$, the circle energy needed for the pilot part of a small allowance $s$ is of order $s^{-1/2}$, not $s^{-1}$ as at the positive-price contact of SC4. This describes the **frame term**, not the cost of reading the banks.

**Lower bound.** Put $s=r-r_{\rm pair}-R_0$. Use the *actual* pre-panel bias $m$ and $J$ in the ordered case and FI2's *auxiliary* bias and $J_*$ in the unrestricted case, writing $J'$ for the appropriate cost. Write $A_c$ for completion, $v=\Pr(A_c^c)$ and define the reliability and squared-mean upper variables as in FI2. Write $a_+$ for the nonnegative mean reliability excess over $x$ and $g_+$ for the mean squared-magnitude excess over **$u$**, not $U$. In particular $g_+\ge\eta$. With $E_2=E(m-z1_{A_c^c})^2$ we have

<a id="qc3a"></a>

$$
 s\ge J'-R_0+\mathscr L^+/(2n)
 \ge E_2/32+\Phi'(z)a_++\mathscr L^+/(2n).
 \tag{QC3a}
$$
This is FI2a with $\chi=0$: the stop graph has curvature at least one and the read price at high $m$ gives the surplus $\Phi'(z)(\beta-t)\ge\beta^2/3$ above the stop slack. The contact equality at read zero is the defining tangent identity. The ordered menu is a subset. The sensor cut still gives $s\gtrsim\vartheta$. Give all $K$ pilots and, in the free case, all panel replies. As in SC7 and FI2, $a_K^2\le\beta^2+2J'$ and $R_0\le(z^2-\beta^2)/2$ by QC1's bounds. This proves the additional weak-frame charge, and the feasibility argument is unchanged.

The reliability identity and Cauchy–Schwarz yield
$$
 |(v-w)(z-t)-a_+|\le \sqrt{E_2},\qquad
 |v-w|\lesssim s/\beta^2+\sqrt{s}/\beta .
$$
Indeed the differences from the ideal two-mode reliabilities $z,t$ are $m-z$ and $(m-\beta)_+$, respectively. For the squared magnitudes, subtract $\beta^2+v(z^2-\beta^2)$. The absolute difference is at most $2z\sqrt{E_2}+E_2$ by expanding the stops and using $0\le g_1(m)-\beta^2\le m^2$. Thus

<a id="qc3b"></a>

$$
 0\le g_+\lesssim\beta\sqrt{s}+s .
 \tag{QC3b}
$$
Unlike FI2b there is no positive linear price for this excess. This is where the squared terms in QC3 originate.

Throughout, $s\gtrsim f_n(K)$: apply AR1K directly for ordered readers. For free readers use FI2's untruncated simulation when $\beta\le.01$; when $\beta>.01$ this bound is automatic outside $s<c\beta^2$ for any fixed $c>0$, and follows inside from the next truncation. In the region $s\ge c\beta^2$ the two other unproved terms of QC3 are $O(\beta^2)$, finishing the lower bound there. Choose $c$ sufficiently small and work henceforth in $s<c\beta^2$. Then
$$
 w/2<v<2w,\qquad E m\le zv+\sqrt{32s}.
$$
In particular completion is possible, so $K,H\ge d$. On noncompletion $b'=m$, where $b'$ is the terminal bias at the relevant background. As in SC3a, the excess $g_+$ covers $\eta$ plus the mean of $(b'-\lambda)_+^2$, even with selection of pilots: apply the pointwise inequality to the posterior for the actual pilot count. Consequently
$$
 v(z-\lambda)_+^2\le 2E_2+2g_+,\qquad
 \eta+(z-\lambda)_+^2\lesssim\beta\sqrt s .
$$
This proves the radius and demand term.

For ordered probes the quantile in SC2 applies unchanged since $v<2w<\gamma$. At its integer $j$ the primary charge is at least a constant times $f_n(j)$ and a mass at least $\gamma/2$ of completed paths has at most $L-j$ pilots available **before seeing any pilot**, with terminal bias at least $\beta-t\ge\beta/3$. Hence $g_+\gtrsim\beta^2\Delta(L-j)$. By QC3b, $s\gtrsim\delta\Delta(L-j)^2$.

For free interleaving the truncation at $L$ of FI2 costs at most $v/2+\beta(zv+\sqrt{32s})/2<3\gamma/4$ for sufficiently small $c$. Hence $s\gtrsim f_n(L)$. The selected-event calculation there did not use a price on the frame. It gives
$$
 g_+\ge\beta^2\{\Pr(m\le t)\Delta(L)-\Pr(A_c^c,m\le t)\}
 \ge\beta^2[.99\Delta(L)-O(s/\beta^2)] .
$$
Here $z-t\ge(11/10-2/3)\beta$, so $\Pr(A_c^c,m\le t)\le E_2/(z-t)^2$, while $\Pr(m>t)\le v+E_2/t^2$. Again $s\gtrsim\delta\Delta(L)^2$. Taking a fixed fraction of the sum of the proved bounds suffices; none requires charging the same resource twice. This completes the converse.

**Upper bound.** Denote the right side of QC3 by $S$. Whenever $S\ge c'\beta^2$ for a fixed small $c'>0$, we have $a_K^2\le z^2+(a_K^2-z^2)_+\lesssim S$. Use SC7's no-panel scheme with $U$ in place of $u$. Its only target-specific requirement was $a_K\ge\sqrt U>\beta>x$, and it costs at most $O(\vartheta+f_n(K)+a_K^2)$ above the primary intercept. This covers the entire weak-frame and short-test range on the feasible set.

Otherwise, by choosing $c'$ sufficiently small, $K,H\ge d$ and the minimizing ordered split or the free choice $L$ gives sufficiently large effective bank depth and sufficiently small mean frame error. More precisely use $j$ and $L-j$ pilots in the ordered case, and in the free case use FI3 and the bank code of FI4. For the pilot counts here $P$ denotes the actual count; put $\bar\Delta=E(1-V_P^2)$. The primary excess is at most $O(\vartheta+f_n(j))$ or $O(\vartheta+f_n(L))$ respectively. Also
$$
 \bar\Delta\le\Delta(L-j)\ \text{or}\ C_0\Delta(L),\qquad
 \eta/\beta^2+\bar\Delta+(z-\lambda)_+/\beta=O((c')^{1/4})
$$
for $c'\le1$, with the bounds in the respective protocols. The panel and calibration archive are independent of this choice of pilot schedule. For the construction alone we may use the QC2 mixture with $H(b)=E h_\lambda(b V_P)$ for that schedule. Indeed the calculation of the **achievable** gain uses only the distribution of this posterior amplitude, independent of the calibration sign and of the intended read/stop position. The primary vote, even on the long-pilot branch, is supplied to the editor and disappears on squaring. The reliability objective is unchanged. By QC2,
$$
 R_{\rm add}
 \lesssim \frac{[\eta+u\bar\Delta+w(z-\lambda)_+^2]^2}{\beta^2}
 \lesssim \frac{[\eta+(z-\lambda)_+^2]^2}{\beta^2}
           +\delta\bar\Delta^2 .
$$
This use of the asymptotic formula as a bound is uniform by its proof. No assertion of fixed-schedule optimality is transferred to a pilot-dependent menu.

For clarity on finite length, take $\lceil nv\rceil$ stops with $v=C/(m-t)\ge w/2$ and round the bias upwards by the one-sided shell construction following GX4b. This costs $v\Phi(m)+O(\ln(en)/n)$ uniformly: $m\ge z>t$, $m=z+o(\beta)$ as the normalized inputs vanish, and the error fractions stay away from zero and one. The remaining positions use no sign label and are read at prior bias zero. Increasing the weight and biases of the stops does not decrease the two gains since $m\ge z>\beta>t$ and $h_\lambda$ increases. This proof tolerates arbitrarily small $\beta$ without requiring a fixed distance to the stop tie. The decoder uses the **actual** posterior. The FW2 test is sound at each reached decision. GX1 implements the protected edit and the direct product of the bank and calibration labels is a single equivariant archive. This proves QC3. $\square$

<a id="qc4"></a>

### QC4. What changes in the scheduling separation

Use FI5's parameters except for QC1's fixed tangent contact, $\eta=0$ and $\Gamma=(\ln L)/(2L)$. Then
$$
 r^*_{\rm free}-r_{\rm pair}-R_0\asymp\frac{\ln L}{L},\qquad
 r^*_{\rm ord}-r_{\rm pair}-R_0\asymp\frac{(\ln L)^2}{L\ln\ln L}.
 \tag{QC4}
$$
Indeed $A_K\to1$ and $u<z^2$ so the weak-frame term vanishes. GX2a gives $\Delta(L)^2\asymp1/(L\ln L)$. At $j\asymp L\ln\ln L/\ln L$ with $j=o(L)$ it gives
$\Delta(L-j)^2\asymp e^{j\ln L/L}/(L\ln L)$.
Use the floor of $L\ln\ln L/\ln L$ for the ordered upper bound and split at four times this value for the lower bound, using monotonicity on either side as in FI5. Thus the same scheduling separation occurs at **half** the logarithmic pilot energy. Neither the power of a radius shortfall nor the frame penalty can be specified by group dimension and conditional TC alone.

<a id="qc4a"></a>

### QC4a. An explicit uniform neighborhood for the mixed coefficient

In QC2 set
$$
 d=\frac{\eta+u\Delta}{w}+(z-\lambda)_+^2,\qquad
 e=\sqrt d/\beta .
$$
This $d$ is a deficit, not the number of signs. If $0<e\le1/64$, the root and dual certificate of QC2 work, and
$$
 1-e/4\ \le\
 \frac{R_{\rm add}}{w\Phi''(z)d^2/(2D_*^2)}
 \ \le\ 1+9e .\tag{QC4a}
$$
These constants are absolute over both parameter regimes, even for any independent posterior amplitude in $[0,1]$ in the fixed-schedule argument.

**Proof.** Use $z-t\ge13\beta/30$ and $7\beta/5<D_*\le2\beta$, the latter from $(z-t)+(\beta^2-t^2)/(z-t)$ using the geometric mean below and $\beta-t\le z-t\le\beta+t$ above. We have $\lambda>\beta$ and $\Delta\le w e^2$. The actual deficit $d_0$ in QC2 lies between $(1-e/384)d$ and $d$ since $2z(z-\lambda)_+\Delta\le(8w/3)ed$. Also $0\le A'-A\le3e^2\beta$, $2z-3e\beta\le H'(z)\le2z$. Thus $H'(z)-A'\ge4\beta/3$ and the slope thereafter is nondecreasing. The root displacement $\xi=m-z$ satisfies $0<\xi\le3d/(4\beta)$ so $m<.801$. The mean slope between $z,m$ lies in $[D_*-4e\beta,D_*+2e^2\beta]$. Therefore
$$
 1-e/16\le \xi D_*/d\le 1+4e .
$$
Indeed $(1-e/384)/(1+2e^2)\ge1-e/16$ and $(1-3e)^{-1}\le 1+4e$. In the pricing formula the numerator is at most $3(m-t)\xi$ and its denominator at least $(m-t)4\beta/3$. Hence $\chi\le2e^2$ and $\alpha\ge m(1-2\chi)>\beta$. These signs suffice, and even rule out extra high-bias reads outside the sound menu by $\alpha(\beta-t)>\chi\beta^2$. Now $1-2e^2\le v/w\le1$ and $\Phi''(m)/\Phi''(z)\le1+3e^2$ by $m<.801$ and the bound on $\xi$. Applying the integral Taylor bounds to the final QC2 identity gives the result by $(1-2e^2)(1-e/16)^2\ge1-e/4$ and $(1+3e^2)(1+4e)^2\le1+9e$. $\square$

<a id="qc5"></a>

### QC5. Uniform maximal scheduling gap, including resolution and blocklength

Here $e$ again denotes Euler’s number, not a normalized deficit. We give an order upper bound on **all** gaps of the FI5 and QC4 kind, as well as an attaining choice of pilot energy. Compare the same endpoints and use the fixed deployment reserve of FI1 for both schedules. Assume $K,H\ge d$, $L=K-d\ge1$, $N=\min(n,L)$, $k=1$ at the positive-price contacts (SC7a and FI1) or $k=2$ at the tangent contacts (QC3). Use $\kappa=\sin(\pi/M)$ for $C_M$, and $\kappa=0$ for $U(1)$. Define
$$
 Q=\frac{\delta\kappa^{2k}}{f_n(L)},\qquad
 T=\frac{N}{L}\ln(e+Q),\qquad
 \mathcal A=\frac{1+T}{\ln(e+T)}.\tag{QC5}
$$
The ratio of ordered to free **excess rates over their common clean contact intercept** is $O(\mathcal A)$ uniformly on the common feasible domain with the symmetry and disk hypotheses. For clean banks, $\lambda=1$ and at the tangent contact $\eta=0$, the supremum of this ratio over feasible pilot SNRs is $\Theta(\mathcal A)$ uniformly. In particular, the two displayed scheduling examples in the manuscript achieve the largest possible order $\ln L/\ln\ln L$ at growing $L$, no such divergence occurs for the circle, and an extremely long read cap compared to blocklength can remove it even on a discrete group.

**Upper bound.** The common nonnegative terms cancel from the question of an upper ratio. It suffices to compare
$$
 B_{\rm ord}=\min_{0\le j\le L}\{f_n(j)+\delta\,\Delta(L-j)^k\},\qquad
 B_{\rm free}=f_n(L)+\delta\,\Delta(L)^k .
$$
Both are subject to the same minimum with $\delta$ in the actual estimates. Clearly $B_{\rm ord}\ge B_{\rm free}$. For the circle a half split suffices by GX2. For finite groups put $x=L\Gamma\kappa^2$ and take $j=\lfloor N/(8k\mathcal A)\rfloor$. Here $\mathcal A\ge1$ by $\ln(e+T)\le1+T$. Then $f_n(j)\le16k\mathcal A f_n(L)$, by the floor estimate for positive $j$ and $N<8k\mathcal A$ for $j=0$. With $x'=x(1-j/L)\ge7x/8$, bounded $x\le2$ gives a bounded frame ratio by GX2a (when the two energies straddle one, both MMSEs are comparable to $\kappa^2$). For $x>4\ln(e+Q)$ the frame term alone at $L-j$ is $O(f_n(L))$, by $Q e^{-kx'}=O(1)$. For the remaining $x>2$,
$$
 \frac{\Delta(L-j)^k}{\Delta(L)^k}
 \lesssim \exp(kxj/L)
 \le \exp(T/(2\mathcal A))
 \le \sqrt{e+T}\le3\mathcal A .
$$
The last inequality follows from $\ln a\le\sqrt a$ for $a\ge1$ and $e+T\le3(1+T)$. This proves the uniform upper bound. If $K<d$, $H<d$, or $L=0$, the two formulas have the same order directly without defining $T$.

**Attainment.** For bounded $T$ a constant lower ratio follows from $B_{\rm ord}\ge B_{\rm free}$; sufficiently large $\Gamma$ is feasible. Suppose $T\to\infty$, hence $Q\to\infty$ and the group is finite. Choose $x>0$ uniquely by
$$
                   e^{kx}(1+\sqrt x)^k=Q,\qquad
                   \Gamma=x/(L\kappa^2).
$$
Then $kx\sim\ln Q$, and $\delta\,\Delta(L)^k\asymp f_n(L)$. This also implies $\Delta(K)\le\Delta(L)=o(1)$, because $Q\le\delta/f_n(L)$. Hence the weak-frame term vanishes: the ratio of the squared target to $z^2$ is uniformly below one by the contact bounds and $\lambda=1$. The exact feasibility conditions hold. The free excess is $\asymp f_n(L)$ since $K\ge L$. For the ordered term split at $j_*=\lceil4N\ln T/T\rceil$. Since $T\le\ln(e+N)$, we have $j_*=o(N)$ and $\ln j_*\sim\ln N$. For $j\le j_*$,
$$
 f_n(j)\ge f_n(j_*)\asymp \mathcal A f_n(L).
$$
For larger $j$ the frame charge is at least that at $j_*$. Relative to $\delta\Delta(L)^k$ this is at least a constant times $\exp(kxj_*/L)\ge T^2$ for sufficiently large $T$, using GX2a, $x(1-j_*/L)\to\infty$ and $kx\ge(\ln(e+Q))/2$. The minimum with $\delta$ cannot truncate the lower bound, since $\mathcal A f_n(L)/\delta\le\mathcal A/Q\to0$. This proves the matching order for the supremum. Finally $T\le\ln(e+L)$ and $(1+t)/\ln(e+t)$ increases for $t\ge0$, so the two example rates in FI5 and QC4 already give the worst possible order as a function of $L$. $\square$

---

<a id="profile"></a>

## Theorem III-F. The missing phase coordinate in the circle limit

The normalized budget in EQ9 resolves the two endpoints. It does **not** alone give a limiting curve between them. We now identify the full family of limits in that experiment. The extra coordinate is the phase of the logarithm of the alphabet size. A Gaussian comparison removes the high-dimensional delayed codebook first; a two-dimensional lattice survives the comparison.

Keep **exactly** EQ9's three times $0,1,\sqrt2$, Gaussian cells, common positive fixed energies, uniform carrier and uniform CFO $\Omega\in[-\pi,\pi]$, independent private $C_M$ symbols, delayed uniform independent time-1 index and $C_M$ actions. Throughout CL1–CL7 take $M,m\to\infty$ and $R_m=(\ln N)/m\to R\in(0,\infty)$. Write
$$
 G=G_{M,m,N},\quad G_*=G^0_{\infty,m,N},\quad
 A=m v_M/M^2,\quad H=M\sqrt A,\quad T=MH,\quad \kappa=6-2\sqrt2 .
$$
Here $H$ is a signal scale and $T$ a local inverse width, not a stopping horizon or a truth variable. The benchmark $G_*$ uses the **same finite** $m,N$ but no CFO; by EQ8 it tends to $F_\infty(R)>0$. The calculations below concern an optimal value of noisy delayed compression, not a bound on an idealized estimator with independent frequency pilots.

<a id="cl1"></a>

### CL1. Scalar factorization and a three-complex-number comparison

Let $\alpha$ be uniform on the circle, independent of $\Omega$, and $W_t$ independent standard proper complex Gaussians of density $\pi^{-1}e^{-|w|^2}$ independent of both. Define the auxiliary experiment
$$
 X_t=H e^{i(\alpha+t M\Omega)}+W_t,\qquad
 \mathcal J(M,A)=E\left|E(e^{-i\Omega}\mid (X_t)_{t=0,1,\sqrt2})\right|.
$$
If $|\ln A|=o(M\ln M)$, then
$$
 \boxed{\quad G=G_*\,\mathcal J(M,A)+O((M!)^{-1/8}).\quad} \tag{CL1}
$$
No distributional approximation of the entire collection of $3m$ payloads in total variation is asserted.

**Proof, posterior and codebook.** Write $L_M=M\ln M$, $Z$ for all payloads, $Y$ for the actual pilot, and $Q(Z)=E(e^{-i\Omega}\mid Z)$. For one independent uniform-root Gaussian experiment at fixed energy $g$ write $p_M$ for its output density relative to the circle reference. By the EQ7 angular expansion, the orders in $p_M$ are multiples of $M$, and those in $p_M d_{M,g}$ are $1$ modulo $M$. The leading terms are respectively one and $d_{\infty,g}$, with the remaining coefficients of order $k$ bounded in mean by $\sqrt{v_{|k|}(g)}$ by Cauchy–Schwarz. EQ9a and the consecutive ratio bound therefore give
$$
 \int |p_M-1|+ E_M|d_{M,g}-d_{\infty,g}|
 \le \exp[-L_M/2+O(M)] .
$$
For the second term integrate $|p_M d_{M,g}-p_M d_{\infty,g}|$ against the reference; there is no division by an arbitrarily small density.

Given $\alpha=M\Theta$ modulo $2\pi$ and $\Omega$, an $M$-th root $\zeta$ of $e^{i\alpha}$ leaves the independent uniform residual carrier root of EQ8. Conditional on these two parameters, the pilot and all payloads are mutually independent after integrating the symbols and carrier root. The posterior of the time-1 symbol at $j$, if the parameters are given in addition to the data, is
$$
 \overline{d_{M,\Gamma}(\bar\zeta Y)}\,d_{M,\gamma}(\bar\zeta e^{-i\Omega} Z_{1,j}).
$$
Replace both factors by circle maps and average back. The true posterior differs in mean absolute value from
$$
 \overline{d_{\infty,\Gamma}(Y)}\,d_{\infty,\gamma}(Z_{1,j})\, Q(Z)
$$
by $O(\exp[-L_M/2+O(M)])$. To see the last substitution, the joint distribution of $(Y,\alpha,\Omega,Z)$ differs in $L^1$ by at most the pilot density error from the experiment replacing $Y$ by an independent circle-law pilot. The mean distance of the two conditional expectations of $e^{-i\Omega}$ given $(Y,Z)$ is at most twice this bound: compare both unnormalized integrals and the two normalizers. In the second law the conditional expectation is $Q(Z)$. This proves the substitution without assuming that the observed payloads do not update frequency.

Let $a_j=|d_{\infty,\gamma}(Z_{1,j})|$, $a$ a variable with this law, and define
$$
 L(\lambda)=E\ln I_0(\lambda a),\qquad P(\lambda)=\lambda L'(\lambda)-L(\lambda).
$$
The $a_j$ are iid, since the conditional radial laws do not depend on the nuisance variables. $P$ increases strictly from zero by the positive tilted variance. Also $L(\lambda)/\lambda\to Ea$ by the Bessel equivalent in EQ9a and bounded convergence. If $P\le C$ then integrating $(L/\lambda)'=P/\lambda^2$ to infinity gives $\lambda Ea-L\le C$, contradicting $s-\ln I_0(s)\to\infty$ at $s=\lambda a$ by nonnegativity, $a>0$ almost surely and truncation. Choose $0<\lambda_-<\Lambda$, $\Lambda\ge1$, with $P(\lambda_-)<R/2$ and $P(\Lambda)>2R$. Set
$$
 \epsilon=\max\big\{m^{-1/3},\,2 e^\Lambda\Lambda^{M-1}/(M-1)!\big\},\qquad
 P(\lambda)=R_m-(4\Lambda+3)\epsilon
$$
with $\lambda$ in this interval, possible eventually. By EQ9a, $\ln m=(1+o(1))L_M$, so $\epsilon=O((M!)^{-1/4})$.

Factor the proxy score into a modulus $D=|d_{\infty,\Gamma}(Y)|\,|Q(Z)|$ and marks $V_j$ obtained by rotating $d_{\infty,\gamma}(Z_{1,j})$ by the common phase of $\overline{d_{\infty,\Gamma}(Y)}Q(Z)$, using any unit phase when the factor vanishes. Then $E D=\mu_\Gamma E|Q(Z)|$ since the pilot radius is independent of the payloads. For a uniform $C_M$ action $a_{\rm act}$ write $U=\operatorname{Re}(\bar a_{\rm act}V_j)$. The averages of $e^{\lambda U}$ and $Ue^{\lambda U}$ differ from their circle averages by at most $\epsilon$: truncate the exponential at degree $M-2$, since Laurent orders of magnitude at most $M-1$ are integrated exactly by roots. Taylor's remainder bounds each tail. Normalizers are at least one by Jensen. Hence the one-coordinate log normalizer and its derivative differ from $\ln I_0(\lambda a_j)$ and its derivative by at most $\epsilon,2\epsilon$ respectively.

For the upper bound, independently multiply the time-1 observations by uniform roots, which preserves their joint law, $D$ and $Q(Z)$ (the exact likelihood uses only powers of order divisible by $M$). Only the corresponding marks rotate. Apply the log-sum and Jensen bound of EQ8 to any fixed codebook under these independent rotations. After integrating, the expected proxy gain is at most
$$
 E D\,(R_m+L(\lambda))/\lambda+O(\epsilon)
 =E D\, L'(\lambda)+O(\epsilon);
$$
the empirical circle log normalizers have mean absolute error $O(m^{-1/2})$ and $D\le1$. This avoids incorrectly factoring a maximum that can be correlated with $Q$.

For attainment draw $N$ rows independently with iid uniform root actions. Outside a set of probability $O(1/(m\epsilon^2))=O(\epsilon)$, the empirical circle log normalizer and its derivative are within $\epsilon$ of their expectations by bounded variances. Given the data on this event, tilt each coordinate by $e^{\lambda U}$ divided by its normalizer. The mean row score differs from $L'$ by at most $3\epsilon$, and variance of the row average is at most $1/m$. Thus with tilted probability at least $1/2$ eventually the average lies within $4\epsilon$ of $L'$. Undoing the tilt gives probability at least
$$
 \tfrac12 e^{-m[P(\lambda)+(4\Lambda+2)\epsilon]}
   =\tfrac12 e^{-m(R_m-\epsilon)}
$$
under the uniform row. Failure of all rows costs at most $\exp(-e^{m\epsilon}/2)=O(\epsilon)$. Choosing the best row gives the matching expectation up to $O(\epsilon)$, hence some deterministic codebook does as well. The same arguments for circle actions and independent circle payloads with $Q=1$ give $G_*=\mu_\Gamma L'(\lambda)+O(\epsilon)$. The mean posterior errors control each maximum by EQ7. This proves $G=G_* E|Q(Z)|+O(\epsilon+\exp[-L_M/2+O(M)])$.

**Proof, uniform likelihood reduction.** In one group let $B=a_M(r)e^{iM\theta}$ be the mark of EQ9 and $S_t$ its sum over the $m$ payloads at time $t$, with true normalized phase $\alpha_t=\alpha+tM\Omega$. For fixed $p=2,3,4$,
$$
 E a_M^p\le e^{-pL_M/2+O(M)} .
$$
Indeed $a_M\le(\sqrt\gamma r)^M/M!$, $r\le\sqrt\gamma+|W|$ in distribution, and the $2j$-th moment of $|W|$ is $j!$; round $pM/2$ up and bound powers below one by one. The log of the single-group likelihood for **every candidate** $\beta$ is, up to a data-only constant,
$$
 2\operatorname{Re}(e^{-i\beta} S_t)+\mathcal E_t(\beta),
 \qquad E[1_{\rm good}\sup_\beta|\mathcal E_t(\beta)|]
 \le e^{-(1/2+o(1))L_M}.
$$
Here good means all payload radii are at most $M/(12\sqrt\gamma)$; its complement has probability at most $3m e^{-c_\gamma M^2}$. To verify the display expand $\ln p_\beta$ to second order on this event, where $|p_\beta-1|=O(4^{-M})$ uniformly by EQ9c. The sum of the linear harmonics at orders $\ell\ge2$ in the normalized angle has expected supremum at most
$$
 2\sum_{\ell\ge2}\left(m v_{\ell M}+\sqrt{m v_{\ell M}}\right)
 \le e^{-(1/2+o(1))L_M};
$$
the individual complex sums have these mean-modulus and standard-deviation bounds by angular orthogonality, and EQ9a controls the tail. For the remaining Taylor errors let $C=2\sum_{\ell\ge2} a_{\ell M}(r)$, so $E C^2\le4(\sum_{\ell\ge2}\sqrt{v_{\ell M}})^2\le e^{-2L_M+O(M)}$. The expectation of the sum on the good event of $a_M C+C^2+a_M^3$ has the desired bound by Cauchy–Schwarz. In the leading quadratic term, after dropping the constant, one needs only $|\sum B^2|$. Its expectation is at most $m\sqrt{E a_M^4\,v_{2M}}+\sqrt{m E a_M^4}$ since $E B^2=e^{2i\alpha_t}E(a_M^2 a_{2M})$. This proves the uniform log approximation. In particular the discarded higher-order linear terms are bounded **after** summation, not by multiplying a pointwise angular error by $m$.

For $s\in\mathbb C^3$ let $f(s)$ be the posterior mean of $e^{-i\Omega}$ using the original uniform priors and likelihood proportional to
$$
 \exp\left(2\operatorname{Re}\sum_t e^{-i(\alpha+tM\Omega)}s_t\right).
$$
A uniform additive log error $d$ changes a posterior mean of a unit variable by at most $\min(2,e^{2d}-1)\le C'd$ for $d\ge0$. Thus $E|Q|=E|f(S)|+O(e^{-(1/2+o(1))L_M})$.

Finally conditional on $(\alpha,\Omega)$ replace the independent summands of $S$ one at a time by complex Gaussians of means $v_M e^{i\alpha_t}$ and centered complex variance $v_M$ with independent equal-variance real and imaginary parts. All real derivatives of $f$ up to degree three are uniformly bounded: differentiating an expectation subtracts a product of expectations and inserts a factor bounded by two, so repeated differentiation gives a bounded number of bounded products. Smooth the modulus to $(|f|^2+\eta^2)^{1/2}$ at $\eta=(M!)^{-1/8}$. This changes it by at most $\eta$ and derivatives of orders two and three are $O(\eta^{-1})$ and $O(\eta^{-2})$ by scaling the smooth norm. Expand at the other summands plus the common mean to order two. First-order terms cancel; each real covariance entry differs by at most $C(v_M^2+|E B^2|)$ and the centered third absolute moments are bounded by $C(E a_M^3+v_M^{3/2})$. The total replacement cost is at most
$$
 C m\left[\eta^{-1}\left(v_M^2+\sqrt{E a_M^4\,v_{2M}}\right)
         +\eta^{-2}(E a_M^3+v_M^{3/2})\right]=o(\eta).
$$
The resulting sums have law $H X_t$, and $f(H X)$ is exactly the Gaussian experiment's posterior by expansion of its squared distances. This proves CL1. $\square$

<a id="cl2"></a>

### CL2. Sharp subcritical orders and the arithmetic phase

In CL1's window set $d_M=\operatorname{dist}(M\sqrt2,\mathbb Z)$. Uniformly along sequences in the indicated ranges,
$$
 \begin{array}{ll}
 H\le1:& G/G_*\asymp H^2 d_M/M,\\
 1\le H\le M:& c A\le G/G_* \le C\sqrt A .
 \end{array}\tag{CL2}
$$
Both powers in the second line are attained. Writing $P_j+Q_j\sqrt2=(1+\sqrt2)^j$ as in EQ9, $M=Q_j$ gives order $A$, while $M=Q_{2j}/2$ gives order $\sqrt A$. These orders hold even on the whole indicated second range, not just at one fixed $A$. CL2 does not assert either power for an arbitrary single specified sequence of alphabets.

**Proof.** Work first with $\mathcal J$. Given the three radii $r_t=|X_t|$, the three angular noises are independent with Fourier coefficients
$$
 c_n(r)= I_{|n|}(2Hr)/I_0(2Hr).
$$
These radii are iid and independent of the nuisance. Integrate the likelihood against $e^{-i\Omega}$ over $\alpha,\Omega$, using angular Haar reference. The integral of the modulus of this **unnormalized** moment over observed angles equals the conditional expectation of the posterior modulus, by cancellation of the density. Its Fourier coefficients indexed by integers $k,l$ at the two nonzero times have magnitudes
$$
 c_{k+l}(r_0)c_k(r_1)c_l(r_{\sqrt2})\,
 \left|\operatorname{sinc}\big(\pi[1+M(k+\sqrt2\,l)]\big)\right|,
 \qquad \operatorname{sinc}(x)=\sin(x)/x.
$$
Indeed the zero-time order must be $-k-l$, and one may reverse all three signs. Absolute summability at fixed radii follows by the exponential series. Thus the angular integral is at least any coefficient and at most both the sum of coefficients and the square root of the sum of their squares, by termwise orthogonality and Cauchy–Schwarz.

Put $w=M(k+\sqrt2\,l)$. The case $l=0$ contributes nothing for $M\ge2$. For $l\ne0$, $|w|\ge c M/|l|$ by $|k^2-2l^2|\ge1$ when $|k+\sqrt2 l|<1$, with the other case immediate. In particular $d_M\ge c/M$. The sinc factor is at most $C l^2 d_M/M$: for $|w|\ge2$ use $|\sin(\pi w)|\le\pi |l|d_M$, and otherwise $|l|\ge c'M$. When $H\le1$ the series bound and the Gaussian even moments give $E c_n(r)\le(2H)^{|n|}/\sqrt{|n|!}$, since $E r^{2j}\le4^j j!$ for $j\ge1$. Sum the coefficients using independence and $|k+l|+|k|+|l|\ge2$ to get the first upper order. Conversely $E c_1(r)\gtrsim H$ by restricting to $1\le r\le2$, an event of probability bounded below by the translated Gaussian density. Use $k=0,l=1$ and $|\sin(\pi M\sqrt2)|\ge2d_M$ for the lower bound.

For $H\ge1$, $E c_l(r)^2\le C(H/|l|)^4$. To see this, integrate the angular density proportional to $e^{s\cos\theta}$ by parts twice, $s=2Hr$. Its normalized second derivative has $L^1$ norm at most $s+s^2 E_s\sin^2\theta\le2s$ since integrating the derivative of $\sin\theta\, e^{s\cos\theta}$ gives $s E_s\sin^2\theta=E_s\cos\theta$. Now use $E r^2=1+H^2$. Among all $k$ and $0<|l|\le L$, the $w$ have distance at least $cM/L$ from zero and that order of pairwise spacing by applying the integer bound to differences. Thus the sum of squared sinc factors over this set is $O((L/M)^2)$ by $|\operatorname{sinc}(\pi(1+w))|\le C/|w|$ and summing inverse squares. For $M=Q_j$, $d_M\le C/M$ and the earlier sine estimate improves this sum to $O((L/M)^4)$. In this last bound use $|\operatorname{sinc}|\le C(L/M)/|w|$ also at $|w|<2$ by spacing from zero. To sum this stronger bound over dyadic shells, one needs more than the fourth-power decay. Independence supplies it: at least one of $|k|,|k+l|$ is at least $|l|/2$, so the expectation of the squared product of the three coefficients is at most $C\min(1,(H/|l|)^8)$. Split at $L=H,2H,4H,\ldots$, use the bound at the lower endpoint of each shell and Jensen's square root. This proves the stated upper orders.

For a lower bound there is an absolute $\epsilon_0>0$ such that $E c_n(r)\ge c_0>0$ whenever $|n|\le\epsilon_0 H$ and $H$ is large. On $r\ge H/2$ the angular second moment on $[-\pi,\pi]$ is at most $C/s$, by $2\theta^2/\pi^2\le1-\cos\theta\le\theta^2/2$ and Gaussian integration (use $|\theta|\le1/\sqrt s$ for the denominator). Then $1-c_n(r)\le n^2 E_s\theta^2/2$. The event has probability bounded below by the Gaussian tail estimate. For $H$ in any fixed compact subset of $[1,\infty)$ and a fixed finite list of orders, use positivity, continuity and a fixed radial interval instead.

Set $\lambda=1+\sqrt2$. Choose two consecutive Pell pairs $k=P_j,l=-Q_j$ and $k=P_{j+1},l=-Q_{j+1}$ with $\lambda^j\asymp H$ and all involved orders at most $\epsilon_0 H$ for large $H$, choosing $j=1$ for bounded $H$ if necessary. Their $w$ have magnitudes $M/\lambda^j,M/\lambda^{j+1}\asymp M/H$. At least one of the two distances to integers is $\gtrsim H/M$: otherwise the nearest integers $p,q$ would have $|p-\lambda q|$ too small, since
$$
 |p-\lambda q|\,|p-(1-\sqrt2)q|=|p^2-2pq-q^2|\ge1
$$
unless both vanish. If both vanish the distances themselves are bounded below by a constant because $M/H\ge1$. Thus one sinc magnitude is $\gtrsim (H/M)^2$. For $M=Q_{2j'}/2$ the integer $P_{2j'}$ is odd and $Q_{2j'}$ even by the recurrence, so $M\sqrt2$ is within $C/M$ of a half-odd integer. Choose the odd Pell index in the two comparisons; its $Q_j$ is odd, and by taking the fixed proportionality in $\lambda^j\asymp H$ sufficiently small, $|l|C/M<1/4$ eventually even for $H=M$. The sine is then bounded away from zero and the sinc magnitude is $\gtrsim H/M$. This proves the second line and its sharpness for $\mathcal J$. All the lower scales dominate $(M!)^{-1/8}$ under CL1's hypotheses, so the same holds for the cache. $\square$

<a id="cl3"></a>

### CL3. Exact interior profiles: the arithmetic survives the noisy limit

Set $\lambda=1+\sqrt2$, $j=\lfloor\log_\lambda M\rfloor$ and $\tau_M=M/\lambda^j\in[1,\lambda)$. For $a>0$, $1\le\tau\le\lambda$ let
$$
 \mathcal L_\tau=
 \left\{\left(\frac{b+c\lambda}{2\sqrt2\,\tau},\
                   \tau(b-c/\lambda)\right): b,c\in\mathbb Z\right\},\qquad
 h=\frac{4\pi^2 a}{\kappa}.
$$
This is a lattice in the plane, distinct from the earlier harmonic subgroup in EQ7. Let $U$ be uniform on $(0,1)$ and $W$ real with density $\pi^{-1/2}e^{-w^2}$, independently. Define
$$
 \mathcal D_\tau(a)=
 E\left|
 \frac{\displaystyle\sum_{(x,y)\in\mathcal L_\tau:\ -U<x<1-U}
              e^{-(W-\sqrt h y)^2}e^{-2\pi i x}}
      {\displaystyle\sum_{(x,y)\in\mathcal L_\tau:\ -U<x<1-U}
              e^{-(W-\sqrt h y)^2}}
 \right| .
$$
The sums converge absolutely, the denominator includes the origin, and $\mathcal D$ is continuous in $(\tau,a)$ for $a>0$, with the two ends of the $\tau$ interval identified. Along **every** sequence with $A\to a\in(0,\infty)$ and $\tau_M\to\tau$,
$$
 \boxed{\qquad G/G_* \longrightarrow \mathcal D_\tau(a),
 \qquad G\longrightarrow F_\infty(R)\mathcal D_\tau(a).\qquad} \tag{CL3}
$$
Equivalently $G/G_*-\mathcal D_{\tau_M}(A)\to0$ uniformly along sequences with $A$ in a compact subinterval of $(0,\infty)$. The set of possible limits at fixed $a$ is the entire image of $[1,\lambda]$ under $\mathcal D_\cdot(a)$, hence a closed interval. Its nondegeneracy need not be presumed; CL4 proves it for a concrete fixed $a$, and in two ranges.

**Proof.** Use CL1. Draw true $\alpha,\Omega$ and rotate the three Gaussian errors into their respective true frames. The resulting vector $W^{(3)}$ has the same independent complex Gaussian law, independent of $U=(\Omega+\pi)/(2\pi)$. In the integral for the Gaussian posterior consider a candidate $\alpha',\Omega'$. Use $r=H(\alpha'-\alpha)$ with the angle difference in $[-\pi,\pi)$, and
$$
 s=T(\Omega'-\Omega)-2\pi H k\in[-\pi H,\pi H),
 \qquad (x,y)=\big(k/M,\ M(\sqrt2 k-l)\big).
$$
Take $l$ so that the third entry of
$$
 D=(r,\ r+s,\ r+\sqrt2 s+2\pi \sqrt A\, y)
$$
lies in $[-\pi H,\pi H)$. Ties are null sets. Then $|k|\le M$ and candidate likelihood, prior truncation and relative phasor are respectively
$$
 L_H(D)=\exp[-\|W^{(3)}-H(e^{iD/H}-1)\|^2],\quad
 0\le U+x+s/(2\pi T)\le1,\quad e^{-2\pi i x-i s/T}.
$$
The exponentials of vectors act componentwise. The common Jacobian cancels. Sum the integrals over these $(k,l)$ domains and take the modulus of numerator divided by denominator. The second entry of $D$ need **not** be principal; its distance to $2\pi H\mathbb Z$ is at least $|s|-|r|$ by the triangle inequality on the circle. Therefore the chord bound gives

<a id="cl3a"></a>

$$
 L_H(D)\le
 \exp\big[\|W^{(3)}\|^2-c(r^2+s^2+A y^2)\big]
 \tag{CL3a}
$$
for an absolute $c>0$: the first principal entry controls $|r|$, the first two control $|s|$, and these and the third control $\sqrt A|y|$.

For $P_j+Q_j\sqrt2=\lambda^j$ the integer pairs $(Q_j,P_j),(Q_{j+1},P_{j+1})$ form an integer basis, since the step matrix has determinant $-1$ and the first two pairs have determinant of absolute value one. Write $(k,l)$ as their combination with coefficients $b,c$. Using $P_j-\sqrt2 Q_j=(-1)^j\lambda^{-j}$ gives exactly
$$
 y=(-1)^{j+1}\tau_M(b-c/\lambda),\qquad
 x=\frac{b+c\lambda}{2\sqrt2\,\tau_M}+\frac{y}{2\sqrt2\,M^2}.
$$
Thus the only additional sign is a reflection in $y$. These linear maps have uniformly bounded inverses for large $M$ by the displayed formulas, and genuine candidate indices satisfy $|x|\le1$. It follows that for $A$ bounded below the right side of CL3a, restricted to $|x|\le1$, is dominated for each fixed noise vector by a summable and integrable multiple of $\exp[-c'(r^2+s^2+b^2+c^2)]$ for some $c'>0$. Here the last $c$ inside the square is the integer coefficient. The same reasoning gives absolute convergence of the limiting sums.

On an even- or odd-index subsequence the map on each fixed integer pair converges. For almost every $U$ none of the limiting strip boundaries lies on any lattice point. All principal-domain constraints disappear pointwise at each fixed $r,s$, and $H(e^{iD/H}-1)\to iD$ with $D$ evaluated at the limit. Dominated convergence therefore gives the ratio of the limiting integrals, whose denominator is positive by the zero pair. In the imaginary noise coordinates write
$$
 B=\begin{pmatrix}1&0\\1&1\\1&\sqrt2\end{pmatrix},\qquad
 n=(\sqrt2-1,-\sqrt2,1)^\top,\qquad B^\top n=0,\quad \|n\|^2=\kappa.
$$
Integrating out $(r,s)$ projects the imaginary residual onto $n/\sqrt\kappa$; explicitly translate $(r,s)$ by the least-squares solution, leaving the same centered Gaussian integral for every $y$. The real-coordinate factor also cancels. Thus each weight is proportional to $\exp[-(W-2\pi\sqrt{a/\kappa}\,y)^2]$, where $W=n^\top\operatorname{Im} W^{(3)}/\sqrt\kappa$ has the stated law. Reflection of $y$ has no effect on the expectation since $W$ is symmetric. Ratios in modulus are at most one, giving CL3 by bounded convergence. The same summable domination and the null-boundary observation prove continuity of $\mathcal D$. Multiplying $b+c\lambda$ by the unit $\lambda$ is an integer basis change and multiplies its conjugate $b-c/\lambda$ by $-1/\lambda$, identifying $\tau=\lambda$ with $\tau=1$ after reflection.

Compactness gives the equivalent formulation by subsequences. Conversely approximate any desired $\tau$ by choosing $M$ near $\tau\lambda^j$, using the appropriate side at endpoints. Take $m$ nearest $a M^2/v_M$ and $N$ nearest $e^{mR}$ (or integer floors); rounding errors vanish. The limiting values are strictly between zero and one by EQ9b, and the interval assertion follows by continuity. $\square$

<a id="cl4"></a>

### CL4. Proving genuine nonuniqueness

There is no universal limit curve in $A$ alone. At the explicit fixed budget $a=16$,
$$
 1-\mathcal D_1(16)>10^{-10},
 \qquad
 1-\mathcal D_2(16)<10^{-12}. \tag{CL4}
$$
In fact for each fixed $\tau$ let $\nu$ be the largest integer with $\lambda^\nu<2\sqrt2\,\tau$ and $d_\tau=\tau/\lambda^\nu$. Then

<a id="cl4a"></a>

$$
 1-\mathcal D_\tau(a)
 \asymp_\tau a^{-1/2}\exp\big[-\pi^2 a d_\tau^2/\kappa\big]\quad(a\to\infty).
 \tag{CL4a}
$$
The strict inequality defining $\nu$ is important; a candidate with $|x|=1$ is available with prior probability zero. In particular the profiles differ at every sufficiently large fixed $a$. CL2 applied along the Pell and half-Pell subsequences and CL3 also give nonuniqueness for every sufficiently small fixed $a>0$.

**Proof.** In the limiting lattice every nonzero point has $|xy|\ge1/(2\sqrt2)$ by taking the norm of $b+c\lambda$. Thus the $y$ coordinates in $|x|<1$ have pairwise spacing greater than $1/(4\sqrt2)$. The smallest nonzero $|y|$ there is $d_\tau$. Indeed write $b+c\lambda=\lambda^\nu z$ for $z=m+n\sqrt2$ with integers $m,n$ and $0<|z|<2\sqrt2\tau/\lambda^\nu\le\lambda$. Its conjugate $z'=m-n\sqrt2$ cannot satisfy $|z'|<1$: the two bounds would force $|n|\le1$, and when $n=1$ one would need $m=1$ or $2$ and $z\ge\lambda$; the negative case follows by symmetry and $n=0$ is immediate. Equality $|z'|=1$ occurs at $z=\pm1$. This proves the claim.

For a nonzero candidate with $b_*=\sqrt h y$ let $p_y$ be its normalized posterior weight in CL3. Ignoring the strip restriction for an upper bound,
$$
 E p_y\le \int \min\{\phi(w),\phi(w-b_*)\}\,dw
 =2\int_{|b_*|/2}^\infty\phi(w)\,dw
 \le \frac{2 e^{-b_*^2/4}}{|b_*|\sqrt\pi},
 \qquad \phi(w)=\pi^{-1/2}e^{-w^2}.
$$
The first inequality uses the weight at the origin. The deficit is at most twice the sum over nonzero candidates. Spacing gives the upper order in CL4a. For the lower order take the point with $y=d_\tau$, available on a set of $U$ of length $1-|x|>0$. Require
$$
 d_\tau/2\le W/\sqrt h\le d_\tau/2+1/h .
$$
Both its weight relative to the origin and the total sum of relative weights are bounded above and below by positive constants for large $a$, by spacing and the Gaussian tail. For any probabilities on unit phases the deficit of the mean modulus is at least $2p_0p_y\sin^2(\pi x)$, by expanding its square. This is bounded below by a positive number depending on $\tau$. The probability of the noise interval has the order in CL4a.

For CL4 use $192<h<200$ by $3.14<\pi<22/7$ and $1.414<\sqrt2<1.415$. At $\tau=1$ one has $d_1=\sqrt2-1\in(.41,.42)$, $|x|=\lambda/(2\sqrt2)\in(1/2,7/8)$. On the displayed interval, with $w=W/\sqrt h$, the nearest relative weight is in $[1,e^{2d_1}]\subset[1,3]$. All other positive $y$ exceed $d_1+.17$ and all negative ones are at most $-d_1$. In both tails the exponents $h y(y-2w)$ begin above $10$ and increase by more than $10$ per step of size $.17$, by $2w\le d_1+2/192$. Thus the total relative weight is below five. The conditional deficit is at least $1/200$ since $\sin(\pi|x|)\ge2(1-|x|)>1/4$. The prior mass is above $1/8$ and the noise probability exceeds $6/(200\cdot 3^{10})$ by the density $\sqrt{h/\pi}e^{-h w^2}$ and $h(d_1/2+1/h)^2<10$. Their product proves the first inequality. At $\tau=2$, $d_2=2(\sqrt2-1)>.82$ and $h d_2^2/4>32$. Successive exponents $h y^2/4$ on either side increase by more than ten, so the upper estimate is at most $8(3/8)^{32}/(1-(3/8)^{10})<10^{-12}$. $\square$

<a id="cl5"></a>

### CL5. Two contributions with their coefficients above the interior window

This calculation resolves the passage from rare wrong aliases to ordinary local uncertainty. It refers to the **moving finite** alias set, not to taking the CL3 limit first. Suppose $A\to\infty$ and $\ln A=o(M\ln M)$. Use
$$
 \mathcal I_M=\{(x,y)=(k/M,M(\sqrt2 k-l)):k,l\in\mathbb Z,\quad 0<|x|<1,\quad |y|\le8\}.
$$
For $i=(x_i,y_i)$ put $\ell_i=1-|x_i|$, $b_i=2\pi\sqrt{A/\kappa}\,y_i$, and define
$$
 \begin{aligned}
 D(x)&=\frac1{2\sqrt\pi}\int_{\mathbb R} e^{-q/2}
  \left(1-\sqrt{1-\frac{\sin^2(\pi x)}{\cosh^2(q/2)}}\right)dq,\\
 \Pi_M(A)&=\sum_{i\in\mathcal I_M}\ell_i D(x_i)\,e^{-b_i^2/4}/|b_i|.
 \end{aligned}
$$
The sum includes **both** signs. Then
$$
 \boxed{\quad 1-G/G_*
  =(1+o(1))\left(\frac{3}{4\kappa A M^4}+\Pi_M(A)\right).\quad} \tag{CL5}
$$
In particular $A/\ln M\to\infty$ gives the equivalent $3/(4\kappa A M^4)$; $A\to\infty$ with $A=O(\ln M)$ gives $\exp[-\Theta(A)]$. No rate of convergence of $(\ln N)/m$ is required. Replacing the benchmark by its limiting value inside the deficit could swamp both terms.

**Proof, uniform comparison with a linear experiment.** By CL1 it suffices to prove the result for $1-\mathcal J$, since $(M!)^{-1/8}=o(T^{-2})$. In CL3's change of variables, include indices with $|k|\le M$ and all $l\in\mathbb Z$. Their $y$ have pairwise spacing at least $1/7$: a nonzero difference of $k$ has modulus at most $2M$, and if $|y-y'|<1$, the nonzero integer norm of the difference gives $1\le |y-y'|(4\sqrt2+1)$; at equal $k$ the spacing is at least $M$. For bounded $|y|$ it also follows that nonzero points have $|x|$ bounded below and different points with bounded $y$ have $|x-x'|$ bounded below independently of $M$ for large $M$. Indeed $|y|(2\sqrt2|x|+|y|/M^2)\ge1$ and likewise for differences.

Let $B_0=\sqrt{40\ln T}$. The event $\|W^{(3)}\|>B_0$ has probability $o(T^{-4})$, for example by a union bound on the three squared moduli. On its complement replace $L_H(D)$ by
$$
 L^0(D)=\exp[-\|W^{(3)}-iD\|^2]
$$
and drop all principal-domain restrictions, retaining the actual strip $0\le U+x+s/(2\pi T)\le1$. For both kernels the integrated mass outside $|r|+|s|+\sqrt A|y|\le C B_0$ is at most $C' e^{B_0^2-c'C^2B_0^2}$ by CL3a (also immediate for $L^0$), spacing and $A\ge1$. Both normalizers are at least $c''e^{-C'' B_0^2}$ from the origin with $|r|\le1$ and a one-sided unit interval of $s$ toward the prior interior. Thus a fixed sufficiently large $C$ makes both discarded fractions $o(T^{-4})$. On the retained region all principal restrictions are automatic and the kernels have ratio $1+O(B_0^3/H)=1+o(1)$ by Taylor's formula; here $\ln T=2\ln M+\tfrac12\ln A$ and $H=M\sqrt A$. A **relative**, not merely additive, comparison of the risks follows: for a random unit phasor $Z_0$, $1-|E Z_0|=\min_{|a|=1} E(1-\operatorname{Re}(\bar a Z_0))$ is an infimum of nonnegative integrals. Therefore the expected deficit for $L_H$ is the expected deficit for $L^0$ times $1+o(1)$, plus $o(T^{-2})$.

**Projection and clipping.** Keep the matrix $B$, unit normal $n/\sqrt\kappa$ and noise $W$ from CL3. Set
$$
 \sigma^2=3/(2\kappa),\qquad d_*=(2\sqrt2-1)/\kappa,\qquad
 \mu=\big[(B^\top B)^{-1} B^\top\operatorname{Im} W^{(3)}\big]_2 .
$$
The subscript selects the second component. Orthogonal Gaussian coordinates give independent $W\sim N(0,1/2)$ and $\mu\sim N(0,\sigma^2)$; this follows also by rotating the radial standard real Gaussian density. Conditional on one index $i=(x_i,y_i)$ before imposing the strip, Gaussian integration of $L^0$ gives relative mass proportional to $\phi(W-b_i)$ and
$$
 s=\mu-2\pi\sqrt A\,d_* y_i+e,\qquad e\sim N(0,\sigma^2).
$$
Indeed $\det B^\top B=\kappa$, the $(2,2)$ entry of the inverse is $3/\kappa$, and the second coefficient of the projection of the third coordinate vector is $d_*$. Put
$$
 u=U+\mu/(2\pi T),\quad x_i'=x_i-d_* y_i/M^2,\qquad
 h_T(t)=\Pr(0\le t+e/(2\pi T)\le1).
$$
After removing the common phase $e^{-i\mu/T}$ the phasor is $\exp[-2\pi i x_i'-i e/T]$. The outer variables $(u,W)$ have joint density $h_T(u)\phi(W)$ by convolution. The posterior on $(i,e)$ has unnormalized mass
$$
 \phi(W-b_i)\,\Pr_e(de)\,\mathbf1_{\{0\le u+x_i'+e/(2\pi T)\le1\}},
$$
where $\Pr_e$ is the centered Gaussian of variance $\sigma^2$. In particular, writing $p_i$ for the normalized branch mass, its true-measure integral over $u$ in any bounded set $E$ is bounded by

<a id="cl5a"></a>

$$
 E_{\rm true}[\mathbf1_{\{u\in E\}}p_i]
 \le |E|\int\min\{\phi(w),\phi(w-b_i)\}\,dw
 \le 2|E| e^{-b_i^2/4}/(\sqrt\pi |b_i|) \tag{CL5a}
$$
for nonzero $b_i$. This uses the origin in the denominator and $0\le h_T\le1$. The integral of the corresponding posterior second moment of $e$ **weighted by $p_i$** is at most $|E|\sigma^2$ by the same origin bound and dropping the indicator. Both observations remain valid after deleting any branches except the origin.

The function $D(x)$ is comparable by absolute constants to $\sin^2(\pi x)$, since $z/2\le1-\sqrt{1-z}\le z$ on $[0,1]$ and $e^{-q/2}/\cosh^2(q/2)$ is integrable. A Pell denominator $Q\in[M/6,M/2]$ has $|M(\sqrt2 Q-P)|\le3$ for large $M$ by the integer norm identity. Thus
$$
 \Pi_M(A)\ge c A^{-1/2}e^{-9\pi^2 A/\kappa}.
$$
Delete all $|y|>8$. Their expected posterior mass on $u\in[-1,2]$ is $O(A^{-1/2}e^{-64\pi^2 A/\kappa})$ by CL5a and spacing. Outside this interval the true probability is $o(T^{-4})$ by the Gaussian tail. Deletion and renormalization change any posterior deficit by at most twice the deleted mass. This costs $o(\Pi_M+T^{-2})$.

**Boundary control.** Only a bounded number of indices remain, including the origin and possibly $x_i=\pm1$. Around each endpoint $-x_i,1-x_i$ delete from $[-1,2]$ an interval of radius
$$
 \zeta=C_1(M^{-2}+\sqrt{\ln T}/T)
$$
with $C_1$ fixed sufficiently large. Their union has length $O(\zeta)=o(1/M)$. On this set upper-bound the posterior deficit by using action one after the common phase removal. Its loss is at most $C(\sin^2(\pi x_i')+e^2/T^2)$ for each $(i,e)$. By CL5a the integrated cost of the first term on the indices in $\mathcal I_M$ is $o(\Pi_M)$, because each $\ell_i\ge1/M$, $|\sin(\pi x_i)|\ge2/M$ and $|x_i'-x_i|=O(M^{-2})$. For $|x_i|=1$ the cost is $O(\zeta M^{-4}e^{-cA}/\sqrt A)=o(T^{-2})$; at the origin it is zero. The second term contributes $O(\zeta/T^2)$ by the weighted moment bound. This step is needed when the closest ambiguity lies almost at the prior edge.

Off these boundary intervals, for $u\in[0,1]$, replace the strip test by $\mathbf1_{\{0\le u+x_i\le1\}}$ and set the true density factor $h_T(u)$ to one. The discrepancy probabilities under $\Pr_e$ and for the true density are $O(T^{-6})$ by the choice of $C_1$. This gives integrated error $O(T^{-6})$ even if individual likelihood ratios are large: the original denominator is at least $h_T(u)\phi(W)$, so in the true-measure integral a normalized total variation change is bounded by the sum of the branchwise unnormalized $L^1$ changes, and $\int\phi(w-b_i)dw=1$. The remaining exterior region with $u\notin[0,1]$ off the excluded intervals has true mass $O(T^{-6})$. Restore the deleted intervals in the new model at cost $o(\Pi_M+T^{-2})$ by the same first and second moment estimates, now with no clipping. The indices with $|x_i|=1$ are absent almost surely. Gaussian integration in $e$ now gives a common magnitude factor $\exp(-\sigma^2/(2T^2))$ (differentiate the Gaussian Fourier integral and integrate by parts). Hence it remains to show that the expected **alias-only** deficit in this model is $(1+o(1))\Pi_M$. The common factor then contributes $\sigma^2/(2T^2)=3/(4\kappa AM^4)$ to first order.

**Resolved pair contributions.** Now $u$ is uniform on $[0,1]$, independent of $W$ with density $\phi$. Nonzero candidate $i$ is present exactly on an interval of length $\ell_i$. Its weight relative to the origin is $e^{q_i}$ with
$$
 q_i=2b_i W-b_i^2,\qquad z_i=e^{-2\pi i x_i'},\qquad s_i=|\sin(\pi x_i')|.
$$
With just the origin and $i$, its deficit is
$$
 F_i=1-\frac{|1+e^{q_i}z_i|}{1+e^{q_i}}
     =1-\sqrt{1-s_i^2/\cosh^2(q_i/2)} .
$$
On changing variable from $W$ to $q_i$, its integral over presence and noise is

<a id="cl5b"></a>

$$
 \frac{\ell_i e^{-b_i^2/4}}{2\sqrt\pi |b_i|}
  \int_{\mathbb R} e^{-q/2-q^2/(4b_i^2)}
        \left(1-\sqrt{1-s_i^2/\cosh^2(q/2)}\right)dq
   \ \sim\ \ell_i D(x_i)e^{-b_i^2/4}/|b_i|. \tag{CL5b}
$$
The bracket divided by $s_i^2$ is bounded by $\cosh^{-2}(q/2)$ and continuous in $s_i\in[0,1]$ with its limit at zero, by rationalizing the square root. Its weighted integral is bounded below by a positive constant. This proves the relative equivalent uniformly since $|b_i|\gtrsim\sqrt A$, $s_i/|\sin(\pi x_i)|\to1$ uniformly and the number of indices is bounded. The same substitution shows that $s_i^2\min(1,e^{q_i})$ integrates to at most an absolute multiple of the right side of CL5b; outside the region $|q_i|\le A^{1/4}$ the integral is little-oh of it, because $e^{-q/2}\min(1,e^q)=e^{-|q|/2}$.

These regions for distinct $i$ are disjoint for large $A$, by spacing of $y$. The full deficit is at most $2\sum_i p_i s_i^2$ by action one, with $p_i\le\min(1,e^{q_i})$ on presence and zero otherwise. Thus outside the corresponding regions the integrated upper contributions are negligible. Within the region for $i$ on its presence interval, call an overlap bad if another present $j$ has $b_j$ strictly between zero and $b_i$. If this does not occur, every other present nonzero $j$ has
$$
 q_j=b_j(b_i-b_j)+(b_j/b_i)q_i\le-c A
$$
by spacing and bounded nonzero $|y_j|$. Thus their total posterior probability $\rho$ is exponentially small. The full loss is at least $(1-\rho)F_i$ because it is a minimum of nonnegative losses. Using the action optimal for the pair gives an upper bound
$$
 F_i+C\rho s_i^2+C\sum_{j\ne0,i}p_j s_j^2.
$$
Indeed this pair action is within $4s_i$ of one by projection of its posterior mean to the circle, using any unit action at a zero mean. The middle term is $o(F_i)$ because $F_i\ge c s_i^2 e^{-A^{1/4}}$ there. The sum is negligible on integration, being outside each $j$'s own region.

For completeness the bad overlaps cost $o(\Pi_M)$, not necessarily a uniformly small pointwise error. Pass on an arbitrary subsequence to a further subsequence with constant index count and convergent $(x_i,y_i)$ for each labelled point. If the closer competitor $j$ has $|x_j|$ bounded away from one, its length and sine are bounded below, and the $i$ term of CL5b is exponentially smaller than its $j$ counterpart because $b_i^2-b_j^2\ge c A$. If instead $|x_j|\to1$, its presence interval has length tending to zero. For $i$ bounded away from these endpoints the overlap is then a vanishing fraction of $i$'s own presence interval. If $|x_i|\to1$ as well, the limits must be opposite by separation of different $x$ entries, so their intervals are eventually disjoint. The same comparisons apply to the integral of the upper bound $s_i^2\min(1,e^{q_i})$ on the bad sets. Because there are boundedly many candidates and this works on every subsequence, the claim follows. Summing CL5b now proves the equivalent and hence CL5. The stated regimes follow from spacing, the Pell lower estimate, and $T^2=AM^4$. $\square$

<a id="cl6"></a>

### CL6. Inverting the critical law for a fixed desired gain

The CL3 profiles are strictly increasing in $a$ from zero to one, for every $\tau$. For any $0<\xi<1$ write $a_\tau(\xi)$ for the unique solution of $\mathcal D_\tau(a)=\xi$. Fix a sequence $N=N_m$ independent of $M$ with $\ln N_m/m\to R\in(0,\infty)$. For all sufficiently large $M$ the minimum below exists and satisfies
$$
 \boxed{\quad
 \min\{m\ge1:G_{M,m,N_m}\ge \xi F_\infty(R)\}
   =\frac{M^2}{v_M}\big(a_{\tau_M}(\xi)+o(1)\big).
 \quad}\tag{CL6}
$$
Thus a phase fluctuation in the window is also a fluctuation of the **acquisition threshold**, not merely a feature of rescaling a bounded utility. For instance $a_1(1-10^{-11})>16>a_2(1-10^{-11})$ by CL4. This is a sample threshold in the three-time experiment, not a read-depth threshold for individual symbol ports.

**Proof.** Write $g_h(z)=\sqrt{h/\pi}\, e^{-h z^2}$, $h=4\pi^2 a/\kappa$, and let $F$ be a half-open fundamental parallelogram of the lattice of shifts $(x,-y)$ with $(x,y)\in\mathcal L_\tau$. On this torus set
$$
 \Psi_h(u,z)=\sum_{(x,y)\in\mathcal L_\tau}
 e^{-2\pi i(u+x)}\,\mathbf1_{\{0\le u+x<1\}}\,g_h(z-y).
$$
The sum is periodic by reindexing. Omitting the phase gives a positive periodic function $P_h$. The ratio $|\Psi_h|/P_h$ is exactly the integrand in CL3 at $(U,W)=(u,\sqrt h z)$ off strip boundaries. Split its integral against $\mathbf1_{\{0\le u<1\}}g_h(z)$ over the translates of $F$; the periodized density is $P_h$. Thus
$$
 \mathcal D_\tau(a)=\int_F|\Psi_h| .
$$
For $0<h_1<h_2$ complete the square to see $g_{h_1}=g_{h_2}*g_{h_3}$ with $1/h_3=1/h_1-1/h_2$. Hence $\Psi_{h_1}$ is the vertical convolution of $\Psi_{h_2}$ with $g_{h_3}$. The integral of the modulus cannot increase by averaging translations. Translation preserves the integral of a periodic function over $F$ by tiling, and all interchanges follow from Gaussian summability on bounded sets and the integrability of the periodized absolute majorant.

In fact the triangle inequality is strict. At any fixed $u$, equality at some convolution point would require all values $\Psi_{h_2}(u,z)$ to lie in one real line through zero, first almost everywhere and then everywhere by continuity in $z$. Resolve perpendicular to this line, multiply by $e^{h_2 z^2}$ and absorb constants. This would give
$$
 \sum_{y:\,0\le u+x<1} c_y e^{-h_2 y^2}e^{2h_2 y z}=0\quad(z\in\mathbb R),
$$
where $c_y$ is the perpendicular component of the phase at $(x,y)$. The sum remains zero for complex $z$: its power series is absolutely convergent at every modulus by Gaussian tails, and every coefficient vanishes by differentiation at zero. Set $z=it/(2h_2)$, multiply by $e^{-it y_0}$ and average over $[-B_0,B_0]$ as $B_0\to\infty$. Since the $y$ are distinct and the coefficients absolutely summable, only the $y_0$ term survives. Thus every phase would lie in that line. But the lattice's horizontal projections contain all integer multiples of $\lambda^{-j}/(2\sqrt2\,\tau)$ for each positive integer $j$ since $\lambda^{-1}=\sqrt2-1$. Their strip phases are dense on the circle, a contradiction. This proves strict increase.

The endpoint limits follow already from EQ9b and CL3 by a diagonal choice of finite systems for a sequence of fixed $a$'s tending to the respective endpoint. The same argument allows changing $\tau$, so the endpoints are uniform. Joint continuity and strict increase then give continuity of the inverse by subsequences. For the upper bound of CL6 round up $(a_{\tau_M}(\xi)+\epsilon)M^2/v_M$ for fixed $\epsilon>0$ and use CL3 on each converging phase subsequence. For the lower bound suppose the target is met along a sequence with $A\le a_{\tau_M}(\xi)-\epsilon$. Fixed bounded $m$ gives zero limiting gain by EQ9's alias argument. Otherwise take a subsequence with $m\to\infty$ and both $A,\tau_M$ convergent. If $A\to0$ apply EQ9b; otherwise apply CL3 and strict increase. Both contradict the target. This argument does not assume that the finite optimal gain is monotone in the group length. $\square$

**Effectivity.** For computable positive $a$ and computable $\tau\in[1,\lambda]$, the integral defining the profile can be enclosed to arbitrary accuracy. For $Y\ge1$ retain all lattice coefficients $|b|,|c|\le5(Y+1)$, which include all points with $|x|\le1,|y|\le Y$ by solving the two coordinate equations. Deleting the rest costs at most
$$
 \frac{8 e^{-h Y^2/4}}{\sqrt{\pi h}\,Y(1-e^{-hY/12})}
$$
in expected modulus, by twice the deleted mass, the CL4 overlap bound and vertical spacing exceeding $1/6$. Truncate $W$ by its Gaussian tail. No exact equality test on the remaining strip endpoints is needed: remove neighborhoods of the finitely many endpoints of arbitrarily small total length. Away from these neighborhoods the index sets are decidable at sufficient precision; in each set the modulus of the normalized sum is Lipschitz in $W$ with constant at most $4\sqrt h\max |y|$, by differentiating the ratio before taking the modulus. This gives a finite mesh bound with elementary series enclosures. For a computable interior $\xi$ the inverse can be found by searching for pairs of rational endpoints with certified strict inequalities and arbitrarily small separation.

**A directly enclosed profile.** Away from the almost-saturated example of CL4 one obtains the stricter operational separation

<a id="cl6a"></a>

$$
 .99319<\mathcal D_1(2)<.99345,\qquad
 .99628<\mathcal D_2(2)<.99653,\qquad
 a_1(.995)>2>a_2(.995). \tag{CL6a}
$$
Here are reproducible interval details for `repro/check_review_limits.py`. Use $w=W/\sqrt h$ so $24<h=8\pi^2/\kappa<25$, and keep $|w|\le1$, $|x|<1$, $|y|\le2$. The combined deletion cost is below $9(3/8)^{24}$ by the preceding tail estimate and the Gaussian tail. The two lattices each leave nine possible points, including zero. Enumerate their integer coefficients through absolute value 15, and partition the $U$ interval at the exact strip changes $-x,1-x$ in $(0,1)$, coalescing coincidences in $\mathbb Q(\sqrt2)$. On each subinterval the active set is fixed. Conjugation and $(U,w,x,y)\mapsto(1-U,-w,-x,-y)$ give symmetry after averaging the subintervals. For $0\le w\le1$ put $p_y\propto e^{-h(w-y)^2}$ over the active points and
$$
 F(w)=g_h(w)\sum_y p_y e^{2\pi i x}.
$$
The desired integrand is $|F|$. Since $p_y'=2h(y-E_p y)p_y$ and $p_y''=4h^2((y-E_p y)^2-\operatorname{Var}_p y)p_y$, the sums of absolute derivatives are at most $4h$ and $32h^2$. Using the Gaussian derivatives yields $|F''|\le (52h^2+2h)g_h\le32550 g_h$.

Use $n=4096$ equal panels on $[0,1]$. On a panel of length $l$ with $|F''|\le B$, a lower integral bound is $l|F(\mathrm{mid})|-B l^3/24$ by the modulus of the integral and Taylor expansion. An upper bound is the trapezoid on endpoint moduli plus $B l^3/12$: linear interpolation of the vector has norm bounded by interpolated norms, and the pointwise error is at most $B x(l-x)/2$ at distance $x$ from the left, by Taylor expansion there toward both endpoints. This uses no differentiability of the modulus at zero. By monotonicity of $g_h$ the sum of the panel $B$'s is at most $32550(n/2+3)$.

The implementation rounds outwards on the $10^{-76}$ grid. For step $d=1/(2n)$ propagate each weight $w_y(v)=e^{-h(v-y)^2}$ from $v=0$ by its first ratio $e^{h(2dy-d^2)}$, multiplying the ratio each step by $e^{-2hd^2}$. Initial exponentials use degree 48 at argument divided by 256 with twice the first omitted magnitude as error then eight outward squarings. For unit phases use degree 70 at an interval midpoint with the next absolute Taylor bound plus half the interval width. The argument brackets are rounded outward to $10^{-25}$. Compute complex component errors before taking lengths by integer squares, use positive denominator intervals, then average the exact strip lengths by enclosures. The verifier compares the resulting rational bounds with CL6a. These are **limiting** gains divided by the positive-rate no-CFO benchmark, not finite-sample simulations or the CL5 large-$A$ approximation.

**Evaluating the CL5 coefficient.** For $t=\sin^2(\pi x)$,
$$
 D(x)=\sqrt\pi\sum_{n\ge1}r_n t^n,\qquad
 r_1=1/2,\qquad r_{n+1}/r_n=(2n-1)^2/[4n(n+1)] .
$$
Indeed symmetrize $e^{-q/2}$ to $\cosh(q/2)$, substitute $z=\sinh(q/2)$, and obtain $\pi^{-1/2}\int_{\mathbb R}(1-\sqrt{1-t/(1+z^2)})\,dz$. Expand $1-\sqrt{1-v}$ in its positive series (differentiate and use the binomial series or the recurrence from $(1-v)f'=(1-f)/2$). The coefficient ratio is $(2n-1)/(2n+2)$. Integration by parts gives the ratio $(2n-1)/(2n)$ for consecutive integrals of $(1+z^2)^{-n}$, starting at $\pi$. The expansion may be integrated termwise by positivity. For $t<1$ the tail is bounded by the first omitted term divided by $1-t$. For $t=1$ the integral gives $D=2/\sqrt\pi$ directly by integrating $1-|z|/\sqrt{1+z^2}$. In particular $D\le2t/\sqrt\pi$. The exact floors of $10^{18}\Pi_M(16)$ below concern the finite **expression** in CL5, not values of the optimal finite-sample gain.

| $M$ | 34 | 41 | 68 | 82 | 96 | 198 | 406 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Floor | 1746166146418 | 203177077941 | 137 | 1753413980736 | 357479061058 | 1752183211330 | 24 |

<a id="cl7"></a>

### CL7. No universal interior profile at any fixed positive budget

For every fixed $a\in(0,\infty)$ the function $\tau\mapsto\mathcal D_\tau(a)$ is locally Lipschitz and has finite one-sided derivatives at each point of $(1,\lambda)$. Its derivative jumps satisfy
$$
 \boxed{\quad
 \partial_+\mathcal D_\tau(a)-\partial_-\mathcal D_\tau(a)>0
 \quad\Longleftrightarrow\quad 2\sqrt2\,\tau\in\mathbb Z[\sqrt2] .
 \quad} \tag{CL7}
$$
Here $\partial_\pm$ denote right and left derivatives in the **same oriented coordinate** $\tau$; off the displayed set they agree. Since the set is dense, the CL3 limit interval is nondegenerate at **every** fixed $a>0$, even restricting $\tau$ to any nontrivial subinterval. For every fixed $0<\xi<1$ the operational threshold coefficient in CL6 is likewise nonconstant on every such interval. The sharp strip edges come from the specified uniform bounded CFO prior. This conclusion is not asserted under smoothing of that prior.

**Proof.** Use CL6's periodization with $t=2\sqrt2\,\tau$, $s=t u$, $v=2\sqrt2 z/t$, and fixed lattice coordinates
$$
 X=b+c\lambda,\qquad Y=b-c/\lambda,\qquad b,c\in\mathbb Z .
$$
Take the fixed half-open fundamental parallelogram $P$ for shifts $(X,-Y)$ centered at zero with edges parallel to $(1,-1),(\lambda,1/\lambda)$. It has no vertical boundary segment. Removing the common phase in the modulus, the profile equals
$$
 \frac{1}{2\sqrt2}\int_P
 \left|\sum_{i:\,-X_i\le s<t-X_i} c_i(t,v)\right|ds\,dv,\qquad
 c_i(t,v)=e^{-2\pi i X_i/t}\, g_h\big(t(v-Y_i)/(2\sqrt2)\big).
$$
Here $i$ ranges over the fixed integer pairs. In a compact neighborhood of a chosen $t_0>0$, only bounded $|X_i|$ matter on $P$. For these indices the $Y_i$ are separated by a positive constant from one another since nonzero differences satisfy $|\Delta X\,\Delta Y|\ge1$. Consequently the sums over those indices of the suprema on the neighborhood and $P$ of $|c_i|$ and $|\partial_t c_i|$ are finite by Gaussian decay.

In a difference at $t=t_0\pm\epsilon$ first vary the coefficients with membership fixed at $t_0$; then vary membership at these new coefficients. The first term of this telescoping difference is Lipschitz and differentiable after integration. Indeed the sum with membership fixed is differentiable, and at $t_0$ it is nonzero for almost every $(s,v)$: for fixed $s$ it is a nontrivial analytic combination of distinct Gaussian translates in $v$, by the same independent-coefficient argument as in CL6. The active set is nonempty by density of the $X_i$. A nontrivial analytic function has isolated zeros, by expanding at a zero to the first nonvanishing coefficient, so the assertion follows by integration over $s$. The derivative may therefore pass under the integral by domination.

For the membership change only **right** endpoints $s_i=t_0-X_i$ move. For a finite set of moving indices their bands of width $\epsilon$ are disjoint for small enough $\epsilon$, since the $X_i$ are distinct. The omitted moving indices can be ignored up to an error in either difference quotient bounded by the vertical height of $P$ times the sum of their coefficient suprema, using the norm inequality and the band widths. This bound tends to zero along an exhaustion; all the stationary memberships in the first term remain in place. It also proves local Lipschitz control, without needing separation of the full set of endpoints. For each retained index substitute $s=s_i\pm\epsilon r$, $0<r<1$. Its quotient has a limit by dominated convergence: the membership-fixed sum has right and left limits by uniform summability, and the cross sections of $P$ have the same one-sided indicator limit at almost every $v$ since no side is vertical.

A right endpoint not meeting a left endpoint gives identical contributions to both derivatives: adding one term on the right changes the norm by the negative of the change when removing it on the left. A collision occurs exactly when some $j$ has $X_j=X_i-t_0$, possible precisely for $t_0\in\mathbb Z[\sqrt2]$. At a collision the two coefficients at $t_0$ have the **same phase**. After rotating this phase to one, let $b_0>0$ be the size of the term leaving membership at $s_i$ as $s$ increases, $a_0>0$ the size of the term entering there, and $Z$ the sum of all other active terms at that line. The right-derivative contribution minus the left-derivative contribution, before integrating over $v$ and the constant factor, is
$$
 |Z+a_0+b_0|-|Z+a_0|-|Z+b_0|+|Z|\ge0 .
$$
Indeed the norm along this real direction is convex, strictly so if $\operatorname{Im} Z\ne0$. The sign follows also directly: an increase in $t$ creates a band with **both** terms instead of just the entering term, and a decrease creates a band with **neither** instead of just the leaving term. The series of contributions is absolutely bounded by twice the earlier sum of suprema times the height.

For strictness choose the collision $X_i=t_0,X_j=0$ at $s_i=0$, whose vertical section contains an interval. The other active $X$ lie strictly between zero and $t_0$ and have dense phases. The imaginary sum is not identically zero on any interval, by independence of Gaussian translates as in CL6. Hence the integrated jump is strictly positive. Returning to $\tau$ multiplies derivatives by a positive constant. Density of $\mathbb Z[\sqrt2]$ follows from its arbitrarily small positive units and their multiples. This proves CL7. If the inverse coefficient at one $\xi$ were constant on an interval then the direct profile at that constant budget would be identically $\xi$ there, impossible. $\square$

---

<a id="release"></a>

## Theorem III-G. The sharp early-release rule for the phase reference

FI3 used a simple screen to give most paths time for bank reads. Here the frame problem can be solved directly with a prescribed early-release probability. Unlike the CFO profile in CL3 this is an experiment with independent Gaussian measurements of **one** frame. It identifies a different, local lattice in the transition from discrete to continuous frames. This chapter is not needed by FI1 or QC3.

<a id="pl1"></a>

### PL1. Exact two-time reduction

Use the GX1 pilot experiment and squared frame loss alone. Let $P,L$ be integers with $0\le P\le L$ and let $p\in(0,1/2)$ be fixed. Optimize over all adapted stopping times $N\le L$ with $\Pr(N\le P)\ge1-p$ and all reports, with independent random coins allowed. Other experiments whose entire potential data are jointly independent of the frame together with **all** the pilot noises are harmless additional coins, including when adaptively interleaved. Write $\mathcal F_j$ for pilot data to time $j$, $R_j=1-|E(g\mid\mathcal F_j)|^2$, $\Delta(j)=E R_j$. For an integrable random variable $D$ define the lower partial expectation
$$
 \mathfrak T_q(D)=\inf_{0\le b\le1,\ E b=q} E[bD],\qquad 0\le q\le1.
$$
This is the integral of the lower $q$ quantiles, not their conditional mean. One can always take $b=1$ below a threshold and $0$ above, splitting its atom to get mass $q$: subtract the threshold in the integrand to prove optimality. It follows also that $|\mathfrak T_q(X)-\mathfrak T_q(Y)|\le E|X-Y|$ on any coupling, since optimizing over that common space gives the same answer.

Here $p$ is a fixed probability, and $O_p$ below allows constants depending on $p$, not a stochastic order. The optimal squared loss is exactly
$$
 \mathcal R(P,L,p)=
 \Delta(L)+\mathfrak T_{1-p}\big(R_P-E[R_L\mid\mathcal F_P]\big).\tag{PL1}
$$
If $P=L$, every policy is early with probability one, reading to $L$ is optimal and the partial expectation vanishes identically. For $P<L$ one may defer each early stop to $P$ and each late stop to $L$, using the posterior report. The event of early release is measurable by $P$, allowing coins. The conditional improvement is nonnegative by the squared projection identity, so equality in the probability constraint is harmless. Conversely the threshold rule implements this optimum. The rule is invariant and the posterior report equivariant; by invariance the same answer holds if the risk and probability requirements are worst-frame rather than Haar-averaged.

<a id="pl2"></a>

### PL2. Discrete, well-resolved case: threshold and constants

For $C_M$ write $u=\sin(\pi/M)$, $c=\cos(\pi/M)$, $s_j=j\Gamma$, $x_j=s_j u^2$, and $r_M=1$ for $M=2$, $r_M=2$ for $M\ge3$. For independent real variables $X,Y$ of density $\varphi(y)=e^{-y^2}/\sqrt\pi$, let $z_{M,p}$ be the $p$-quantile of
$$
 Z=uX-c|Y|.
$$
Its density is $f_M(z)=2\varphi(z)\int_{cz/u}^\infty\varphi(v)\,dv$. This follows by rotating $(X,Y)$ on $Y\ge0$ and using reflection. In particular $\varphi(z)\le f_M(z)\le2\varphi(z)$ on $z\le0$. The quantile lies in a compact subinterval of $(-\infty,0)$ depending only on $p$; for the upper endpoint compare $Z$ with $uX-cY$ under the same coupling. On that compact interval, slightly enlarged inside $(-\infty,0)$, the densities are uniformly bounded below and uniformly Lipschitz, since $(c/u)\exp[-(cz/u)^2]$ is bounded.

As $x_P\to\infty$ one has, **uniformly in $M\ge2$, $L\ge P$ and $\Gamma>0$**,
$$
 \Delta(L)\sim \frac{r_M\sqrt\pi}{2}\,u^2 \frac{e^{-x_L}}{\sqrt{x_L}},
 \qquad
 \mathcal R(P,L,p)\sim
 \Delta(L)+ u^2 f_M(z_{M,p})
 \frac{\exp(-4x_P-4\sqrt{x_P}z_{M,p})}{\sqrt{x_P}} .
$$
Here a ratio equivalent applies to the whole sum; it does not assert equivalence of its difference from $\Delta(L)$ if the second term is negligible. In particular $\mathcal R=O_p(\Delta(L))$ holds **if and only if**
$$
 4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1).\tag{PL2}
$$
This places the critical fractional pilot expenditure at $1/4-z_{M,p}/(2\sqrt{x_L})+O_p(1/x_L)$ in the continuous energy coordinate. If $a=4x_P+4\sqrt{x_P}z_{M,p}-x_L$ stays bounded, the ratio is
$$
 \frac{\mathcal R}{\Delta(L)}
 =1+\frac{4 f_M(z_{M,p})}{r_M\sqrt\pi}e^{-a}+o(1).
$$
All integer choices are tested by the original energy inequality, not by rounding a fractional expansion with an unpriced error. The necessity concerns the pilot-only service with a prescribed early-release probability; it does not assert that a particular fraction of the path budget is necessary in every architecture.

**Proof of the full-pilot equivalent.** Use a single normalized pilot at energy $s$ and $x=su^2$. For center $a_i=\sqrt s\,g_i$, write $p_i$ for the translated Gaussian density. Posterior variance gives the pair formula
$$
 \Delta=\frac1M\sum_{i<j}|g_i-g_j|^2
      \int\frac{p_i p_j}{\sum_k p_k}.
$$
For an adjacent pair at half-distance $\sqrt x$, the same integral with denominator $p_i+p_j$ is
$$
 \frac{e^{-x}}{2\sqrt\pi}\int_{\mathbb R} e^{-t^2}\operatorname{sech}(2\sqrt x\,t)\,dt
 \ \sim\ \frac{\sqrt\pi}{4\sqrt x}\,e^{-x}
$$
by centering on the midpoint, integrating the orthogonal coordinate, and using $\int_{\mathbb R}\operatorname{sech}(v)\,dv=\pi$ (substitute $e^v$). The full denominator changes this by a relative $o(1)$ uniformly. In fact inside the ball of radius $\sqrt x/10$ about the midpoint $a$, any third center at circular index distance $j$ from the first center satisfies
$$
 |a_k-a|^2=
 \tfrac12(|a_k-a_i|^2+|a_k-a_{i+1}|^2)-x
 \ge x\left(1+2(v_j/u)^2\right),\qquad v_j=\sin(j\pi/M).
$$
For $r=v_j/u\ge1$ the competing exponent exceeds the first-pair exponent by at least
$x[(\sqrt{1+2r^2}-1/10)^2-(11/10)^2]\ge x r^2$.
Since $2j/\pi\le r\le j$ and there are at most two such roots per index distance, their total relative likelihood is $o(1)$. Outside the ball the numerator divided by $p_i+p_j$ is bounded by $\sqrt{p_i p_j}/2$, so its discarded mass is at most $e^{-x-x/100}/2$. Finally all nonadjacent pairs cost only $O(u^2\sum_{j\ge2}j^2e^{-4xj^2/\pi^2})$ using the same square-root bound. This is negligible relative to the nearest terms. There are $Mr_M/2$ unordered adjacent pairs, giving the claimed constant.

**Proof of the screened prefix equivalent.** Put $x=x_P$ and work in coordinates relative to the true root, so the observation noise is $X+iY$. On $|X+iY|\le\sqrt x/10$, the nearest competitor has relative likelihood
$$
 T=\exp(-4x-4\sqrt x\, Z).
$$
For $M\ge3$ the other adjacent competitor has likelihood $T e^{-8\sqrt x c|Y|}$, and for $M=2$ there is no second one. All competitors with $j\ge2$ have likelihood at most $\exp[-x(4r^2-.4 r)]$, $r=v_j/u\ge2j/\pi$. Even after multiplication by $r^2$ their sum is $O(Te^{-c_0 x})$ for an absolute $c_0>0$, since $T\ge e^{-4.4x}$ and $4(4/\pi)^2-.4(4/\pi)>5$. The posterior variance is its second moment about the true root minus its squared posterior displacement. The latter is at most the total posterior mass off that root times the second moment, by Cauchy–Schwarz. This yields
$$
 R_P=4u^2T\left(1+\mathbf 1_{\{M\ge3\}} e^{-8\sqrt x c|Y|}
                          +O(e^{-c_0' x})\right)
$$
uniformly on this good event for some $c_0'>0$. The exceptional probability is $e^{-x/100}$.

To justify quantile selection rather than thresholding on the unobservable $Z$, define the **observable**
$$
 D_x=\frac{-\ln(R_P/(4u^2))-4x}{4\sqrt x}.
$$
On the good event $|D_x-Z|\le C/\sqrt x$. Moreover, uniformly over the compact negative interval around $z_{M,p}$,
$$
 \sup_a|\Pr(D_x\le a)-\Pr(Z\le a)|=o(x^{-1/2}).
$$
For $M=2$ the approximation error on the good event is exponentially small. For $M\ge3$, when $|Y|>x^{-1/4}$ the error is exponentially small in $x^{1/4}$ since $c\ge1/2$. The remaining possible differences require both $|Y|\le x^{-1/4}$ and $|Z-a|\le C/\sqrt x$. Their joint density is bounded there uniformly: it is at most $(\pi u)^{-1} e^{-(Z+c|Y|)^2/u^2}$, and the numerator in the exponent stays separated from zero. The probability is therefore $O(x^{-3/4})$. This proves the assertion without replacing an observable threshold by an oracle one.

Select the largest $1-p$ mass of $D_x$ (with ties split), which is the lowest $1-p$ of $R_P$. The cutoff is $z_{M,p}+o(x^{-1/2})$. On the interval from the cutoff to a fixed slightly larger negative point, replacing the distribution function of $D_x$ by that of $Z$ in the integral of $e^{-4\sqrt x(D_x-z_{M,p})}$ costs $o(x^{-1/2})$: integrate by parts, using the bounded variation of the integrand there. Cutoff atoms have mass $o(x^{-1/2})$ by the same distribution-function estimate. Shifting the cutoff back to $z_{M,p}$ costs that same order. The remaining upper tail costs exponentially little in $\sqrt x$. Integrating the uniformly Lipschitz density from $z_{M,p}$ upwards now gives $f_M(z_{M,p})/(4\sqrt x)+o(x^{-1/2})$. Thus
$$
 B_P:=\mathfrak T_{1-p}(R_P)
 \sim u^2 f_M(z_{M,p})
            e^{-4x-4\sqrt x z_{M,p}}/\sqrt x.
$$
Exceptional observations could not have been dropped by multiplying their probability by a trivial unit loss; the cutoff argument is essential when $u$ itself vanishes rapidly.

**Why the two costs add asymptotically.** A policy using the prefix test just constructed has loss at most $\Delta(L)+B_P$. If $x_P\ge x_L/3$, $B_P=o(\Delta(L))$ by the two equivalents, so the lower bound $\Delta(L)$ suffices. Otherwise $t=x_L-x_P\ge2x_L/3$. Conditional on the prefix, let $\pi_i$ be the frame probabilities and $b=1-\max_i\pi_i$. Then $R_P\ge2u^2 b$ by the pair formula. Applying the pair formula to the future experiment with prior $\pi$ and using the arithmetic-geometric mean bound in each denominator gives
$$
 E[R_L\mid\mathcal F_P]\le
 \tfrac12\sum_{i<j}|g_i-g_j|^2\sqrt{\pi_i\pi_j}
                      e^{-t\,|g_i-g_j|^2/(4u^2)}
 \le C u e^{-t}\sqrt{R_P}.
$$
For the last inequality, at each displacement $j\ne0$ modulo $M$ one has $\sum_i\sqrt{\pi_i\pi_{i+j}}\le2\sqrt b+b$: remove the two pairs involving a largest atom and apply Cauchy–Schwarz to the rest. The remaining geometric sum is $O(u^2 e^{-t})$ as in the full-energy comparison.

For an optimizing early event $D$ one has $B_P\le E[R_P1_D]\le\Delta(L)+B_P$. Hence, by Cauchy–Schwarz, the subtracted late risk on that event is at most $C u e^{-t}\sqrt{\Delta(L)+B_P}=o(\Delta(L)+B_P)$ by the full-pilot lower equivalent and $t\ge2x_L/3$. This proves the equivalent of the sum. Finally divide $B_P$ by $\Delta(L)$. A bounded ratio forces $4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1)$; conversely this inequality forces $x_P$ comparable with $x_L$ and suffices. Expanding the positive quadratic root proves the transition and ratio formulas.

<a id="pl3"></a>

### PL3. Circle and unresolved angular cells: the lattice crossover

Here is the complementary high-energy law. Suppose $s_P=P\Gamma\to\infty$, $x_P\to a\in[0,\infty)$ and $P/L\to\rho\in[0,1]$. For the circle use $x_j=0$. For $a>0$ let
$$
 w_j^{(a)}(y)=
 \frac{\exp[-(y-2\sqrt a\,j)^2]}{\sum_{k\in\mathbb Z}\exp[-(y-2\sqrt a\,k)^2]},
 \qquad
 D_a(y)=\operatorname{Var}_{w^{(a)}(y)}(2\sqrt a\,j),\qquad
 d_a=E D_a(Y).
$$
Take $D_0(y)=d_0=1/2$. Here $Y,Y'$ independently have density $\varphi$. Define $B_{a,0}=0$, $B_{0,\rho}=\rho/2$, and for $a,\rho>0$ put
$$
 B_{a,\rho}(y)=
 \rho\sum_{j\in\mathbb Z} w_j^{(a)}(y)
 E_{Y'}D_{a/\rho}
 \left(\sqrt{\rho}(y-2\sqrt a\,j)+\sqrt{1-\rho}\,Y'\right).
$$
Then
$$
 s_P\Delta(P)\to d_a,\qquad
 s_P\mathcal R(P,L,p)\longrightarrow
 E B_{a,\rho}(Y)+\mathfrak T_{1-p}(D_a(Y)-B_{a,\rho}(Y)).\tag{PL3}
$$
For a circle or $a=0$ the second limit reduces to $(1-p+p\rho)/2$. Thus a nonvanishing fraction of early releases on a circle cannot preserve the full leading constant when $P/L$ stays below one. The conditional mixture over $j$ in $B_{a,\rho}$ is important: the realized noise in a frame oriented to the unknown truth is not an observable pilot statistic.

**Proof.** Consider first any single energy $s\to\infty$ with $x=s\sin^2(\pi/M)\to a<\infty$. Conditional on the true frame, rotate it to one and use $U=\sqrt s+X+iY$. Then $s R$ is exactly the posterior variance in the complex plane of $d_j=\sqrt s(e^{2\pi i j/M}-1)$ under weights proportional to $\exp(-|X+iY-d_j|^2)$, with indices centered on zero. For fixed $j$, $d_j\to 2i\sqrt a\,j$, and for $a>0$ the uniform lower bound $|d_j|\ge(4/\pi)\sqrt x |j|$ and the upper bound $|d_j|\le2\sqrt x |j|$ dominate the weight sums through second moments on compact sets of $(X,Y)$. Thus $sR\to D_a(Y)$ locally uniformly. If $a=0$, multiply all sums by mesh $2\pi\sqrt s/M$. With $t=2\pi\sqrt s\,j/M$, $d_j\to it$ locally uniformly in $t$, and $2|t|/\pi\le |d_j|\le |t|$. Gaussian domination of tails makes these Riemann sums converge to the variance of the continuous normal kernel proportional to $\exp[-(y-t)^2]$, namely $1/2$. For the circle use the same integral with $t=\sqrt s\,\theta$ directly. All the convergences hold in mean as well, since by comparison to the estimator $U/\sqrt s$ and conditional Jensen,
$$
 E[(sR)^2]\le E|X+iY|^4=2.
$$
In particular the formulas apply to both the prefix and the final experiment. The functions $D_a$ for $a>0$ are continuous, bounded and periodic, by the same local convergence of the defining sums and by translating the index.

For $\rho=0$ the $s_P$-scaled future risk tends to zero in mean since $s_L\Delta(L)\le1$. For $a=0,\rho>0$ the scaled future risk tends to $\rho/2$ in mean, hence so does its conditional expectation. For $a,\rho>0$, condition on the prefix and average over possible true orientations indexed by $j$ relative to the actual orientation in the foregoing coupling. For candidate $j$ the normalized prefix noise in its own coordinates is
$$
 e^{-2\pi i j/M}(X+iY-d_j).
$$
The future normalized noise at time $L$ is this vector times $\sqrt{P/L}$ plus a fresh Gaussian times $\sqrt{1-P/L}$. Replace $s_L R_L$ by $D_{a/\rho}$ of the final imaginary noise, first in the actual-truth coupling. This replacement has vanishing mean error, hence also after conditioning on the prefix. Its conditional expectation is the mixture over candidates just described. The prefix posterior weights converge to $w_j^{(a)}(Y)$ with summable tails for each fixed prefix noise, and $D_{a/\rho}$ is bounded and continuous. Thus $s_P E[R_L\mid\mathcal F_P]$ converges to $B_{a,\rho}(Y)$ in mean in this coupling. The Lipschitz property of $\mathfrak T_q$ and the exact two-time reduction prove the result. No assertion here uses Gaussian tails in an arbitrary non-Gaussian sensor.

<a id="pl4"></a>

### PL4. Two finite pilot certificates

Both enclosures use the integer and rational arithmetic in `repro/check_review_interleaving.py`.

**A nonasymptotic early-screen interval.** Take $M=2,\Gamma=1,P=36,L=120$. At the prefix release on $|\operatorname{Re} U_P|\ge5$ and let $p$ be the resulting late probability. Then
$$
 .0786496035251<p<.0786496035252,\qquad
 1.4645395<\mathcal R(P,L,p)/\Delta(L)<1.46894695 .
$$
These bounds refer to the **optimal constrained risk**, not a numerical simulation. For $C_2$ the posterior magnitude is $|\tanh(2\sqrt P\,\operatorname{Re}U_P)|$, so this event indeed minimizes the early *component* and $p=\Pr(-11<X<-1)$. The full risk is between
$$
 e^{-L}\frac{\pi-2/L}{2\sqrt{\pi L}}
 \quad\text{and}\quad
 e^{-L}\frac{\pi}{2\sqrt{\pi L}}
$$
by the exact two-root integral, $e^{-v^2/(4L)}\ge1-v^2/(4L)$ and $\int v^2\operatorname{sech}(v)\,dv\le8$ over the real line. At the prefix,
$$
 B_P=\frac{2e^{-P}}{\sqrt\pi}\int_5^\infty e^{-v^2}\operatorname{sech}(2\sqrt P\,v)\,dv
 \in [1-e^{-120},1]\cdot\frac4{\sqrt\pi}\int_{11}^\infty e^{-v^2}\,dv .
$$
The interval follows by factoring the larger exponential out of the hyperbolic cosine. Bound $\int_b^\infty e^{-v^2}dv$ between $e^{-b^2}/(2b+1/b)$ and $e^{-b^2}/(2b)$ by one integration by parts. For the optimum, at each prefix the future pair bound in the proof above reduces to $E[R_L\mid\mathcal F_P]\le e^{-(L-P)}\sqrt{R_P}$. For any candidate early contribution $B\ge B_P$, total risk is therefore at least $\Delta(L)+B-e^{-(L-P)}\sqrt B$. The latter increases over this range, since $B_P>e^{-2(L-P)}/4$ by the given lower bound. The constructive upper bound is $\Delta(L)+B_P$. Cancel the common $e^{-120}$ before arithmetic. The code uses the alternating Gaussian integral up to one, integer square-root bracketing, a Machin identity with alternating arctangents, and alternating Taylor intervals reduced to $[0,1]$ with outward squaring. The tail estimates just proved control the residuals.

**A resolved value of the crossover constant.** For $a>0$, the lattice quantity $d_a$ equals $E\operatorname{Var}(Y\mid Y\bmod 2\sqrt a)$: at a given residue $y$, the alternatives $y-2\sqrt a\,j$ have the weights in the formula. In particular $0<d_a<1/2$. The upper bound is strict, for $E[Y\sin(\pi Y/\sqrt a)]\ne0$ by differentiating the Gaussian characteristic function. To see that transform directly, integrate by parts with $\varphi'=-2y\varphi$. The function $F(t)=E e^{itY}$ satisfies $F'=-(t/2)F$, $F(0)=1$.

At $a=1$ the certificate gives
$$
 .464256057069581487316 < d_1 < .464256057069581487317.
$$
On $[-1,1)$ the residue density is $\rho(y)=\tfrac12 Q(\pi y)$,
$$
 Q(t)=1+\sum_{k\ne0}q^{k^2}e^{ikt},\qquad q=e^{-\pi^2/4}.
$$
Indeed periodize $\varphi$ and integrate against each complex exponential to obtain these coefficients. This series converges absolutely with all derivatives. Equality follows also without appealing to a Fourier inversion assumption: a continuous periodic difference with zero coefficients has zero convolution with each kernel $N^{-1}|\sum_{j=0}^{N-1}e^{ijt}|^2$. Their average is one and they are $O(1/N)$ outside any neighborhood of zero mod $2\pi$ by the geometric series, so convolution converges uniformly to the difference. Now $E[Y\mid y]=-\rho'(y)/(2\rho(y))$ by termwise differentiation of the Gaussian sum. Taking its mean square gives
$$
 d_1=\tfrac12-\tfrac{\pi^2}{4}\,[e^{0it}]\,(Q'(t)^2/Q(t)).
$$
Here the brackets mean the constant Fourier coefficient. Put $A=Q-1$. Retain frequencies through four and round each positive coefficient with error at most $2\cdot10^{-25}$. Both $A$ and $A'$ have absolute coefficient sum below $1/5$, and both rounding-plus-tail errors are below $\epsilon=40\cdot10^{-25}+20(.09)^{25}<10^{-23}$ since $q<.09$ and the omitted derivative terms have ratios below $1/2$. The same absolute bounds hold for the approximations. Thus replacing the numerator and denominator in $Q'^2/Q$ costs at most
$$
 \left(\frac{2/5}{4/5}+\frac{1/25}{(4/5)^2}\right)\epsilon
 \le\epsilon .
$$
Discarding terms of degree at least 30 in the geometric reciprocal in $A$ costs at most $1/(20\cdot5^{30})$ after multiplication by the numerator. The code computes the remaining constant coefficient by exact Laurent-polynomial convolution. This is a finite enclosure of the analytic limit constant; the convergence to that constant was proved separately.

---

<a id="reserve"></a>

## Theorem III-H. Interleaving through the entire deployment-reserve transition

The gain from screening in FI1 is **not free at the bank endpoint**. Here we allow the deployment constraint to move all the way to the full-survivor requirement. At zero reserve the ordered law returns, even for completely interleaved observations. In between, it is a lower partial expectation of the *posterior frame variance* that determines the tradeoff. Taking a constant fraction of the available reserve in a tail estimate is delicate: the equivalence below holds for the optimized resource expression, not necessarily at a fixed split.

<a id="zr1"></a>

### ZR1. The all-reserve law

Use FI1's interleaving experiment (including its upper and lower policy classes), but replace its bank constraints by
$$
 p=a+\xi,\qquad q=b+\min(\xi,\tau),\qquad
 D_0\le p,\quad D_n\le q,\quad D_{\rm dec}\le b+\tau=q+h,\qquad
 h=(\tau-\xi)_+ .
$$
As before, both endpoints are imposed **without** the extra signals. Here $h$ denotes the deployment error reserve, not entropy. Take $0\le\tau\le\delta_*-1/100$ and $0\le\xi<.005$ in the same small common reference neighborhoods as in SC2. The proof uses $q<.068$ and $e_*-.01-q>.025$ from AR1. In particular $0\le h<1/20$. Use either of the following contacts, writing $k$ for a power, not a probe count:

* $k=1$: either regime in SC7, with $U=u$, $R_{\rm ref}=R_c$, $C_1=(z-\lambda)_+^2$;
* $k=2$: either tangent regime of QC1, with $U=u+\eta$, $R_{\rm ref}=R_0$, $C_2=[\eta+(z-\lambda)_+^2]^2/\beta^2$.

Thus the two targets are paid reliability $\ge x$ and squared gain $\ge U$, with $\delta=\Phi(\beta)$ throughout. Feasibility at finite rate is given by SC7 with $U$ in place of $u$, and $a_K$ uses that substitution too. The realization assumptions are the same as there. For $P\ge0$ write $R_P=1-V_P^2$ for the posterior variance of the frame after $P$ pilots, $\Delta(P)=E R_P$ and
$$
 \mathcal T_h(P)=\mathfrak T_{1-h}(R_P)
 =\min_{0\le B\le1,\ E B=1-h}E[B R_P]
$$
as in PL1. Set $L=K-d$. When $K,H\ge d$ put
$$
 \mathcal B_h=\min_{0\le j\le L}
 \left\{f_n(j)+\delta\left[\Delta(L)+\mathcal T_h(L-j)\right]^k\right\},
 \qquad f_n(j)=\ln(e j_n)/j_n,\quad j_n=\min(n,\max(1,j)).
$$
The minimum is over integers; put $\mathcal B_h=+\infty$ when either prerequisite fails. On the feasible domain the infimal rate satisfies
$$
 \boxed{\quad
 r^*_{\rm int}-r_{\rm pair}(p,q)-R_{\rm ref}
 \ \asymp\
 \vartheta+f_n(K)+(a_K^2-z^2)_++C_k+\min\{\delta,\mathcal B_h\}.
 \quad}\tag{ZR1}
$$
The constants are uniform also in $h$. As in FI1 the lower bound does not require the realizability hypotheses on the protected disk and invariant symmetric MAP statistic; the upper bound uses both. The bank margin argument in ZR3 uses a **single** panel of correlation $\beta\le3/5$, not repeated independent purchases of its informative output.

At $h=0$, $\mathcal T_0(P)=\Delta(P)$, so ZR1 has the ordered rate of SC7a or QC3 up to constants. If $h$ is bounded below by a positive constant the **uncapped** scheduling term $\mathcal B_h$ is comparable to $f_n(L)+\delta\Delta(L)^k$ with constants allowed to depend on that bound. Both assertions concern $K,H\ge d$. ZR2 gives a direct Gaussian expression, including for $h\to0$, and ZR5 gives an explicit changing-order example.

<a id="zr2"></a>

### ZR2. Gaussian trimming at a moving probability

Let $Q(v)=\int_v^\infty e^{-y^2}\,dy/\sqrt\pi$, let $z_r=Q^{-1}(r)$ for $0<r<1$ and $z_0=+\infty$. Thus $Q$ uses variance $1/2$. Use $Y(a,z)=a+(a-z)_+$, with $Y(a,\infty)=a$. In this section $a$ is a local signal scale. For finite $C_M$ set $\kappa=\sin(\pi/M)$ and $a=\kappa\sqrt{P\Gamma}$. For every $0\le r\le1/8$,
$$
 \mathcal T_r(P)\ \gtrsim\ \kappa^2 Q(Y(a,z_{2r})),\qquad
 \mathcal T_r(P)\ \lesssim\ \kappa^2 Q(Y(a,z_{r/2}))\quad(a\ge1).
 \tag{ZR2}
$$
Only the second bound requires $a\ge1$.

**Proof of the lower cut.** Select the $1-r$ lowest variances, randomizing ties, and report the posterior mean. Both the selection probability and the unnormalized selected risk are constant under changing the true frame, by equivariance. Restrict to two adjacent frames with equal probabilities, and classify by the nearer of the two centers on selection. A mistake costs at least $\kappa^2$ in squared error, so it suffices to lower-bound the probability of a selected mistake. For $P=0$ the bound is immediate. Otherwise the axis of their mean difference, centered at the midpoint, has laws $N(\pm a,1/2)$. The likelihood ratio is the exponential of $4a$ times this coordinate, so neither other data in the pilot sequence nor independent coins improve upon selecting the largest absolute coordinates and using their signs. Indeed at a given coordinate the conditional classification loss is minimized by its sign and decreases with the absolute coordinate; apply the threshold argument of PL1. The optimal discarded central interval $(-b',b')$ has
$$
 Q(a-b')-Q(a+b')=r,\qquad
 \Pr(\text{selected mistake})=Q(a+b').
$$
For $a\le1$, $Q(a-b')\le5/8<Q(-1)$ implies $Q(a+b')\ge Q(3)$. For $a\ge1$ and $r\ge Q(a)$ we have $Q(a-b')\le2r$, so $b'\le a-z_{2r}$. Otherwise $Q(a-b')<2Q(a)<1/2$, using $Q(a)\le e^{-a^2}/2$ by shifting the tail. Thus $b'\le a$ and integrating the shifted density gives $Q(a-b')\ge e^{2ab'-b'^2}Q(a)$, so $ab'\le\ln2$. The tail estimates of GX2, namely $Q(y)\asymp e^{-y^2}/(1+y)$ on $y\ge0$, now give $Q(a+b')\gtrsim Q(a)$. This proves the lower bound, including $r=0$.

**Proof of the upper cut.** At $a\ge1$, accept the nearest root when its log likelihood exceeds that of every rival by at least $4v$, with $v=a(a-z_{r/2})_+$. Work at true root one, with normalized sum $\sqrt{P\Gamma}+X+iY_0$ and independent real noises of density $e^{-y^2}/\sqrt\pi$. Put $s_j=\sin(j\pi/M)$ and $r_j=s_j/\kappa$ for $1\le j<M$. The true-minus-rival log likelihood divided by four is
$$
 a^2r_j^2+a r_j(s_jX-\cos(j\pi/M)Y_0)
 \ \ge\ r_j^2[a^2+a(\kappa X-\cos(\pi/M)|Y_0|)].
$$
When $v>0$, $\kappa X-\cos(\pi/M)|Y_0|\ge-z_{r/2}$ suffices for acceptance and has probability at least $1-r$ by a two-tail union bound. At $v=0$ accept always. On acceptance a wrong decision for root $j$ requires the displayed likelihood difference to be at most $-v$. The unnormalized selected squared error, and thus $\mathcal T_r(P)$ by using the better posterior report and discarding extra mass, is bounded above by
$$
 8\kappa^2\sum_{j=1}^{\lfloor M/2\rfloor}r_j^2 Q\big(a r_j+v/(a r_j)\big).
$$
For $t=v/a^2\in[0,1]$ the difference of the squared arguments from $(a+v/a)^2$ is $a^2(r_j^2-1)(1-t^2/r_j^2)\ge(r_j-1/r_j)^2$. For $y\ge x\ge0$, shifting gives $Q(y)\le e^{x^2-y^2}Q(x)$. Since $2j/\pi\le r_j\le j$, the resulting series after division by $Q(a+v/a)$ is uniformly bounded, proving ZR2.

**Absorbing probability factors by changing depth.** Define the surrogate $\mathcal D_r(P)=\kappa^2Q(Y(a,z_r))$ for finite groups at $a\ge1$, and $\mathcal D_r(P)=\Delta(P)$ otherwise, including on the circle. With either choice $W,W'\in\{\mathcal T,\mathcal D\}$, $P=L-j$, $P'=L-\lfloor j/2\rfloor$, one has

<a id="zr2a"></a>

$$
 W'_{r'}(P')\ \lesssim\ \Delta(L)+W_r(P)
 \qquad (0\le r,r'\le1/8,\ r\le40r'). \tag{ZR2a}
$$
For the circle use $P'\ge L/2$ and GX2. For finite groups put $A=\kappa\sqrt{L\Gamma}$, $a'=\kappa\sqrt{P'\Gamma}$. For $A\le2$, $W'_{r'}(P')\lesssim\Delta(P')\lesssim\Delta(L)$ by GX2a: at squared scales up to four the frame loss is comparable to $1/(1+P\Gamma)$ at the corresponding count. At $A>2$, $a'\ge A/\sqrt2>1$. The lower cut in ZR2 holds for $\mathcal D_r$ too, by GX2a and $z_{2r}\le z_r$. Its upper cut at $a'\ge1$ likewise applies. It remains to compare $Q(Y(a',z_{r'/2}))$ with $Q(\min(A,Y(a,z_{2r})))$. For $r=0$ or $r'\ge4r$, monotonicity suffices. Otherwise write $z_1=z_{r'/2}>z_0'=z_{2r}>0$. If $2a'-z_1\ge A$ we are done. In the other case $z_1>(\sqrt2-1)A$, and
$$
 z_1-z_0'\le\frac{\ln(4r/r')}{z_1+z_0'}\lesssim1/A
$$
by the shifted tail inequality. The new argument is at least the old minimum minus $O(1/A)$, since $Y$ is increasing in its first argument and 1-Lipschitz in its second. The tail comparison follows from GX2's bounds because the old minimum is at most $A$. This proves ZR2a.

Replacing $\mathcal T_h$ by $\mathcal D_h$ in ZR1 therefore gives the same order: apply ZR2a in each direction, noting $f_n(\lfloor j/2\rfloor)\le3f_n(j)$. If $h\ge h_0>0$, then $\mathcal T_h(\lceil3L/4\rceil)\lesssim_{h_0}\Delta(L)$. For $A$ larger than a constant depending on $h_0$ this follows from the upper cut since $2\sqrt{3/4}\,A-z_{h_0/2}\ge A$; on bounded scales or the circle use GX2 as above. Taking $j=\lfloor L/4\rfloor$ proves the asserted fixed-reserve simplification, the reverse inequality following directly. $\square$

<a id="zr3"></a>

### ZR3. Why a full pilot path cannot buy an uncharged bank advantage

Let $s=r_{\rm lab}-r_{\rm pair}(p,q)-R_{\rm ref}$ for a feasible interleaved code. Use FI2's background with the independent raw-cell simulation table, exposed **only** for bank comparisons. The auxiliary sign bias $m$ is still conditioned on both original raw banks and the archive as in FI2. Write $\mathcal A$ for completion of the panel, $N$ for the number of bank probes, $P$ for the actual pilot count, and $b'$ for the enlarged terminal absolute sign bias. Write $g_+$ for the enlarged mean squared sign bias minus $u$ at either contact (not minus $U$). Use $E_2=E(m-z1_{\mathcal A^c})^2$.

Here are the estimates from FI2 and QC3 used in this proof. Their entropy, sensor and contact calculations are unchanged at these $p,q$: they use the **two original endpoints**, not an assumption about deployment headroom. In particular, retaining the nonnegative endpoint terms of FW4,
$$
 s\ \ge\
 \frac{\mathscr L^+}{2n}
 +\ln((1-q)/q)(q-D_n^+)+E_2/32 .
 \tag{ZR3}
$$
Indeed $H(M|S,T',R)\ge nJ_*$ with latent banks $S$ and independent simulation table $T'$ as in FI2. Substitute this charge in the FW4 entropy identity at the exposed background, and use $J_*-R_{\rm ref}\ge E_2/32$ by FI2a or QC3a. The other cuts give
$$
 s\gtrsim\vartheta+(a_K^2-z^2)_+,\qquad
 g_+\ge E[(b')^2 R_P],\qquad
 g_+\ge U-u+E(b'-\lambda)_+^2 .
$$
For $k=1$, $g_+\le20s$ by FI2b; for $k=2$, $g_+\lesssim\beta\sqrt{s}+s$ by QC3b. The latter bound is **not** $O(s)$ in general.

Generate all $K$ potential pilots in advance and denote their whole observation sequence by $\Pi$. It is independent of the bank, question, label, calibration, panel and reader tapes. For almost every fixed $\Pi=\pi$ put $D(\pi)=\Pr(\text{deployed bank mistake}\mid\Pi=\pi)$. We claim

<a id="zr3a"></a>

$$
 D(\pi)\ge q-16s,\qquad
 \Pr\{D(\Pi)>e_*-.01\}\le40(h+16s).
 \tag{ZR3a}
$$
Fixing the pilots does not reweight the law of any of the other variables just listed. Give a bank oracle the exposed background, full latent survivor, question and entire panel. With fixed pilots these data simulate the deployed bank predictor, including any adaptive use of the informative panel product. **Before the panel**, let $e$ be the full-survivor posterior bit error on this background. Then $E e=D_n^+$, and
$$
 E d(e\Vert q)\le\mathscr L^+/(2n)\le s
$$
by the conditional product-reference chain rule applied to individual bits about the full-survivor centers. Here $d$ denotes binary KL. Conditional on the bit and the oracle data before the panel, every panel word has probability between $(1-\beta)2^{-d}$ and $(1+\beta)2^{-d}$ by averaging FW1 over the remaining calibration uncertainty. The two bit likelihoods thus have ratio at most four on supported states. At $e\le1/5$ the old answer remains optimal for every panel word, including ties; a certain bit needs no comparison. Hence even the full panel improves the mean by at most
$$
 \tfrac12\Pr(e>1/5)
 \le\frac{s}{4(1/5-.068)^2}<15s
$$
for $s>0$, with zero bound at zero. Also $D_n^+\ge q-s$ by ZR3. This proves the first bound in ZR3a, and the second follows by Markov on $D(\Pi)-q+16s$ since $E D(\Pi)\le q+h$ and $e_*-.01-q>.025$. A total-variation comparison alone could lose the order here. The full-survivor margins and the bounded informative likelihood are what give a **linear** exception budget.

<a id="zr4"></a>

### ZR4. Matching converse and construction

**Converse.** The feasibility tests follow by the same extra disclosures as in SC7; its full-information code also works here. Suppose first that $s\ge c\beta^2$ for some sufficiently small fixed $c>0$. The terms $C_k$ and $\min(\delta,\mathcal B_h)$ are $O(\beta^2)$ in both contact regimes. For $s\gtrsim f_n(K)$, if $\beta>.01$ this is automatic up to a fixed constant. Otherwise replace the panel by fresh independent signs, costing at most $\beta E m/2\le.005$ in mean bank error by FI2. The untruncated simulator, with pilots supplied by independent coins, has error at most $e_*-.005$. AR1K at gap $.01/4$ and the same exposed background gives the bound, with depth clamped to $[1,n]$. This completes this case.

Take $s<c\beta^2$ from now on. Reducing $c$ as necessary, FI2c or QC3's reliability calculation gives
$$
 w/2<\Pr(\mathcal A^c)<2w,\qquad E m<.002,\qquad\Pr(m>t)<.003 .
$$
Indeed $E m\le2wz+\sqrt{32s}$ and $\Pr(m>t)\le2w+32s/t^2$. Hence $K,H\ge d$. On noncompletion $b'=m$; thus $(w/2)(z-\lambda)_+^2\le2E_2+2g_+$ and $s\gtrsim C_k$ by the contact-specific bounds in ZR3. Also
$$
 \Pr(\mathcal A^c,m\le t)\le32s/(z-t)^2\lesssim s/\beta^2,\qquad
 g_+/\beta^2\lesssim (s/\beta^2)^{1/k}
$$
since $z-t\ge13\beta/30$.

Truncate the deployed bank simulator on requesting more than $L$ bank probes, guessing fairly there. This loses at most $\Pr(\mathcal A^c)/2<w$ in mean error since a path exceeding that depth cannot complete. Now replace the panel by fresh independent signs, costing at most $\beta E m/2<.0006$. AR1K yields $s\ge c_* f_n(L)$ with $c_*$ the AR1K constant at gap $.01/4$. Take the **least** integer $j\in[1,\min(n,L)]$ with $s\ge c_* f_n(j)$. By reducing $c$, both effective depths exceed one (the AR1K argument uses a dummy depth one if $L=0$), so $j$ exists and $j\ge2$.

On **each** pilot path outside the exceptional set of ZR3a, up to null sets,
$$
 \Pr(N\ge j\mid\Pi=\pi)\ \ge\ .01 .
$$
Otherwise cut before probe $j$, guessing fairly on truncation, and replace the panel by independent signs. The replacement bound is still $\beta E m/2<.0006$ at this fixed pilot path: the raw banks, label, latent simulator, calibration and panel have not been tilted. In particular the conditional panel law given the whole raw banks, label, question and even the latent simulator uses the same $m$; the reader does not know the panel product in advance. The bank error is now at most $e_*-.01+.005+.0006<e_*-.01/4$. The fixed pilot path can be built into the tree, the fresh simulated signs and reader coins are independent, and each raw probe is simulated with one latent survivor probe. This contradicts AR1K at $j-1$ by the choice of $j$. The argument conditions on potential pilot observations, **not** on the selected pilot count.

On the event $F=\{\mathcal A,N\ge j,m\le t\}$ we have $P\le L-j$ and $b'\ge(\beta-t)/(1-\beta t)\ge\beta/3$ by FW2. More generally if $F'$ is any of the events $F$ or $\{\mathcal A,m\le t\}$, with pilot limits $l=L-j$ or $l=L$ respectively,
$$
 g_+\ge(\beta^2/9)E[1_{F'}R_P]\ge(\beta^2/9)E[1_{F'}R_l].
$$
Indeed condition on the independent nonpilot primitives (bank, source signs, panel and tapes), including unused panel replies and the reader tape, not the latent frame or its target. The event $F'\cap\{P=p'\}$ is then measurable using just the pilot prefix of length $p'$. For $p'\le l$, the conditional expected posterior variance at $l$ is at most $R_{p'}$ by Jensen. Sum over $p'$, and then remove the conditioning. This step does not regard the events as independent of the pilots.

With the second event, independence of $m$ and $\Pi$, and the noncompletion bound at $m\le t$, we get
$$
 .997\,\Delta(L)\le9g_+/\beta^2+O(s/\beta^2).
$$
With $F$, use the depth probability just proved and subtract $\Pr(m>t\mid\Pi)=\Pr(m>t)<.003$ on good pilot paths. Since $0\le R_{L-j}\le1$, this yields
$$
 .007\,E[1_{\{D(\Pi)\le e_*-.01\}}R_{L-j}]
 \ \le\ 9g_+/\beta^2+O(s/\beta^2).
$$
If $h\le1/320$, the left expectation without its coefficient is at least $\mathcal T_{40h}(L-j)-640s$ by ZR3a: enlarge the good subset to mass $1-40h$ if needed, with a randomized fraction costing at most the missing mass, or discard extra mass. Selection using future observations cannot improve the lower partial expectation of the prefix variable itself. Consequently
$$
 \Delta(L)+\mathcal T_{40h}(L-j)\lesssim (s/\beta^2)^{1/k}.
$$
Use ZR2a with $r=40h$, $r'=h$ and depth $\lfloor j/2\rfloor$. Since $\delta\asymp\beta^2$, we obtain $\mathcal B_h\lesssim s$. If $h>1/320$, this already follows from the $\Delta(L)$ bound, $s\ge c_* f_n(L)$ and the fixed-reserve simplification in ZR2. As $f_n(K)\le f_n(L)$ this completes the converse.

**Construction.** Denote the right side of ZR1 by $S_*$. If $S_*\ge c'\beta^2$ for a sufficiently small fixed $c'>0$, the no-panel code of SC7 with gain requirement $U$ works, because $a_K^2\le z^2+(a_K^2-z^2)_+\lesssim S_*$. Its primary code meets $q$, not just $q+h$, and its rate above the primary intercept is $O(\vartheta+f_n(K)+a_K^2)$, including the exact-storage case there.

Otherwise $K,H\ge d$ and $\mathcal B_h$ is small, since $\delta\ge\beta^2/2$. Take its minimizing $j$, with $\min(n,j)$ large, and begin with $L-j$ pilots. Release the lowest $1-h$ fraction of posterior variances, splitting ties by independent coins. On those paths run the ordinary GX3a bank code of cap $j$. On the remaining $h$ paths use all $L$ pilots and guess the bank bit fairly without probes. At $h=0$ release always. The bank archive, independent of the pilots, still attains both original endpoints and costs $r_{\rm pair}+O(\vartheta+f_n(j))$. Deployment error is at most $(1-h)q+h/2\le q+h$. The posterior frame estimate is equivariant and its expected variance satisfies
$$
 \bar\Delta\le \mathcal T_h(L-j)+\Delta(L).
$$
The early contribution is exactly the first term and the late contribution is bounded by the full potential-stream expectation. The release rule uses only observable pilot data.

All paths still have room for $d$ panel signs. The pilot schedule is independent of the calibration service, so the active part of FI4 ($k=1$) or QC3's construction ($k=2$) now uses this $\bar\Delta$. Indeed $S_*<c'\beta^2$ ensures $\lambda\ge\beta$ and sufficiently small $\bar\Delta$; at the tangent contact $\eta/\beta^2+(z-\lambda)_+/\beta=O((c')^{1/4})$. The rounded stop mixture and unencoded read positions there cost at most
$$
 R_{\rm ref}+O(C_k+\delta\bar\Delta^k+\ln(en)/n).
$$
The sign posterior uses the actual record, the FW2 test is sound with its matched pricing, and the frozen vote factor cancels in the edit loss even when the bank answer is a fair guess. This is one feasible interleaved code; $\ln(en)/n\le f_n(j)$ absorbs rounding. Together these bounds prove ZR1. $\square$

<a id="zr5"></a>

### ZR5. Where the order separation begins

Take the clean $C_2$ examples FI5 ($k=1$) or QC4 ($k=2$), with $\xi=0$ so $h=\tau$ and $q=b$. In particular $\lambda=1$, $\eta=0$ at the tangent contact, $H\ge d\ge2$ with $d$ fixed, $n=L=K-d\to\infty$, $\Gamma=(\ln L)/(kL)$, and the contact uses $\beta=3/5$. Uniformly over $0\le h\le\delta_*-1/100$ one has
$$
 \boxed{\quad
 r^*_{\rm int}-r_{\rm pair}(a,b)-R_{\rm ref}
 \ \asymp\ \frac{(\ln L)^2}
 {L\left[\ln\ln L+\big(k^{-1}\ln L-\ln(1/h)\big)_+\right]} .
 \quad}\tag{ZR5}
$$
Use $\ln(1/0)=+\infty$. Thus with $h=L^{-\alpha}$, fixed $\alpha>0$, the free $O(\ln L/L)$ regime holds for $\alpha<1/k$, whereas at and above $1/k$ the order is the ordered one. At intermediate moving exponents the gain over ordering can itself have intermediate orders. This is a scheduling effect in **excess rates**, not a change in the optimal unrestricted archive constant.

**Proof.** Put $\ell=\ln L$, $A^2=\ell/k$, $B=\ln\ell+(A^2-\ln(1/h))_+$. Then $B\in[\ln\ell,\ln\ell+A^2]$. The weak-frame term is zero eventually since $A_K\to1$ and $u<z^2$. By ZR1 and ZR2 use the surrogate $\mathcal D_h(P)$ in the minimum. For this binary group, with $a^2=A^2(1-j/L)$, the surrogate is comparable to $Q(Y(a,z_h))$ also for $a<1$, since both quantities are bounded above and below by positive constants there. Likewise $\Delta(L)\asymp Q(A)$. Its $k$-th power is at most a constant times $L^{-1}$.

For the upper bound set $j=\lfloor LB/(10A^2)\rfloor$, so $f_n(j)\lesssim\ell^2/(LB)$ and $a^2\ge A^2-B/10$. Write $y=Y(a,z_h)$. For $h>0$, $z_h^2\le\ln(1/h)$ by shifting the tail. For all $h$,
$$
 y^2\ge a^2,\qquad y^2\ge2a^2-z_h^2
$$
by expanding when $a>z_h$. These give $y^2\ge A^2-(\ln\ell)/5$: if $\ln(1/h)\ge A^2$ use the first, otherwise use the second. Thus $Q(y)^k\lesssim L^{-1}\ell^{k/5}\lesssim\ell/L$, as required.

For the lower bound, if $B\ge A^2/16$ use $f_n(L)$. Otherwise at every $j\le 4 LB/A^2$ the bank term alone suffices, by monotonicity and $\ln(4 LB/A^2)\sim\ln L$ uniformly there. For larger $j$, $a^2\le A^2-4B$. If $z_h\le A$, the Gaussian lower tail gives
$$
 z_h^2\ge\ln(1/h)-\ln(1+A)-O(1)
 \ge A^2-2B
$$
eventually. In all cases $z_h\ge a$, so $y=a$. Thus
$$
 Q(y)^k\gtrsim\frac{\exp(4kB)}{L(1+A)^k}
 \gtrsim\frac{\ell^2}{LB}.
$$
The common fixed $\delta>0$ does not truncate this vanishing lower order. This proves the claim. $\square$

**Finite check on the tail operation.** Take $C_2$, $P=16$, $\Gamma=1$, and $a=\sqrt{P\Gamma}=4$. For $b'=1,2$ put $r_{b'}=Q(a-b')-Q(a+b')$. Then
$$
 .00001104<r_1<.00001105,\qquad
 .002338<r_2<.002339,\qquad
 71000<\mathcal T_{r_1}(P)/\mathcal T_{r_2}(P)<72000 .
$$
These are selected prefix variances, not ratios of total rates. The real part of the normalized sum has symmetric mixture density $e^{-v^2-a^2}\cosh(2av)/\sqrt\pi$, with posterior variance $\operatorname{sech}^2(2av)$. Thus the optimum keeps $|v|\ge b'$, and
$$
 \frac{4Q(a+b')}{1+2^{-4ab'}}
 \le\mathcal T_{r_{b'}}(P)
 =4\int_{b'}^\infty\frac{e^{-(v+a)^2}}{\sqrt\pi(1+e^{-4av})}\,dv
 \le 4Q(a+b').
$$
The intervals follow by the finite calculation in `repro/check_reserve.py`: use $\pi/4=\arctan(1/2)+\arctan(1/3)$ with 112 terms and the first omitted term for each alternating series, take reciprocal square roots by bounding integer squares on a $10^{-54}$ grid, then integrate the first 228 terms of the exponential series on $[0,j]$, $j=2,3,5,6$. The first omitted integrated term bounds the error because the alternating magnitudes decrease in the tail.

---

<a id="locked"></a>

## Theorem II-D. One shared parameter vector: rank, leakage and archive cost

A transcript-indexed table is not the only way to implement a protected correction. We now require one update vector chosen **without seeing the record**, applied to a fixed feature map at every site, with a single Euclidean budget. In this model a change can be impossible for lack of rank even when the mean response space of ED3 is large. We will obtain an exact rank law for leakage, a substitution into the shared-cap theorem, and an explicit finite-length minimum-memory law. In particular one need not count an independently trainable parameter for every leaf.

<a id="sl1"></a>

### SL1. Locked features and simultaneous exact protection

Use $n$ site experiments. A site is a question index, not a latent row. Site $i$ has its actual frozen record $Z_i$ and a scalar target $T_i$ of modulus one, real or complex. No coupling of the site experiments on a common probability space is required. Examples are the sign in FW1 times the frozen vote, and that product times the frame in GX1. Take all expectations for a site under its own specified law, including any public tape and question-side randomness. An operation may not change that law. We require the old outputs to remain pointwise unchanged, implementable by an immutable branch.

For this chapter $Z_i$ is the observed record, not FW1's latent calibration sign. $D$ counts editable real parameters, not paid loss; $b$ denotes a response cap, not the AR1 endpoint. Take $D$ real parameters **after** exact linear protections have been eliminated as in ED1. The initially zero revision output at site $i$ becomes
$$
 F_i(Z_i)h,\qquad h\in\mathbb R^D,\quad
 \|h\|_2\le\rho,\qquad \|F_i(z)\|_{\rm op}\le\sigma,
 \qquad b=\rho\sigma ,
$$
where $\rho,\sigma>0$ and complex output is a real Euclidean plane. For every $z$, $F_i(z)$ is a real-linear map into $\mathbb R$ or $\mathbb C$. Its dependence on $z$ may be nonlinear. The measurable feature maps are fixed at design time, the same for all requests. Only $h$ depends on the request; it cannot depend on the archive word, label, tape, observations or hidden truth. In particular a request is not a second input to $F_i$. The features have access to the original reader's record, no additional stream. They must be pathwise equivariant when required: we use actions fixing each site, scalar sign actions or orthogonal actions on the output, with equivariant versions of the posterior means. This last hypothesis holds by the finite symmetry formulas or the explicit kernels in the physical constructions. On invariant null sets the maps may be set to zero. Our sufficiency statements design the features; an arbitrary preassigned matrix need not attain them.

Let $m_i=E(T_i\mid Z_i)$, $X_i=|m_i|$ and use
$$
 h_c(x)=x^2-(x-c)_+^2,\qquad
 a_i=\min\{c\in[0,1]:E h_c(X_i)\ge u_i\},
 \qquad 0<u_i\le1 ,
$$
where a missing minimum is $+\infty$. For each nonempty set $S\subseteq\{1,\ldots,n\}$ of size at most $s$, $1\le s\le n$, and every choice $y_i=\pm1$ on $S$, require
$$
 E|y_iT_i-F_i(Z_i)h|^2\le1-u_i\quad(i\in S),\qquad
 F_j(z)h=0\quad(j\notin S)
$$
on the preserved records. Use all records for pointwise protection, or all almost surely; the criterion is the same. There is such a design if and only if
$$
 \boxed{\quad D\ge n,\qquad \sum_{i=1}^s a_{(i)}^2\le b^2,\quad} \tag{SL1}
$$
where $(i)$ is the order of decreasing $a_i$. When all complex polarities $|y_i|=1$ rather than just the two signs must be served at **every** site (all complex scalar sites, with commuting frame rotations), replace $D\ge n$ by $D\ge2n$.

**Proof.** Under a pointwise bound $c$, radial clipping of $m_i$ to that ball is the optimal predictor and gives improvement $E h_c(X_i)$ over zero. For each singleton, the response under the chosen update must be nonzero on its own site. These $n$ vectors are linearly independent by testing the responses at each site. For arbitrary complex polarities consider the real-linear functional with complex values
$$
 h\ \mapsto\ E[\overline{T_i}\,F_i(Z_i)h]
$$
on the parameter subspace null at all other sites. Its image must be the whole plane: otherwise a unit polarity orthogonal to it has no possible positive gain. Two directions realizing a real basis at each site give $2n$ independent directions by the same test.

For any fixed $S$, average its choices $h_y$ over independent fair **requested** signs. Write $h_i=E_y y_i h_y$. Then $\sum_{i\in S}\|h_i\|^2\le E_y\|h_y\|^2\le\rho^2$ by expanding $E_y\|h_y-\sum y_i h_i\|^2$. Convexity of squared error gives $E|T_i-F_i h_i|^2\le1-u_i$. Hence $\sigma\|h_i\|\ge a_i$. Apply this to the $s$ largest requirements. It also applies to sign choices inside the complex request set.

Conversely set $f_i$ to $m_i$ clipped at $a_i$. Use one real coordinate per site, the row $F_i h=(\sigma/a_i)f_i h^{(i)}$ and update $h^{(i)}=y_i a_i/\sigma$ on $S$, zero elsewhere. For complex polarities take two real coordinates as one complex coordinate and use complex multiplication. All requirements, including the operator bound, are immediate. Each coefficient is computed from the ordinary record by a fixed map. A frozen branch can preserve an entire old serialization; the proof is not inferring byte equality from an expected risk. $\square$

<a id="sl2"></a>

### SL2. Substitution for a pointwise cap, and a finite heterogeneity bound

If the $X_i$ have identical laws and $u_i=u$, then at $D\ge n$ (two polarities) SL1 is exactly the unit-target disk test with
$$
                    \lambda=\min(1,b/\sqrt s). \tag{SL2}
$$
In particular the $s=1$ construction works for **any** laws with all the requested individual risks feasible at cap $b$. For the label and read experiments FW1, GX1, SC1 and FI1, assume the uniform independent site query and permutation symmetry of the full experiment. This includes exchangeable auxiliary marks or an equivalent simulation that preserves their access restrictions, not just source independence of a side tape. Then a pointwise-cap design meeting a *mean* squared risk target for each polarity yields one meeting all **individual** targets at the same cap: use an independent uniform public permutation on site indices before running the design, undone on the queries. Permute both banks, marks and calibration positions consistently. Conditional on the permutation the transformed experiment has its original law, the label cap and path costs do not change, and the equipped policies remain sound when conditioned on that permutation. The laws of the posterior magnitudes, now averaging over the permutation, agree across sites. One may always replace the terminal report by its optimal clipped posterior without changing the frozen protocol. In this paragraph policies and frozen votes must not be redesigned after the request, the edited target before polarity is fixed by the service, and the clipped posterior must be permitted by its symmetry requirements. These conditions hold in the achievability constructions above. In converses the relaxed posterior bound always applies.

Thus at $s=1$ with the public permutation and $D\ge n$ the single-update restriction gives exactly the same minimum rates as the corresponding pointwise problem for the unrestricted equivariant posterior models just described. At arbitrary $s$ this is an exact equality **within site-symmetric designs**. One cannot assume a random permutation preserves a pre-existing association between feature scale and update direction. The following quantitative relaxation avoids making that assumption.

For any SL1 design with common $u$, even with unequal sites, the best mean improvement using a pointwise cap $\lambda$ from SL2 is at least

<a id="sl2a"></a>

$$
     \frac1n\sum_i E h_\lambda(X_i)\ \ge\
          u\left(1-\frac{s-1}{n}\right). \tag{SL2a}
$$
At most $s-1$ indices have $a_i>\lambda$ (none at $\lambda=1$). This proves the bound. In particular the same threshold is recovered in the large-block limit with $s=o(n)$ at points of left continuity in the demanded gain, when the reduced radius is held fixed. More precisely, for fixed $u>0$, fixed $\lambda$, and a sequence of these permutation-invariant protocols with public permutations allowed, let $r_n(v)$ be the infimum rate at gain $v$ with the pointwise cap, and $\tilde r_n$ the rank-sufficient, exactly protected optimum at gain $u$. Then
$$
             r_n(u(1-(s-1)/n))\le \tilde r_n\le r_n(u).
$$
If the limiting $r(v)$ exists at and just to the left of $u$ and is left continuous there, comparison at any fixed $v<u$ proves the assertion, with no exchange of two nonuniform limits.

<a id="sl2b"></a>

**SL2b (a public shuffle need not preserve simultaneous editability).** For $n=s=4$, $u=1/4$, $D=4$, $b=19/16$, use fair signs. At one site reveal with probability $64/247$, otherwise erase. At the other three take binary symmetric measurements of crossover $1/4$. The first magnitude is one on revelation and zero otherwise, the others are always $1/2$. Their least caps are $13/16,1/2,1/2,1/2$ since $(64/247)h_{13/16}(1)=1/4$ and $h_{1/2}(1/2)=1/4$. The sum of the four squared caps is exactly $(19/16)^2$, so SL1 is feasible. At the uniform cap $b/\sqrt s=19/32$ the mean gain is strictly smaller:
$$
           \big[(64/247)h_{19/32}(1)+3/4\big]/4<1/4 .
$$
After uniform public shuffling a simultaneous locked design would require this uniform-cap gain by SL2, hence fails. This distinguishes a given acquisition experiment from optimization over new acquisitions.

<a id="sl3"></a>

### SL3. Sharp leakage law for insufficient edit rank

Now use **one selected site and two polarities** at a time, a common required gain $0<u\le1$, and $1\le D\le n$. Keep the immutable branch, but replace exact protection of the other, initially zero, revision outputs by the worst-singleton budget $\mathcal L\ge0$
$$
 \sum_{j\ne i} E|F_j(Z_j)h_{i,y}|^2\le \mathcal L,\qquad y=\pm1.
$$
This is a sum, not a mean; targets are still tested **at every site**. The quantity charged is the actual squared perturbation on each other site's record distribution, not its signed average. Let $d_i^2$ be the least possible $E|f_i|^2$ subject to a record-measurable prediction with
$$
 |f_i|\le b,\qquad E|T_i-f_i|^2\le1-u .
$$
If this is infeasible no locked design works. Otherwise $d_i>0$, and a minimizer is
$$
 f_i=\operatorname{clip}_{b}(c_i m_i),\qquad
 0<c_i\le1,\qquad 2 E\operatorname{Re}(\overline m_i f_i)-E|f_i|^2=u.
$$
Indeed the left hand side varies continuously and nondecreasingly from zero to the pointwise optimum. For $c_i<1$ the stated map maximizes gain minus $(c_i^{-1}-1)$ times energy by completing a square. At $c_i=1$ the gain maximizer is unique almost surely by strict convexity of squared error. These observations prove minimality including endpoint ties.

A necessary condition on every design, with no homogeneity assumption, is
$$
                 \sum_{i=1}^n \frac{d_i^2}{d_i^2+\mathcal L}\le D .
                 \tag{SL3}
$$
If the $d_i$ are identical, equal to $d_*$, it is also sufficient. In that case the exact minimum leakage is $(n/D-1)d_*^2$. Equality includes the hard protection case $D=n$, where the constructed off-site response is identically zero.

**Proof of the lower bound.** Take the update $h_i$ for positive polarity and denote $g_i=F_i h_i$, $\gamma_i=(E|g_i|^2)^{1/2}\ge d_i$. In the real inner product of the site's squared-integrable responses put
$$
 C_{ji}=E\operatorname{Re}(\overline g_j F_j h_i)/\gamma_j .
$$
This matrix factors through the same $D$ parameters. It has diagonal $\gamma_i$, and squared column norm at most $\gamma_i^2+\mathcal L$ by Cauchy–Schwarz. Let $\Pi$ project orthogonally onto its column space. Testing column $i$ against $\Pi e_i$ gives $\Pi_{ii}\ge\gamma_i^2/(\gamma_i^2+\mathcal L)$. Sum and use $\operatorname{tr}\Pi\le D$. One cannot replace the matrix by separate projections chosen for each requested index.

**Construction.** Choose $n$ real unit vectors $v_i$ in $\mathbb R^D$ satisfying $\sum_i v_i v_i^\top=(n/D)I_D$. For completeness take the columns of $D$ orthonormal real Fourier rows on $n$ equally spaced sites and scale by $\sqrt{n/D}$. Use frequency pairs $\sqrt{2/n}\cos(2\pi ji/n),\sqrt{2/n}\sin(2\pi ji/n)$ for $1\le j<n/2$, the constant row $1/\sqrt n$ for an odd count and, if needed for $D=n$ even, the alternating row $(-1)^i/\sqrt n$ with the constant and all pairs. The finite geometric sum gives orthonormality, and every squared column length before scaling is $D/n$. Use
$$
 h_{i,y}=y\rho v_i,\qquad F_j(Z_j)h=f_j(Z_j)\langle v_j,h\rangle/\rho .
$$
The norm bound is pointwise, the intended prediction is exact, and $\sum_{j\ne i}|\langle v_j,v_i\rangle|^2=n/D-1$ proves attainment. In SL3 the ordered collection of singleton updates is a design, not a simultaneous application of all the updates. $\square$

<a id="sl4"></a>

### SL4. A rank threshold for the whole experiment

Put $V_i=E|m_i|^2$, $\bar V=n^{-1}\sum_i V_i$. Define
$$
 \begin{aligned}
 B_D&=\begin{cases}
 +\infty,&D=n,\\
 \mathcal L D/(n-D),&D<n,
 \end{cases}
 &c&=\min\{b,\sqrt{B_D},\sqrt u\},\\
 a&=(u+c^2)/(2c)\quad(c>0),&
 a&=+\infty\quad(c=0).
 \end{aligned}
$$
Every SL3 design necessarily satisfies
$$
                    \bar V\ge a^2 . \tag{SL4}
$$
When $b\ge1$ this is sufficient in the permutation-invariant models of SL2, with public symmetrization allowed and equivariant posterior implementation. Specifically an arbitrary admissible **acquisition and archive** giving this mean can be symmetrized and fitted with features and updates without any additional labels or reads. The converse does not need symmetrization, covariance of an optimizing report, or independence of the observations across tasks.

**Proof.** By Cauchy–Schwarz, $u\le2\sqrt{V_i}\,d_i-d_i^2$. In particular $V_i\ge u$ and
$$
 d_i^2\ge t(V_i),\qquad t(v)=(\sqrt v-\sqrt{v-u})^2,\quad u\le v\le1.
$$
For $\mathcal L>0$ the function $t(v)/(t(v)+\mathcal L)$ is decreasing and convex. In the interior, $q=\sqrt{v(v-u)}$, $t'=-t/q$ and $t''=t(1+(2v-u)/(2q))/q^2\ge 2t/q^2$, so $(t+\mathcal L)t''\ge2(t')^2$. Continuity handles $v=u$, and the singleton interval $u=1$ needs no differentiation. Equation SL3 and Jensen therefore give $t(\bar V)\le B_D$. If $\mathcal L=0$ we must have $D=n$ and there is no energy restriction from leakage. The pointwise bound implies $t(V_i)\le b^2$, hence $t(\bar V)\le b^2$. Since $t(v)\le u$, simultaneous inversion of these bounds gives SL4, also when $a>1$ or $c=0$. The convexity here is in **posterior power**, not in update energy.

For sufficiency permute the sites as in SL2, so each new $V_i$ equals $\bar V$. Use
$$
          f_i=\sqrt{t(\bar V)/\bar V}\,m_i .
$$
The multiplier is at most one, so $b\ge1$ suffices even if the posterior is sometimes certain. Energy is $t(\bar V)$ and gain is exactly $u$. Apply SL3's construction. It is also sufficient without permutations if all powers were already equal. $\square$

<a id="sl4a"></a>

**SL4a (exact transfer).** For $b\ge1$ the SL3 rate optimum in the preceding symmetric protocols is the rate optimum with the original unit disk but demanded squared gain changed from $u$ to $a^2$. Indeed the best mean gain of the unrestricted unit-disk posterior is precisely $\bar V$. Taking infima on the two sides of SL4 proves the assertion, including an empty feasible set. For $D<n$, $0<B_D<u$ the increased requirement is
$$
                a^2-u=\frac{(u-B_D)^2}{4B_D}. \tag{SL4a}
$$
For $B_D\ge u$ there is no charge. Thus the allowable off-site regression and the rank can enter a *rate* lower bound even though neither enters the source alphabet.

For instance, keep QC1's paid target, priors and known-frame assumptions at a fixed $\beta$, impose the SL3 constraint on the revision and use $b\ge1$. In the asymptotic fixed-menu calculation, for $B_D\uparrow u$ from below,

<a id="sl4b"></a>

$$
 R_{\rm add}\sim
 \frac{\Phi''(z)}{32 w D_*^2 u^2}(u-B_D)^4 . \tag{SL4b}
$$
This follows by substituting SL4a for $\eta$ in QC2a at $\lambda=1,\Delta=0$. Here $D_*$ is QC1's tangent coefficient, **not** the number of editable coordinates. For a fixed finite $n$ the label count is integral. The meaning of SL4b is first the limiting menu cost at each chosen $B_D$, then the approach to the contact, or the menu term itself. One can keep $B_D$ fixed as $n$ changes by choosing $\mathcal L$ accordingly. In QC3 the same substitution, whenever $\eta\le\beta^2/10$, gives the matching finite-depth and pilot orders for the corresponding schedules, with $a_K$ evaluated at $a^2$. Unlike SL1, these are guarantees with a **positive** tolerance for changes on other revision outputs if $D<n$. They do not permit any change on the frozen primary or calibration branches.

<a id="sl5"></a>

### SL5. Sharp minimum memory at every rank, with a deterministic finite correction

Take $n$ iid fair signs $T_i$, observed at encoding. The delayed reader uses only the label and independent or public randomness, with no additional measurements. An old immutable sign prediction must have mean reliability at least $x\in[0,1]$ (error at most $(1-x)/2$) for a uniform independent index. In addition require gain $u\in(0,1]$ for each requested site as above. The following single formula applies in either of two cases:

* **Many simultaneous exact corrections** as in SL1, $D\ge n$, signs as polarities. Put $c=\min(b/\sqrt s,\sqrt u)$.
* **One correction with bounded regression** as in SL3, $1\le D\le n$. Put $c=\min(b,\sqrt{B_D},\sqrt u)$, including $b<1$.

Let
$$
 z=\max\{x,(u+c^2)/(2c)\},
$$
using $+\infty$ if $c=0$. If $z>1$ the task is impossible; if $z=1$ it requires and admits $2^n$ labels. For $0<z<1$ the minimum count satisfies
$$
 \boxed{\qquad
 \ln N_n^*= n\Phi(z)+\tfrac12\ln n+O(1).
 \qquad} \tag{SL5}
$$
The constants are uniform for $z$ in any compact subinterval of $(0,1)$; even $D,s,b,u,x,\mathcal L$ may move subject to this condition. The converse admits stochastic encoders, private coins and public tapes. The upper bound uses neither a public permutation nor encoder randomization. It even meets the old reliability requirement at every site individually.

**Necessary posterior power.** Here $m_i$ is the posterior mean given the label and public tape; additional reader randomization cannot increase its second moment. The old task implies $\bar V\ge x^2$ by $x\le n^{-1}\sum E|m_i|$ and Cauchy–Schwarz. In the leakage case SL4 gives $\bar V\ge z^2$. In the simultaneous case the least squared cap at each site satisfies $a_i^2\ge t(V_i)$ by the energy inequality of SL4. The average of all squared caps is no greater than that of the largest $s$. Thus $t(\bar V)\le b^2/s$ by convexity of $t$, again giving $\bar V\ge z^2$. This proves impossibility and, at equality $z=1$, each requested sign is determined by the label and tape. Exact storage with the features below attains this endpoint.

**Converse at finite length.** Fix an interior $z$. Write $\theta=\operatorname{atanh}(z)/(2z)$ and $J_0=\theta z^2-\Phi(z)$. For every real $v\in[-1,1]$,
$$
             \ln\cosh(2\theta v)-\theta v^2\le J_0 .
$$
On $[0,1]$ the derivative has the sign of $\tanh(2\theta v)-v$, positive before $z$ in the interior and negative after it, since $\operatorname{atanh}(v)/v$ increases. Evaluation at $z$ gives $J_0$, strictly positive by comparison to zero. On the specified compact sets it is uniformly positive. For a fixed public tape and a proposed label with posterior vector $v$ define
$$
             S_v=\theta\sum_i(2v_i T_i-v_i^2).
$$
The unconditional expected score of the **assigned** label, integrated over public tapes and encoder choices, is $\theta n\bar V\ge\theta n z^2$. For each *fixed* vector the fair-word moment bound just proved gives
$$
              \Pr(S_v\ge t)\le C n^{-1/2}\exp(nJ_0-t)
$$
by the interval proof of GE9: here the coefficients $2\theta v_i$ are bounded and each log-moment term is at most $J_0$, or at most $J_0/2$ when the absolute coefficient is sufficiently small. The independent fair-sign mixture in that proof is used under each fixed-vector tilt, not conditional on the actual label. Union over labels, integrate the upper tail above $n\theta z^2-1$ and use the expectation bound. This gives $1\le C e N_n^* e^{-n\Phi(z)}/\sqrt n$.

**Deterministic simultaneous accuracy on all coordinates.** There is a deterministic code of $O(\sqrt n\,e^{n\Phi(z)})$ sign reproductions $\widehat T$ with

<a id="sl5a"></a>

$$
                    E[T_i\widehat T_i]\ge z\quad\text{for every }i. \tag{SL5a}
$$
We give the argument since centering only the *average* correlation over coordinates would not suffice. Draw $N=\lceil C_1\sqrt n\,e^{n\Phi(z)}\rceil$ independent uniform sign vectors. Choose the first maximizing agreement score $T\cdot \widehat T$ if its score is at least $nz+4-J$, $J=\lfloor\ln n\rfloor$, otherwise choose a fixed all-plus fallback with its own label.

For each fixed input and $0\le j\le J$, a single random vector has probability at least
$$
              c_1 n^{-1/2}\exp[-n\Phi(z)+c_2 j]
$$
of scoring at least $nz+4-j$, with uniform positive constants. Take the first attainable lattice value $n v$ at or above this threshold. Its probability is at least $e^{-n\Phi(v)}/(4\sqrt n)$ by the modal binomial estimate in GE9. On the slightly enlarged compact interval, $\Phi'$ is bounded above and bounded below by a positive constant, and $v\in[z+(4-j)/n,z+(6-j)/n)$. This gives the bound. Thus the probability of a miss at level $j$ is at most $\exp[-C_1 c_1 e^{c_2 j}]$. The expected positive shortfall of the selected reproduction below $nz+4$ is at most
$$
 \sum_{j=0}^{J-1}\exp[-C_1 c_1 e^{c_2j}]
    +(2n+4)\exp[-C_1 c_1 e^{c_2J}]
$$
by summing the tail at the unit thresholds and bounding everything else by $2n+4$. For large enough fixed $C_1$ and all sufficiently large $n$ this is below one. By coordinate symmetry, the expectation over lists of each $R_i=E_T[T_i\widehat T_i]$ is at least $z+3/n$.

For a fixed vector the proportion of inputs exceeding or attaining the **lowest** admitted score $nz+4-J$ is at most
$$
 p_n=\exp[-n\Phi(z)+(J-4)\Phi'(z)].
$$
Indeed apply the exponential moment bound with coefficient $\Phi'(z)$ to the sum of signs. Changing a single list entry affects the winner only when the old or new entry meets this cutoff; hence it changes $R_i$ by at most $4p_n$. Expose independent entries in order and subtract successive conditional expectations. Each centered increment is bounded in absolute value by $4p_n$ (average over the unexposed entries), and distinct increments are orthogonal by conditioning on the later one's past. Consequently $\operatorname{Var}(R_i)\le16 N p_n^2$, exponentially small uniformly in the specified range. Chebyshev and union over $n$ indices show that some list gives SL5a. All choices in the realized encoder are deterministic. Small exceptional lengths can use exact storage by increasing the constant uniformly.

Use $\widehat T_i$ as frozen vote and $y_i c\widehat T_i$ as the intended revised output at a requested site. Its gain is at least $2cz-c^2\ge u$. In SL1 use $s$ or fewer signed coordinate updates of amplitude $\rho/\sqrt s$ and row multiplier $c\sqrt s\,\widehat T_i/\rho$. In SL3 use the frame in that proof with $f_i=c\widehat T_i$. The pointwise bound follows from the definition of $c$ and the leakage is $(n/D-1)c^2\le\mathcal L$. This proves SL5. $\square$

<a id="sl5b"></a>

**SL5b (the actual cushion).** For $0<x\le z<1$ in a common compact subinterval the no-revision count obeys the same law at $x$ by exactly the two score bounds above. Thus the extra **total** log-cardinality required in either model is
$$
               n[\Phi(z)-\Phi(x)]+O(1).
$$
At fixed parameters (fixed $b/\sqrt s$ or fixed $b,B_D$ as appropriate), this per-site increment vanishes precisely at $x\ge\sqrt u$ and, in the simultaneous case, $b\ge\sqrt s\,(x-\sqrt{x^2-u})$, or, in the leakage case, both $b$ and $\sqrt{B_D}$ at least $x-\sqrt{x^2-u}$. The meaning is an asymptotic price, not a decision that the two optimal integer counts must be identical. With moving parameters one must instead inspect the difference $\Phi(z_n)-\Phi(x_n)$; it may tend to zero while positive at every length. For $x=0$ the baseline needs just one label. For $D<n$ and $\mathcal L=0$ no finite archive can supply even the singleton service with $u>0$. These are three different consequences of a *specified* response geometry, none a universal strictly positive threshold.

<a id="sl6"></a>

### SL6. A joint bank consequence without a response-table hypothesis

Include the independent bank service of FW1, with the same public tape, a fixed primary cap $k$, both endpoints in FW4's noncritical neighborhood and $D_{\rm dec}\le D_{\rm target}=b_{\rm bank}+\tau\le e_*-\gamma$, $q\le D_{\rm target}$, where $b_{\rm bank}$ is AR1's endpoint. Use iid fair calibration signs as in SL5 (no fresh calibration signal or frame in this corollary). The archive may mix all sources. The site record includes the frozen bank transcript. Require the old sign reliability $x$, and take the requested unit target to be that calibration sign multiplied by the frozen bank vote. No new probes are made after the vote. Use either set of SL5 rank and risk requirements. For $z$ in its compact interior regime the minimum total rate is
$$
          r_{\rm pair}(p,q)+\Phi(z)+\Theta_\gamma(f_n(k)), \tag{SL6}
$$
where the comparison constants may also depend on the compact set. The realizations are invariant through the clean cell presentation of FW1. No separate labels are assumed in the converse.

Indeed the vote is known, so the conditional mean of the product has exactly the same magnitude as that of the sign. The power argument of SL5 works on the actual records. Providing both banks can only increase each posterior second moment by conditional Jensen. If the enlarged posterior sign magnitudes are $m_i'$, then
$$
 \frac1n H(M\mid S,R)\ge \frac1n\sum_i E\Phi(m_i')\ge \Phi(z),
$$
where $S$ denotes both banks, $R$ includes any independent presentation tape used by the encoder as in FW1, and reader coins cannot further change the posterior given this background. The first inequality is GE1's conditional-information bound. For the second, $v\mapsto\Phi(\sqrt v)$ is increasing and convex because its derivative is $\operatorname{atanh}(\sqrt v)/(2\sqrt v)$ with the endpoint limits. Apply FW4's primary entropy and AR1K argument with this charge in place of its menu bound. It uses only the primary data and the endpoint and deployed errors, so gives the additional lower term in SL6. For the reverse bound concatenate FW5's bank code with SL5's deterministic reproduction. For the remaining small effective depths, storing both banks exactly costs a bounded rate absorbed by $O(f_n(k))$. In the feature multiply each site's $\widehat T_i$ by its observed vote; the pointwise norms, gain and leakage calculation are unchanged. The $O(\ln(e n)/n)$ excess for the secondary word is absorbed by $f_n(k)$. This proves SL6 without assigning the isolated half-log coefficient to the joint problem. With genuinely useful paid calibration and unknown frame, use the different substitution SL4a, not the no-signal formula SL6.

<a id="sl7"></a>

### SL7. A sharp finite witness and an antipodal bound

For any fair-sign archive without extra observations, even stochastic with public tapes,
$$
                       2n\bar V\le N . \tag{SL7}
$$
At a fixed public tape let $p_m(X)$ be the conditional probability of label $m$, with mean $w_m$. The signs $X_i$ are orthonormal functions under uniform measure. Their coefficients against $p_m$ are unchanged on replacing it by its odd part $[p_m(X)-p_m(-X)]/2$. Subtract the orthogonal projection onto the signs and expand the nonnegative residual square. This gives
$$
 \sum_i (E[X_i p_m(X)])^2
 \le E[(p_m(X)-p_m(-X))^2]/4\le w_m/2
$$
since the two probabilities lie in $[0,1]$. Divide by $w_m$ on positive labels, sum and average over the tape. This proves SL7. For example a single stored sign at any length attains the inequality. Unlike the half-log law this is a pointwise, all-length restriction.

Take the singleton model of SL5 with $D=n/2$ at even lengths, $b=1$, $\mathcal L=1/16$, $u=1/4$, $x=1/2$. Then $c=1/4$, $z=5/8$. The extra asymptotic storage over the protected task is
$$
 .079757579441796 < \Phi(5/8)-\Phi(1/2) < .079757579441797
$$
in nats per sign, by the log series of FW8. At $n=4$ the **exact** old and revised label counts allowing public randomness are three and four. For the old task, the optimum total Hamming distance over the sixteen equiprobable inputs to a pair of votes is 20, and to a triple is 16. For two centers at distance $j$ the minimum distance averaged over the cube is $(4-j)/2+E\min(B,j-B)$ for $B$ binomial with $j$ fair trials. This is at least $5/4$ by checking $0\le j\le4$. For three centers at least thirteen words have distance at least one; the exact total 16 is obtained by minimizing
$$
 \sum_{a=0}^{15}\min\{|a|,\ |a\oplus i|,\ |a\oplus j|\},
 \qquad 1\le i<j\le15
$$
with four-bit weights. This finite minimum of 105 integers, attained at $(1,14)$, is verified in `repro/check_linear.py`. Translation fixes the first center at zero. Randomization cannot improve a mean minimum: optimize every bit report given its label first, and use the nearest remaining command at each word.

The new task needs $\bar V\ge25/64$, so SL7 requires at least four labels. Store one bit and the majority sign of the other three. Use these as the four-bit vote, with a public uniform cyclic permutation to equalize positions. The individual correlation is $(1+3/2)/4=5/8$. Use SL3 with $f_i=\widehat T_i/4$, two orthogonal directions each repeated twice. This gives gain $1/4$ and total off-site perturbation $1/16$ for every singleton and both polarities. The example spends **one real edit vector per requested correction**, not a different vector per realized sign word.

---

<a id="heterogeneous"></a>

## Theorem II-E. When heterogeneous sites can share the same protected directions

An archive may have a few reliable sites and many nearly ambiguous ones. Changing their experimental laws by a public permutation is not always permitted. Here we keep the **individual frozen laws fixed** in SL3, without requiring an identical distribution, and ask for the least worst leakage. The projection bound is exact for every such collection when the response cap is at least one. Below one, even its order can fail as the cap shrinks. We give the exact feasibility test and quantify the gap.

<a id="lh1"></a>

### LH1. Eliminating the unknown feature functions

Use one selected site at a time, two polarities, common gain $u>0$, $1\le D\le n$, and the frozen and initially zero branches of SL1–SL3. Denote the least leakage by $\mathcal L_*$, setting it to infinity if a single site cannot achieve the gain even at cap $b$. The intended update cannot see the record and the feature map cannot see the request. Normalize the positive updates to $p_i=h_{i,+}/\rho$ in the closed unit ball in $\mathbb R^D$, and use their negatives for negative requests. This loses nothing because the responses are linear. Write $e_i=m_i/X_i$ for the direction of the posterior mean at $X_i>0$, and $e_i=0$ at zero.

It suffices to have rows of the form
$$
       F_i(Z_i)h = e_i\, f_i(X_i)^\top h/\rho,
                  \qquad \|f_i(x)\|\le b .
$$
Indeed, project every output onto the real span of $m_i$, zeroing it if $m_i=0$. This preserves its expected linear reward and can only lower both the squared output and the off-site leakage. For the remaining real coefficient vector take its conditional mean given $X_i$. This again preserves the linear reward and decreases every quadratic term by Jensen. Conversely the displayed features are admissible, also with the equivariant posterior versions of SL1, and may be set to zero at $X_i=0$.

Let $\lambda_j,\omega_i\ge0$ with $\sum_j\lambda_j+\sum_i\omega_i=1$. Define
$$
 \begin{aligned}
 A_j&=\lambda_j p_jp_j^\top+\sum_{i\ne j}\omega_i p_i p_i^\top,
 & z_j(x)&=\lambda_j x p_j,\\
 V_j(x)&=\max_{\|f\|\le b}\{2z_j(x)^\top f-f^\top A_j f\}.
 \end{aligned}
$$
Then at any $L\ge0$ the exact test is
$$
 \boxed{\quad \mathcal L_*\le L\ \Longleftrightarrow\
 \min_{\|p_i\|\le1}\ \max_{\lambda,\omega}
 \left\{u\sum_j\lambda_j-L\sum_i\omega_i
                     -\sum_j E V_j(X_j)\right\}\le0 .\quad} \tag{LH1}
$$
There are only finitely many outer variables, irrespective of the number or type of leaves. For the inner evaluation, $z_j(x)$ lies in the range of $A_j$: a null vector is orthogonal to every positively weighted column. Use $f=A_j^\dagger z_j(x)$ if its norm is at most $b$. Otherwise use $f=(A_j+tI_D)^{-1}z_j(x)$ at the unique $t>0$ giving norm $b$. In an orthonormal eigenbasis that norm decreases continuously from the unregularized norm to zero. Completing the square after subtracting $t(\|f\|^2-b^2)$ proves optimality. This prescription is measurable in $x$ for fixed parameters.

**Proof.** At fixed updates, consider all lower bounds on the $n$ gains $E[2X_j p_j^\top f_j-(p_j^\top f_j)^2]$ and the $n$ negative leakages $-\sum_{j\ne i}E(p_i^\top f_j)^2$ that can be met simultaneously. This set is downward closed and convex by pointwise mixing of features and concavity of the scores. It is closed, including when the laws have atoms or continuous parts. To see this, for any putative limit require its inequalities with slack $1/k$ and let $a_k$ be the infimum of $\sum_j E\|f_j\|^2$ in that nonempty convex set of features. The $a_k$ increase to a finite limit. Choose feasible arrays within $1/k$ of these infima. The midpoint of two arrays indexed by $l\ge k$ and $k$ is feasible in the $k$th problem, so the parallelogram identity bounds their squared distance by $2(a_l-a_k)+2/l+2/k$. A subsequence with successive squared distances at most $4^{-r}$ at step $r$ has summable expected distances. It converges almost surely on each site, with the bound on the features intact; bounded convergence passes the inequalities to the limit. The exceptional sets in $x$ can be filled with zero.

A point outside this closed convex set separates by a nonnegative normal because of downward closure. Its attainable support is $\sum_j E V_j(X_j)$ by the optimizing rows just derived. This gives exactly the inner test, including normals with zero weight on leakage. The objective is continuous on compact outer domains: compare the **same** $f$ before taking each maximum, using $\|f\|\le b$ and $0\le X_j\le1$. Hence the outer extrema exist, and feasibility is closed in $L$. If all single-site tests pass, putting all updates on one common direction gives finite leakage. This proves LH1 and attainment without exchanging the outer minimum and maximum. For instance replacing every $X_j$ on a coupling by an approximation within $\epsilon$ changes the test by at most $2b\epsilon$, by the same comparison and $\sum_j\lambda_j\le1$. $\square$

<a id="lh2"></a>

### LH2. Exact equality in the projection bound

Assume all individual tests pass and $D<n$; for $D=n$ the answer is zero. Write $g_i$ for the SL3 minimum-energy prediction, $w_i=E|g_i|^2=d_i^2>0$ and $\kappa_i=\operatorname{ess\,sup}|g_i|$. The minimizing prediction is unique almost surely since the gain constraint is convex in the report and squared norm is strictly convex. Write $L_0>0$ for the unique solution of
$$
  \sum_i\frac{w_i}{w_i+L_0}=D,\qquad
  a_i=w_i+L_0,\qquad \alpha_i=w_i/a_i .
$$
These $a_i$ are local to this calculation, not the radii of SL1. SL3 says $\mathcal L_*\ge L_0$. Equality holds **if and only if** there are real unit vectors $v_i\in\mathbb R^D$ and a positive definite symmetric matrix $B$ such that
$$
 \boxed{\quad
 \sum_i \alpha_i v_i v_i^\top=I_D,\qquad
 v_i^\top Bv_i\le 1/a_i,\qquad
 v_i^\top B^{-1}v_i\le a_i b^2/\kappa_i^2
 \quad(i=1,\ldots,n).\quad} \tag{LH2}
$$
In particular a sufficient test is

<a id="lh2a"></a>

$$
             \kappa_i^2\max_j a_j \le b^2 a_i
                         \qquad\text{for all }i. \tag{LH2a}
$$

**Proof.** At equality, every intermediate inequality of the SL3 projection proof is tight: the functions on the diagonal are $g_i$, the projection has rank $D$ and diagonal $\alpha_i$, the column norms use all their leakage allowances, and every off-diagonal response in row $j$ is a real multiple of $g_j$ almost surely, by equality in Cauchy–Schwarz. Each column of SL3's matrix $C$ is a multiple of the corresponding projected basis vector. Write the projection as $Q^\top Q$ with $QQ^\top=I_D$, and let $q_i=\sqrt{\alpha_i}v_i$ be the columns of $Q$. Thus
$$
 C=Q^\top Q\,\operatorname{diag}(d_i/\alpha_i).
$$
The normalized updates span $\mathbb R^D$ since $C$ has rank $D$. Their matrix has the same row space as $C$, so it is $A Q\operatorname{diag}(d_i/\alpha_i)$ for an invertible $A$. In particular $p_i=\sqrt{a_i}A v_i$. The responses on these spanning inputs determine the feature functions:
$$
        \rho F_j(Z_j) = \frac{g_j(Z_j)}{\sqrt{a_j}}\ v_j^\top A^{-1}.
$$
Indeed applying this row to $p_i$ gives $g_j C_{ji}/d_j$. Thus $B=A^\top A$ gives exactly the two norm constraints of LH2. Conversely take the positive square root $A$ of such a $B$, and use these updates and features. Normalize the features on null sets if necessary, for example by radial clipping $g_j$ at $\kappa_j$ everywhere. The diagonal prediction is $g_i$ and the entire squared column norm is $a_i\sum_j \alpha_j(v_j^\top v_i)^2=a_i$, leaving $L_0$ in off-site leakage.

For LH2a take $B=I_D/\max_j a_j$. The required system of unit vectors exists for **any** positive weights $\alpha_i\le1$ summing to an integer $D$. Here is a short construction. Build an orthogonal projection with that diagonal. For a zero-one diagonal it is immediate. Otherwise choose two fractional entries and replace them by their sum and zero, or by one and their sum minus one, keeping both in $[0,1]$. By induction on the number of fractional entries a projection with the new diagonal exists. The zero or one coordinate has all cross terms zero, since the sum of squares of its row equals its diagonal. A rotation in the chosen plane now restores the original two diagonal entries by taking complementary convex combinations, leaving all others unchanged. Factoring the resulting projection as above and normalizing columns gives the unit vectors. $\square$

**Fixed-law consequence for a full cap.** If $b\ge1$, LH2a always holds, even without public permutations. Let $V_i=E X_i^2\ge u$. By SL4 the minimum energy is $w_i=(\sqrt{V_i}-\sqrt{V_i-u})^2\le u$ and $\kappa_i^2\le w_i/V_i\le w_i/u$. Therefore $\kappa_i^2\max_j a_j\le (w_i/u)(u+L_0)\le a_i$. This is an exact law on the individual sites; replacing $V_i$ by their average need not give their exact answer.

**Saturated sites.** If every $\kappa_i=b$, equality holds exactly when each group of identical $w_i$ has an integer sum of the $\alpha_i$. Indeed $(v_i^\top Bv_i)(v_i^\top B^{-1}v_i)\ge1$ by Cauchy–Schwarz. Equality forces $Bv_i=v_i/a_i$, so distinct groups are orthogonal. Taking traces on each group gives necessity, and the preceding projection construction within the respective subspaces gives sufficiency. Saturation of the **minimum-energy** predictor is all that is needed for this equality test.

<a id="lh3"></a>

### LH3. Projection failure at every subunit cap, and an exact all-rank family

Fix $0<b<1$, $0<u<2b-b^2$, and any $D\ge1$. There exist $n=D+1$ binary experiments, all with fair signs and individually feasible, for which $\mathcal L_*>L_0$. The restriction on $u$ is exact: above the displayed range the cap makes the task infeasible; at equality $E h_b(X_i)\ge h_b(1)$ forces $X_i=1$ almost surely for every site, hence identical energies.

Choose $x$ with $\max\{b,(u+b^2)/(2b)\}\le x<1$. On each of the first $D$ sites let $X_i=x$ with probability $u/(2bx-b^2)$ and zero otherwise. On the last replace $x$ by one in both places. These are actual posteriors: toss an independent activation coin and if active pass the fair sign through a binary symmetric channel of correlation $x$ or one, respectively. This can also be done before querying, storing only the erasure or noisy sign at each site. The pointwise optimal gain just equals $u$. Thus the intended prediction must equal $b e_i$ on activation and zero otherwise, where $e_i$ is the posterior direction in LH1. With
$$
 W=\frac{u b^2}{2bx-b^2},\qquad
 q=\frac{2bx-b^2}{2b-b^2}\in(0,1),
$$
the energies are $W$ at the first $D$ sites and $qW$ at the last. Every site is saturated. The last group consists of just one site with $0<\alpha_i<1$, so the projection bound is strict by LH2.

The **exact leakage**, not just strictness, is as follows:
$$
 \boxed{\quad
  \mathcal L_*=Wt_D(q),\qquad
  t_1(q)=1,\qquad
  t_D(q)=\frac{(1-t_D(q))^2}{D-1}+\frac{q t_D(q)}{D}
       \quad(D\ge2),\quad 0<t_D(q)<1/D .
 \quad} \tag{LH3}
$$
For $D\ge2$ the right side minus the variable is strictly decreasing on $[0,1]$, positive at zero and negative at $1/D$. The projection price is $L_0=W l$ with

<a id="lh3a"></a>

$$
              D l^2+q(D-1)l-q=0,\qquad l>0 . \tag{LH3a}
$$

**Proof.** Activation has positive probability at every site. To reach norm $b$ there, every normalized update must be a real unit vector $v_i$, and on an active record the real row $\rho F_i$ must equal $b e_i v_i^\top$ by equality in the norm bound. Zero rows suffice on inactive records. Thus on request $i$ the exact least leakage at these vectors is $\sum_{j\ne i} w_j (v_j^\top v_i)^2$, $w_j\in\{W,qW\}$ as above. Rank one is immediate.

Write $M$ for the matrix of the first $D$ columns, $v$ for the last unit vector and $t$ for the least eigenvalue of $M^\top M$, lying in $[0,1]$ since the trace is $D$. In units of $W$ the last leakage is $\|M^\top v\|^2\ge t$. The first $D$ leakages have average at least
$$
 \frac{\|M^\top M-I_D\|_F^2+q\|M^\top v\|^2}{D}
 \ \ge\ \frac{(1-t)^2}{D-1}+\frac{qt}{D}.
$$
The other $D-1$ eigenvalue deviations sum to $1-t$. The latter function is decreasing on $[0,1/D]$, so the maximum of the two lower bounds is at least $t_D(q)$. For equality set $t=t_D(q)$, $v=\mathbf1/\sqrt D$ and
$$
 M=\sqrt t\,vv^\top+\sqrt{(D-t)/(D-1)}\,(I_D-vv^\top).
$$
The Gram matrix has unit diagonal, equal off-diagonal entries and all entries of $M^\top v$ equal to $\sqrt{t/D}$. Every leakage matches. Substitution in the projection equation gives LH3a. $\square$

Take in particular $x=b,\ u=b^2$. Then $q=b/(2-b)$, and at fixed $D$ as $b\downarrow0$ the projection price divided by $W$ is asymptotic to $\sqrt{q/D}$, while $t_D(q)$ tends to a positive constant. For $b=2/5$ and $D=1$ the two energies are $4/25,1/25$, the projection price is $2/25$, and the exact leakage is $4/25$. This example is not a failure of the rank-only lower bound, but a failure of its sufficiency under the **pointwise** feature norm.

<a id="lh4"></a>

### LH4. The exact rank-one price and the sharp worst-case factor

For $D=1$ and $n\ge2$, at arbitrary $b>0$ and individually feasible laws, let $c_i$ be the minimum feasible scalar cap from SL1 and $e_i(t)$ the minimum energy of SL3 at cap $b\sqrt t$ for $t\in[\theta_i,1]$, $\theta_i=(c_i/b)^2>0$. The notation $e_i(t)$ here refers to energy, not direction. Each $e_i$ is nonincreasing and continuous. Indeed the gain and energy of $\operatorname{clip}_{b\sqrt t}(s m_i)$ are continuous by bounded convergence for $0\le s\le1$. Limits of multipliers attaining gain $u$ still attain it and give minimum energy by SL3; subsequences prove the assertion.

For a proposed budget $L$, let $S$ range over
$$
 \sum_i w_i \ \le S\le\
            \min_i (L+e_i(\theta_i))/\theta_i .
$$
For each such $S$, take $t_i(S)$ to be the largest $t\in[\theta_i,1]$ satisfying $St-e_i(t)\le L$. This is a one-variable monotone test with a continuous boundary. Then
$$
 \mathcal L_*\le L\quad\Longleftrightarrow\quad
 \text{there is such an }S\text{ with }\sum_i e_i(t_i(S))/t_i(S)\le S .\tag{LH4}
$$
Indeed if squared normalized updates are $t_i>0$, make each intended prediction its minimum-energy one at that cap. It minimizes every other leakage component it affects, since leakage from row $j$ on update $i$ is $t_i e_j(t_j)/t_j$. With $S=\sum_j e_j(t_j)/t_j$ the resulting total on $i$ is $St_i-e_i(t_i)$. Increasing each $t_i$ to its largest value allowed at that $S$ cannot increase the required sum for $S$. This proves necessity and, by using the same choices with the actual sum no larger than $S$, sufficiency.

For $0<b<1$ put
$$
             R=\sqrt{(2-b)/b},\qquad C=u/R^2 .
$$
Uniformly over individually feasible fixed laws, common $u>0$ and $n\ge2$, one has

<a id="lh4a"></a>

$$
                     L_0\le \mathcal L_*\le R L_0\qquad (D=1). \tag{LH4a}
$$
The upper factor is **sharp for every $b$** by LH3 with $n=2,x=b,u=b^2$.

We prepare a normalized construction also useful for arbitrary rank. Put
$$
  W_i=w_i/C,\qquad r_i=\kappa_i^2/b^2,\qquad l=L_0/C .
$$
Then

<a id="lh4b"></a>

$$
 0<W_i\le R^2,\qquad r_i\le\min(1,W_i),\qquad
 \sum_i\frac{W_i}{W_i+l}=D . \tag{LH4b}
$$
In fact $w_i\le u$ because the minimum-energy prediction has amplitude no greater than $X_i$. If its clipping multiplier $s$ from SL3 satisfies $s\ge b$, then $|g_i|\ge bX_i$ since $X_i\le1$, whence $u\le(2/b-1)w_i$. Otherwise $|g_i|=sX_i$, $w_i=u s/(2-s)$ and $r_i\le(s/b)^2\le W_i$ by $s(2-s)\le b(2-b)$. For unit vectors $v_i$ choose squared scales $t_i\in[r_i,1]$ and set
$$
       h_{i,y}=y\rho\sqrt{t_i}\,v_i,\qquad
       F_j(Z_j)h=g_j(Z_j)\langle v_j,h\rangle/(\rho\sqrt{t_j}) .
$$
These realize exact intended predictions. By clipping on null sets the norm bounds hold everywhere. In units of $C$ the leakage on $i$ is

<a id="lh4c"></a>

$$
         t_i\sum_{j\ne i}(W_j/t_j)(v_j^\top v_i)^2 . \tag{LH4c}
$$

Here is a useful group rule. In any group with $W_i\le A$, $A\ge1$, a leakage of at most $A l'$ in these units is achievable in
$$
                  \left\lceil\sum_i W_i/(W_i+l')\right\rceil
$$
directions for any $l'>0$. In fact the upper bound is $(A+l')l'/(1+l')$. Increase the fractions $W_i/(W_i+l')$ to weights $\alpha_i'\le1$ with that integer sum and use LH2's projection construction for unit $v_i$. Take $t_i=\min(1,(W_i+l')/(1+l'))\ge r_i$. Then $W_j/(t_j\alpha_j')\le A+l'$ and $t_i(1-\alpha_i')\le l'/(1+l')$. The rule follows from $\sum_{j\ne i}\alpha_j'(v_j^\top v_i)^2=1-\alpha_i'$. Different groups using orthogonal subspaces have no cross leakage.

**Proof of LH4a.** For $l\ge R$ take $A=R^2,l'=l$ in the group rule; $(R^2+l)/(1+l)\le R$. For $l<R$ set $B=Rl$, $S_*=\min_i(B+W_i)/r_i$, and $t_i=\min(1,(B+W_i)/S_*)$. By LH4c it suffices to show
$$
       \sum_i\max\{W_i/S_*,W_i/(B+W_i)\}\le1 .
$$
Write $W=\max_i W_i$. If $S_*\ge W+l$, use LH4b. Otherwise any minimizer $k$ for $S_*$ is distinct from a maximizing index for $W$, so $W W_k\le l^2$ by the two corresponding terms of LH4b. The term for $k$ is $W_k/(B+W_k)$ and all others together are at most $(W+l)l/[S_*(W_k+l)]$, again by LH4b. This is at most $B/(B+W_k)$ since
$$
          (W+l)r_k\le(W+l)W_k\le l(l+W_k)\le R(l+W_k).
$$
This proves the claimed sum bound. $\square$

<a id="lh5"></a>

### LH5. The uniform gap order at all ranks

For every $1\le D<n$, every $0<b<1$ and all SL3 laws with a feasible common gain,
$$
                  L_0\le\mathcal L_*\le 4 R L_0 . \tag{LH5}
$$
Consequently the sharp **order** of the worst ratio, uniformly over dimensions, is $b^{-1/2}$ at a small cap. LH3 gives the same order already at any fixed $D$ with a constant depending on $D$. We do not assert that the number four is optimal.

**Proof.** Work in the normalized units of LH4b–c. The group rule with $A=R^2,l'=l$ suffices if $R\le4$ or $l\ge R/4$, since then $(R^2+l)/(1+l)\le4R$. Otherwise $R>4$ and $l<R/4$. Call the indices with $W_i>R$ heavy, write their set as $H$ and their count as $m$, and put
$$
        p_i=W_i/(W_i+l),\qquad
        h=\sum_{i\in H}(1-p_i)\le m l/(R+l).
$$
If $m=0$ apply the group rule with $A=R$. A group with no members needs no directions.

Suppose first that
$$
                  U=\frac{4m l}{R+4l}\ \ge1 .
$$
Then $U\ge 2h$ and $\lceil h\rceil\le U<m$. Use $m-\lceil h\rceil$ directions for the heavy sites with all $t_i=1$ and equal weights in the projection construction. Each heavy leakage is at most $R^2\lceil h\rceil/(m-\lceil h\rceil)\le4Rl$. On the other sites $\sum p_i=D-m+h$, so the group rule with $A=R,l'=l$ fits in the remaining directions.

Suppose $U<1$. Then $m l<R/4+l<R/2$, $h<(R/4+l)/(R+l)<2/5$ and $D\ge m$ by integrality. If $\sum_{i\notin H}p_i'\le D-m$ for $p_i'=W_i/(W_i+4l)$, take heavy directions orthonormal and apply the group rule to the rest with $A=R,l'=4l$. Otherwise
$$
 \sum_{i\notin H}(p_i-p_i')<h,\qquad
          p_i-p_i'=\frac{3p_i(1-p_i)}{4-3p_i}.
$$
Among the nonheavy sites let $G$ contain those with $p_i>2/3$ and $J$ the others. The displayed saving is at least $1-p_i$ on $G$ and at least $p_i/2$ on $J$. Thus $\sum_G(1-p_i)<h$, $\sum_J p_i<2h$. Since $D-m-|G|=\sum_J p_i-\sum_G(1-p_i)-h$ is an integer in $(-2h,h)$, it is zero. Moreover
$$
            S=\sum_J W_i=\sum_J l p_i/(1-p_i)<6h l .
$$

Assign the $D$ orthonormal basis vectors to $H$ and $G$, using scales one. If $J$ is nonempty all its sites share a single unit direction $v$ in the heavy subspace, with squared coordinates
$$
 c_i=\frac{1/W_i}{\sum_{j\in H}1/W_j}\quad (i\in H).
$$
Write $g=\max_{H} c_i\le l/(R h)$ and $q=\sum_{H} W_i c_i\le m l/h$ by $\sum_{H}1/W_i\ge h/l$. Use the common squared scale
$$
              t=\max\{\min(1,S),\, Sg/(4Rl)\}.
$$
It lies in $(0,1]$ and is at least every $r_i$ in $J$ by LH4b. The new leakage to a heavy request is at most $Sg/t\le4Rl$; sites in $G$ are unaffected. For a request in $J$ the leakage is at most $S+tq$. If $t\le S$, then
$$
 S+tq\le S+6m l^2<(12/5)l+3Rl<4Rl.
$$
Otherwise
$$
 tq=\frac{Sgq}{4Rl}\le\frac{3m l^2}{2R^2 h}
 \le\frac{3l(R^2+l)}{2R^2}<\frac85 l ,
$$
using $h\ge m l/(R^2+l)$, $R>4$ and $l<R/4$. This again suffices. All constructions use a single feature map per site, and the scale choices are made before any request. $\square$

---

<a id="width"></a>

## Theorem II-F. Exact finite checks beyond the asymptotic remainder

The half-log correction of SL5 has an unspecified bounded term. It cannot by itself determine the minimum number of whole bits at any fixed length. Here we give two direct calculations. The first distinguishes public randomization from a privately randomized archive; the second certifies a particular fixed binary width by taking a first moment under a product tilt. Both keep the locked feature model, not a lookup table of editable offsets.

<a id="sf1"></a>

### SF1. Four labels: the exact price of withholding a public tape

Keep the four-site SL7 singleton example, now minimizing the allowed leakage with at most four labels. Thus $n=4$, $D=2$, $x=1/2$, $u=1/4$ and $b=1$. Put
$$
 H=\frac{3-2\sqrt2}{4},\qquad J=\frac{2-\sqrt3}{4}.
$$
For a deterministic archive with no public tape, and for archives allowing public tapes respectively, the sharp budgets are
$$
 \boxed{\quad \mathcal L_{\rm det}=\sqrt{HJ},\qquad
             \mathcal L_{\rm pub}=H .\quad} \tag{SF1}
$$
In particular $.05360317934095<\mathcal L_{\rm det}<.05360317934097<1/16$, so the three-to-four label change in SL7 holds even without any coins. Private encoder randomization without a public tape cannot attain $\mathcal L_{\rm pub}$.

**Public optimum.** The antipodal bound gives $\bar V\le1/2$. SL4 yields $\mathcal L\ge t(1/2)=H$. Store two of the four signs, using the public tape to choose each of two complementary pairs with probability $1/2$. Each site's posterior is now its sign half the time and zero otherwise. Its mean absolute value and second moment are both $1/2$. Use the posterior vote and SL4's construction.

**Deterministic achievement.** Index words by the integers $0,\ldots,15$, with site one the least significant bit and signs $-1,+1$ corresponding to bits $0,1$. Partition them into
$$
 \{2,3,6,11\},\quad\{8,10,12,14\},\quad
 \{5,7,13,15\},\quad\{0,1,4,9\}.
$$
Each site has mean absolute posterior $1/2$, so the old vote meets its target. Posterior powers are $(1/2,1/2,3/8,3/8)$. Set
$$
 f_i=m_i\big(1-\sqrt{1-u/V_i}\big),\qquad d=(H/J)^{1/4}.
$$
Each prediction gives the required gain, with squared energies $H,H,J,J$. Pair sites $1,3$ on one coordinate and $2,4$ on the other. On a pair $i,i+2$ use updates of norm $\rho d,\rho$ respectively along its coordinate, with sign set by the polarity. Take the corresponding feature coefficients $f_i/(\rho d), f_{i+2}/\rho$ on that coordinate and zero on the other. Since $.8<d<1$ and $|f_i|<.3$ for the first two sites, the bounds hold. Each leakage is either $H/d^2$ or $Jd^2$, both $\sqrt{HJ}$.

**Deterministic converse, including a finite partition certificate.** It suffices to consider $\mathcal L\le\sqrt{HJ}<.054$. Then SL4 gives
$$
 \bar V\ge \frac{(u+.054)^2}{4\cdot .054}>\frac{27}{64},
$$
since the inverse power decreases up to $\mathcal L=u$. SL7 excludes fewer than four cells. The remaining finite calculation uses only the following necessary conditions on the four nonempty cells. Write $s_i(A)=\sum_{X\in A}X_i$. Then
$$
 V_i=\frac1{16}\sum_A\frac{s_i(A)^2}{|A|}\ge\frac14,\qquad
 \sum_{i,A}|s_i(A)|\ge32,\qquad
 \sum_{i,A}\frac{s_i(A)^2}{|A|}\ge27,\qquad
 \sum_i\frac{t(V_i)}{t(V_i)+\mathcal L}\le 2 .
$$
The first three follow from individual gain, mean old reliability and mean power. The last follows from SL3 because every site's needed energy is at least $t(V_i)$.

Here is the full enumeration rule, implemented in `repro/check_referee_finite.py`. For each nonempty subset $A$ of the sixteen words compute its four signed counts, its contribution $P(A)=\sum_i s_i(A)^2/|A|$, and the maximum $U_l$ of $P$ for each size $l$. Use integer scale $\operatorname{lcm}(1,\ldots,16)$. Enumerate the largest cell first, of size $4$ to $13$, retaining one mask per orbit of bit permutations and XOR translations (384 representatives). These symmetries preserve the conditions up to coordinate permutation. Enumerate the other three sizes in nonincreasing order, positive and no larger than the first, summing to the remaining size. If at the first or second cell the sum of the known contributions plus the remaining $U_l$ is below 27, skip. Otherwise choose the remaining subsets successively in the complement, ordering tied sizes among the last three by increasing mask. These steps test 13,588 ordered splits, with harmless repetitions up to symmetry. The first three conditions leave 64 candidates in 19 sorted power profiles. For each profile except $(3/8,3/8,1/2,1/2)$, the last sum at $.054$ exceeds $2.01$, using integer-square bounds of width $10^{-33}$ in computing $t$. At the remaining profile the test reads
$$
 2H/(H+\mathcal L)+2J/(J+\mathcal L)\le2
 \quad\Longleftrightarrow\quad \mathcal L^2\ge HJ.
$$
This completes the deterministic proof.

Finally equality in the public lower bound would force equality in SL7. At a single tape this requires every used label probability function to be zero-one valued: the nonnegative losses from $p_m^2\le p_m$ and $p_m(X)p_m(-X)\ge0$ in the odd-part proof must vanish. Thus a private stochastic kernel without a public tape attaining that bound would already be deterministic, ruled out above. $\square$

<a id="sf2"></a>

### SF2. An exact large-block minimum in whole bits

In SL5 take $n=60\,000\,000$ fair signs, $x=1/4$ and $u=3/16$. In the singleton case use $D=n/2$, $b=1$, $\mathcal L=1/16$. Alternatively, in the simultaneous exactly protected case take $s=4$, $D=n$, $b=1/2$. Both have $c=1/4$, $z=1/2$. The minimum **binary fixed width**, in either case, is
$$
 \boxed{\qquad \left\lceil\log_2 N_n^*\right\rceil
          =11\,323\,325 .\qquad} \tag{SF2}
$$
It is the same with public tapes and stochastic encoders as with a deterministic archive. This is a finite existence result, **not** an exact label cardinality or a construction with a practical search time. The argument bounds the whole-bit optimum directly, rather than inserting a finite length into SL5's asymptotic remainder.

**Arithmetic used below.** Here $K$ denotes a bit count, not a read cap. Write $K=11\,323\,325$, $h=3n/4$, $P=\Phi(1/2)=\tfrac34\ln 3-\ln 2$, $\theta=(\ln 3)/2$, $J_0=\theta/4-P$. The controlling gap is

<a id="sf2a"></a>

$$
 -.314<K\ln2-nP-\tfrac12\ln n<-.313 . \tag{SF2a}
$$
For $l\ge1$ put $A_l=\ln(l!)-(l+1/2)\ln l+l$. At $v=1/(2l+1)$ the log expansion gives
$$
 A_l-A_{l+1}=\sum_{j\ge1}\frac{v^{2j}}{2j+1}
 \in\left(0,\frac{1}{12l(l+1)}\right].
$$
Hence $A_l$ converges to a number $A$, $0<A_l-A\le1/(12l)$, and evaluation at $l=100$ gives $.9189<A<.9198$. This suffices for all factorial estimates.

For clarity, every strict scalar decimal inequality in this proof uses the rational bounds in `repro/check_referee_finite.py`. To reproduce them, shift each positive logarithm argument by powers of two into $[1,2]$ and use $2\sum_{j=1,3,\ldots,95}r^j/j$ with $r=(a-1)/(a+1)$, adding at most $2r^{97}/(97(1-r^2))$. For $0\le a\le128$ enclose $e^{a/256}$ by its through-degree-14 Taylor sum plus between zero and twice the next term, then square outwards eight times. Take reciprocals for negative arguments. Use outward integer grid $10^{-33}$ after the positive unit-interval log series and at each squaring and reciprocal, and integer squares on the same grid for square roots. Log comparisons of large probability bounds avoid evaluating a large exponential.

**Converse: a first-moment bound on weighted chains.** For SL5's fixed command $v\in[-1,1]^n$ write $S=S_v=\theta\sum_i(2v_iT_i-v_i^2)$. We prove, for every threshold $q$,

<a id="sf2b"></a>

$$
            E(S-q)_+\le n^{-1/2} e^{nJ_0-q}. \tag{SF2b}
$$
Tilt the fair signs by $e^S/Ee^S$. The single-coordinate log moment at $t=|2\theta v_i|$ is $F(t)=\ln\cosh t-t^2/(4\theta)$. It is at most $J_0$, increasing up to $\theta$ then decreasing by SL5. For $t$ outside $[.53,.57]$ it is at most $J_0-1/40000$ by testing the two endpoints. Writing $E_*$ for the tilted expectation,
$$
 E(S-q)_+=e^{-q}E(e^S) E_*[(S-q)_+e^{-(S-q)}].
$$
If fewer than $.96n$ absolute coefficients are in the interval, the log-moment gap is at least $60$, and $e^{-60}<n^{-1/2}$ suffices since the last integrand is bounded by one.

Otherwise let $m\ge.96n$ be the number in the interval. Orient each of those signs so its coefficient is positive. Its tilted positive probability $1/(1+e^{-2t})$ is between $.72$ and $.76$, so it can be sampled as a biased sign of positive probability $3/4$ with probability $.96$, and as a residual sign otherwise. Use independent mixtures. The number $L$ of active biased signs has mean $.96m$ and variance $.96\cdot .04m$, so $\Pr_*(L<.90m)<11/m$.

Condition on the active indices and all other signs. The positive subset on the active indices is the first $B$ elements of a uniform ordering, with $B$ an independent binomial of parameters $L,3/4$. If $L\ge.90m$, then $L\ge .864n>50\,000\,000$. The greatest point probability of $B$ is at most $.925/\sqrt L$. Indeed by successive mass ratios a mode has frequency $p$ within $1/L$ of $3/4$. The probability of that count is at most its probability at parameter $p$, which by the $A_l$ formula is at most
$$
 \frac{\exp[-A+1/(12L)]}{\sqrt{L p(1-p)}}\le
 \frac{.4}{\sqrt{L\cdot .75001\cdot .24999}}<\frac{.925}{\sqrt L}.
$$

On a fixed ordering, successive scores are separated by at least $w=1.06$. If the first strictly positive value of $S-q$ is $y$, the remaining positive values are at least $y+jw$ for $j\ge1$. The function $u e^{-u}$ decreases for $u\ge1$. Therefore with $r=e^{-w}$ the **sum** of the last integrand over all count choices is at most
$$
 \sum_{j\ge0}(y+jw)e^{-(y+jw)}
 =\frac{e^{-y}}{1-r}\left(y+\frac{wr}{1-r}\right)
 \le \frac{\exp[wr/(1-r)-1]}{1-r}<1 .
$$
For the last inequality $r<.347$, $wr/(1-r)<.564$ and $e^{-.436}<1-r$. The sum is zero if the score never exceeds the threshold. Multiplying by the greatest point probability, and allowing the exceptional active counts, gives
$$
 E_*[(S-q)_+e^{-(S-q)}]\le
 \frac{.925}{\sqrt{.864 n}}+\frac{11}{.96 n}<n^{-1/2}.
$$
This proves SF2b.

For a fixed public tape take $q=n\theta/4-1$ and sum SF2b over the label vectors, then integrate over the tape. Since the assigned score has expectation at least $n\theta/4$ by SL5, $1\le N e^{1-nP}/\sqrt n$. For $N\le2^{K-1}$ this contradicts SF2a since $-.313+1-\ln2<0$.

**Deterministic upper bound with no extra label.** Draw $N=2^K-1$ independent uniform sign words of length $n$ and reserve one all-plus fallback. Score by number of agreements. Select a word having the most agreements if that number is at least $h-4$, otherwise select the fallback. Ties use list index. For any fixed input a candidate's agreement count $Y$ is binomial with fair trials. First $Ne^{-nP}/\sqrt n>.73$ by SF2a. At $h$,
$$
 \Pr(Y=h)=\frac{\exp[-nP+A_n-A_h-A_{n-h}]}{\sqrt{3n/16}}
 \ge\frac{.398\,e^{-nP}}{.434\sqrt n}
$$
since $A_h+A_{n-h}-A_n<.92$. For integer $-4\le j\le10$ the finite products of the adjacent ratios $(n-l)/(l+1)$ give
$$
 \binom{n}{h+j}/\binom{n}{h}>.999\cdot 3^{-j}.
$$
Thus $N\Pr(Y=h+j)\ge (2/3)3^{-j}$. Summing from $j$ through $10$ gives $N\Pr(Y\ge h+j)\ge .995\cdot 3^{-j}$ for $-4\le j\le6$. By independence of the list entries, the probability that all their scores are **below** $h+j$ is at most $M_j=\exp(-.995\cdot3^{-j})$. For the selected agreement count $Y_*$ this yields
$$
 E[Y_*-h]\ge
 \sum_{j=1}^6(1-M_j)-\sum_{j=-3}^{0}M_j-n M_{-4}>1/100.
$$
Indeed below the fallback threshold we have bounded the loss by $n$; the other four negative layers have the stated miss probabilities.

By symmetry the expected agreement probability at each site, as a function of the random list, is above $3/4+1/(100n)$. Replacing one entry changes this probability by at most $2p_0$, where $p_0=3^4e^{-nP}$. For a fixed entry only that proportion of uniform inputs can reach $h-4$, by the moment $E 3^Y=2^n$; include both replaced vectors. The variance of the site's agreement probability over lists is therefore at most $4Np_0^2$ by SL5's orthogonal-increment argument. The probability some site has agreement below $3/4$ is at most
$$
 n(100n)^2\,4Np_0^2\le4\cdot10^4\,3^8 n^{7/2}e^{-nP}<1
$$
by Chebyshev, a union bound and SF2a. A single deterministic list thus gives correlation at least $1/2$ at every site. Use the specified SL5 features with $c=1/4$. They give gain at least $3/16$, the old votes meet the reliability bound, and the requested leakage or exact protection holds. There are at most $2^K$ labels, completing the proof. $\square$

---

<a id="combined"></a>

## The four-way master law with one locked Euclidean update

The following is the combined quantitative result. It is for a specified experiment, not a universal lower bound on architecture names. Both **pointwise range** and a **global rank and regression budget** may bind. We optimize one joint label, a single acquisition procedure and fixed equivariant features. There is a sharp feasibility test even outside the small-excess regime. In the small regime there is an additional interaction: two edit restrictions can have a joint leading coefficient different from the sum of their separate prices.

<a id="um1"></a>

### UM1. Model and finite feasibility

Use ZR1's primary endpoints, deployment cap and small neighborhood, cell model, delayed uniform independent question and erased side. Both orders are allowed as separate problems: the ordered protocol SC1 or the fully interleaved one of ZR1. Use their specified lookahead and hard path cap, the single fresh panel and the independent fresh frame on $C_M$ or $U(1)$ with pilot SNR $\Gamma>0$. There is no extra port for latent bank truth, frame or hidden pilot noise. The encoder still sees the calibration word as in GX1. Use permutation-invariant site laws and access with the public permutation of SL2 allowed. The construction needs the symmetric invariant MAP realization of GX1, fixed features implementing the specified observations, measurable equivariant posterior reports and the authorized public randomness. The converse needs no assumption that a particular architecture can implement these features. All comparisons are uniform over the two ZR1 contact families and their stated parameter ranges.

Here $k=1,2$ denotes **contact order**, not a read count. Use $z=4\beta/3$ for $k=1$ and $z=x_t$ for $k=2$, where $(x_t-t)\Phi'(x_t)=\Phi(x_t)$ on the positive tangent branch of FW7b. With $w=1/1024$ set
$$
 x=t+w(z-t),\quad u=\beta^2+w(z^2-\beta^2),\quad
 U=u+\eta,\quad R_{\rm ref}=w\Phi(z).
$$
Use $\eta=0$ at order one and $0\le\eta\le\beta^2/10$ at order two. The same archive must provide both primary endpoints, the deployed vote $B_i$, and mean paid reliability at least $x$ for the calibration vote. The reader may use the matched information certificates of FW2. Maintain both delivered services unchanged by an edit. For the new output take the SL3 architecture on the actual frozen records, with $1\le D\le n$ real parameters, response bound $b_e=\rho_{\rm edit}\sigma>0$, leakage allowance $\mathcal L\ge0$ and zero initial revised scores. At each requested site $i$ and each polarity $y=\pm1$ one fixed update, knowing only $i,y$, must predict $y B_i Z_i^{\rm cal}g$ at squared risk at most $1-U$. Here $Z_i^{\rm cal}$ denotes the true calibration sign, not the observed record. In M1 this is a joint loss $|v-yB_i Z_i^{\rm cal}g|^2$ of the revised output $v$ and the already frozen action $B_i$, with latent input $Z_i^{\rm cal}g$, not a new observation. Every such update must respect the same off-site budget $\mathcal L$ as in SL3. No change at all is allowed on either old branch, even when $\mathcal L>0$.

Set $\lambda=\min(1,b_e)$, $B=+\infty$ if $D=n$ and otherwise $B=\mathcal L D/(n-D)$. This $B$ is an output **energy**, not a likelihood bound. Put $V_P=|E(g\mid\text{first }P\text{ pilots})|$, $A_P=E V_P^2$, $\Delta(P)=1-A_P$ and define
$$
 \mathcal H_K(\lambda,B)=
 \max_{0\le f(V_K)\le\lambda,\ E f^2\le B}
                  E[2V_K f-f^2].
$$
For $B=0$ take $f=0$. Otherwise use $f=\min(\lambda,\alpha V_K)$, $\alpha=1$ if allowed and otherwise the unique $0<\alpha<1$ with $E f^2=B$. This follows by the energy pricing argument of SL3, or by maximizing the gain minus $(1/\alpha-1)E f^2$ pointwise. The second moment is continuous and strictly increasing up to a possible final plateau: if two values coincide the smaller multiplier already clips every nonzero input almost surely.

There is a finite-rate solution **if and only if**
$$
                      \vartheta\le q,\qquad
                 U\le \mathcal H_K(\lambda,B). \tag{UM1}
$$
In particular a nonzero rank and a large archive need not suffice. For necessity, even both full raw banks cannot beat the MAP error. For each new task give the estimator the true calibration sign, every nonpilot primitive and the full potential pilot observations, not the latent frame. The vote is simulable and known. All sites then have the **same** posterior-magnitude law $V_K$ even for pilot-dependent votes. A feasible design still meets its constraints with this disclosure by ignoring the extra data. The SL3 minimum energies at this enlarged experiment are identical. The trace bound requires that common energy to be at most $B$, equivalent to the second test (clipping to one never increases energy or error). Conversely store both MAP words and the calibration word, spend no bank or panel probes, assign zero panel capacity and use all $K$ pilots. The rule of gain $\mathcal H_K$ has energy at most $B$ and norm at most $\lambda$. Attach the SL3 real frame to its oriented prediction, with the actual frozen vote and known calibration sign. This costs at most $3\ln2$ per site, has sound stopping at any lookahead, and obeys exact old-output preservation. This proves UM1. $\square$

<a id="um1a"></a>

### UM1a. Two relaxed tests can both pass strictly on the Gaussian model

Even supplying all pilots, optimizing radius alone and energy alone does not decide joint feasibility. Take even $n$, clean banks, $D=n/2$, $C_2$, any $K\ge d$, $H\ge d$, $\Gamma=1/K$, and the order-one contact $\beta=3/5$. Then $U=9223/25600$. With $X$ the absolute real part of the normalized sum of all $K$ pilots, the density on $x\ge0$ is
$$
 p(x)=\frac{\exp[-(x-1)^2]+\exp[-(x+1)^2]}{\sqrt\pi},
 \qquad V=\tanh(2X),\quad A=E V^2 .
$$
By Cauchy–Schwarz on the normalized pilot sum (second moment two, inner product with the frame one), $1/2\le A\le1$. Set
$$
 c=1-\sqrt{1-U/A},\quad d'=10^{-4},\quad \epsilon=10^{-15},
 \qquad \lambda=c-d',\quad \mathcal L=B=Ac^2+\epsilon.
$$
Here $c$ is a local scale, not the minimum in UM2. Put $a_0=1/5$, $b_0=12/25$. Since $2a_0-a_0^2<U<(2b_0-b_0^2)/2$, we have $a_0<c<b_0$. On $X\in[1/3,1/2]$ of probability greater than $1/36$, $1/2<V<4/5$. Use just the first summand of the density: the probability exceeds $(1/6)(1/3)/2$. The bounds on $V$ follow from $5/2<\exp(1)<3$, $(5/2)^4>3^3$ and $\sqrt\pi<2$. Thus $1-A>(1-(4/5)^2)/36=.01$, so $Ac^2+\epsilon<c^2-2d'<\lambda^2$, and $B/A<b_0^2+2\epsilon<1/4$. Also $B<U$ since $U-Ac^2=2Ac(1-c)>a_0(1-b_0)$.

* With only the energy restriction the optimum is $2\sqrt{AB}-B$, by Cauchy–Schwarz and a scaled posterior, above $U+\epsilon$: it equals $U$ at $Ac^2$ and its derivative on $[Ac^2,B]$ exceeds one. Since $B<\min\{\lambda^2,U\}$, the UM2 minimum equals $\sqrt B$ (not the local $c$ here); hence even $a_{\rm eff}<1$.
* With only the amplitude restriction, first impose cap $c$. The clipped optimum at least matches $cV$, which has gain $U$, and on $[1/3,1/2]$ improves the gain pointwise by
$$
 c(1-V)[2V-c(1+V)]>(1-3b_0/2)a_0/5.
$$
Decreasing the cap to $\lambda$ costs at most $2d'$ in gain. The resulting margin over $U$ exceeds $(1-3b_0/2)a_0/(5\cdot36)-2d'=1/9000$.
* With both constraints take shadow price $c^{-1}-1$. Completing the square around the unrestricted priced optimum $cV$ gives for all admissible $f$
$$
 E(2Vf-f^2)\le U+(c^{-1}-1)\epsilon
                       -E[(cV-\lambda)_+^2]/c .
$$
On $X\in[3,4]$ of probability greater than $1/(2\cdot3^9)$, $V>1-d'$ since $(5/2)^{12}>2/d'$. There $cV-\lambda>d'/2$. Thus the joint optimum is below $U-10^{-13}$ by $2(d'/2)^2/(2\cdot3^9)-4\epsilon>10^{-13}$.

Thus even with sufficient lookahead and with a strictly passing scalar power test in UM2, there need not be any finite-rate system. This example uses the actual noisy frame law, not an abstract posterior distribution. $\square$

<a id="um2"></a>

### UM2. Uniform finite-resource price and the rate cushion

Work on UM1, so $A_K>0$ and $B>0$. Write
$$
 \begin{aligned}
 c&=\min(\lambda,\sqrt B,\sqrt U),&
 a_{\rm eff}&=\frac{U+c^2}{2c\sqrt{A_K}},\\
 \zeta&=\frac{(U-B)_+^2}{4B},&
 X&=\eta+\zeta+(z-\lambda)_+^2 .
 \end{aligned}
$$
Use $\zeta=0$ when $B=+\infty$. Put $\mathcal P_1(X)=X$ and $\mathcal P_2(X)=\min(X,X^2/\beta^2)$. The linear branch for large $X$ matters when the desired energy is very small relative to the gain. Write $b_{\rm bank}=b$ for AR1's full-read endpoint. Let $h=b_{\rm bank}+\tau-q$, $L=K-d$, $\delta=\Phi(\beta)$ and $f_n(j)$ as in ZR1. With $K,H\ge d$ put
$$
 \begin{aligned}
 \mathcal B_{\rm ord}&=\min_{0\le j\le L}
                  \{ f_n(j)+\delta\,\Delta(L-j)^k\},\\
 \mathcal B_{\rm int}&=\min_{0\le j\le L}
  \{ f_n(j)+\delta\,[\Delta(L)+\mathcal T_h(L-j)]^k\}.
 \end{aligned}
$$
Use integer counts, the lower partial expectation of ZR1 and $+\infty$ for both expressions if $K<d$ or $H<d$. For either schedule $i\in\{\mathrm{ord},\mathrm{int}\}$, the infimum label rate of UM1 satisfies
$$
 \boxed{\begin{aligned}
 S_i&:= r^*_{i,\mathrm{lock}}-r_{\rm pair}(p,q)-R_{\rm ref}\\
 &\asymp
  \underbrace{\vartheta+f_n(K)}_{\text{bank}}
  +\underbrace{(a_{\rm eff}^2-z^2)_+}_{\text{weak frame or small response}}
  +\underbrace{\mathcal P_k(X)}_{\text{revision}}
  +\underbrace{\min\{\delta,\mathcal B_i\}}_{\text{stopping and shared reads}} .
 \end{aligned}}\tag{UM2}
$$
Uniformity includes arbitrary $n,D,\mathcal L,\rho_{\rm edit},\sigma$ in the stated domain and $0\le h\le\delta_*-.01$ with the ZR1 restrictions. The clean, asymptotic old-service reference with unbounded bank reads, full panel capacity and full stopping lookahead is

<a id="um2a"></a>

$$
 r_{\rm old}=r_{\rm pair}(p,q)+(x-t)\Phi'(x_t),\qquad
 r^*_{i,\mathrm{lock}}-r_{\rm old}
 =w[\Phi(z)-(z-t)\Phi'(x_t)]+S_i . \tag{UM2a}
$$
Indeed $x<x_t$ and the old service has the FW7b tangent price by SC6 and QC1, including the interleaved converse with both raw banks disclosed but no unpaid panel answer. The bracket is strictly positive for $k=1$ and zero for $k=2$. This baseline deliberately does not count a requirement that has not yet been made. At a given rate slack above $r_{\rm old}$, subtract the bracket times $w$: the remainder must dominate the right side of UM2 up to a lower constant, and an upper constant multiple suffices. This is a two-sided theorem about slack and resources, not equality of the comparison constants.

**Converse.** Let $s$ be the excess rate of a feasible architecture over $r_{\rm pair}+R_{\rm ref}$. Relaxing to the pointwise response class gives the lower bounds of SC7, QC3 and ZR1, initially without $\zeta$ and with $\min(\lambda,\sqrt U)$ in place of $c$. Indeed allowing response amplitude above one cannot improve the squared prediction criterion beyond radius one. The paid service, its stopping information and the full primary tree are unchanged.

Let $V_{\rm act}$ denote the mean over sites of the posterior powers of the **unit** targets on their actual records. SL4 gives

<a id="um2b"></a>

$$
 V_{\rm act}\ge (U+c^2)^2/(4c^2)\ge U+\zeta . \tag{UM2b}
$$
For a first upper bound enlarge the background as in FI2: give both whole raw banks, all panel signs and **all potential** pilots. This works for either order. The terminal vote is known and has modulus one. The posterior factors between the frame and the calibration sign on this background. With $J_*$ from FI2 we have
$$
 V_{\rm act}\le A_K(\beta^2+2J_*),\qquad
 s\ge J_*-R_{\rm ref},\qquad 2R_{\rm ref}\le z^2-\beta^2 .
$$
Here the first bound uses $E g_1(m)\le\beta^2+2J_*$; giving even unbought panel signs is a relaxation, not the basis of the stopping calculation. We obtain $s\ge(a_{\rm eff}^2-z^2)/2$. In particular $a_{\rm eff}\le1$ by also bounding the full sign power by one. That scalar inequality is not the feasibility test.

For the contact bound give the auxiliary bank information but keep only the actual selected observations. Let $g_+$ be the mean enlarged squared sign bias minus $u$, as in ZR3 or QC3. In the ordered case one may use the pre-panel context instead, with sign power averaged over the actual sound choices. Dropping the frame contraction only increases the power. Thus $g_+\ge\eta+\zeta$. At order one $g_+\lesssim s$ by the positive contact multiplier. At order two $g_+\lesssim \beta\sqrt s+s$ by QC3b. These imply $s\gtrsim\mathcal P_k(\eta+\zeta)$ by considering $s\le\beta^2$ and $s>\beta^2$ separately. Together with the radius term of the earlier pointwise lower bound this implies $s\gtrsim\mathcal P_k(X)$, since $\mathcal P_k$ is increasing and $\mathcal P_k(2v)\le4\mathcal P_k(v)$. Summing the finitely many lower bounds loses only an absolute factor. There is no assumed independence of a selected pilot set and its outcomes.

**Construction away from the contact.** Write $S$ for the right hand side of UM2. Suppose first $S\ge c_0\beta^2$ for a sufficiently small fixed constant $c_0>0$ to be chosen. Then $a_{\rm eff}^2\le z^2+(a_{\rm eff}^2-z^2)_+\lesssim S$. If $a_{\rm eff}>3/20$ or $\vartheta+f_n(K)$ exceeds a fixed small constant, the exact UM1 construction costs $O(S)$ above the reference. Otherwise use the SC7 no-panel code with $P=\lceil K/2\rceil$ pilots and $\lfloor K/2\rfloor$ for the bank. Stop biases are at least $m=6a_{\rm eff}\le9/10$; in particular $m\ge\sqrt U\ge\beta>x$. The cost above the primary intercept is $O(\vartheta+f_n(K)+a_{\rm eff}^2)$. Use prediction of constant magnitude $c$ oriented along the frozen vote times the posterior sign and posterior frame direction; at a vanishing frame posterior use zero. The resulting gain is at least
$$
        2cm E V_P-c^2\ \ge\ 2c a_{\rm eff}\sqrt{A_K}-c^2=U
$$
by SC7b, and energy is at most $c^2\le B$. This uses the actual available sign bias, not full sign disclosure. The rank implementation is given below.

**Construction near the contact.** Now $S<c_0\beta^2$. For small enough $c_0$, $\lambda\ge\beta$, $K,H\ge d$, the untruncated scheduling minimum is used and $X/\beta^2$ is uniformly small. The bound $\lambda\ge\beta$ uses $z\ge 11\beta/10$. First design a pointwise-cap estimator to meet the stronger demand

<a id="um2c"></a>

$$
                              U'=U+\zeta . \tag{UM2c}
$$
Choose a minimizing split in $\mathcal B_i$. In the ordered case use the SC6 schedule with that split; for interleaving use the ZR4 observable early release rule at that split. The resulting frame policy is independent of the calibration sign service, and its mean posterior variance $\bar\Delta$ is at most $\Delta(L-j)$ or $\Delta(L)+\mathcal T_h(L-j)$ respectively. This is uniformly small because $\delta\ge\beta^2/2$. The primary code costs $r_{\rm pair}+O(\vartheta+f_n(j))$. It meets both endpoint caps and the required deployment error even when $h=0$.

At order one, use stop bias $z$ and weight rounded up from
$$
           w+\frac{\zeta+z^2\bar\Delta+(z-\lambda)_+^2}{z^2-\beta^2}.
$$
This is less than one for small $c_0$. Zero prior bias on the remaining positions makes buying the full panel strictly optimal. GX1 bounds the total loss from frame and clipping by $z^2\bar\Delta+(z-\lambda)_+^2$ at the two design magnitudes. The display pays for this and the increased demand without decreasing the old reliability. At order two use QC3's active construction with $\eta+\zeta$ instead of $\eta$; this is permitted by taking $c_0$ small. In each case the calibrated vote and the matched certificates see the true records and have room for the entire panel. Rounding toward higher stop bias by the balanced shell argument preserves the bounds. The secondary cost over $R_{\rm ref}$ is
$$
         O(\mathcal P_k(X)+\delta\bar\Delta^k+\ln(e n)/n).
$$
This is $O(S)$, with the last term absorbed by $f_n(j)$.

**From a pointwise estimator to one rank-constrained change.** Symmetrize the constructed experiment as in SL2, so the gain $G$ and energy $W$ of the positive-polarity prediction are identical at every site. Use fixed features multiplying the real frame directions of SL3. It suffices to give the desired diagonal predictions of norm at most $\lambda$, energy at most $B$ and gain at least $U$. The remote-regime construction already does so. In the near regime use the clipped posterior, so $G\ge U'$ and $W\le G$ since the clipped magnitude is at most the posterior magnitude. If $W\le B$ nothing changes. Otherwise multiply the prediction by $\sqrt{B/W}$ before building the feature row. Its gain becomes
$$
          \sqrt B\,\big(G/\sqrt W+\sqrt W\big)-B
          \ \ge\ 2\sqrt{BG}-B\ \ge U .
$$
For the last step use $G\ge U+\zeta=(U+B)^2/(4B)$ if $B<U$, and $G\ge W>B$ otherwise. Every site costs energy at most $B$, so the exact frame construction has leakage at most $\mathcal L$ and operator norm at most $\sigma$. A single vector $y\rho_{\rm edit}v_i$ realizes the requested change independently of the random tape and observed data. The other output branches remain frozen. This proves UM2 in both orders. $\square$

<a id="um3"></a>

### UM3. Joint leading price when two edit constraints bind

The order theorem hides how two limitations of a *single* edit interact. Here is a sharp local law for a **fixed allocation**, including the full archive optimization over heterogeneous acquisitions and joint labels. Retain the UM1 tangent experiment ($k=2$); use the ordered protocol with hard bank cap $j$, full panel capacity, $H\ge d$, and separate cap $P$ for pilots only after both votes. There is no transfer of unused capacity. The entire history is retained at the pre-panel and post-panel stages; the pilot stage reveals no additional sign data. One may alternatively supply the true fresh frame then, with $V_P=1$. Write $\Delta=1-E V_P^2$, $D_*=2z-(z^2-\beta^2)/(z-t)$, and
$$
 e=(z-\lambda)_+,\qquad l=(u-B)_+,\qquad
 (\pi_0,\pi_1)=(1-w,w),\qquad (r_0,r_1)=(\beta,z).
$$
Here index 0 means **read**, 1 means **stop**, not the action numbers of FW2. Thus $\sum_i\pi_i r_i^2=u$. Let
$$
 \mathcal D(e,l)=
 \min_{h_0\ge0,\ h_1\ge e,\ 2\sum_i\pi_i r_i h_i\ge l}
        \sum_i\pi_i h_i^2
 =
 \begin{cases}
 we^2,&l\le 2wze,\\[2pt]
 we^2+\dfrac{(l/2-wze)^2}{(1-w)\beta^2},&2wze<l<2ue/z,\\[4pt]
 l^2/(4u),&l\ge 2ue/z .
 \end{cases} \tag{UM3}
$$
If $l=e=0$ the two end formulas agree. Indeed the first feasible minimum is $(0,e)$. In the last case Cauchy–Schwarz is sharp at $h_i=l r_i/(2u)$. In between the linear constraint is tight (otherwise a positive free coordinate could decrease); after elimination the unconstrained quadratic minimum would have $h_1<e$, so $h_1=e$. This proves the formula, including uniqueness. In particular $e^2+l^2/\beta^2\asymp\mathcal D$ when the sum is nonzero: take the two individual lower bounds and the feasible choice $(l/[2(1-w)\beta],e)$.

Put $\alpha=\eta+u\Delta+\mathcal D(e,l)$. Along **every** sequence in this model with
$$
 \alpha>0,\qquad \alpha/\beta^2\longrightarrow0,\qquad
              \vartheta+f_n(j)=o(\alpha^2/\beta^2),
$$
the infimum excess $S_{\rm fix}=r^*_{\rm fix,lock}-r_{\rm pair}(p,q)-R_0$ satisfies

<a id="um3a"></a>

$$
 \boxed{\qquad S_{\rm fix}\sim
      \frac{\Phi''(z)}{2w D_*^2}\,\alpha^2 . \qquad} \tag{UM3a}
$$
The group and its resolution, the primary parameters in the stated neighborhoods, rank, response, leakage, $\beta$ in the two regimes, and all permitted integer counts can vary. At $\alpha=0$ the ideal calibration price over $R_0$ is zero, and for $\vartheta\le q$ the operational excess is $\asymp\vartheta+f_n(j)$. In particular this is not a leading constant for the separate finite-length correction or optimal variable scheduling.

**Proof, converse.** It suffices to consider feasible designs of excess $s=O(\alpha^2/\beta^2)$, since the displayed coefficient is comparable to $1/\beta^2$ and an upper construction of that order is given below. Average over a uniform site, with all usual randomness. Write $m$ for the pre-panel bias magnitude, $I$ for the stop indicator, $R$ for the terminal sign posterior magnitude just before pilots. Use the actual contexts, including the tape, as in FW2. In particular the terminal record for revision may retain the entire transcript. Giving it to a policy that discarded some of that record only relaxes the revision constraint. By QC3a,b and their weight estimate, writing $J=E\Phi(m)$,

<a id="um3b"></a>

$$
 \begin{aligned}
 s&\ge J-R_0\ge0,\qquad E[(m-z I)^2]=O(\alpha^2/\beta^2),\\
 \Pr(I=1)&=w+O(\alpha/\beta^2),\qquad
 u\le E R^2\le u+O(\alpha).
 \end{aligned} \tag{UM3b}
$$
Here the lower power bound follows from the required gain even ignoring the frame. On reads $|R-\beta|\le 2m$ by FW2, using $m\le t<\beta\le3/5$; on stops $R=m$. Give all potential $P$ pilots, independently of the earlier votes, so the posterior magnitude for revision is $r=RV_P$. Thus
$$
 E[(R-r_I)^2]=O(\alpha^2/\beta^2),\quad
 E|r-r_I|=O(\alpha/\beta),\quad E[(r-r_I)^2]=O(\alpha).
$$
Indeed $E[(1-V_P)^2]\le E(1-V_P)\le\Delta\le\alpha/u$ and $E R=O(\beta)$. In particular $\bar v=E r^2=(1-\Delta)E R^2=u+O(\alpha)$.

Use a site subscript $a$ now. Apply SL3 to these enlarged experiments, on which every original prediction is still implementable. Let $t_a$ denote the least energy at that site for gain $U$, using the optimal aligned, possibly clipped response of magnitude $f\le\min(r,\lambda)$, and write $v_a=E_a r^2$. The gain is exactly $U$. Hence $0<t_a\le U$, and
$$
 (U-t_a)^2\le4t_a(v_a-U)
$$
by Cauchy–Schwarz on $U+t_a=2E_a(r f)$. The trace bound implies the following stronger local consequence, using bars for arithmetic site means:

<a id="um3c"></a>

$$
                        \bar t\le u-l+O(\alpha). \tag{UM3c}
$$
For $B\ge u$ this holds since $\eta\le\alpha$. Otherwise $l=O(\beta\sqrt\alpha)$, so $B\sim u$, $D<n$ and $\mathcal L>0$ eventually. Subtract $B/(B+\mathcal L)=D/n$ from the mean in SL3 and multiply by $(B+\mathcal L)^2/\mathcal L$ to get
$$
 \bar t-B\le\frac1n\sum_a\frac{(t_a-B)^2}{t_a+\mathcal L}.
$$
Where $t_a\le B$ the summand is at most $4(v_a-U)$; otherwise it is at most $(U-B)^2/B=O(\alpha)$. Since $\bar v-U=O(\alpha)$ this proves UM3c without symmetrizing a given update design.

Set $d'=r-f\ge0$. We have $E[(d')^2]=\bar v-U=O(\alpha)$ and $2E[r d']=\bar v-\bar t+E[(d')^2]\ge l-O(\alpha)$. Put $h_i=E(d'\mid I=i)$ for $i=0,1$; the probabilities are bounded below, so $h_i=O(\sqrt\alpha)$. By the first-moment estimate for $r-r_I$, $h_1\ge e-O(\alpha/\beta)$. Replacing $r$ by $r_I$ in the linear constraint costs $O(\alpha)$ by Cauchy–Schwarz. Replacing the actual weights by $\pi_i$ costs $O(\beta\sqrt\alpha\,\alpha/\beta^2)=o(\alpha)$ there and $O(\alpha^2/\beta^2)=o(\alpha)$ in the squared objective. Thus increasing both $h_i$ by a sufficiently large constant times $\alpha/\beta$ makes them feasible in UM3, increasing the objective by $o(\alpha)$. Jensen gives
$$
 \bar v-U=E[(d')^2]\ge\mathcal D(e,l)-o(\alpha),\qquad
 E R^2\ge\frac{U+\mathcal D(e,l)-o(\alpha)}{1-\Delta}
               \ge u+\alpha-o(\alpha).
$$
Apply QC2's supporting cut to this same sign menu with **known frame and unit cap**, paying for the last squared-power demand in addition to the old reliability $x$. With $\eta$ there replaced by $\alpha-o(\alpha)>0$, QC2a gives the desired lower bound on $J-R_0$. This argument explains why the energy deficit in UM3 is relative to $u$, not $U$: the difference $\eta=O(\alpha)$ in its linear constraint costs only $o(\alpha)$ in squared distance.

**Proof, construction.** Put $\epsilon=\alpha/\beta^2$ and $a=\alpha(1+\epsilon^{1/4})$. Use the QC2 known-frame, unit-cap design for ideal extra demand $a$. Its read and stop design magnitudes and weights are
$$
  s_0=\beta,\quad s_1=\tilde m=z+O(\alpha/\beta),\qquad
  \tilde\pi_1=\frac{w(z-t)}{\tilde m-t}=w+O(\epsilon),\quad
  \tilde\pi_0=1-\tilde\pi_1,\qquad
  \sum_i\tilde\pi_i s_i^2=u+a.
$$
Take the minimizer $(h_0,h_1)$ of UM3, so $h_i=O(\sqrt\alpha)$. Fix $C_0=1024$ and prescribe oriented prediction of magnitude
$$
                V_P\,b_i,\qquad b_i=s_i-h_i-C_0\alpha/\beta
$$
in mode $i$. The orientation uses the actual vote, sign posterior direction and frame posterior direction, with zero output at vanishing frame posterior. Both $b_i$ are positive for all sufficiently small $\epsilon$. The first is below $\beta<\lambda$, the second is at most $\lambda$ by $h_1\ge e$ and the displacement estimate: from QC2 and QC4a, $(\tilde m-z)\beta/\alpha=(1+o(1))\beta/(wD_*)\le(1+o(1))5/(7w)$. The constant $C_0$ is for sufficiently small $\epsilon$, not a global finite-parameter prescription. These are design amplitudes, not an instruction to observe any latent variable.

Here are the two constraints separately. We have $2\sum_i\tilde\pi_i s_i h_i\ge l-O(\alpha\sqrt\epsilon)$ from UM3 by the displacement and weight estimates. Also $\sum_i\tilde\pi_i(s_i-h_i)\ge\beta(1-O(\sqrt\epsilon))$. Consequently the energy is at most
$$
 (1-\Delta)\sum_i\tilde\pi_i b_i^2
 \ \le\ u+a-l+\mathcal D+O(\alpha\sqrt\epsilon)
       -2 C_0\alpha(1-O(\sqrt\epsilon))+C_0^2\alpha\epsilon
 \ \le\ u-l\le B .
$$
The constants in the first two error terms do not depend on $C_0$; for the last inequality $a/\alpha\to1$ and $\mathcal D\le\alpha$. If the actual terminal sign magnitudes are at least $s_i$ in the respective modes, the achieved gain is at least
$$
 \begin{aligned}
 (1-\Delta)\sum_i\tilde\pi_i(2s_i b_i-b_i^2)
 &=(1-\Delta)\big[u+a-\mathcal D+O_{C_0}(\alpha\sqrt\epsilon)\big]\\
 &\ge U .
 \end{aligned}
$$
Indeed the squared shift of the two magnitudes is $\mathcal D+O_{C_0}(\alpha\sqrt\epsilon)$ after the change of weights and common downward adjustment. The reserve $a-\alpha=\alpha\epsilon^{1/4}$ dominates this error and $O(\Delta\alpha)$, since $\Delta\le\epsilon$.

To implement the mixture without an energy overshoot from rounding, use a public coin between $\lfloor n\tilde\pi_1\rfloor$ and $\lceil n\tilde\pi_1\rceil$ stops, with mean exactly $n\tilde\pi_1$. Use the SL2 public permutation consistently on the banks and signs. The stops have a balanced shell with actual magnitudes at least $\tilde m$ (round the design upwards as after GX4b); the remaining signs are not encoded and the full panel is bought at prior zero. Old reliability is at least $x$ and FW2 is sound in both modes. Each site sees the specified weights, including the tape in both risk and leakage averages. The design energy and gain estimates therefore apply site by site. Now use the SL3 feature frame with these very predictions. The updates depend only on the requested site and polarity. No public randomization of the caps is involved.

Each possible stop count is of order $n$ for large $n$ and the shell error fractions lie in a common compact subinterval of $(0,1)$. Even the **larger** of the two label widths costs at most $\tilde\pi_1\Phi(\tilde m)+O((1+\ln n)/n)$ per position. Use the bank construction in GX3a (the transformed endpoints and FW5 alone), costing at most $r_{\rm pair}+O(\vartheta+f_n(j))$. The two label indices specify one joint label. Both error terms are negligible since $(1+\ln n)/n\le f_n(j)$ and the assumptions force $n,j\to\infty$. QC2a at extra demand $a\sim\alpha$ proves the matching upper bound.

For $\alpha=0$, use the same rounding with $\tilde m=z$, $\tilde\pi_1=w$ and $b_i=r_i$; $V_P=1$ almost surely, $\lambda\ge z$, $B\ge u$. This gives exact design energy $u$ and gain at least $u$. For bounded length, bounded bank cap or sensor error outside the small coding neighborhood use full MAP storage and exact calibration storage with constant oriented magnitude $\sqrt u$; the rate cost is then covered by a constant times $\vartheta+f_n(j)$. The matching lower order follows from GX3, with the known-frame menu cost $R_0$ by QC1 and the bank cap $j$ (use the bounded-cap endpoint of AR1K as in SC7). This completes UM3a. $\square$

**A non-additive example.** Fix $\beta=3/5$, $t=2/5$, $\eta=0$, using the known-frame option ($\Delta=0$). For $l=ze$ with $e\downarrow0$ we have $2wz<z<2u/z$. One realization uses even $n$, $D=n/2$, $\mathcal L=u-ze$, $\lambda=z-e$. The coefficient of $e^4$ under UM3a's bank condition is
$$
 \frac{\Phi''(z)}{2wD_*^2}
 \left[w+\frac{(1/2-w)^2 z^2}{(1-w)\beta^2}\right]^2 .
$$
The bracket is strictly larger than either individual squared-distance coefficient and strictly smaller than their sum $w+z^2/(4u)$. Indeed both constraints bind with positive multipliers; for the strict upper comparison use $(1-2w)^2u<(1-w)\beta^2$, which follows from $z\le4\beta/3$ and $0<w<1/2$. In the two outer regions one contact alone absorbs the other. Adding two independent penalties before taking a square would in general give the wrong leading constant. The correct coefficient lies in $(148.70487321165,148.70487321167)$, versus $(149.45323472231,149.45323472233)$ for that addition rule. To check the numbers without fitting a curve, write the tangent function as $-t\operatorname{atanh}z-\ln(1-z^2)/2$. For $t=2/5$ its positive root solves $(1+z)^7(1-z)^3=1$ on $[.66,.8]$, where the product is strictly decreasing. Bisect 195 times using exact integer signs; substitute intervals for $z$ in the displayed expressions, with $\Phi''(z)=1/(1-z^2)$.

---

<a id="intervals"></a>

## Finite certificates for the circular experiment

<a id="iv1"></a>

### IV1. Harmonic power and frame loss from one positive series

This appendix tightens the finite bounds in EQ9 and GX4b by a different integration method. In the scalar pilot experiment of GX1 with total energy $s$, write $v_k(s)$ for the expected squared modulus of the conditional $k$-th harmonic, so $v_k(\gamma)$ is EQ9's $v_k$. The angular expansion at the end of GX4b gives the magnitude $(s x)^{k/2}b_k(sx)/b_0(sx)$ at $x=|U|^2$: to integrate a mode of order $k$, keep precisely the powers whose indices differ by $k$. Multiply the squared magnitude by the density of $x$ to obtain the following integrand. The finite certificate is `repro/check_review_circle.py`.

For $s>0$, $b_j(u)=\sum_{l\ge0}u^l/[l!(l+j)!]$, put
$$
 f_{k,s}(x)=e^{-s-x}(s x)^k b_k(sx)^2/b_0(sx).
$$
Integrating over $x\ge0$ gives $v_k(s)$, and $1-v_1(32)$ is the circle frame MMSE at effective pilot SNR 32. The checks use $s=1$, $k=4,8,16$ and $s=32$, $k=1$. Beyond $x=144$ the integral is bounded by the tail of $|\sqrt{s}+W|$, at most $(3/8)^{121}$ and $(3/8)^{40}$ respectively, by $e>8/3$.

Use panels $x=c+h t=(n+b t)/(8s)$, $-1\le t\le1$. Choose dyadic $b$ so $H=4h$ satisfies $H\min(s,\sqrt{s/c})\le1/2$. This follows from $b=1$ or $n\ge8b^2$; exact coverage is checked as the subintervals are produced. For $B(x)=b_0(sx)$,
$$
  B'(x)/B(x)=s b_1(sx)/b_0(sx)\le\min(s,\sqrt{s/x})
$$
by the series and $I_1/I_0\le1$. Hence $B(c+H)/B(c)\le e^{1/2}<5/3$ (for the last strict inequality sum the exponential series through degree two and bound the tail by a geometric series). To bound the sum of absolute Taylor coefficients weighted by $4^i$, expand $1/B(c+h t)$ using the geometric series in $[B(c+h t)-B(c)]/B(c)$. The absolute coefficient sum for this argument is at most $2/3$. Other than the exponential $e^{-ht}$, all remaining numerator factors have nonnegative coefficients. Using $(s x)^k b_k(sx)^2\le B(x)^2$ and $e^{-s-c}B(c)\le1$, the weighted absolute sum for the whole integrand is at most
$$
 e^{-s-c+H}\frac{B(c+H)^2}{2B(c)-B(c+H)}
 \le(25/3)\,3^{\lceil H\rceil}.
$$
Thus discarding degrees $>D$ costs at most $2h(25/3)3^{\lceil H\rceil}4^{-(D+1)}$ per panel, including its width. This bound uses a convergent majorant for the reciprocal, not a heuristic derivative estimate.

For implementation set $q=8s$. Use $b_j'=b_{j+1}$, first evaluating the two largest needed orders at $n/8$ by positive series with subsequent ratios at most $1/2$; then recurse down using $b_j=(j+1)b_{j+1}+(n/8)b_{j+2}$. The coefficient for order $k$, degree $i$ is $b_{k+i}(n/8)(b/8)^i/i!$. The coefficients of the square divided by $b_0$ are enclosed by signed triangular division with strictly positive constant denominator. For the remaining polynomial-times-exponential factor write
$$
 T_i=q^{k+i}i!\,[t^i]\,x^k e^{-ht},\qquad
 T_0=n^k,\quad T_{-1}=0.
$$
Differentiating gives $n T_{i+1}=b[((k-i)q-n)T_i-b q i T_{i-1}]$. The integers are exact by direct binomial expansion. The program verifies the exact divisions in this recurrence, uses a common denominator containing the least common multiple of $1,\ldots,D+1$, integrates even powers via $2/(i+1)$, and encloses $e^{-s-c}$ by outward powering of alternating bounds for $e^{-1/q}$. All signed grid divisions are directed. The two runs use $(D,\text{decimal grid digits})=(74,226),(38,176)$.

The following are strict bounds: if the middle column is $B$, then $B<10^{38}v_k(1)<B+1$. The last column, for these fixed energies, is the **first integer $m$ with $m v_k/k^2\ge1$**, not an operational gain threshold.

| $k$ | $B$ | first such $m$ |
|---:|---:|---:|
| 4 | 617520252837844074326974543670794724 | 2592 |
| 8 | 102112152180636859183272319341373 | 62676184 |
| 16 | 27024553679337374560624 | 947286689865795270 |

At total pilot energy 32 we get
$$
     0.015752203963310<\Delta_g(32)<0.015752203963311. \tag{IV1}
$$
The enclosing interval has width $10^{-15}$. It is inside the earlier Poisson-mixture enclosure. These are finite inequalities, not substitutes for GX2 or EQ10.

---

<a id="synthesis"></a>

## Recovery and open boundaries

### What specializes exactly

The value set in M1 is deliberately defined **before** scalarization. The following reductions are identities of feasible systems or optima, not analogies. The references identify the proofs of the reduced assertions.

**1. Equivariant representation.** Give the archive and reader one queried cell at a time through the simulation ports of [EQ1](#eq1). If the sign and its quotient encoding simulate one another with one read and with independent auxiliary seeds, apply the two maps to the same archive and to each adaptive request. Induction on the paths preserves the label cap, transcript law and stop decisions; composing the frozen and updated outputs preserves any response constraint on these quantities. With invariant ports the action factors through the quotient, so the invariant optimum agrees with the discrete one under the stated seed convention. For a nonzero crossover use EQ1's exact distortion substitution, not noiseless equivalence. The two-sample and ramp-canceling statistics of [EQ2](#eq2) instantiate those ports. Keeping the **whole** old Gaussian window instead and allowing only a delayed label is the M2 specialization in [EQ7–EQ9](#eq7): terminal phasor gain is a linear posterior moment, constraints on that moment are harmonic visibility, and the maximization over labels is precisely the delayed cache optimization there. A phase relative to a fresh pilot and an absolute phase returned from an invariant finite label are different tasks by [EQ5](#eq5).

**2. Minimum memory.** Set the read budget and all edit demands to zero. A deterministic label is a cell of rows; simultaneous feasibility of its delayed reports gives the hyperedges of [M3](#m3). A cover becomes an encoder by assigning any covering cell, and any encoder supplies a cover. Taking independent question coordinates with the per-position requirement gives its product rate. Replacing that requirement by worst-word mean cost gives [M4](#m4) with the specified causal or joint information, and the A72 instance [M5](#m5) shows why they cannot simply be identified. With two erased-bank words instead, declare no secondary truth, let $r=\ln2$ and use the two reference factorizations of GE1. The secondary charge vanishes. At fixed references $(a,b)$ the affine endpoint budget is [AR4](#ar4); at moving references it is [FW9](#fw9). Setting its response request to zero and imposing $D_{\rm dec}\le b+\tau$ gives the noncritical two-sided order, including the endpoint $0$ for $\tau$. The finer critical brackets require the tilted comparisons of [AR5–AR8](#ar5), the finite-length coefficient requires [AR9](#ar9), and a *single tree* for all budgets requires [AR10](#ar10). None follows from a one-letter entropy inequality alone.

**3. Paid information.** Hold the free archive record fixed, set the edit and bounded-loss multipliers to zero, take unit log weight and use the true experiment. Optimizing the reports in [BK1](#bk1) leaves information minus expected charges. The acquisition cost and the first forced action are then exactly those used in [BK6](#bk6). For example a nonpositive upper bound on optional net implies stopping and a positive lower bound implies continuation. Suppressing prices and appending a simulated optimal tree yields [BK5](#bk5); no independent-copy coupling of the transcript is allowed. The exact loss from using the wrong stopping signal need not equal the regret from executing the wrong plan. Under separately priced history edges [RG2–RG3](#rg2) determine both, and [PC2](#pc2) solves the common binary price problem. The two fully specified tables of [BK9](#bk9) agree on prior and single columns but have opposite forced signs. Under bounded loss the **same** posterior nodes enter [DR1](#dr1), and [DR4](#dr4) gives the extra conditions needed to carry those signs over. Pricing both a path observable and information in [BK4](#bk4) and then charging visited cells against the two archive references in [BK7](#bk7) explains why the two sequential analyses can share a KL potential. Their particular inequalities are cuts of that potential, not a claim that every relaxation has zero duality gap.

**4. Local inverse revision.** With a single fixed record and no acquisition, fix the protected subspace and let each new request specify a response vector. The feasible correction set is the image under the restricted response map of the allowed parameter ball; hence [ED1](#ed1). With local derivative uncertainty, letting the model be chosen before or after the action gives the three different optima of [ED2](#ed2). A shared record now allowed to depend on the read transcript gives [ED3](#ed3): for signed mean response the available radius is the row radius times $1-2D_Z$, not a scalar multiple of mutual information. A squared response request gives the clipped posterior menu in [FW2](#fw2), and a frame-covariant version gives [GX1](#gx1). An immutable serialization is a separate constraint satisfied by the constructed frozen branch, not inferred from agreement of mean decisions. These reductions recover the mathematical radius and non-regression questions, not the success of any specific weight update in a trained model.

### Why the joint implications require more than specialization

* An M2 split with the chosen acquisition tree fixes both an information gain and a loss gain. At each starting posterior it admits sharp sections such as DR3. A hidden dependence budget further restricts which sections can be reached by a panel ([BK8](#bk8), [BL1–BL6](#bl1)); the multiplicative comparison [GR1](#gr1) concerns how much information a greedy procedure reaches, not the classification error of that tree. The SL1 and DR4 tests constrain different maps on the **same** transcripts.
* With a joint archive, [GE1](#ge1) forces the cost of an auxiliary posterior to be added to the primary divergence. [GE5](#ge5) determines when its optimum changes on asking for a new benefit. [AR1K](#ar1k) lower-bounds the divergence for the actual adaptive budget; [RA2](#ra2) and [RA9](#ra9) explain why a full-depth arbitrary-law count and a conditional uniform-fiber count need not have the same coefficient. [FW4](#fw4) and its constructions give the fixed-allocation joint law, not two independent lower bounds combined by a maximum.
* At an exposed contact, giving a predictor all frame data only establishes a feasibility cut. The common cap requires a quantile argument for [SC4](#sc4) or a *conditional* deployment floor for [ZR3](#zr3). The latter is obtained from the full-information margin and a bounded panel likelihood ratio. This explains why [PL1](#pl1) alone cannot decide the scheduling law, and why the squared loss in [QC2a](#qc2a) enters **before** taking the final square. The temporary enlargement of the bank background never becomes an implementable extra channel.
* Requiring one locked linear update instead of free transcript offsets changes the relevant constraint. [SL3](#sl3) turns off-site perturbations into a rank bound; its inversion [SL4a](#sl4a) changes the demand in QC2, even at fixed diameter of the response ball. [SL6](#sl6) shows how the resulting posterior cost returns to the adaptive bank lower bound without assuming the joint label contains a separable editing field.
* When the acquisition is fixed and sites need not agree, [LH1](#lh1) gives the full feasibility test. At subunit response range the trace bound can fail to be sufficient ([LH3](#lh3)). In the combined optimization [UM1](#um1) the common full-information experiment and a designed feature frame instead give a necessary **and** sufficient global feasibility test. [UM2](#um2) converts it to matching uniform rate orders. [UM3c](#um3c) controls the energy of heterogeneous near-optimizers to the accuracy needed for the projection law [UM3a](#um3a). This last coefficient is for a fixed allocation, not for arbitrary interleaving.

### What is not implied

* **No architecture-free positive cushion.** [ED0](#ed0) and [ED0a](#ed0a) give counterexamples even with a useful protected change of sign or a profitable paid panel and a noisy covariant output task. [FW7](#fw7) gives an exact positivity test *within a specified model*. Its baseline includes the old task, not the proposed correction. [SC4](#sc4) is a uniform small-excess theorem for an ordered shared-cap experiment, not for every possible port model. [ZR1](#zr1) allows arbitrary interleaving of the specified probes through zero deployment reserve, not cached requests, access to the actual truth, uncharged repeat panels or data-bearing external stopping signals.
* **No universal identification of utility.** More data cannot increase optimized **gross** Bayes risk when ignoring them is legal. They can lower gross risk and simultaneously increase both answered-error statistics. They may be a bad purchase. The maxima in [DR5](#dr5) optimize over starting experiments at fixed stated statistics. They are not claims about one given sensor. [DR6](#dr6) addresses a fixed binary prior with its own tie convention.
* **No silent transfer between encoders.** For posterior constraints, deterministic labels with reader-visible tapes may be weaker than a stochastic kernel with genuinely private coins ([GE2a](#ge2a), [GE4](#ge4)). For the bank converse, exposing independent encoder coins can strengthen the bank prediction benchmark. Exposing them to a calibration policy could change its posterior and invalidate a claimed equality. The entropy cuts price the original policy without doing this.
* **No unproved archive tail.** The intermediate critical logarithm, the general sharp unrestricted tree constant and a limiting finite-length remainder are not asserted. The uniform positive constants obtained by compactness are not an effective numerical deployment threshold. The calculated menu intercept is different: it is obtained from a finite-dimensional variational problem with explicit error moduli in the stated regimes.
* **No universal tax by dimension.** A quotient, a finite equivariant index, a fresh absolute alignment problem and a joint carrier/frequency problem admit different answers. In the specific three-time CFO experiment [EQ9](#eq9), the harmonic scale separates the two endpoint behaviors. [CL3](#cl3) identifies a full family of interior limits, [CL6](#cl6) inverts them and [CL7](#cl7) rules out an alphabet-independent curve even for one fixed positive interior budget. This uses the times $0,1,\sqrt 2$ and a specific bounded uniform prior. General sampling geometries and an optimal soft-sensor constant for arbitrary equivariant raw channels remain outside these proofs.

### Verification contract

The accompanying suite uses the Python standard library only. From the directory containing this manuscript:

```powershell
python -B -X utf8 repro/run_all_umt.py
python -B -X utf8 repro/build_umt_monograph.py --check
```

The first command runs the build check and every named certificate in an isolated subprocess with assertions enabled. The second compares the assembled UTF-8 bytes against the staged proofs. In addition to running the mathematical entry points normally, the arithmetic gate repeats them in separate processes with the results of ordinary division and powers instrumented, including the shared rational helper. This guards against an accidental integer division returning a binary float. It checks executed expressions, not arbitrary Python semantics. Running the builder without `--check` writes the manuscript from those sources. [The matrix](UMT_ACCEPTANCE_MATRIX.md) separates the theorem statuses and links the checks. No external repository, cloud service, checkpoint, package installation or prior report is needed for the mathematical replay.

Certain **finite inequalities are computer-assisted parts of the arguments**. [AR5e](#ar5e) has a finite interval covering and a second polynomial certificate at [AR5e+](#ar5e-plus). [GR2](#gr2) and [GR5](#gr5) give the bounding rules for exhaustive subdivisions; the first and independent second implementations use different subdivisions. The sharp two-read conclusion uses the exchange bound, not a fit to experiments. The finite partition enumeration of [SF1](#sf1) and chain, tilt and binomial bounds of [SF2](#sf2) are part of the respective whole-budget results; independent arithmetic rechecks use different symmetries or enclosures. The numerical brackets for the uniform panel tariff [RG7](#rg7) and prior transition [PC3](#pc3) are also obtained by rational logarithm tests. The finite profiles in [CL6a](#cl6a), the examples in [PL4](#pl4), [ZR5](#zr5), [SL7](#sl7) and [IV1](#iv1), and numerical contact enclosures are checked by finite arithmetic as described there. Other checks exercise identities, sign conditions, extremizers, count and probability tables and analytic enclosures. A finite test of a limiting sequence is **not** a proof of its limit. Independent reports record what reviewers attacked and what changed; neither these reports nor passing assertions are proof-assistant certification of the monograph.

---

<a id="sources"></a>

## Sources, versions and boundaries

The following is a provenance ledger, not a list of lemmas the reader must import. The proofs use the models specified here and in the relevant chapters. We do not re-run old experiments, infer a hardware result from a bit model, certify upstream repositories wholesale, or claim a priority search. Hashes in this ledger identify the versions inspected; the offline replay does not require access to them.

| Reference | Version or SHA-256 | Boundary used |
|---|---|---|
| EM-FloatFormer, `research/u1_shared_evidence` | checkout `29905aab834f52d7680eabde162506a642a15b67`; README `631fda2e06d123e2099e65e343db857fa8480109264c5ea26b0be7985abe0079` | Unknown common phase, CFO, delayed service; not a measured radio gain. |
| `research/universal_math_toolkit`; `research/uncut_iq_discovery` | Git objects `9e48fc2b7c95837bbd35fd7396503068f3213fe2` and `3b43e7d46a92cad49659cb1dd7f275ad02b5db10` (not checked out on the inspected HEAD) | Harmonic visibility and raw-window distinctions. No transfer of Lean status to this manuscript. |
| `emff_dec26_28_theory_digest.md` | `70fb596b8456a1204ef8aa84ab981599d9a3fa4d286685904415038f00810bbc` | Index of A, A72, B, B73 and model boundaries. |
| [Theory A](https://github.com/20171806011/EM-FloatFormer/tree/55aa37bb23cc89b21564b813efc8e8e6d6e1a251/research/theory-a-minimum-memory) | `55aa37bb23cc89b21564b813efc8e8e6d6e1a251`, EMFA_A.typ | Hard per-row feasibility, deterministic labels, randomized decisions. |
| [Dec 26 collection](https://github.com/20171806011/EM-FloatFormer/tree/98b0ef70d2dda70592dccd243d0cd8d4d02cda92/research) | `98b0ef70d2dda70592dccd243d0cd8d4d02cda92` | A72 main input; B source; B73 frozen table. No Checkpoint-1780 dependency. |
| R304-L2, `closure_work/ACCEPTANCE_MATRIX.md` | `255daa17c233bf9ac5cb454f8f3426276fe0508156202b70464a54e56e732656` | Scope filter, not an axiom. |
| `R304_L2_FINAL_CLOSURE.md`; `stages/M1_interrupt.md` in that work | `00428f5a6f7289817d6635a200f8efc33623a7d0ef37b828ca0e28e9de72a391`; `a9898b9ebdbd13ba3be309cf06a5639c9d2df111fc5f9c8a432adf81ea0776cd` | Only the unconditional tree band, proved general brackets, finite-length order and interruption. No unrestricted sharp constant, missing critical logarithm or limiting remainder assumed. |
| M01, `m01_audit/manuscript.md` | `8ba3b6770282c29ca2d5f663be42145a2627ab721806bc7dd78ae85978e7f65d` | Common real edit versus per-model retuning; linear protected subspace and derivative uncertainty. No extrapolation from the s17 experiment. |

Three traps shape the problem. **First**, R304's $\varepsilon$ is an endpoint distortion allowance at a fixed label budget, not a number of free bits. **Second**, the B73 H summary reports a *decrease* of wrong-and-answered mass from 25.375% to 10.619% with increased refusal, not a general increase in conditional error. The separation results here are proved separately. **Third**, matching protected averages, matching actions on each reference input and preserving stored bytes are different constraints. Throughout, a byte condition means zero differing bytes of a specified frozen serialization; a boolean named `byte_equal` is not, by its name alone, a count of differences.

No result uses the open parts labelled T1.2b, T2.1b/T2.2c or T3.2b. In particular, improving on a construction does not settle the optimal constant for unrestricted trees. The numerical examples are finite mathematical experiments. No archive search, neural training, external deployment or equipment claim is part of the verification.

**Version drift during the run.** A later read-only SHA-256 check at approximately 06:36 UTC on 2026-12-29 returned `b246d11538b33fc015afe8e3c8bd4dc11106f644d0230550ada9eadeaff63530` for the live R304 acceptance matrix and `8910d0a746703e512b0f6942b0ec89badc796fc059690137836f6e958bf1a05b` for its live closure manuscript. The interrupt note, local digest, M01 and local U(1) README hashes still matched the table. The R304 work was being edited elsewhere. The table records the **initial** versions, not a claim of an immutable live checkout. No later tail, status change or uninspected result is imported into these proofs.
