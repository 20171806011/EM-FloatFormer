# Pointwise-Optimal Causal Erasure Recorders on Public Control Trees and the Complexity of Support Discovery

**《公开控制树上的逐点最优因果擦除记录器与支持集发现复杂度》**

*EM-FloatFormer LV5 Research Suite · Paper 02 of 05 · December 2026*  
*Base commit:* [`882c3a5f`](https://github.com/20171806011/EM-FloatFormer/blob/882c3a5f)  
*Canonical source tree:* [`synthesis/WHEN_MAY_A_RECORDER_FORGET.md`](../../research/lv5-open-dec17/synthesis/WHEN_MAY_A_RECORDER_FORGET.md), [`information/tree-unequal/`](../../research/lv5-open-dec17/information/tree-unequal/TREE_UNEQUAL.md), [`information/gf-compiler/`](../../research/lv5-open-dec17/information/gf-compiler/COMPILE_AND_REGISTERS.md), [`information/conditional-audit/`](../../research/lv5-open-dec17/information/conditional-audit/CONDITIONAL_AUDIT.md), [`information/succinct-support-complexity/`](../../research/lv5-open-dec17/information/succinct-support-complexity/SUCCINCT_SUPPORT_COMPLEXITY.md), [`resource-nonsubstitutability/`](../../research/lv5-open-dec17/resource-nonsubstitutability/RESOURCE_NON_SUBSTITUTABILITY.md), [`r230_cognitive_resource_contract/`](../../research/lv5-open-dec17/r230_cognitive_resource_contract/COGNITIVE_RESOURCE_CONTRACT.md)  
*Verification workflow:* [`lv5-dec18-lean-and-audit.yml`](https://github.com/20171806011/EM-FloatFormer/blob/research/dec18-lv5-r201-noisy-amortization-persistent/.github/workflows/lv5-dec18-lean-and-audit.yml) ([GitHub Actions](https://github.com/20171806011/EM-FloatFormer/actions/workflows/lv5-dec18-lean-and-audit.yml))

---

## Abstract

When may a finite-memory streaming recorder safely discard raw past inputs? We decompose this question into three sharply distinct mathematical layers: the **access contract** (what bounded late reads actually purchase), the **recoverability contract** (exact causal storage once the admissible release-and-erasure tree is publicly declared), and the **knowledge and complexity contract** (what it costs to discover, audit, or sustain that declaration).

First, on a four-address Gaussian-dithered residue task with identical read budget ($\le 3$ reads, target error $\le 1/160$ at $\sigma = 0.15$), we establish an exact finite three-way separation of deterministic archive widths: **7 bits** (stable world, adaptive read order) $<$ **9 bits** (stable world, fixed pre-read address list) $<$ **10 bits** (one chronological world switch, adaptive read order), and trace how $19$ explicitly charged pre-shared fair bits reduce the one-switch archive to $9$ bits without lowering total storage. Second, for streaming finite-field records over an arbitrary payload-independent public control tree whose feasible release dates and maximum erasure allowances narrow monotonically along disclosed branches, we derive a closed-form **residual-scan / interval-packing lower bound** valid against arbitrary nonlinear state—and construct a **single causal finite-field linear recorder** that attains this exact minimum **simultaneously at every node of the tree** via suffix-supported rows with immutable absolute starts, fine-prefix rank preservation, and nested Hall matchings, paired with a Schwartz–Zippel certified binary-extension-field compiler.

Third, we prove that discovering the declared support is computationally intractable in succinct representations: given a Boolean circuit mapping a finite hidden tape to a release date, deciding whether minimum width is at least $2$ is $\mathrm{NP}$-complete, and computing exact minimum width is $\mathrm{FP}^{\mathrm{NP}[\log]}$-complete. Moreover, conditional evidence can hide completely from all smaller read views via degree-$2$ Shamir-masked auxiliaries, while active context auditing saves a $\Theta(\log L)$ factor in fresh captures over uniform random auditing. Fourth, we prove two sharp non-substitutability theorems: (i) two auxiliary-observation matrices with **identical** single-sensor information ($I(\theta;z_j)=0$), **identical** global mutual information ($I(\theta;z)=d$), and **identical** target-only transcript laws separate adaptive hit capacity exponentially ($2^{A-2}$ vs. $A$), exact asymptotic archive rate $R(g) = \log_2[m2^n/(m+g(2^n-1))]$, and required live working memory ($\Omega(A)$ bits vs. $O(1)$); (ii) under an exact signed-polarity readout factorization, a $1$-bit terminal archive conceals an unbounded $\Theta(\log N/N)$ versus $\Theta(1/N)$ gap between $3$-state phase-aware writers and $2$-state (or reversible homogeneous phase-blind $3$-state) writers.

## 中文摘要

有限记忆流式记录器究竟何时能够安全遗忘原始历史输入？本文将这一问题拆解为三个严格区分的数学层次：**访问契约**（晚到补读究竟买到了什么）、**可恢复性契约**（公开控制树已知时的精确因果存储下界与构造）、以及**知识与计算复杂度契约**（发现、审计或维持该声明本身需要付出什么代价）。

首先，在相同读出预算（至多 3 次读出、$\sigma = 0.15$ 处误差 $\le 1/160$）的四地址高斯抖动同余任务上，建立了确定性档案宽度的精确三路分离：**7 比特**（稳态、自适应选址）$<$ **9 比特**（稳态、固定预设地址表）$<$ **10 比特**（允许一次时序切换、自适应选址），并阐明在消耗 19 比特显式计费的预共享公平随机比特时可将单次切换存档压至 9 比特而不降低总存储代价。其次，针对公开、输入无关控制树上的有限域流式记录器（随着控制分支公开，可行发布时刻与最大擦除容忍度单调收缩），证明了适用于任意非线性状态的**区间装填 / 残差扫描下界**，并构造出**单一因果有限域线性记录器**——通过保持绝对起始位置不变的后缀支撑行、精细前缀秩不变量与嵌套 Hall 匹配，在控制树的**每一个节点上同时逐点达到精确最优**，并配以基于 Schwartz–Zippel 校验的有限域编译器。

第三，证明了从简洁电路描述中发现该支持集本身具有计算难解性：给定从隐藏带计算发布时刻的布尔电路，判定最小带宽是否 $\ge 2$ 为 $\mathrm{NP}$-完全，求精确最小带宽为 $\mathrm{FP}^{\mathrm{NP}[\log]}$-完全；同时利用二次 Shamir 掩码构造表明条件证据可以对所有更少读数视角完全隐身，且主动上下文审计相对均匀随机审计可节省 $\Theta(\log L)$ 倍独立采样次数。第四，给出两组严格不可替代性定理：（i）两套具有**完全相同**单传感器互信息（均为 0）、**完全相同**全局互信息（均为 $d$）且**完全相同**纯目标轨迹律的辅助矩阵，其自适应命中容量呈指数分离（$2^{A-2}$ 对比 $A$），精确渐近归档率 $R(g)$ 与所需活跃工作记忆（$\Omega(A)$ 比特对比 $O(1)$）同步分离；（ii）在精确带符号极性读出因子分解下，相同的 1 比特终端存档宽度可隐藏三状态相位感知写入器（$\Theta(\log N / N)$）与二状态或可逆齐次无相位三状态写入器（$\Theta(1/N)$）之间的无界优势差。

---

## Contents

1. [Introduction and Unified Resource Ledger](#1-introduction-and-unified-resource-ledger)
2. [Access Contract: Equal Read Counts Do Not Buy Equal Evidence](#2-access-contract-equal-read-counts-do-not-buy-equal-evidence)
   - 2.1 [The Four-Address Gaussian-Dithered Residue Model](#21-the-four-address-gaussian-dithered-residue-model)
   - 2.2 [Achievability: Path Coupling, Mills' Inequality, and Explicit Constructions](#22-achievability-path-coupling-mills-inequality-and-explicit-constructions)
   - 2.3 [Converse: Raw-Interface Simulation and Pathwise Mixture Collapse](#23-converse-raw-interface-simulation-and-pathwise-mixture-collapse)
   - 2.4 [Full-Access Asymptotic Rates, Switching, and Fixed-List Locality](#24-full-access-asymptotic-rates-switching-and-fixed-list-locality)
3. [Pointwise-Optimal Causal Erasure Recorders on Public Control Trees](#3-pointwise-optimal-causal-erasure-recorders-on-public-control-trees)
   - 3.1 [Public Control-Tree Contract and Residual-Scan Formula](#31-public-control-tree-contract-and-residual-scan-formula)
   - 3.2 [Nonlinear Converse and Equivalence to Interval Packing](#32-nonlinear-converse-and-equivalence-to-interval-packing)
   - 3.3 [Simultaneous Causal Linear Attainment: Constructions I, II, and III](#33-simultaneous-causal-linear-attainment-constructions-i-ii-and-iii)
   - 3.4 [Control-Knowledge Separations Across Rounds R34–R43](#34-control-knowledge-separations-across-rounds-r34r43)
4. [Executable Certified GF Compiler and Register Accounting](#4-executable-certified-gf-compiler-and-register-accounting)
   - 4.1 [Polynomial-Time Offline Synthesis at Bounded Erasures](#41-polynomial-time-offline-synthesis-at-bounded-erasures)
   - 4.2 [Charged Runtime Memory and Register Separation](#42-charged-runtime-memory-and-register-separation)
5. [Complexity of Support Discovery and Shamir-Masked Auditing](#5-complexity-of-support-discovery-and-shamir-masked-auditing)
   - 5.1 [Computational Intractability of Succinct Support Discovery (R41)](#51-computational-intractability-of-succinct-support-discovery-r41)
   - 5.2 [Shamir-Masked Auxiliary Invisibility and Active Context Auditing](#52-shamir-masked-auxiliary-invisibility-and-active-context-auditing)
6. [Resource Non-Substitutability Under Identical Information](#6-resource-non-substitutability-under-identical-information)
   - 6.1 [Concentrated vs. Spread Observation Matrices](#61-concentrated-vs-spread-observation-matrices)
   - 6.2 [Complete Proofs of Hit Capacity, Archive Rate, and Working-Memory Barrier](#62-complete-proofs-of-hit-capacity-archive-rate-and-working-memory-barrier)
7. [Signed Readout Factorization, Writer Separation, and Physical Gate](#7-signed-readout-factorization-writer-separation-and-physical-gate)
   - 7.1 [Signed Readout Factorization and Wrong-Root Provenance Collapse](#71-signed-readout-factorization-and-wrong-root-provenance-collapse)
   - 7.2 [Complete Proofs of the Causal Writer Separations (R226–R229)](#72-complete-proofs-of-the-causal-writer-separations-r226r229)
   - 7.3 [Proved R215–R229 Boundary Map, Finite Witnesses, and Fail-Closed Physical Gate](#73-proved-r215r229-boundary-map-finite-witnesses-and-fail-closed-physical-gate)
8. [Verification Inventory and Concluding Summary](#8-verification-inventory-and-concluding-summary)
9. [References](#9-references)

---

## 1. Introduction and Unified Resource Ledger

A central design problem in streaming inference and finite-state memory systems is deciding *when* a causal recorder may irrevocably discard raw observations without sacrificing future recovery guarantees. Informal intuition often collapses this question into a single scalar quantity—such as Shannon mutual information, total erasure budget, or terminal archive bit width—as if all operational resources could be traded at fixed exchange rates. Across our sequence of synthetic mathematical models (Rounds R26–R47 and R215–R230), we establish the opposite: *an information bound, a computable causal code, and a warranted observation or provenance model are three fundamentally distinct deliverables*.

We organize these distinctions around four operational layers:

1. **The access contract (Section 2, R26–R31, `SIGMA15_SUPPLEMENT`).** Fixing the number of post-seal reads does not fix the required archive width. Whether the decoder may choose helper addresses adaptively after observing a paid reply, whether the world can switch chronologically, and whether shared randomness is charged separately produce sharp finite and asymptotic separations.
2. **The recoverability contract (Sections 3 and 4, R34–R47, `tree-unequal/`, `gf-compiler/`).** Once the admissible future release calendar and erasure allowances are declared via a payload-independent public control tree $\mathcal{T}$, a single finite-field linear recorder attains the exact information-theoretic minimum payload dimension *simultaneously at every node* of $\mathcal{T}$, compiled with certified Las Vegas arithmetic and strictly separated transient registers.
3. **The knowledge and complexity contract (Section 5, R41, `conditional-audit/`).** Executing a supplied safe calendar is polynomial-time in the explicit tree, whereas *discovering* the minimal safe support from a succinct circuit is $\mathrm{FP}^{\mathrm{NP}[\log]}$-complete. Likewise, high-order conditional leakage can remain completely invisible to all bounded-size marginal and pairwise audits while separating passive uniform auditing from active sequential auditing.
4. **The resource non-substitutability and provenance contract (Sections 6 and 7, `resource-nonsubstitutability/`, R215–R230).** Equal single-sensor mutual information, equal global mutual information, equal target-only transcript distributions, equal reference marginals, and equal $1$-bit terminal archive widths all fail to make two systems equivalent in adaptive hit capacity, live working memory, or signed late-query advantage. We pair these separations with a fail-closed physical qualification gate (`PHYSICAL_IQ_ELIGIBILITY.md`).

**Table 1: Master notation and non-collapsible resource ledger used throughout Paper 02.**

| Symbol / Layer | Scope | Exact Operational Meaning in Paper 02 |
|---|---|---|
| $B, W^*(v), \kappa$ | Persistent payload state | Hard bit width or $\mathbb{F}_q$-symbol count at committed node $v$; $\kappa = \lceil\log_2 q\rceil$ bits per $\mathbb{F}_{2^\kappa}$ symbol. |
| $r_i, g_i, u_i, w_i$ | Residual-scan ledger | Erasure cap at date $t_i$, deadline-group size, incoming/outgoing carry $u_i$, and retained row count $w_i$. |
| $C_0, \alpha(i), s \in C_0$ | Causal tree invariants | Root support, root last eligible release date $\alpha(i)$, and immutable row birth start $s$. |
| $A, d, a, m, V, g, S$ | Access/memory matrix | Paid read cap $A$, nullity $d=A-3$, selector dimension $a=dA$, mask $V$, hit capacity $g$, working states $S$. |
| $a, p, Z, Z', T, W$ | Signed readout contract | Delivery probability $a$, flip rate $p$, true/wrong polarity $Z,Z'$, source function $T$, writer output $W$. |
| $\mathrm{Adv}^*_{\mathrm{signed}}, \mathrm{Adv}^*_{\mathrm{unsigned}}$ | Bayes advantage | Optimal excess over $1/2$ in predicting $Y=TZ$ (signed) or $T$ (unsigned) from archive $M$ and query $j$. |
| Static vs. scratch | Compiler | Read-only coefficient/inverse tables ($AT\kappa$, $\sum |U|^2\kappa$) metered separately from live payload $\kappa B_h$ and transient $O(R)$ scratch. |

---

## 2. Access Contract: Equal Read Counts Do Not Buy Equal Evidence

Before studying causal storage along a branching control tree, we isolate the *access contract*: how the structure and timing of bounded late observations determine what must be stored before sealing.

### 2.1 The Four-Address Gaussian-Dithered Residue Model

Let $x = (x_1, x_2, x_3, x_4) \in \mathbb{Z}_5^4$ be a four-record payload known exactly at seal time. An unknown world path $w = (w_1, w_2, w_3, w_4) \in \{A, B\}^4$ specifies per-coordinate additive disturbance supports:

$$\mathrm{supp}(A) = \{0, 1\} \pmod 5, \qquad \mathrm{supp}(B) = \{0, 2\} \pmod 5.$$

Conditional on $w$, latent disturbances $\zeta_i$ are drawn independently and fairly from $\mathrm{supp}(w_i)$, producing ideal latent residues $Y_i = x_i + \zeta_i \pmod 5$. Each address $i \in \{1,2,3,4\}$ outputs a continuous two-dimensional observation

$$Z_i = \mu_{Y_i} + G_i \in \mathbb{R}^2, \qquad \mu_j = \bigl(\cos(2\pi j/5),\, \sin(2\pi j/5)\bigr), \qquad G_i \stackrel{\text{iid}}{\sim} \mathcal{N}(0, \sigma^2 I_2), \tag{1}$$

sampled once per address and latched across repeated queries (a reread returns the same $Z_i$). The encoder sees $x$ at seal time, has no advance knowledge of $w$, $\zeta$, $G$, or the queried coordinate $q \in \{1,2,3,4\}$, and produces a deterministic archive label $M(x) \in \{1,\dots,L_{\mathrm{lbl}}\}$ of width $B = \lceil \log_2 L_{\mathrm{lbl}} \rceil$ bits.

At late query time, $q \in \{1,2,3,4\}$ is revealed. The decoder is required to read address $q$ itself ($Z_q$) and may read at most $3$ distinct addresses in total, with access to the full continuous vectors $Z_i$ at visited addresses, but no world tag, auxiliary side channel, or co-resident raw payload. We compare three regimes:

- **Stable world, adaptive read order:** $w \in \{AAAA, BBBB\}$ is constant across the four addresses, and the decoder may choose subsequent helper addresses adaptively as a function of $(M(x), q)$ and previously observed continuous vectors.
- **Stable world, fixed address list:** $w \in \{AAAA, BBBB\}$, and the decoder chooses its address subset $N(M(x), q) \subseteq \{1,2,3,4\}$ ($q \in N$, $|N| \le 3$) as a deterministic function of $(M(x), q)$ *before* observing any continuous vector $Z_i$ (the final answer may still be randomized).
- **One chronological world switch, adaptive read order:** $w$ may change mode at most once chronologically ($|\{i \in \{1,2,3\}: w_i \neq w_{i+1}\}| \le 1$, giving $8$ legal schedules), while the decoder remains adaptive with budget $\le 3$ distinct reads including $q$.

Error is averaged over $(\zeta, G)$ and decoder coins, and evaluated worst-case over all fixed $(x, w, q)$.

**Theorem 2.1 (Four-Address Gaussian-Dithered Separation; R29–R31).** *At dither scale $\sigma = 0.15$ and a fixed worst-case per-query error tolerance of $\varepsilon = 1/160 = 0.00625$, the exact minimum deterministic binary archive widths in the four-address model are:*

$$B_{\mathrm{stable,adaptive}} = \mathbf{7} \;<\; B_{\mathrm{stable,fixed\text{-}list}} = \mathbf{9} \;<\; B_{\mathrm{one\text{-}switch,adaptive}} = \mathbf{10}.$$

*The discrete lower bounds of $125$, $313$, and $625$ labels give the stated bit widths. Constructions using $125$, $375$, and $625$ labels, respectively, match these widths at continuous error $\le 3\delta < 0.005558 < 1/160$.*

### 2.2 Achievability: Path Coupling, Mills' Inequality, and Explicit Constructions

To prove achievability in the continuous Gaussian sensor (1) without assuming that single-coordinate correctness implies correctness of an adaptive tree, we couple the actual continuous decoder to a discrete ideal zero-error tree along the actual visited path.

**Lemma 2.2 (Mills' Inequality and Nearest-Center Path Coupling).** *Let $\Phi$ denote the standard normal cumulative distribution function. For every $t > 0$,*

$$\Phi(-t) \le \frac{e^{-t^2/2}}{t\sqrt{2\pi}}. \tag{2}$$

*On the unit-pentagon constellation (1) with dither $\sigma > 0$, the nearest-center quantizer $\hat{Y}(Z_i) = \arg\min_{j \in \mathbb{Z}_5} \|Z_i - \mu_j\|_2$ has conditional error probability given $Y_i$ bounded by*

$$\delta(\sigma) \le 2\Phi\!\left(-\frac{\sin(\pi/5)}{\sigma}\right) + 2\Phi\!\left(-\frac{\sin(2\pi/5)}{\sigma}\right) \le 4\exp\!\left(-\frac{\sin^2(\pi/5)}{2\sigma^2}\right). \tag{3}$$

*Moreover, at $\sigma = 0.15$, the standardized half-separations satisfy $\sin(\pi/5)/0.15 > 3.918 > 3.91$ and $\sin(2\pi/5)/0.15 > 6.340 > 6.33$, giving $\delta(0.15) < 0.000098$ via (2), and along any ideal zero-error adaptive tree of depth at most $3$ the total error is at most $3\delta(0.15) < 0.000294 < 1/160$ (or $\le 0.0055571$ via the uniform exponential bound).*

*Proof.* For $t > 0$, bounding the tail integrand by $(u/t)e^{-u^2/2}$ for $u \ge t$ gives

$$\Phi(-t) = \frac{1}{\sqrt{2\pi}}\int_t^\infty e^{-u^2/2}\,du \le \frac{1}{t\sqrt{2\pi}}\int_t^\infty u e^{-u^2/2}\,du = \frac{e^{-t^2/2}}{t\sqrt{2\pi}}.$$

Relative to any true center $\mu_{Y_i}$, two neighboring pentagon centers lie at Euclidean distance $2\sin(\pi/5)$ and the two opposite centers lie at distance $2\sin(2\pi/5)$. The event that competitor $\mu_j$ is closer than $\mu_{Y_i}$ is the half-space event $\langle G_i, \mu_j - \mu_{Y_i}\rangle > \frac{1}{2}\|\mu_j - \mu_{Y_i}\|_2^2$, which has standardized normal threshold $\|\mu_j - \mu_{Y_i}\|_2 / (2\sigma)$. Summing over the four competitors yields (3); plugging $\sigma = 0.15$ into (2) gives $2\Phi(-3.91) + 2\Phi(-6.33) < 0.000098$ (and $4e^{-\sin^2(\pi/5)/(2\cdot 0.15^2)} \approx 0.00185236$, thrice $0.00555708$).

Now fix $x, w, q$, and condition on the complete latent residue vector $Y = (Y_1,\dots,Y_4)$. Let the continuous decoder run the discrete zero-error tree $\mathcal{T}_{\mathrm{disc}}(M(x), q)$ by substituting $\hat{Y}(Z_i)$ at each visited address $i$. Because $\mathcal{T}_{\mathrm{disc}}$ is deterministic given $(M(x),q)$ and prior discrete replies, the visited addresses of the continuous execution coincide identically with the ideal discrete path $(i_1, i_2, i_3)$ until the first index $r$ at which $\hat{Y}(Z_{i_r}) \neq Y_{i_r}$. Conditional on $Y$, the ideal visited sequence $(i_1,i_2,i_3)$ is fixed independently of $G$, and the vectors $G_{i_1}, G_{i_2}, G_{i_3}$ are independent $\mathcal{N}(0,\sigma^2 I_2)$. By the union bound over at most $3$ visited addresses along that ideal path,

$$\mathbb{P}\bigl(\exists r \le 3 : \hat{Y}(Z_{i_r}) \neq Y_{i_r} \mid Y\bigr) \le 3\delta(\sigma).$$

On the complementary event, all quantized replies match $Y$, so the zero-error discrete tree outputs $x_q$ exactly. Averaging over $Y$ preserves the bound $3\delta(\sigma)$. $\square$

We now instantiate the three discrete zero-error constructions required for Theorem 2.1:

1. **7-bit stable adaptive upper ($125$ labels):** For this construction and its decision tree, index coordinates from $0$ to $3$ and set $h(x) = x_2 - x_1 \pmod 5$. The five words $\mathcal{W}_5 = \{0000,\, 0123,\, 1302,\, 2434,\, 3142\} \subset \mathbb{Z}_5^4$ take the five distinct values $h(w) = 0, 1, 2, 4, 3 \pmod 5$, hence form a transversal of $\ker(h)$. Every $x \in \mathbb{Z}_5^4$ decomposes uniquely as $x = a + w$ with $a \in \ker(h)$ ($|\ker(h)| = 125 \le 2^7$) and $w \in \mathcal{W}_5$. The archive stores $a$. At query $q$, the decoder subtracts $a_i$ from every quantized residue $\hat{Y}(Z_i)$ it observes and adds $a_q$ to its final output; since $Y_i - a_i = w_i + \zeta_i \pmod 5$, this reduces decoding to the $5$-word class $\mathcal{W}_5$. Table 2 displays the verified target-first policy (depth $\le 3$): the first read is always $q$, and after observing $y_q - a_q \in \mathbb{Z}_5$, the second read address is read directly from the table, followed by at most one third address determined by the pair of seen residues. Exhaustive literal verification over all $625 \times 2 \times 16 \times 4 = 80{,}000$ discrete histories confirms zero errors ($37{,}500$ two-read paths and $42{,}500$ three-read paths).
2. **9-bit stable fixed-list upper ($375$ labels):** Partition $\mathbb{Z}_5^3$ into the $25$ cosets of $\mathrm{span}\{(1,2,3)\}$. Along each five-element coset line indexed by $t \in \mathbb{Z}_5$, partition $\{0,1,2,3,4\}$ into the three classes $\{0,1\}$, $\{2,3\}$, and $\{4\}$; within any two-word class the difference is $\pm(1,2,3) \pmod 5$, which contains both $2$ and $3$ and an element of $\{1,4\}$, so every two words in the same class are distinguishable on coordinates $\{1,2,3\}$ under both $A$ and $B$ and even across $A$ vs. $B$. Store this $75$-label class for $(x_1, x_2, x_3)$ together with $x_4 \in \mathbb{Z}_5$ explicitly ($75 \times 5 = 375 \le 2^9$ labels). For $q \in \{1,2,3\}$ the fixed read list is $\{1,2,3\}$; for $q=4$ the decoder reads $Z_4$ as mandated and answers $x_4$ directly from the archive.
3. **10-bit one-switch adaptive upper ($625$ labels):** Store $x \in \mathbb{Z}_5^4$ verbatim ($625 \le 2^{10}$ labels). Read $Z_q$ as required, ignore its value and return the stored $x_q$ with zero error.

**Table 2: Target-first adaptive decision rule on $\mathcal{W}_5 = \{0000, 0123, 1302, 2434, 3142\}$ (zero-indexed, R29 / `ADAPTIVE_TARGET.md`).**

| Query $q$ | Second address ($y_q-a_q = 0$) | $1$ | $2$ | $3$ | $4$ | Third-read rule and verification |
|---:|---:|---:|---:|---:|---:|---|
| $0$ | $2$ | $1$ | $1$ | $1$ | $1$ | Leaf if singleton; else read remaining distinguishing coordinate ($\le 3$ reads). |
| $1$ | $0$ | $3$ | $0$ | $0$ | $0$ | Target $q=1$ read first; conditional second read eliminates mixed $A/B$ ambiguity. |
| $2$ | $0$ | $0$ | $1$ | $0$ | $0$ | Symmetric reduction on $\mathcal{W}_5$ residues. |
| $3$ | $1$ | $0$ | $0$ | $0$ | $2$ | Verified across all $80{,}000$ histories ($37{,}500$ of depth $2$, $42{,}500$ of depth $3$). |

### 2.3 Converse: Raw-Interface Simulation and Pathwise Mixture Collapse

Proving a lower bound against an arbitrary raw continuous decoder requires simulating the complete continuous interface from a discrete residue oracle, so that no extra analog cue inside $Z_i$ can be bypassed in the converse.

*Proof of the lower bounds in Theorem 2.1.* Given any discrete residue oracle returning $Y_i$ on the first visit to address $i$, a decoder can simulate the full raw interface (1) identically by sampling an independent $G_i \sim \mathcal{N}(0, \sigma^2 I_2)$ upon the first visit to $i$, caching $Z_i = \mu_{Y_i} + G_i$, and replaying $Z_i$ on repeats. Conditional on any prior transcript, the next raw response law is exact, and the simulator's randomness is independent of $x, w$.

1. **Stable adaptive lower ($7$ bits, $>64$ labels; exact discrete cap $125$):** By exhaustive graph verification in R26/R29, even with unrestricted $4$-coordinate discrete access in a stable world, the maximum safe color size in $\mathbb{Z}_5^4$ is $5$. Any archive with $< 125$ labels (in particular any $6$-bit archive of $\le 64$ labels) places two distinct words $x \neq x'$ in the same label class that fail to separate under some $(w, w', q)$ with $x_q \neq x'_q$ and share a full $4$-coordinate latent residue vector $y \in \mathbb{Z}_5^4$. Under both $(x, w)$ and $(x', w')$, the event $\{Y = y\}$ occurs with probability at least $2^{-4} = 1/16$. Conditional on $\{Y=y\}$, the joint distribution of the entire Gaussian tape $(Z_1,\dots,Z_4)$ is identical for $(x,w)$ and $(x',w')$, so the sum of error probabilities on $(x,w,q)$ and $(x',w',q)$ is at least $1/16$; hence the worst-case error is at least $1/32 > 1/160$. Thus $B_{\mathrm{stable,adaptive}} \ge 7$.
2. **Stable fixed-list lower ($9$ bits, $\le 256 < 313$ labels):** By the fixed-list three-read capacity bound (Proposition 2.6 below), any stable fixed-list safe class in $\mathbb{Z}_5^4$ has cardinality at most $2$, forcing $\ge \lceil 625/2\rceil = 313$ labels (hence $>8$ bits) for zero error. With $< 313$ labels, even when the fixed $3$-address list $N(M,q)$ depends on $(M,q)$, some label class contains two words $x, x'$ requiring different answers at some $q$ that share a legal $3$-coordinate restricted latent ticket $y_{N(M,q)}$ under a pair of stable worlds $(w,w')$. Since $|N(M,q)| \le 3$, that ticket occurs with probability at least $2^{-3} = 1/8$ on each side, and conditional on it the raw continuous observations on $N(M,q)$ are identically distributed. Hence the worst-case error is at least $1/16 > 1/160$, forcing $B_{\mathrm{stable,fixed\text{-}list}} \ge 9$.
3. **One-switch adaptive lower ($10$ bits, $\le 512 < 625$ labels):** With $< 625$ labels, two distinct words $x \neq x'$ share the same archive label. If all nonzero coordinate differences $x'_i - x_i$ lie in $\{\pm 1\}$, both words collide under constant world $w = AAAA$ at any differing coordinate $q$ with common ticket probability $\ge 2^{-3}$, giving worst error $\ge 1/16$. Otherwise, pick $q$ with $x'_q - x_q \equiv \pm 2 \pmod 5$ and re-index if needed so $x'_q - x_q \equiv +2 \pmod 5$. Fix the first history in constant world $w^{(1)} = BBBB$. At every potential helper coordinate $i \neq q$:
   - if $x'_i - x_i \in \{0, \pm 2\}$, choose a common ticket achievable under $(w^{(1)}_i, w^{(2)}_i) = (B, B)$;
   - if $x'_i - x_i \in \{\pm 1\}$, choose a common ticket achievable under $(w^{(1)}_i, w^{(2)}_i) = (B, A)$.
   At target $q$, choose the common ticket $y_q = x_q + 2 = x'_q \pmod 5$, which is supported under $w^{(1)}_q = B$ (noise $2$) and under *either* $w^{(2)}_q \in \{A, B\}$ (noise $0$). Pre-sample one Gaussian tape $G$ and decoder coin independently of both histories, and simulate the decoder on the prescribed common tickets along its adaptive branch. At most two distinct helper addresses are visited, forcing at most two second-history modes; inserting $q$ between or beside them without increasing mode transitions yields a $\le 1$-switch chronological schedule $w^{(2)}$ supporting the entire visited branch (along with every prefix of the simulated run). Instead of letting $w^{(2)}$ adapt to $G$, compare the fixed history $(x, BBBB)$ against the uniform mixture over all $M = 8$ chronological $\le 1$-switch schedules on $x'$. For every Gaussian tape $G$, at least one of the $M$ schedules supports the simulated branch with conditional latent probability $\ge 2^{-3}$, so the mixture assigns that branch probability $\ge 2^{-3}/M$. Because the decoder cannot distinguish the two histories on that branch, the sum of error on $(x, BBBB)$ and average error over the $M$ schedules on $x'$ is at least $2^{-3}/M$, forcing some fixed $(x', w^{(2)}, q)$ to incur error $\ge 1/(16M) = 1/128 = 0.0078125 > 1/160$. Hence $B_{\mathrm{one\text{-}switch,adaptive}} \ge 10$. $\square$

**Remark 2.3 (Private randomized early encoding and pre-shared randomness).** If the early encoder uses private randomness to choose among $M_{\mathrm{lbl}}$ labels, assign each $x$ its most probable label $M^*(x)$, which carries probability $\ge 1/M_{\mathrm{lbl}}$. Applying the deterministic collision converses to $M^*$ multiplies each error lower bound by $1/M_{\mathrm{lbl}}$. At $\sigma = 0.11$ and target error $\varepsilon = 10^{-5}$, $3\delta(0.11) \le 7.568 \times 10^{-6} < 10^{-5}$, whereas $1/(32\cdot 124)$, $1/(16\cdot 312)$, and $1/(128\cdot 624) \approx 1.252 \times 10^{-5}$ all strictly exceed $10^{-5}$, preserving the $7 < 9 < 10$ bit separation for private-coin encoders. By contrast, `SIGMA15_SUPPLEMENT.md` shows that charging $19$ explicitly pre-shared fair bits (reduced modulo $20{,}000$ across a $32$-slot policy palette of $512$ archive labels) achieves $9$ archive bits in the one-switch setting at $\sigma = 0.15$: the uniform latent ticket error is $16/512$ weighted by $113/625$, giving $0.00565 \cdot (540{,}000/524{,}288) + 0.000294 < 0.006114 < 1/160$, without reducing total bits if the shared seed is stored alongside the archive.

### 2.4 Full-Access Asymptotic Rates, Switching, and Fixed-List Locality

To situate Theorem 2.1 in the asymptotic regime ($n \to \infty$), we summarize the exact zero-error rates proved across Rounds R26–R30 (`WORLD_STABILITY.md`, `RETRIEVAL_LOCALITY.md`, `ADAPTIVE_TARGET.md`, `DRIFT_WITH_LOCAL_READS.md`), together with the rolling-erasure Fano bounds from R36.

**Proposition 2.4 (Full-Access Compound Capacity and $o(n)$-Switch Extension; R26–R27).** *Let $x \in \mathbb{Z}_5^n$ be sealed before late reading under supports $A=\{0,1\}$ and $B=\{0,2\}$. With full $n$-coordinate late access:*

1. *Under a single unknown constant world (or $s = o(n)$ chronological switches), the exact untagged zero-error asymptotic seal rate is $\log_2(5/2) \approx 1.321928$ bits/record, and the trusted-tag rate is $(\log_2 5)/2 \approx 1.160964$ bits/record. Under arbitrary switches, both collapse to $\log_2 5 \approx 2.321928$ bits/record.*
2. *For a constant world, the untagged rate follows from the directed family-capacity theorem of Gargano–Körner–Vaccaro (1994) in Nayak–Rose's compound-channel form (2004) applied to the four coordinate distinguishability digraphs (two symmetrically directed pentagons of Lovász capacity (1979) $\frac{1}{2}\log_2 5$ and two cyclic step-$2$ pentagons of capacity $1$ bit via rank bound $f(d)=1-\zeta^{d-2}$ over a primitive $5$th root $\zeta$), together with greedy translation covering ($\chi_n \le \lceil (5^n/\alpha_n)(1+n\ln 5)\rceil$).*
3. *For $s = o(n)$ switches without world tags, partitioning into $L = \lceil n/m\rceil$ blocks of length $m$, storing the optimal fixed-world color index inside $\mathbb{F}_{5^m}$ per block, and adding an outer linear checksum over $\mathbb{F}_{5^m}$ of $r = \lceil \log_{5^m}\!\sum_{j\le 2s}\binom{L}{j}(5^m-1)^j\rceil + 1 = o(n)$ parity rows rejects all nonzero differences supported on $\le 2s$ blocks without identifying switch locations.*
4. *For a fixed positive switch fraction $\rho > 0$, the untagged asymptotic rate increases by at least $\rho$ bits/record over $\log_2(5/2)$ (proved via a prefix-suffix construction yielding $313$ labels instead of naive $315$, and an explicit $2.069266$ bits/record upper bound at $\rho = 1/32$) and saturates at $\log_2 5$ for $\rho \ge 1/2$.*

**Proposition 2.5 (Positive-Error Fano Bounds for Rolling Erasures; R36).** *In the R36 rolling-erasure contract over $\mathbb{F}_Q$ ($Q \ge L$) with known active deadlines $v \ge t$ and designated sizes $m_v = \min(r, n_v(t))$ summing to $K(t)$:*

1. *Under a uniform conditional whole-window error tolerance $\varepsilon \le \min_{v:m_v>0}(1 - Q^{-m_v})$ (with the erasure pattern committed before independent decoder coins), the binary state capacity $B$ at tick $t$ satisfies*
   $$B \;\ge\; K(t)\log_2 Q - \sum_{v: m_v > 0} \bigl[h_2(\varepsilon) + \varepsilon\log_2(Q^{m_v}-1)\bigr],$$
   *and no deterministic-state encoder can achieve uniform $\varepsilon < 1/2$.*
2. *Under independent per-coordinate erasures of probability $p > 0$ in the every-tick mid-horizon regime (whole-window failure $\le \delta$ with $\delta/p \le 1 - 1/Q$), conditioning on the oldest window coordinate being erased and simulating remaining erasure flags by a genie forces $B \ge L\bigl[\log_2 Q - h_2(\delta/p) - (\delta/p)\log_2(Q-1)\bigr]$.*

**Proposition 2.6 (Fixed-List Locality vs. Adaptive Access and Switching Collapse; R28–R30).** *In the untagged stable $\mathbb{Z}_5^n$ model:*

1. *(Fixed-list frontier, R28.) With at most $2$ pre-installed reads per target (including $q$), every safe class has size $1$, forcing $\log_2 5$ bits/record ($5^n$ labels at every $n$). With at most $3$ pre-installed reads per target (even with arbitrarily overlapping query lists $N(q)$), every safe class $C$ satisfies $|C| \le 2^{\lfloor n/3\rfloor}$: in any fiber of $a$ live coordinates, every live vertex has outdegree $2$ in the dependency digraph and alphabet size $\le 2$ (since three pairwise safe differences in $\mathbb{Z}_5^3$ permuting $(2,3,a)$, $a\in\{1,4\}$, cannot exist), so some live vertex $v$ has $\ge 2$ live predecessors and branching on $v$ fixes $\ge 3$ coordinates per step. Disjoint triples $\{000, 123\}$ attain exact asymptotic rate $\log_2 5 - 1/3 \approx 1.988595$ bits/record. By contrast, equally metered cyclic windows $(q, q+1, q+2)$ save at most $O(1)$ bits (and $0$ bits when $3 \nmid n$).*
2. *(Adaptive 3-read separation, R29.) Applying the $7$-bit transversal $\mathcal{W}_5$ on disjoint $4$-record blocks attains asymptotic rate $\frac{3}{4}\log_2 5 \approx 1.741446 < \log_2 5 - 1/3$ using only $3$ adaptive target-first reads.*
3. *(Switching collapse and helper-only control, R30.) With at most $k \ge 2$ adaptive reads including mandatory target $q$, allowing $s \ge k - 2$ chronological switches forces full archival ($5^n$ labels) at every $n$. Dropping the mandatory-target constraint restores savings at $s=1, k=3$: the pair $\{000000, 212312\}$ is separated by reading coordinates $5$ then $2$ and choosing the third coordinate $\{3,6,1,4\}$ for shared replies $\{(1,1),(1,2),(2,1),(2,2)\}$, yielding asymptotic rate $\le \log_2 5 - 1/6$.*

---

## 3. Pointwise-Optimal Causal Erasure Recorders on Public Control Trees

We now turn to the second layer: once an explicit, payload-independent control tree $\mathcal{T}$ specifies all feasible future release dates and erasure budgets, how much persistent state must a causal recorder store, and can a *single* causal encoder match that lower bound at *every* node simultaneously?

### 3.1 Public Control-Tree Contract and Residual-Scan Formula

Let $x_1, x_2, \dots \in \mathbb{F}_q$ arrive one symbol per discrete tick. At a single *first eligible release* date $t$, the decoder must reconstruct the latest $L$ symbols $(x_{\max(1,t-L+1)}, \dots, x_t)$ exactly from the recorder's live persistent state at $t$, the trusted non-erased symbols inside that window, and at most $r_t \in \{0,\dots,L\}$ adversarial erasures (whose locations and values arrive only at release). Raw symbols older than the current tick are permanently discarded unless encoded in the persistent state.

The admissible future is governed by a finite, public, payload-independent control tree $\mathcal{T}$. Nodes of $\mathcal{T}$ sit between elementary operations (arrival/commit, public metadata disclosure, or eligible recovery), so same-tick ordering between commitment and disclosure is explicitly represented in $\mathcal{T}$. At any node $v \in \mathcal{T}$:

- $C(v)$ is the set of ticks of still-feasible future first releases conditional on all public disclosures up to $v$, ordered $t_1 < t_2 < \dots < t_m$ (with $t_1 \ge \mathrm{tick}(v)$).
- For each $t_i \in C(v)$, $r_i = r_{t_i}(v)$ is the maximum erasure allowance among supported continuations from $v$ that first release at $t_i$.
- Every descendant $v'$ of $v$ satisfies $C(v') \subseteq C(v)$ (no unannounced release dates appear) and $r_a(v') \le r_a(v)$ for every surviving $a \in C(v')$.

For each already-arrived live record at tick $j \le \mathrm{tick}(v)$, its *effective deadline* at $v$ is $\max\{a \in C(v) : j \le a \le j + L - 1\}$ if nonempty (otherwise the record is irrelevant to all future releases from $v$ and dropped). Partition the arrived live records into groups $G_1, \dots, G_m$ by their effective deadline $t_1, \dots, t_m$, with sizes $g_i = |G_i| \ge 0$ (retaining even empty groups $g_i = 0$ because their $r_i$ still constrains later groups).

Define the *residual scan* from oldest group $i=1$ to $m$ with initial carry $u_0 = 0$:

$$c_i = \max(r_i, u_{i-1}), \qquad w_i = \min(g_i, c_i), \qquad u_i = (c_i - g_i)_+ = c_i - w_i, \qquad W^*(v) = \sum_{i=1}^{m} w_i. \tag{4}$$

**Theorem 3.1 (Pointwise-Optimal Causal Erasure Recorder; R44–R46, `TREE_UNEQUAL.md`).** *Let $\mathcal{T}$ be any finite payload-independent public control tree over $\mathbb{F}_q$.*

1. *(Nonlinear converse.) Over **every** finite field $\mathbb{F}_q$ and against arbitrary nonlinear encoders, decoders, and independent private coins, any valid causal recorder must maintain at least $q^{W^*(v)}$ distinguishable persistent states at every node $v \in \mathcal{T}$ (at least $W^*(v)$ field symbols).*
2. *(Simultaneous causal linear attainment.) For any sufficiently large finite field $\mathbb{F}_q$ (specifically $q > LN(2^L+1)$ over $N$ elementary nodes), there exists a **single causal linear recorder** whose live payload dimension equals $W^*(v)$ **simultaneously at every node $v \in \mathcal{T}$**, without ever rereading expired symbols or recomputing deleted terms.*

### 3.2 Nonlinear Converse and Equivalence to Interval Packing

**Lemma 3.2 (Disjoint Interval Packing Equivalence; R44–R45).** *At any node $v$ with ordered active deadlines $t_1 < \dots < t_m$, group sizes $g_1,\dots,g_m$, and erasure caps $r_1,\dots,r_m$, define the interval-packing dynamic program $d_0 = 0$ and, for $h = 1, \dots, m$,*

$$d_h = \max\!\left(d_{h-1},\; \max_{1 \le j \le h}\left[d_{j-1} + \min\!\left(r_j,\, \sum_{i=j}^{h} g_i\right)\right]\right). \tag{5}$$

*Then $d_h$ equals the maximum weight $\sum_{\ell=1}^p \min(r_{j_\ell}, \sum_{i=j_\ell}^{h_\ell} g_i)$ over all pairwise disjoint index intervals $[j_1,h_1],\dots,[j_p,h_p] \subseteq \{1,\dots,h\}$, and $d_h - d_{h-1} = w_h$ for every $h = 1,\dots,m$; in particular, $d_m = W^*(v)$.*

*Proof.* That $d_h$ is the maximum disjoint interval packing within $\{1,\dots,h\}$ is immediate: an optimal packing either leaves $h$ uncovered (value $d_{h-1}$) or uses a final interval $[j,h]$ preceded by an optimal packing on $\{1,\dots,j-1\}$ (value $d_{j-1} + \min(r_j, \sum_{i=j}^h g_i)$).

To show $w_h = d_h - d_{h-1}$ by induction on $h$, observe first from (4) that $u_h = \max_{1 \le j \le h}(r_j - \sum_{i=j}^h g_i)_+$, because for any $j < h$, $r_j - \sum_{i=j}^h g_i = (r_j - \sum_{i=j}^{h-1} g_i) - g_h$, and $u_h = (\max(r_h, u_{h-1}) - g_h)_+$. Suppose inductively that $\sum_{k=1}^{h-1} w_k = d_{h-1}$ and for every $1 \le j \le h-1$ let $A_j = \sum_{k=j}^{h-1} w_k$ and $G_j = \sum_{k=j}^{h-1} g_k$. By the induction hypothesis on prefix $h-1$, $A_j \ge \min(r_j, G_j)$ and $w_k \le g_k$ gives $A_j \le G_j$. Whenever $r_j - A_j > 0$, we must have $A_j = G_j$ (otherwise $A_j < G_j$ would imply $A_j \ge r_j$, a contradiction), so the residual deficit at $j$ entering step $h$ is $(r_j - G_j)_+$. Taking the maximum over $1 \le j \le h-1$ yields precisely $u_{h-1}$. Combining with $j=h$ (where $A_h = G_h = 0$) gives $c_h = \max(r_h, u_{h-1})$, and the minimum nonnegative addition at $h$ satisfying every interval $[j,h]$ is $\min(g_h, c_h) = w_h$. Thus $d_h - d_{h-1} = w_h$, and summing gives $d_m = \sum_{i=1}^m w_i = W^*(v)$. $\square$

*Proof of Theorem 3.1(1) (Nonlinear Converse).* Fix node $v \in \mathcal{T}$ and a maximizing disjoint interval packing $[j_1, h_1], \dots, [j_p, h_p]$ attaining $d_m = W^*(v)$ in Lemma 3.2 with $h_1 < j_2 \le h_2 < \dots < j_p \le h_p$. For each $\ell \in \{1,\dots,p\}$, designate a subset $S_\ell \subseteq \bigcup_{i=j_\ell}^{h_\ell} G_i$ of cardinality $|S_\ell| = \min(r_{j_\ell}, \sum_{i=j_\ell}^{h_\ell} g_i)$. Hold all arrived records outside $\bigcup_{\ell=1}^p S_\ell$ fixed at zero, and fix all future arrivals after $\mathrm{tick}(v)$ to deterministic constants. Let the $W^*(v)$ coordinates in $\bigcup_{\ell=1}^p S_\ell$ vary freely over $\mathbb{F}_q^{W^*(v)}$.

We reconstruct all $W^*(v)$ designated coordinates from a single persistent state $M_v$ by running *counterfactual* first-release continuations in *descending* interval order $\ell = p, p-1, \dots, 1$:

- At step $\ell$, select one feasible continuation from $v$ along $\mathcal{T}$ that first releases at $t_{j_\ell}$ with erasure allowance $r_{j_\ell}$, and feed the fixed future constants starting from $M_v$.
- Erase precisely $S_\ell$ at release $t_{j_\ell}$. By definition, $|S_\ell| \le r_{j_\ell}$, and every record in $S_\ell$ belongs to a group $G_i$ with $i \ge j_\ell$, so its effective deadline at $v$ is $t_i \ge t_{j_\ell}$, guaranteeing that all of $S_\ell$ lies inside the latest-$L$ window at $t_{j_\ell}$.
- Any designated symbol in an earlier interval $S_{\ell'}$ ($\ell' < \ell$) belongs to a group with $i \le h_{\ell'} < j_\ell$, so its last eligible date is $< t_{j_\ell}$: it has already expired prior to $t_{j_\ell}$ and cannot enter the release window.
- Any designated symbol in a later interval $S_{\ell'}$ ($\ell' > \ell$) that remains in the window at $t_{j_\ell}$ was already uniquely recovered in the previous steps of this descending induction; all other coordinates in the window are fixed constants.

Hence zero-error correctness along these $p$ counterfactual continuations uniquely determines $S_p, S_{p-1}, \dots, S_1$ from $M_v$ alone. (On any real trajectory, at most one release occurs; the converse compares distinct feasible continuations branching from the common public node $v$.) Because an arbitrary private coin tape can be fixed inside the probability-one intersection over the finitely many test inputs and continuations, no nonlinear encoder or private RNG can store fewer than $q^{W^*(v)}$ states at $v$. $\square$

### 3.3 Simultaneous Causal Linear Attainment: Constructions I, II, and III

Merely constructing an optimal MDS matrix independently at each node $v$ violates causality, because shrinking branches merge groups and forbid rereading expired symbols. We now present the full three-stage construction from `TREE_UNEQUAL.md` (R46).

**Construction I (Root supports, immutable starts, and the fine-prefix invariant).** Fix the root support $C_0 = C(v_{\mathrm{root}})$ once before any input arrives. A record arriving at tick $i$ has *root deadline*

$$\alpha(i) = \max\{a \in C_0 : i \le a \le i + L - 1\},$$

or undefined if empty (such records are immediately discarded). Because $[i, i+L-1]$ shifts monotonically, $\alpha(i)$ is nondecreasing on records with defined deadlines. At any descendant node $v \in \mathcal{T}$ with current support $C = C(v) \subseteq C_0$ (all elements of $C$ are $\ge \mathrm{tick}(v)$), the effective deadline of any arrived record $i$ with defined $\alpha(i)$ is the predecessor

$$\mathrm{pred}_C(\alpha(i)) = \max\{b \in C : b \le \alpha(i)\}$$

(or undefined/dropped if no $b \in C$ satisfies $b \le \alpha(i)$). Every such $b$ satisfies $i \le \mathrm{tick}(v) \le b \le \alpha(i) \le i + L - 1$, so $b$ is indeed an eligible window containing $i$. Ordering columns inside effective group $b$ by their root deadline $\alpha(i)$ defines a *fine order* refining the group partition.

Assign each linear parity row born at the recorder an immutable birth ID and an immutable *absolute start index* $s \in C_0$. A row with start $s$ carries independent formal coefficients $\gamma_{\mathrm{row}, i}$ strictly on arrived columns $i$ with $\alpha(i) \ge s$ (suffix support), and $0$ on all columns with $\alpha(i) < s$. At node $v$ with support $C$, the row belongs to effective group $b = \mathrm{pred}_C(s)$ (or is dropped if no such $b \in C$ exists). We enforce at every node $v$:

1. *Exact group cardinality:* the recorder retains exactly $w_b$ rows in each active group $b \in C$, computed over all currently arrived columns in $G_{\ge b}$.
2. *Fine-prefix rank invariant:* for every active group $b \in C$ and every fine prefix of group $b$ consisting of columns with $\alpha(i) \le z$ (say $g_{\mathrm{prefix}}$ arrived columns in that fine prefix of $G_b$),
   $$\#\{\text{retained group-}b\text{ rows with immutable start } s \le z\} \;\ge\; \min(c_b,\; g_{\mathrm{prefix}}). \tag{6}$$

The invariant (6) tracks not only how many rows a merged group retains, but how far back into expired root deadlines its surviving rows see.

**Construction II (Support and budget shrinkage, including mergers).** Suppose a public metadata disclosure or tick expiration shrinks $C$ to $C' \subseteq C$ and reduces allowances $r_a$ to $r'_a \le r_a$ without payload access. Because $\mathrm{pred}_{C'}(\mathrm{pred}_C(x)) = \mathrm{pred}_{C'}(x)$ for every $x \in C_0$ (as $C' \subseteq C$), every arrived record and every retained row migrates by the same predecessor map: any old group or row whose predecessor in $C'$ does not exist has $\alpha(i), s < \min C'$, hence will have expired before every remaining date in $C'$ and can be dropped outright without subtracting anything from surviving rows.

Each surviving group $b \in C'$ merges a contiguous block of old groups $\mathcal{B}_b = \{a \in C : b \le a < b_{\mathrm{next}}\}$ (including any old empty groups in $\mathcal{B}_b$), where $b_{\mathrm{next}}$ is the successor of $b$ in $C'$ (or $+\infty$). Its merged group size is $G'_b = \sum_{a \in \mathcal{B}_b} g_a$.

**Lemma 3.3 (Merger Carry Monotonicity and Fine-Prefix Clipping).** *Under the residual scan (4) from earliest $b \in C'$ upward:*

1. *The new scan values satisfy $c'_b \le c_b^{\mathrm{old}}$ at the start $b$ of every block $\mathcal{B}_b$, and the outgoing carry $u'_b \le u_{\mathrm{last}(\mathcal{B}_b)}^{\mathrm{old}}$.*
2. *Retaining the $w'_b = \min(c'_b, G'_b)$ rows of $\bigcup_{a \in \mathcal{B}_b} \mathrm{rows}(a)$ with the **earliest** absolute starts $s \in C_0$ (breaking ties deterministically) preserves the fine-prefix invariant (6) at $C'$ with zero recomputation.*

*Proof.* (1) Proceed by induction over surviving $b \in C'$ in increasing order. At the earliest surviving $b$, incoming carry $u'_{\mathrm{prev}} = 0 \le u^{\mathrm{old}}_{\mathrm{prev}}$. If inductively $u'_{\mathrm{prev}} \le u^{\mathrm{old}}_{\mathrm{prev}}$, then since $r'_b \le r_b^{\mathrm{old}}$, we have $c'_b = \max(r'_b, u'_{\mathrm{prev}}) \le \max(r_b^{\mathrm{old}}, u^{\mathrm{old}}_{\mathrm{prev}}) = c_b^{\mathrm{old}}$. Along the old block $\mathcal{B}_b$ of total size $G'_b$, each intermediate step subtracts at most its group size and can only increase carry via intermediate $r_a$, so the old outgoing carry at the end of $\mathcal{B}_b$ is at least $(c_b^{\mathrm{old}} - G'_b)_+ \ge (c'_b - G'_b)_+ = u'_b$, advancing the induction.

(2) Fix a fine prefix inside the merged group $b$, ending inside some old source group $k \in \mathcal{B}_b$ at root deadline $z$, with $g_{\mathrm{partial}}$ columns inside group $k$ up to $z$ and total prefix columns $G_{\mathrm{prefix}} = (\sum_{a \in \mathcal{B}_b,\, a < k} g_a) + g_{\mathrm{partial}}$. Let $A = \sum_{a \in \mathcal{B}_b,\, a < k} w_a$ be the number of old rows retained in earlier source groups of $\mathcal{B}_b$, and let $c_0 = c_b^{\mathrm{old}}$.

- *Case $A \ge c_0$:* Every row in an earlier source group $a < k$ has immutable start $s \le a < \min\{\alpha(i) : i \in G_k\} \le z$, so the pooled block already contains at least $A \ge c_0 \ge c'_b \ge \min(c'_b, G_{\mathrm{prefix}})$ eligible rows with start $\le z$.
- *Case $A < c_0$:* Because the old scan entered $\mathcal{B}_b$ with $c_0$ and spent only $A < c_0$ rows before group $k$, the carry entering group $k$ was at least $c_0 - A > 0$. Consequently, every earlier group $a \in \mathcal{B}_b$ with $a < k$ must have attained full allocation $w_a = g_a$ (otherwise $w_a = c_a < g_a$ would have set outgoing carry $u_a = 0$, contradicting positive carry into $k$). Thus $A = \sum_{a < k} g_a$ and $c_k^{\mathrm{old}} \ge c_0 - A$. By the old fine-prefix invariant (6) inside group $k$, group $k$ supplies at least $\min(c_k^{\mathrm{old}}, g_{\mathrm{partial}}) \ge \min(c_0 - A, g_{\mathrm{partial}})$ rows with start $\le z$. Adding $A$ earlier-group rows gives at least $\min(c_0, A + g_{\mathrm{partial}}) = \min(c_0, G_{\mathrm{prefix}}) \ge \min(c'_b, G_{\mathrm{prefix}})$ eligible rows.

Taking $z = \max \mathcal{B}_b$ shows at least $\min(c'_b, G'_b) = w'_b$ rows exist in total. Because keeping the $w'_b$ earliest-start rows clips every start-prefix count $\le z$ at $\min(\text{available}, w'_b)$, the retained count with $s \le z$ is at least $\min(w'_b, \min(c'_b, G_{\mathrm{prefix}})) = \min(c'_b, G_{\mathrm{prefix}})$. Since no dropped group contributed to any surviving row and no column outside $C'$ was ever present in a row whose start $\ge \min C'$, existing row sums require zero recomputation. $\square$

**Construction III (Zero-reread append, nested Hall matching, and finite-field certification).** When a new symbol $x_t$ arrives at tick $t$, first execute Construction II for any elapsed deadlines or same-tick pre-arrival disclosures. If $\alpha(t)$ is defined, $x_t$ enters effective group $b^* = \mathrm{pred}_C(\alpha(t))$, which is necessarily the largest currently populated effective group in $C$ (as $\alpha$ and $\mathrm{pred}_C$ are monotone nondecreasing). All earlier groups $b < b^*$ have unchanged $g_b$ and $c_b$, hence unchanged $w_b$; later empty groups $b > b^*$ may increase $c_b$ but still have $g_b = 0 \implies w_b = 0$. Only $w_{b^*}$ can increase, and by at most $1$ (from $w_{b^*}^{\mathrm{old}}$ to $w_{b^*}^{\mathrm{old}} + 1$).

Crucially, if $w_{b^*}$ increases by $1$, then prior to arrival we must have had $w_{b^*}^{\mathrm{old}} = g_{b^*}^{\mathrm{old}}$ (since $\min(g, c_{b^*})$ increases to $\min(g+1, c_{b^*})$ only when $c_{b^*} > g = g_{b^*}^{\mathrm{old}}$). By (6), at $w_{b^*}^{\mathrm{old}} = g_{b^*}^{\mathrm{old}}$ every fine prefix of the old columns of group $b^*$ of size $g_{\mathrm{prefix}}$ has at least $\min(c_{b^*}, g_{\mathrm{prefix}}) = g_{\mathrm{prefix}}$ rows in group $b^*$ with start $\le z$. Processing the $g_{b^*}^{\mathrm{old}}$ old columns of $G_{b^*}$ in nondecreasing $\alpha$-order greedily matches each column to a distinct retained row of $G_{b^*}$ whose start $s \le \alpha(\mathrm{col})$. Because there are no later arrived groups ($> b^*$) and every group-$b^*$ row has zero coefficients on all earlier groups ($< b^*$), the resulting $w_{b^*}^{\mathrm{old}} \times g_{b^*}^{\mathrm{old}}$ square block of coefficients on $G_{b^*}$ is invertible over generic field coefficients. Hence the recorder initializes the fresh row's contribution over old columns as a precomputed linear combination of the existing $w_{b^*}^{\mathrm{old}}$ row sums of group $b^*$—without ever materializing or rereading expired inputs—then adds $x_t$'s preselected coefficient to every retained row whose start satisfies $s \le \alpha(t)$, including the new row (which is born with start $s = b^*$, preserving (6)).

**Lemma 3.4 (Nested Hall Matching and Recovery; R44, R46).** *At any supported release date $t_j \in C(v)$ and any erased subset $U$ in the latest-$L$ window with $|U| \le r_j$, every erased column $h \in U$ (in effective group $b \ge j$) can be matched to a distinct retained row in $\bigcup_{i \ge j} \mathrm{rows}(i)$ whose immutable start satisfies $s \le \alpha(h)$, with zero reliance on expired groups $i < j$.*

*Proof.* Keep only retained rows in groups $i \ge j$ (so all coefficients on expired columns with $\alpha(\mathrm{col}) < t_j$ are zero). For an erased column $h \in U$ in group $b \ge j$, its eligible retained rows are those in groups $i \in \{j, \dots, b\}$ with start $s \le \alpha(h)$. Because these neighborhoods are nested in increasing $(\text{group } b, \text{root deadline } \alpha(h))$, Hall's marriage theorem (1935) guarantees a full matching provided every prefix ending at $(b, z)$ inside $G_{\ge j}$ is covered by at least as many eligible rows as erased columns in that prefix. Let $A = \sum_{i=j}^{b-1} w_i$ and $G_{\mathrm{prev}} = \sum_{i=j}^{b-1} g_i$.

- If $A \ge r_j$, the $A$ rows in earlier groups $j \le i < b$ (all with starts $s < \min\{\alpha(h): h \in G_b\} \le z$) already exceed $|U| \le r_j$.
- If $A < r_j$, the residual-scan feasibility of $[j, b-1]$ ($A \ge \min(r_j, G_{\mathrm{prev}})$) combined with $w_i \le g_i$ forces $A = G_{\mathrm{prev}}$ and incoming carry into $b$ at least $c_b \ge r_j - A$. The remaining erased columns inside the prefix of $G_b$ up to $z$ number at most $\min(r_j - A, g_{\mathrm{prefix}}) \le \min(c_b, g_{\mathrm{prefix}})$, which is bounded above by the number of group-$b$ rows with start $\le z$ via (6).

Greedy assignment in nondecreasing $(\text{group}, \alpha)$ order therefore yields a matching minor (extending Reed–Solomon erasure recovery (1960) across shrinking control trees). Setting matched entries to $1$ and all other permitted entries in that minor to $0$ yields determinant $\pm 1 \not\equiv 0$, proving every matching minor (and every own-group growth minor) is a nonzero polynomial in the global formal coefficient variables. Over $N$ elementary nodes, multiplying all recovery minors ($\le N 2^L$ minors of degree $\le L$) and growth minors ($\le N$ minors of degree $\le L$) yields a nonzero polynomial of total degree $\le LN(2^L+1)$. By the multivariate finite-field root bound, any field $\mathbb{F}_q$ with $q > LN(2^L+1)$ admits a simultaneous nonzero assignment, completing the proof of Theorem 3.1(2). $\square$

### 3.4 Control-Knowledge Separations Across Rounds R34–R43

Theorem 3.1 immediately exposes why raw erasure allowances never determine causal storage without specifying *when* control metadata arrives.

**Table 3: Exact storage and audit-cost separations driven by control-disclosure timing (Rounds R34–R43).**

| Scenario (Round) | Early / pre-disclosed control | Late / ambiguous control |
|---|---|---|
| Release timing (R36) | Single known date: $r$ symbols; period $P \mid L$: $(L/P)\min(r,P)$ | Every mature tick eligible: $L$ symbols even for $r=1$ |
| Identical distribution (R38) | Date from $\{L,\dots,2L-1\}$ disclosed pre-payload: $r$ symbols | Same law disclosed after $L$-th commit: peak $L$ symbols |
| $b$-bit calendar hint (R39) | Before commit: $\min(L,\, r-1+\lceil L/2^b\rceil)$ symbols | After $d$ commits: $\max(\min(d,L),\, W^*(b))$ symbols |
| Noisy calendar query (R39–R40) | Known erasure flag: expected peak $L\,\mathbb{E}[2^{-\min(N,m)}]$; $16$ dates, $3$ $10\%$-flips, $r$-store $\implies 76.95\%$ w/ abstain | Binary flips without abstention: hard zero-error peak remains $L$ regardless of adaptive queries |
| Two-date unequal budget (R43) | Pre-disclosed exclusive profiles $(2,0)$ or $(0,2)$ ($L=4,\Delta=2$): peak $2$ | Disclosed after early commit: common state forces $4$ ($B=\max(r_1,e+s)$) |
| Intermittent audit vs. schedule (R34, R37) | Adaptive Wald-type block test: $B = \Theta(K/\lambda^2)$ audits, delay $d = \Theta(\lambda^{-2}\log(1+K))$ | Precommitted calendar at same delay: $\Omega(K\lambda^{-2}\log(1+K))$; periodic release width $F(L,P,r)$ |

We record the exact proofs for the three core calendar-pricing mechanisms in Table 3:

- **Early vs. delayed $b$-bit calendar hint (R39, `CALENDAR_KNOWLEDGE_PRICE.md`):** For any cell $D = \{a_1 < \dots < a_k\} \subseteq \{L, \dots, 2L-1\}$ with circular gaps $g_j = a_{j+1}-a_j$ ($j<k$) and $g_k = L - (a_k - a_1)$ ($\sum g_j = L$), evaluating Theorem 3.1 at earliest release $a_1$ partitions $[a_1, a_1+L-1]$ into group sizes $g_j$, giving $W(D) = \sum_{j=1}^k \min(r, g_j)$ (subsequent eligible boundaries drop a $\Delta$-group and add at most $\min(r,\Delta)$). Because $g \mapsto \min(r,g)$ is concave, shifting slack into one gap minimizes $W(D)$ at $(k-1) + \min(r, L-k+1) = \min(L, k+r-1)$. With $\le 2^b$ hint messages, pigeonholing forces a cell of size $k \ge \lceil L/2^b\rceil$, giving optimal pre-payload peak $W^*(b) = \min(L, r-1+\lceil L/2^b\rceil)$ (attained by contiguous balanced cells). If the hint arrives after $d$ commits, the pre-disclosure node already has $d$ distinct live deadlines, forcing width $\max(\min(d,L), W^*(b))$. Under binary flips ($0 < p < 1$) with zero error required, every adaptive query transcript retains full support $\{L,\dots,2L-1\}$ so peak remains $L$; under $b$ independent erasure-flagged bits ($r=1, L=2^m$), $N \sim \mathrm{Binomial}(b, 1-p)$ successes partition $L$ dates into $\le 2^N$ cells, yielding optimal expected zero-error peak $L\,\mathbb{E}[2^{-\min(N,m)}]$ via Cauchy–Schwarz and chronological binary-digit queries with retry-on-erasure.
- **Two-date unequal reliability (R43, `TWO_DATE_RELIABILITY.md`):** For two possible first releases at $t$ and $t+\Delta$ ($1 \le \Delta \le L$) with allowances $r_1, r_2$, exclusive prefix $E$ ($|E|=\Delta$), overlap $S$ ($|S|=L-\Delta$), and $e = \min(r_1,\Delta)$, $s = \min(r_2, L-\Delta)$, Theorem 3.1 gives exact earlier state $B = \max(r_1, e+s)$ and whole-run peak $\max(B, r_2)$. This defeats both naive rules: at $L=4,\Delta=2$ with mutually exclusive profiles $(2,0)$ and $(0,2)$, pre-announcement requires $2$ symbols in each world, whereas disclosing which profile applies only after $t$ commits forces $B = 4$ symbols before disclosure.
- **Scheduled release under drifting audit scores (R34, R37, `INTERMITTENT_AUDIT.md`, `SCHEDULED_RELEASE.md`):** Comparing null $\mathrm{Bernoulli}(1/2)$ vs. post-change $\mathrm{Bernoulli}(1/2+\lambda)$ ($0 < \lambda \le 1/4$) over horizon $T=KP$ with block size $P = \lceil \max\{\log(16K), 32\log 16\}/\lambda^2\rceil$, Wald's sequential likelihood-ratio block test (1945) (reset per block, upper latch $\log(16K)$, abandonment boundary $-\log 16$, hard cap $\lceil 16K(\log 16 + 1)/(2\lambda^2)\rceil$) releases only at block boundaries $\{P,2P,\dots,KP\}$, achieving false-alarm $\le 1/8$, detection $\ge 3/4$ within $2P$ ticks, and payload width $F(L,P,r) = \lfloor L/P\rfloor \min(r,P) + \min(r, L \bmod P)$. Adaptive within-block abandonment cuts total audits by $\Theta(\log(1+K))$ relative to any precommitted randomized calendar at the same delay $d=2P$, while the release calendar $P$ cuts payload width by $P/r$ when $P \mid L$ and $r < P$.

**Example 3.5 (Nonlocal interval packing over $\mathbb{F}_{11}$ and nonmonotone shrink without reread; R44–R45).**
1. *(Nonlocal interval packing, R44.)* Take $L=7$ at checkpoint $t=7$ with feasible future dates $\{7, 8, 11\}$, group sizes $(1,3,3)$, and unequal erasure budgets $(3,1,2)$. Summing singleton bounds gives $\min(3,1)+\min(1,3)+\min(2,3)=4$, whereas grouping $[1,2]$ and $[3,3]$ gives exact interval packing $3 + 2 = 5$ (still below full retention $7$), with residual increments $w=(1,2,2)$. Over $\mathbb{F}_{11}$, an explicit achieving matrix installs: row 1 as all-ones $(1,\dots,1)$ on columns $1,\dots,7$; rows 2–3 on columns $2,\dots,7$ with entries $x$ and $x^2$ (evaluated at distinct $x \in \{2,\dots,7\}$); and rows 4–5 on columns $5,\dots,7$ with entries $1$ and $x$. At $t=7$, any $3$-erasure mask lies either in $\{2,\dots,7\}$ (solved by the first three Vandermonde rows) or includes column 1 plus $\le 2$ columns (pivoted by row 1 and solved by rows 2–3); at $t=8$ columns $\{2,\dots,7\}$ carry nonzero $x$-entries; at $t=11$ rows 4–5 form a Vandermonde pair.
2. *(Surviving-group shrink without reread, R45.)* Take $L=3$, feasible dates $\{1,2,3\}$, and nonmonotone profile $r=(0,2,1)$ with all three symbols $x_1, x_2, x_3$ having last deadline $3$. At tick 2, the early requirement $r_2=2$ forces group 3 to retain $w_3 = 2$ rows; once date 2 passes without release, the same surviving group 3 shrinks to $w_3 = 1$ row at tick 3 by discarding its later-start row, without rereading $x_1$ or $x_2$.

---

## 4. Executable Certified GF Compiler and Register Accounting

While Theorem 3.1 guarantees existence over fields of cardinality $q > LN(2^L+1)$, an operational system requires an explicit synthesis algorithm, certified finite-field arithmetic, and clean separation between persistent payload bits, read-only tables, and transient release scratch. This is provided by `gf-compiler/` (R47, `COMPILE_AND_REGISTERS.md`).

### 4.1 Polynomial-Time Offline Synthesis at Bounded Erasures

Take an explicit finite control tree $\mathcal{T}$ with $N$ elementary nodes, $T$ possible arrival ticks, maximum window size $L$, and maximum erasure allowance $R = \max r_a$. The compiler performs offline planning strictly on symbolic row IDs, immutable starts $s \in C_0$, and column indices—storing zero future payload values:

1. **Minor preselection:** Execute the residual scan (4), Construction II merge/clipping order, and Construction III growth layout symbolically across all $N$ nodes. For each recovery node $h$ (with $L_h \le L$ arrived live positions) and each admissible erasure subset $U$ of size $k = |U| \le R$, record the unique $k \times k$ minor selected by the greedy nested Hall matching (Lemma 3.4). For each nonempty row-growth transition, record the $w \times w$ ($w \le R$) own-group square block.
2. **Degree bound and field sizing:** Let $D$ be the sum of degrees of all preselected nonempty determinant polynomials (each $k \times k$ minor has degree $k \le R$). Summing over $N$ nodes and at most $1 + \sum_{k=1}^R \binom{L}{k}$ recovery/growth tests per node gives
   $$D \;\le\; N R \left(1 + \sum_{k=1}^{R} \binom{L}{k}\right). \tag{7}$$
   Choose $q = 2^\kappa$ as the smallest power of two strictly exceeding $2D$ (with $q=2$ if $D=0$), so $q \le 4D$ for $D \ge 1$. Each $\mathbb{F}_{2^\kappa}$ symbol occupies exactly $\kappa$ binary bits, matching the structural lower bound $\kappa B_h$ bits at node $h$.
3. **Irreducible polynomial construction:** Find an irreducible binary polynomial of degree $\kappa$ deterministically by enumerating monic degree-$\kappa$ polynomials over $\mathbb{F}_2$ and testing divisibility by all monic polynomials of degrees $1$ to $\lfloor \kappa/2 \rfloor$ (polynomial time in $q$).
4. **Las Vegas Schwartz–Zippel certification:** Draw every permitted nonzero-support entry independently and uniformly from $\mathbb{F}_{2^\kappa}$ ($\kappa$ fair bits per entry) and evaluate all preselected determinants via exact $\mathbb{F}_{2^\kappa}$ Gaussian elimination. By the Schwartz–Zippel root bound (1980), a draw fails certification with probability at most $D/q < 1/2$; repeating independent draws on failure yields a *certified* coefficient assignment in strictly fewer than $2$ expected draws ($q/(q-D) < 2$), with fail-closed rejection of any singular draw.

For any fixed maximum erasure bound $R$, $q = O(N L^R)$, every matrix inversion takes $O(R^3)$ field operations, and the entire offline synthesis runs in polynomial time in the explicit tree representation.

### 4.2 Charged Runtime Memory and Register Separation

The compiler strictly meters four non-interchangeable memory classes:

- **Static read-only artifacts (independent of payload):** With $A$ total row births, a dense coefficient table occupies $A \cdot T \cdot \kappa$ bits (omitting structural zeros); precomputed inverse tables across legal $(h, U)$ require $\sum_{(h,U)} |U|^2 \kappa$ bits (or $O(R^2)$ transient registers if inverted on demand at release); precomputed growth-hook weights require $\le R\kappa$ bits per nonempty growth step.
- **Persistent payload state:** An in-place slot array of $\kappa \max_h B_h$ bits holding only the active $B_h = W^*(h)$ row syndromes.
- **Transient commit scratch:** One input register plus $O(1)$ $\kappa$-bit arithmetic registers for schoolbook shift-XOR-reduction over $\mathbb{F}_{2^\kappa}$. On a row birth, the fresh slot itself accumulates the $\le R$-term dot product of existing same-group rows before adding the fresh input $x_t$ to all active suffix rows in $O(B_h + R)$ field operations—never duplicating the $B_h$ array or reconstructing raw old inputs.
- **Transient release scratch:** At a release with $k \le R$ erasures, copy only the $k$ certified syndromes into $k$ transient residual registers ($\le R$ registers), stream the $L_h - k$ trusted visible symbols once to subtract their contributions, and multiply by the certified $k \times k$ inverse. Emitting `(address, value)` pairs requires $O(1)$ output registers (whereas an ordered monolithic output array must be explicitly charged).

The pinned audit fixture in `information/gf-compiler/audit.json` instantiates this entire pipeline over $\mathbb{F}_{2^8}$ ($q = 256$, $\kappa = 8$, irreducible polynomial `0b100011011`) with $51$ fixed minors of total degree $D = 86$: it verifies all $255$ nonzero multiplicative inverses via extended Euclidean arithmetic, explicitly rejects a singular zero-table candidate, certifies a single shared coefficient table of $49$ coefficient slots and $172$ inverse-table entries in $1$ seeded draw, achieves persistent peak $4$ symbols and transient release peak $4$ registers, and executes $168$ full window recoveries with $510$ trusted visible reads.

---

## 5. Complexity of Support Discovery and Shamir-Masked Auditing

Theorem 3.1 and Section 4 presuppose that the control tree $\mathcal{T}$ is already explicitly enumerated. We now examine the third layer: what does it cost to *discover* the minimal safe support from a succinct description, or to *audit* whether an auxiliary observation channel is leaking conditional evidence?

### 5.1 Computational Intractability of Succinct Support Discovery (R41)

Consider the R38/R39 single-erasure ($r=1$) latest-$L$ contract over an implicit timing law specified by a fan-in-two Boolean circuit $C : \{0,1\}^m \to \{0,\dots,L-1\}$ (out-of-range outputs clamped to $0$), where $L \ge 1$ is supplied in *unary*. A private timing tape $\omega \in \{0,1\}^m$ is drawn uniformly (every tape has positive probability), and the single first release occurs at tick $L + C(\omega)$, revealed to the recorder only *after* committing $L$ payload symbols $X_1,\dots,X_L$ (before any same-tick release). By R38/R39, at the pre-disclosure node $t = L$, every supported release date defines one nonempty deadline group, so the exact minimum persistent width in symbols is the support cardinality:

$$w(C, L) = \bigl|\{ C(\omega) : \omega \in \{0,1\}^m \}\bigr|. \tag{8}$$

**Theorem 5.1 (Support-Discovery Complexity; R41, `SUCCINCT_SUPPORT_COMPLEXITY.md`).** *Given a fan-in-two Boolean circuit $C$ and unary window size $L \ge 1$:*

1. *(Threshold decision.) Given $(C, L, k)$, deciding $w(C, L) \ge k$ is $\mathrm{NP}$-complete even restricted to $k = 2$ and $L = 2$; dually, deciding whether width-$1$ suffices ($w(C, L) \le 1$) is $\mathrm{coNP}$-complete, and deciding $w(C,L) = 2$ is $\mathrm{DP}$-complete.*
2. *(Exact minimum width.) Computing $w(C, L)$ is $\mathrm{FP}^{\mathrm{NP}[\log]}$-complete under polynomial-time metric reductions (Krentel 1988).*
3. *(Certificate verification and inapproximability.) Given an explicit candidate list $S \subseteq \{0,\dots,L-1\}$, verifying safety ($\forall \omega,\, C(\omega) \in S$) is $\mathrm{coNP}$-complete even at $S=\{0\}$. Moreover, unless $\mathrm{P} = \mathrm{NP}$, no deterministic polynomial-time algorithm can approximate $w(C,L)$ within two-sided factor $c < \sqrt{L}$, within one-sided safe upper factor $c < L$, or within additive error $< (L-1)/2$.*

*Proof.*
**(1) Decision classes.** For $1 \le k \le L$, $w(C,L) \ge k$ lies in $\mathrm{NP}$ because $k$ witness tapes $\omega^{(1)},\dots,\omega^{(k)}$ producing pairwise distinct $C(\omega^{(j)})$ have total length $km \le Lm$, which is polynomial in the unary input length $|(C, 1^L)|$. For $\mathrm{NP}$-hardness at $k=L=2$, given a CNF formula $\varphi(z)$ (Cook 1971), define $C(b, z) = 1$ if $b=1$ and $\varphi(z)$ is true, else $0$. Then $C(0,z)=0$ always, so $w(C,2) = 2$ iff $\varphi \in \mathrm{SAT}$ (and $w(C,2)=1$ otherwise), proving $\mathrm{NP}$-completeness of $w \ge 2$ and $\mathrm{coNP}$-completeness of $w \le 1$. For $\mathrm{DP}$-completeness of $w=2$, given $(\varphi, \psi)$, define a circuit emitting fallback $0$, index $1$ on $(b_1=1 \wedge \varphi(z_1))$, and indices $2$ or $3$ on $(b_2=1 \wedge \psi(z_2))$ selected by an extra bit; then $w = 1 + [\varphi \in \mathrm{SAT}] + 2[\psi \in \mathrm{SAT}]$, so $w = 2$ iff $\varphi \in \mathrm{SAT}$ and $\psi \notin \mathrm{SAT}$.

**(2) $\mathrm{FP}^{\mathrm{NP}[\log]}$-completeness.** Membership follows by binary search on $k \in \{1,\dots,L\}$ using $O(\log L)$ queries to the $\mathrm{NP}$ threshold oracle $w(C,L) \ge k$ (encoding $k$ circuit copies on independent tapes with pairwise distinct outputs into SAT).

For hardness under metric reductions, let $M$ be any polynomial-time oracle machine making at most $k = O(\log n)$ adaptive SAT queries on input $x$ of length $n$ (padded with fixed unsatisfiable queries so it always makes $k$ queries). Set $L = 2^k = \mathrm{poly}(n)$ in unary. Construct a Boolean circuit $C_x$ whose hidden tape $\omega = (y, a_1,\dots,a_k, z)$ contains a guessed $k$-bit oracle transcript $y \in \{0,1\}^k$, $k$ polynomial-length assignment slots $a_j$, and a $k$-bit integer $z \in \{0,\dots,2^k-1\}$. On input $\omega$, $C_x$ simulates $M(x)$ using $y_j$ as the answer to the $j$-th SAT query $\phi_j$, verifies for every $j$ with $y_j = 1$ that $a_j$ satisfies $\phi_j$ (guessed $y_j = 0$ needs no witness), and checks $0 \le z \le \mathrm{int}(y)$ where $y_1$ is the most significant bit. If all checks pass, $C_x(\omega) = z$; otherwise $C_x(\omega) = 0$. Let $s \in \{0,1\}^k$ be the true oracle transcript of $M(x)$. Clearly $s$ is feasible, so $\{0,\dots,\mathrm{int}(s)\} \subseteq \mathrm{im}(C_x)$. Conversely, if any feasible transcript $y$ satisfied $y \neq s$, let $j$ be the first position where $y_j \neq s_j$: up to query $j$, $M(x)$ generated the exact same formula $\phi_j$, so $y_j = 1, s_j = 0$ is impossible because $\phi_j$ is unsatisfiable and no $a_j$ can witness it. Hence every feasible $y$ satisfies $\mathrm{int}(y) \le \mathrm{int}(s)$, giving exact support $\{0, \dots, \mathrm{int}(s)\}$ and

$$w(C_x, 2^k) = \mathrm{int}(s) + 1.$$

Given $w(C_x, 2^k)$, subtracting $1$ recovers $s$ in $O(k)$ time and resimulating $M(x)$ with transcript $s$ outputs $M^{\mathrm{SAT}}(x)$ in polynomial time.

**(3) Safety verification and inapproximability.** Verifying $C(\omega) \in \{0\}$ reduces directly from $w \le 1$, hence is $\mathrm{coNP}$-complete. For inapproximability, given $\varphi$ and any polynomially bounded $L \ge 2$, define $C(u, z) = u \bmod L$ if $\varphi(z)$ is true and $0$ otherwise. Then $w(C, L) = 1$ if $\varphi \notin \mathrm{SAT}$ and $w(C,L) = L$ if $\varphi \in \mathrm{SAT}$. Any deterministic polynomial-time estimator satisfying $w/c \le \hat{w} \le cw$ with $c < \sqrt{L}$, or $w \le \hat{w} \le c w$ with $c < L$, or $|\hat{w} - w| < (L-1)/2$, separates $\{1\}$ from $\{L\}$ and decides SAT. In black-box testing where a hidden $m$-bit tape releases at an extra date on a single tape, $n$ independent captures achieve total variation $1 - (1 - 2^{-m})^n \le n 2^{-m}$, forcing $\Omega(2^m)$ samples. $\square$

**Remark 5.2 (Tractable support contrasts).** The hardness in Theorem 5.1 stems from implicit circuit representation rather than hidden tape count alone: (i) on an explicit timed DAG $(V,E)$ with absorbing release leaves in $\{0,\dots,L-1\}$, reverse topological propagation of $L$-bit reachability masks computes all vertex supports in $O((|V|+|E|)\lceil L/w_{\mathrm{word}}\rceil)$ word operations; (ii) for an independent additive rule $t = \sum_{j=1}^m d_j \Omega_j \le L-1$ with explicit $d_j \ge 0$, bitset shift-OR updates $U \leftarrow U \vee (U \ll d_j)$ compute exact support over $2^m$ tapes in $O(m \lceil L/w_{\mathrm{word}}\rceil)$ operations. The fixture `succinct-support-complexity/audit.json` verifies four adaptive 3-query Krentel circuits ($152$–$159$ gates, $4{,}096$ tapes each, widths $1, 8, 6, 5$ matching transcripts `000`, `111`, `101`, `100`), the $1$-vs-$8$ SAT gap, $625$ additive bitset fixtures, and explicit DAG support $\{0,2\}$.

### 5.2 Shamir-Masked Auxiliary Invisibility and Active Context Auditing

Augment the four-address $\mathbb{Z}_5^4$ sensor of Section 2 at each address $i \in \{1,2,3,4\}$ with an auxiliary vector $U_i \in \mathbb{F}_5^4$ included in the same unit-cost address read. Fix any payload $x \in \mathbb{F}_5^4$ and condition on the complete baseline sensor record:

- Under the **null** ($P_0$), $U_1, U_2, U_3, U_4$ are independent uniform vectors in $\mathbb{F}_5^4$.
- Under the **pure leaking alternative** ($P_1$), draw independent uniform $a, b \in \mathbb{F}_5^4$ per capture and set $U_i = x + i a + i^2 b \pmod 5$ (Shamir degree-$2$ masking, 1979).
- Under the **$\lambda$-mixture** ($P_\lambda$, $0 < \lambda \le 1/2$), draw from $P_1$ with probability $\lambda$ and $P_0$ with probability $1-\lambda$, independently of $x$, world, and baseline noise.

**Theorem 5.3 (Shamir-Masked Invisibility and Active Context Auditing; R33).**
1. *(Two-read invisibility vs. three-read total recovery.) Conditional on $x$ and the entire baseline record, for every adaptive policy making at most $2$ distinct address reads, the joint transcript under $P_\lambda$ is **identically distributed** to $P_0$. Yet at $\lambda = 1$, $3$ distinct reads recover $x = f(0)$ with **zero error and zero archive bits** in both stable and one-switch worlds.*
2. *(Calibration audit sample complexity.) In an independent-reset audit across $L$ contexts with one unknown affected context $j^*$ of intensity $\ge \lambda$ ($0 < \lambda \le 1/2$) and constant errors $\alpha, \beta \le 1/4$:*
   $$n_{\mathrm{passive}} = \Theta\!\left(\frac{L \log(1+L)}{\lambda^2}\right), \qquad n_{\mathrm{active}} = \Theta\!\left(\frac{L}{\lambda^2}\right) \quad \text{fresh captures.}$$
3. *(Exogenous uniform-testing impossibility.) If an exogenous logged gate $H \sim \mathrm{Unif}[0,1]$ restricts the $\lambda$-leakage to an interval of length $\eta$, then $n$ independent captures have $\mathrm{TV} \le 1 - (1-\eta)^n \le n\eta$, preventing any finite test from bounding worst conditional history-TV.*

*Proof.*
**(1) Invisibility and Lagrange recovery.** For any two distinct addresses $i \neq j \in \{1,2,3,4\}$, the Vandermonde evaluation map $(a,b) \mapsto (i a + i^2 b,\, j a + j^2 b)$ has determinant $ij(j-i) \not\equiv 0 \pmod 5$. Since $(a,b)$ is uniform over $\mathbb{F}_5^4 \times \mathbb{F}_5^4$, $(U_i, U_j)$ is exactly uniform on $\mathbb{F}_5^4 \times \mathbb{F}_5^4$ even conditioned on $x$ and all baseline observations. Proceeding inductively over an adaptive policy's private coins, before the second distinct read any newly selected unvisited address has conditional uniform law identical to $P_0$. Thus all $1$-read and $2$-read tests have zero power above type-I error at any sample size. Conversely, three distinct reads $(i_1, i_2, i_3)$ uniquely interpolate $f(t) = x + t a + t^2 b$ at $t=0$ over $\mathbb{F}_5$, returning $x$ exactly at $\lambda=1$ without storing any archive bits. (More generally, over $\mathbb{F}_Q$, a degree-$(k-1)$ polynomial masks $x$ against all $\le k-1$ reads while yielding full recovery at $k$ reads.)

**(2) Sufficiency and $\chi^2$/KL calculations.** Fix $x$, a context $j \in \{1,\dots,L\}$, and any $3$-read policy; let $Z \in \{0,1\}$ indicate whether the degree-$2$ interpolant from the $3$ auxiliary reads equals $x$. Under $P_0$, $p = \mathbb{P}_0(Z=1) = 5^{-4} = 1/625$; under $P_\lambda$, $q = \mathbb{P}_\lambda(Z=1) = p + (1-p)\lambda$. Conditional on the first two reads and baseline data, $P_\lambda$ adds mass $\lambda$ exclusively on the unique third evaluation that interpolates to $x$, so $Z$ is a sufficient statistic for the full $3$-read likelihood ratio at fixed $(x,j)$. One-capture $\chi^2$ divergence at the affected context is

$$d = \chi^2(P_\lambda \,\|\, P_0) = \frac{(q-p)^2}{p} + \frac{((1-q)-(1-p))^2}{1-p} = \frac{(1-p)\lambda^2}{p} = 624\lambda^2,$$

and since $P_\lambda \ge (1-\lambda)P_0$, reverse KL obeys $D(P_0 \,\|\, P_\lambda) \le \chi^2(P_0 \,\|\, P_\lambda) \le d/(1-\lambda) \le 1248\lambda^2$ for $\lambda \le 1/2$.

*Passive uniform context selection:* Contexts are i.i.d. uniform over $\{1,\dots,L\}$. Mixing uniformly over $j^*$, let $R_j$ be the one-capture likelihood ratio for alternative $j^* = j$. Under $P_0$, $\mathbb{E}_0[R_j R_h] = 1$ for $j \neq h$ (at most one context is affected per capture) and $\mathbb{E}_0[R_j^2] = 1 + d/L$. Across $n$ independent captures, the exact $\chi^2$ divergence of the uniform mixture against $P_0^{\otimes n}$ is

$$\chi^2_{\mathrm{mix}, n} = \frac{(1 + d/L)^n - 1}{L}.$$

Requiring $\alpha, \beta \le 1/4$ forces $\mathrm{TV} \ge 1/2$, and $\mathrm{TV} \le \frac{1}{2}\sqrt{\chi^2_{\mathrm{mix}, n}}$ gives $\chi^2_{\mathrm{mix}, n} \ge 1$, hence

$$n \;\ge\; \frac{\ln(1+L)}{\ln(1 + 624\lambda^2/L)} \;\ge\; \frac{L\ln(1+L)}{624\lambda^2}.$$

For the matching upper bound, taking $n \ge C L \lambda^{-2}\log(1+L)$ guarantees by a binomial lower tail and union bound that all $L$ context bins receive $\ge m = \lceil c \lambda^{-2}\log(1+L)\rceil$ captures simultaneously; testing the first $m$ indicators in each bin at midpoint $p + (1-p)\lambda/2$ via Hoeffding's inequality bounds both errors by $1/4$.

*Active context selection:* For the lower bound, compare $P_0$ against each fixed $j^*$. By the chain rule for KL, $D(P_0^{\mathrm{trans}} \,\|\, P_{j^*}^{\mathrm{trans}}) \le 1248\lambda^2 \mathbb{E}_0[N_{j^*}]$, where $N_{j^*}$ is the number of captures requested from context $j^*$. Pinsker's inequality gives $D \ge 2\mathrm{TV}^2 \ge 2(1/2)^2 = 1/2$ for every $j^*$, and summing over $j^* \in \{1,\dots,L\}$ yields $n \ge \sum_{j^*} \mathbb{E}_0[N_{j^*}] \ge L/(2496\lambda^2)$.

For the matching upper bound, start with all $L$ contexts active. In stage $t = 0, 1, \dots, T-1$ with $T = \lceil \log_4(16L)\rceil$, retest each surviving context with $m_t = \lceil C \lambda^{-2}\log(16(t+1)(t+2))\rceil$ fresh captures and retain it only if its sample mean exceeds $p + (1-p)\lambda/2$. By Hoeffding with suitable $C$, each stage error is $\le \frac{1}{16(t+1)(t+2)} \le \frac{1}{4}$ for $t \ge 0$ (and summing $\sum_{t \ge 0} \frac{1}{16(t+1)(t+2)} = \frac{1}{16}$ keeps the affected context with probability $\ge 15/16$). Under $P_0$, each null context survives $t$ stages with probability $\le 4^{-t}$, so the probability that any null context survives $T$ stages is $\le L \cdot 4^{-T} \le 1/16$, while the uncapped expected total captures under $P_0$ is $\le K = L \sum_{t\ge 0} 4^{-t} m_t = O(L/\lambda^2)$. Imposing a predeclared hard cap of $\lceil 8K \rceil$ captures (rejecting null if hit) adds $\le 1/8$ to type-I error by Markov's inequality, giving $\alpha \le 1/16 + 1/8 < 1/4$ and $\beta \le 1/16 < 1/4$.

**(3) Exogenous gate.** Coupling null and alternative identically outside the length-$\eta$ interval of $H$ bounds the $n$-capture total variation by $1 - (1-\eta)^n \le n\eta$, which vanishes as $\eta \to 0$ for any fixed $n$. $\square$

**Remark 5.4 (Audited rational checks).** The pinned replay `conditional-audit/audit.json` verifies $30$ exact scalar pair views matching the null identically, $2{,}500$ scalar triple likelihood checks, vector hit rates $1/625$ (null) vs. $1$ (pure leak), zero above-type-I power for two-read auxiliary-only tests, and exact rational mixture $\chi^2$ values $7825/62208$ ($L=3, n=4, p=1/5, \lambda=1/4$), $579969/250000$ ($L=2, n=3, p=1/625, \lambda=1/20$), and $2101/1024$ ($L=1, n=5, p=1/2, \lambda=1/2$).

---

## 6. Resource Non-Substitutability Under Identical Information

We now prove the first of our two sharp non-substitutability theorems (`resource-nonsubstitutability/RESOURCE_NON_SUBSTITUTABILITY.md`): two observation matrices can match in *every* single-sensor mutual information, in *global* mutual information, and in *every* target-only transcript law, yet diverge exponentially in adaptive hit capacity, asymptotically in archive rate, and linearly vs. constantly in live working memory.

### 6.1 Concentrated vs. Spread Observation Matrices

Fix integer budget $A \ge 5$, and set $d = A - 3$, $a = dA$, and $m = 2^a$. Each group carries a selector $\theta \in \mathbb{F}_2^a$ and a primary payload $x \in \{0,1\}^n$. The encoder observes $(\theta, x)$ and seals a finite archive label. At late query time, a single coordinate index $i \in \{1,\dots,n\}$ of $x$ is requested, and the decoder is granted at most $A$ adaptive paid attempts inside that group:

- A **target attempt** submits a candidate $\hat{\theta} \in \mathbb{F}_2^a$: if $\hat{\theta} = \theta$, it returns exact $x_i$; otherwise it returns $\bot$ (miss).
- An **auxiliary attempt** reads latched bit $z_j = \theta_j \oplus (v_j \cdot u) \in \mathbb{F}_2$, where $u \in \mathbb{F}_2^{a-d}$ is a latent group mask (all mask values $u \in \mathbb{F}_2^{a-d}$ must succeed for zero-error guarantees; repeats return the same bit).

Compare two mask matrices $V$ of full rank $a - d = d(A-1)$ with all rows $v_j \neq 0$:

- **Concentrated ($V_{\mathrm{conc}}$):** $d+1$ copies of the first basis vector $e_1 \in \mathbb{F}_2^{a-d}$, followed by every remaining basis vector $e_2, \dots, e_{a-d}$ once each (total $a$ rows, nullity $d$).
- **Spread ($V_{\mathrm{spread}}$):** $d$ disjoint blocks of $A$ rows each; block $r$ consists of $A-1$ private basis vectors $e_{r,1}, \dots, e_{r,A-1}$ and their XOR $\bigoplus_{\ell=1}^{A-1} e_{r,\ell}$ (total $dA = a$ rows, rank $d(A-1)=a-d$, nullity $d$; every linear dependency inside a block involves all $A$ rows).

**Theorem 6.1 (Exponential Access, Rate, and Working-Memory Separation).**
1. *(Passive, global, and target-only indistinguishability.) Under uniform $(\theta, u)$, both $V_{\mathrm{conc}}$ and $V_{\mathrm{spread}}$ satisfy $I(\theta; z_j) = 0$ for every isolated auxiliary $j$, identical global mutual information $I(\theta; z) = d$, and identical target-only transcript distributions conditional on every fixed $(\theta, x)$.*
2. *(Exact adaptive hit capacities.) Under arbitrary adaptive read trees of budget $A$, the maximum robustly covered selector counts per archive label are*
   $$g_{\mathrm{spread}} = A, \qquad g_{\mathrm{concentrated}} = 2^{A-2}.$$
3. *(Exact asymptotic archive rates.) Across $N$ independent groups, the exact asymptotic zero-error archive rate (bits per group) is*
   $$R(g) = \log_2 \frac{m 2^n}{m + g(2^n - 1)}. \tag{9}$$
   *For $n \ge a$, $R(g_{\mathrm{spread}}) - R(g_{\mathrm{concentrated}}) = A - 2 - \log_2 A + O(1)$ bits/group.*
4. *(Live working-memory barrier.) If a deterministic decoder retains at most $S$ mutable working states between paid attempts (even with free read-only access to the archive label), coverage is bounded by $\min(g, AS)$. Attaining $R(g_{\mathrm{concentrated}})$ forces $S \ge \lceil 2^{A-2}/A \rceil$—hence $\Omega(A)$ mutable working bits (achieved by $d = A-3$ bits)—whereas $V_{\mathrm{spread}}$ attains $R(g_{\mathrm{spread}})$ with $O(1)$ mutable state.*

### 6.2 Complete Proofs of Hit Capacity, Archive Rate, and Working-Memory Barrier

*Proof of Theorem 6.1.*
**(1) Indistinguishability.** Every row $v_j$ of both matrices is nonzero, so for uniform $u \in \mathbb{F}_2^{a-d}$, $v_j \cdot u$ is uniform on $\mathbb{F}_2$ independent of $\theta$. Thus $z_j = \theta_j \oplus v_j \cdot u$ is uniform independent of $\theta$, giving $I(\theta; z_j) = 0$. Globally, $H(z \mid \theta) = \mathrm{rank}(V) = a - d$ while $z = \theta \oplus Vu$ is uniform on $\mathbb{F}_2^a$ when $\theta$ is uniform, so $I(\theta; z) = a - (a-d) = d$ for both. Any policy making only target attempts never reads $z$, so its transcript law is identical.

**(2) Hit capacities.** Fix an archive label and target coordinate $i$. A selector $\theta$ is *robustly covered* if every mask $u \in \mathbb{F}_2^{a-d}$ triggers a target hit $\hat{\theta} = \theta$ within the $A$ allowed attempts. Until the first hit, replies are independent of $x$. Charge unit hit mass $1$ to each $\theta \in \mathbb{F}_2^a$, counted only at its first target hit. Along a fixed branch of the adaptive read tree, for a given $\theta$, prior auxiliary replies impose fixed linear equations $v_j \cdot u = z_j \oplus \theta_j$ on $u$:

- A *repeated* auxiliary row $v_j$ is determined by the branch and adds zero hit mass (can be skipped).
- A *linearly independent* new auxiliary row $v_j$ splits the uniform mask $u$ evenly ($1/2$ weight on each branch $z_j \in \{0,1\}$), producing no amplification of total continuation mass.
- A *linearly dependent* new auxiliary row $v_j$ yields at most two children of conditional mass at most the parent mass, at most doubling the upper bound; the number of distinct dependent reads along any branch is at most $\mathrm{nullity}(V^T) = d$.
- A *target* node captures at most unit mass $1$ (if $\hat{\theta}$ survives at that branch) and recurses with the remaining budget on the miss branch.

In $V_{\mathrm{spread}}$, every dependency involves at least $A$ distinct rows; since at most $A-1$ auxiliary reads can precede a final target attempt (a slot-$A$ auxiliary cannot produce a hit), no dependent auxiliary read can occur on any productive branch. Thus only independent helpers and target hits operate, capping total covered mass at $g_{\mathrm{spread}} \le A$, trivially achieved by $A$ direct target attempts.

In $V_{\mathrm{conc}}$, after at least one independent auxiliary read, let $F_{\mathrm{ready}}(t, b)$ denote the maximum continuation hit mass achievable with $t \ge 0$ remaining attempts and at most $b \ge 0$ remaining dependent reads. We prove by induction on $t$ that $F_{\mathrm{ready}}(0,b) = 0$ and for $t \ge 1$,

$$F_{\mathrm{ready}}(t, b) \;\le\; \max_{0 \le j \le \min(b, t-1)} 2^j (t - j).$$

At $t=1$, no helper can hit, so a target attempt captures $\le 1 = 2^0(1-0)$. For $t \ge 2$:

- a target attempt yields at most $1 + F_{\mathrm{ready}}(t-1, b) \le 1 + \max_{j \le \min(b,t-2)} 2^j(t-1-j) \le \max_{j \le \min(b,t-1)} 2^j(t-j)$ (since $1 \le 2^j$);
- an independent auxiliary splits weight $1/2$ across two children, giving $\le F_{\mathrm{ready}}(t-1, b) \le \max_j 2^j(t-j)$;
- a dependent auxiliary (when $b \ge 1$) doubles the bound at $(t-1, b-1)$, giving at most $2 \max_{0 \le j \le \min(b-1, t-2)} 2^j(t-1-j) = \max_{1 \le j' \le \min(b, t-1)} 2^{j'}(t - j')$.

Before any independent auxiliary is read, the first step is either a target attempt (total $\le A$) or the first independent auxiliary (giving $F_{\mathrm{ready}}(A-1, d)$). Using $d = A-3$, the total mass is bounded by

$$\max\bigl(A,\; \max_{0 \le j \le \min(d, A-2)} 2^j (A - 1 - j)\bigr) = 2^{A-3}(A - 1 - (A-3)) = 2^{A-2},$$

because $2^j(A-1-j)$ increases for $j \le A-3$ (ratio $\frac{2(A-2-j)}{A-1-j} \ge 1$ iff $j \le A-3$).

For achievability in $V_{\mathrm{conc}}$, spend the first $d+1 = A-2$ attempts reading the $d+1$ duplicated-noise rows $z_1, \dots, z_{d+1}$ (each sharing $e_1 \cdot u$). Differencing $z_1 \oplus z_r = \theta_1 \oplus \theta_r$ for $r = 2, \dots, d+1$ recovers $d$ exact linear contrasts of $\theta$ for every $u$. Restrict the archive class to the $(d+1)$-dimensional affine subspace where all remaining $a - (d+1)$ coordinates of $\theta$ are fixed (or encoded by translation) and $\theta_1, \dots, \theta_{d+1}$ are free: given the $d$ differences $\theta_1 \oplus \theta_r$, exactly two candidate selectors $\hat{\theta}^{(0)}, \hat{\theta}^{(1)}$ survive in that $(d+1)$-dimensional affine subspace (corresponding to $\theta_1 \in \{0,1\}$). The remaining $A - (d+1) = 2$ attempts test both candidates directly, robustly covering all $2^{d+1} = 2^{A-2}$ selectors.

**(3) Exact asymptotic archive rate.** Fix a single label and group, and let $d_\theta \in \{0,\dots,n\}$ be the number of coordinates $i \in \{1,\dots,n\}$ at which $\theta$ is robustly covered. At each of the $n - d_\theta$ un-covered coordinates $i$, there exists a fixed legal mask $u^{(i)}$ causing all attempts to miss $\theta$; along that trace the decoder outputs a fixed bit independent of $x_i$, leaving at most $2^{d_\theta}$ distinguishable payloads $x \in \{0,1\}^n$ for that $\theta$. Because $\sum_{\theta \in \mathbb{F}_2^a} d_\theta \le n g$ and $t \mapsto 2^t$ is convex on $[0,n]$, the chord bound $2^t \le 1 + (2^n - 1)t/n$ yields total pairs served by one label:

$$\sum_{\theta \in \mathbb{F}_2^a} 2^{d_\theta} \;\le\; \sum_{\theta \in \mathbb{F}_2^a} \left(1 + \frac{2^n - 1}{n}\, d_\theta\right) \;\le\; m + g(2^n - 1) =: v.$$

Across $N$ independent groups, testing factorwise legal masks confines each label's served subset to a Cartesian product of local valid regions, hence of size at most $v^N$, giving rate $\ge \frac{1}{N}\log_2((m2^n)^N / v^N) = R(g)$. For achievability, fix one $g$-selector covered set $\Theta_0$ (a size-$A$ set for spread, or the $(d+1)$-dimensional subspace for concentrated) and one fallback word $x_0 \in \{0,1\}^n$ used on missed coordinates. Taking independent translations $(\theta', x') \in \mathbb{F}_2^a \times \{0,1\}^n$ covers a fraction $v/(m2^n)$ per group; choosing $M = \lceil (m2^n/v)^N (1 + N\ln(m2^n))\rceil$ random independent policy labels covers all $(m2^n)^N$ inputs by the union bound, giving asymptotic rate $R(g) + o(1)$. For $n \ge a$, $m/(m+g(2^n-1)) \approx m/(g 2^n)$ up to $\log_2(1+1/g)$, giving $R(g_{\mathrm{spread}}) - R(g_{\mathrm{concentrated}}) = A - 2 - \log_2 A + O(1)$.

**(4) Live working-memory barrier.** At a fixed archive label, target $i$, and step clock $t \in \{1,\dots,A\}$, a deterministic decoder holding at most $S$ mutable states can issue at most $S$ distinct target guesses $\hat{\theta}$ at step $t$. Summing over $A$ steps bounds covered selectors by $\min(g, AS)$. Matching $g_{\mathrm{conc}} = 2^{A-2}$ requires $S \ge \lceil 2^{A-2}/A \rceil$, i.e., $\Omega(A)$ mutable bits. The concentrated decoder achieves this with $d = A-3$ bits: store $z_1$ during read $1$, accumulate parities $z_1 \oplus z_r$ for $r=2,\dots,d$ in $d-1$ bits, and overwrite the $z_1$ register with $z_1 \oplus z_{d+1}$ at read $d+1$, then emit the two candidate selectors indexed by the step clock. Spread needs only $O(1)$ working state because a fixed clock-indexed list of $A$ candidates suffices. $\square$

**Table 4: Exact audited hit-capacity separation across $A=5,\dots,10$ (`resource-nonsubstitutability/audit.json`, verified alongside $386$ spread subsets, $2{,}048$ noise paths at $A=5$, and $8{,}192$ translated incidences).**

| $A$ | $d = A-3$ | $a = dA$ | $\mathrm{rank}(V)$ | $g_{\mathrm{spread}} = A$ | $g_{\mathrm{concentrated}} = 2^{A-2}$ |
|---:|---:|---:|---:|---:|---:|
| $5$  | $2$ | $10$ | $8$  | $5$  | $8$ |
| $6$  | $3$ | $18$ | $15$ | $6$  | $16$ |
| $7$  | $4$ | $28$ | $24$ | $7$  | $32$ |
| $8$  | $5$ | $40$ | $35$ | $8$  | $64$ |
| $9$  | $6$ | $54$ | $48$ | $9$  | $128$ |
| $10$ | $7$ | $70$ | $63$ | $10$ | $256$ |

---

## 7. Signed Readout Factorization, Writer Separation, and Physical Gate

We now establish the second non-substitutability theorem (`r230_cognitive_resource_contract/COGNITIVE_RESOURCE_CONTRACT.md`, Rounds R215–R230) and place the entire R215–R229 boundary map under a unified contract together with the fail-closed physical qualification gate.

### 7.1 Signed Readout Factorization and Wrong-Root Provenance Collapse

Let $T \in \{-1, +1\}$ be any late binary source function evaluated at a delayed request $j$ (e.g., $T = X_j$), with an arbitrary joint distribution over $(X, j)$. Let $Z \in \{-1, +1\}$ be a fresh, fair polarity independent of $(X, j)$ and the archive $M$. The evaluator scores $Y = T Z \in \{-1, +1\}$. After sealing $M$, a single polarity ticket arrives independently with delivery probability $a \in [0,1]$ (otherwise flagged $\mathrm{NULL}$); when delivered, it emits $R = Z W$ where $W \in \{-1,+1\}$ is an independent flip with $\mathbb{P}(W = -1) = p$. Let $\mathrm{Adv}^*_{\mathrm{signed}} = \sup \bigl(\mathbb{P}(\hat{Y} = Y) - \frac{1}{2}\bigr)$ denote the optimal signed advantage over all decoders within an admitted writer class, and $\mathrm{Adv}^*_{\mathrm{unsigned}} = \sup \bigl(\mathbb{P}(\hat{T} = T) - \frac{1}{2}\bigr)$ the corresponding unsigned advantage without polarity masking.

**Theorem 7.1 (Signed Readout Factorization and Writer Separation; R226–R230).**
1. *(Exact signed readout factorization.) For any admitted writer class and any $(X, j)$ distribution,*
   $$\mathrm{Adv}^*_{\mathrm{signed}} \;=\; a |1 - 2p| \cdot \mathrm{Adv}^*_{\mathrm{unsigned}}. \tag{10}$$
2. *(Wrong-root provenance collapse.) Replacing $Z$ in the delivered ticket by an independent wrong-root polarity $Z'$ leaves the ticket delivery probability, value marginals, and unconditional mutual information ($I(R; Y) = 0$ whenever $T$ is fair) completely unchanged, yet collapses $\mathrm{Adv}^*_{\mathrm{signed}}$ to $0$ even if the archive $M$ retains the complete raw payload.*
3. *(Equal terminal archive width, inequivalent causal writers.) Let $X_1,\dots,X_N \stackrel{\text{iid}}{\sim} \mathrm{Unif}\{-1,+1\}$ arrive in one pass, followed by an independent uniform query $J \in \{1,\dots,N\}$ and a **$1$-bit terminal archive** (or single published bit). Then:*
   - *Every $2$-state causal writer (even with public phase boundaries, R226) achieves $\mathrm{Adv}^*_{\mathrm{unsigned}} \in [\frac{1}{2N}, \frac{1}{N}]$.*
   - *Every reversible homogeneous phase-blind $3$-state writer (warm, R228, or cold, R229) achieves $\mathrm{Adv}^*_{\mathrm{unsigned}} = \Theta(1/N)$.*
   - *A $3$-state causal writer equipped with a non-payload public phase boundary (R227) implements disjoint all-ones OR clauses (Ben-Or–Linial tribes) collapsed to $1$ terminal bit, attaining $\mathrm{Adv}^*_{\mathrm{unsigned}} = \Theta(\log N / N)$—matching the Steinke–Vadhan–Wan (2017) first-level Fourier bound—while a $4$-state phase-aware writer attains $\Theta(\log^2 N / N)$.*

*Proof of Theorem 7.1(1)–(2).*
(1) When the ticket is $\mathrm{NULL}$ (probability $1-a$), $(M, j)$ is independent of the fair coin $Z$, so $\mathbb{E}[Y \mid M, j, \mathrm{NULL}] = \mathbb{E}[T \mid M, j]\,\mathbb{E}[Z] = 0$, giving optimal conditional advantage $0$. When the ticket delivers $R = ZW$ (probability $a$), $(M, j, T)$ is independent of $(Z, W)$, and $\mathbb{E}[Z \mid R] = (1-2p)R$, so

$$\mathbb{E}[Y \mid M, j, R] = \mathbb{E}[T \mid M, j]\,\mathbb{E}[Z \mid R] = \mathbb{E}[T \mid M, j](1 - 2p) R.$$

For any binary $\pm 1$ target, the Bayes-optimal advantage given an observation $O$ is $\frac{1}{2}\mathbb{E}[|\mathbb{E}[Y \mid O]|]$. Averaging over receipt gives

$$\mathrm{Adv}^*_{\mathrm{signed}} = a \cdot \frac{1}{2}\mathbb{E}\bigl[|\mathbb{E}[T \mid M, j]\,(1-2p)R|\bigr] = a|1-2p| \cdot \frac{1}{2}\mathbb{E}\bigl[|\mathbb{E}[T \mid M, j]|\bigr] = a|1-2p|\cdot \mathrm{Adv}^*_{\mathrm{unsigned}}.$$

(2) Replacing $Z$ with an independent $Z'$ keeps $R' = Z'W$ uniform on $\{-1,+1\}$, independent of $Y = TZ$, so $\mathbb{E}[Y \mid M, j, R'] = \mathbb{E}[T \mid M, j]\,\mathbb{E}[Z] = 0$ even when $M = X$. Moreover, when $T$ is fair, $Y = TZ$ is uniform on $\{-1,+1\}$ independent of both $R$ and $R'$, so $I(R; Y) = I(R'; Y) = 0$ despite the gap between (10) and $0$. $\square$

### 7.2 Complete Proofs of the Causal Writer Separations (R226–R229)

*Proof of Theorem 7.1(3).* For any $X_i \in \{-1,+1\}$ and terminal state $S_N$ over a finite alphabet, the conditional MAP advantage for predicting $X_J$ under uniform $J \in \{1,\dots,N\}$ is

$$\mathrm{Adv}_{\mathrm{unsigned}} = \frac{1}{2N}\sum_{i=1}^{N}\sum_{s} \bigl|\mathbb{E}[X_i \mathbf{1}(S_N = s)]\bigr|. \tag{11}$$

**Case 1: 2-state causal writer (R226).** Represent the two states as $S_i \in \{-1,+1\}$. Conditional on $S_{i-1} = s$ and $X_i = x \in \{-1,+1\}$, write the possibly inhomogeneous, randomized update mean as $\mathbb{E}[S_i \mid S_{i-1}=s, X_i=x] = a_x + r_x s$. Since $S_i \in [-1,1]$ at both $s = \pm 1$, $|a_x| + |r_x| \le 1$. Put $b_i = (r_+ + r_-)/2$ and $\mu = \mathbb{E}[S_{i-1}]$. Because $X_i$ is independent and fair, every past correlation $\mathbb{E}[X_k S_{i-1}]$ ($k < i$) multiplies by $b_i$ at step $i$: $\mathbb{E}[X_k S_i] = b_i \mathbb{E}[X_k S_{i-1}]$. For the new bit $X_i$,

$$c_i = \mathbb{E}[X_i S_i] = \frac{(a_+ + \mu r_+) - (a_- + \mu r_-)}{2}.$$

Setting $\sigma = \mathrm{sign}(b_i)$ ($\pm 1$ arbitrarily if $b_i = 0$) and subtracting $\mu \sigma$ inside both terms yields

$$|c_i| \le \frac{1}{2}\sum_{x \in \{+,-\}} \bigl(|a_x| + |\mu|\,|r_x - \sigma|\bigr) \le \frac{1}{2}\sum_{x \in \{+,-\}} (1 + |\mu|)(1 - \sigma r_x) \le 2(1 - |b_i|),$$

using $|a_x| \le 1 - |r_x| \le 1 - \sigma r_x$, $|r_x - \sigma| = 1 - \sigma r_x$, and $|\mu| \le 1$. Propagating through future steps gives a telescoping sum:

$$\sum_{i=1}^{N} |\mathbb{E}[X_i S_N]| \;\le\; 2\sum_{i=1}^{N} (1 - |b_i|) \prod_{j=i+1}^{N} |b_j| \;=\; 2\left(1 - \prod_{j=1}^N |b_j|\right) \;\le\; 2.$$

Since $|\mathbb{E}[X_i \mathbf{1}(S_N=+1)]| + |\mathbb{E}[X_i \mathbf{1}(S_N=-1)]| = |\mathbb{E}[X_i S_N]|$ for fair $X_i$, (11) gives $\mathrm{Adv}^*_{\mathrm{unsigned}} \le 1/N$ (attained to factor $2$ by storing $X_1$, giving $1/(2N)$, and contrasted with offline majority $\Theta(N^{-1/2})$ via $\mathbb{E}|\sum X_i| = \Theta(\sqrt{N})$ and Parseval $\sum_i \mathbb{E}[X_i S_N]^2 \le 1$).

**Case 2: Reversible homogeneous 3-state writer (R228–R229).** Let $T_+, T_-$ be homogeneous transition matrices on $W = 3$ states, with averaged kernel $P = (T_+ + T_-)/2$ reversible with respect to a strictly positive invariant measure $\pi$, and write $D_{\mathrm{orig}} = (T_+ - T_-)/2$. Pairing consecutive inputs defines $Q = P^2$, which is reversible and positive semidefinite on $L^2(\pi)$, with signed pair insertions $D_1 = D_{\mathrm{orig}} P$ and $D_2 = P D_{\mathrm{orig}}$ obeying $D_h \mathbf{1} = 0$, $D_h \Pi = 0$ (where $\Pi$ has rows $\pi$), and $|(D_h)_{xy}| \le Q_{xy}$. (An unpaired trailing bit adds $\le 1$ singleton mass and contracts prior $\ell_1$ norms.) Thus it suffices to bound $\sum_{i=0}^{m-1} \|\nu Q^i D Q^{m-1-i}\|_1$ uniformly over all initial distributions $\nu$, lengths $m$, and $D \in \{D_1, D_2\}$ without dependence on $\pi_{\min}$.

First, if $\mu \le M \pi$ (warm start, R228), sorting states by each real $L^2(\pi)$-normalized $Q$-eigenvector $v$ with eigenvalue $\lambda < 1$ gives on each of the $W-1$ cuts the detailed-balance identity

$$\sum_{x \text{ top},\, y \text{ bottom}} \pi_x Q_{xy}(v_x - v_y) = (1 - \lambda)\sum_{x \text{ top}} \pi_x v_x,$$

whence $\sum_{x,y} \pi_x Q_{xy} |v_y - v_x| \le 2(W-1)(1-\lambda)\|v\|_{L^1(\pi)}$ and $\sum_{i,s} |\mathbb{E}[X_i \mathbf{1}(S_N=s)]| \le 4M(W-1)^2 + 1$.

For cold starts ($M$ unbounded, $W=3$, R229), perturb $(1-\eta)Q + \eta \Pi$ with $\eta \downarrow 0$ if $1$ is degenerate, so assume $1$ is simple with remaining eigenvalues $1 > \lambda \ge \mu \ge 0$, spectral gaps $a = 1-\lambda \le b = 1-\mu$. Since $|D_{xy}| \le Q_{xy}$ and $D\mathbf{1} = 0$, $\|D\|_\infty \le 2\max_i(1-Q_{ii}) \le 2\,\mathrm{tr}(I-Q) \le 4b$. Setting $F = Q - I + b(I-\Pi)$ gives $\|F\|_\infty \le 6b$ and the exact two-mode spectral formula

$$Q^t - \Pi \;=\; \mu^t (I-\Pi) + \frac{\lambda^t - \mu^t}{\lambda - \mu} F \qquad (t \ge 0).$$

If $a \ge b/2$, then $|(\lambda^t - \mu^t)/(\lambda-\mu)| \le t\lambda^{t-1}$ and $\sum_{t \ge 0} \|Q^t - \Pi\|_\infty = O(1/b)$; multiplying by $\|D\|_\infty \le 4b$ bounds the entire sum by $O(1)$. If $a < b/2$, then $\lambda - \mu = b - a > b/2$, so the slow rank-one projector $E = F/(\lambda - \mu) = v v^T \mathrm{diag}(\pi)$ and fast projector $G = I - \Pi - E$ both satisfy $\|E\|_\infty, \|G\|_\infty = O(1)$ uniformly in $\pi_{\min}$. Decomposing prefix $\nu Q^i = \pi + \lambda^i \nu E + \mu^i \nu G$ and suffix $Q^j = \Pi + \lambda^j E + \mu^j G$ (noting $D\Pi = 0$):

- Every term with a fast factor $\mu^i$ or $\mu^j$ contributes $\le \|D\|_\infty \sum_{t\ge 0} \mu^t \cdot O(1) = O(b/b) = O(1)$.
- For the remaining $(\pi + \lambda^i \nu E) D (\lambda^j E)$ terms, R228's sorted-cut inequality on the $L^2(\pi)$-unit slow eigenvector $v$ yields $\sum_{x,y} \pi_x Q_{xy} |v_y - v_x| \le 4a\|v\|_{L^1(\pi)}$. Hence $\|\pi D E\|_1 \le 4a\|v\|_{L^1(\pi)}^2 \le 4a$ and $|\langle v, Dv\rangle_\pi| \le 4a\|v\|_\infty \|v\|_{L^1(\pi)} = 4a\|E\|_\infty$ (since $E = v v^T \mathrm{diag}(\pi)$ has $\|E\|_\infty = \|v\|_\infty \|v\|_{L^1(\pi)}$). Summing $O(a) \sum_{j\ge 0} \lambda^j = O(a/a) = O(1)$ bounds all slow-prefix/slow-suffix terms by a universal constant independent of $a, b, \pi, N$.

Dividing by $2N$ in (11) gives $\mathrm{Adv}^*_{\mathrm{unsigned}} = \Theta(1/N)$.

**Case 3: Phase-aware 3-state (and 4-state) writers (R227).** For $b = 2^k$ disjoint all-ones clauses of $k$ unbiased bits with $k 2^k \le N$ maximal (so $k = \Theta(\log N)$) and $p = 2^{-k}$, a 3-state writer with states $\{\text{inner-success (sticky)}, \text{clause-alive}, \text{clause-dead}\}$ resets at each public $k$-tick clause boundary (to $\text{clause-alive}$ if previous clause died, else sticking in $\text{inner-success}$), collapses to $1$ terminal bit ($\mathbf{1}[\text{inner-success}]$), and ignores any leftover suffix. Each active bit has pivotal probability $p(1-p)^{b-1}$, giving total singleton correlation $2 b k p (1-p)^{b-1} = \Theta(k) = \Theta(\log N)$ and advantage $\Theta(\log N / N)$. By Steinke–Vadhan–Wan (2017, Theorem 1.5; cf. Reingold–Steinke–Vadhan 2013 for regular branching programs), any width-$w$ oblivious read-once branching program has level-$1$ Fourier mass $O((\log N)^{w-2})$, matching $\Theta(\log N / N)$ at $w=3$ and $\Theta(\log^2 N / N)$ at $w=4$ (achieved by an outer AND of $m = \lfloor 1/(1-p)^b\rfloor$ inner tribes blocks of size $b = k 2^k$ with one additional sticky outer-failure state). $\square$

**Remark 7.2 (Audited $1$-bit separation).** In `r230_cognitive_resource_contract/audit.json`, exact finite conditional enumeration at equal $1$-bit terminal archive width gives unsigned advantages $1/18$ vs. $3/32$, matched noisy polarity delivery ($a = 3/4, p = 1/8$, multiplier $a|1-2p| = 9/16$) yields signed advantages $1/32$ vs. $27/512$, and wrong-root polarity gives $0$ for both even with a raw decoder.

### 7.3 Proved R215–R229 Boundary Map, Finite Witnesses, and Fail-Closed Physical Gate

Table 5 summarizes the complete R215–R229 boundary map synthesized in `COGNITIVE_RESOURCE_CONTRACT.md`. None of the bounds below allows exchanging independent roots, scalar observations, working states, phase signals, or trusted references at an instance-independent scalar exchange rate. To illustrate the finite mechanics behind two critical entries in Table 5, we record the exact witnesses for R220 and R224:

- **Pooled-readout causal falsifier (R220):** Draw independent $x \in \{-3,-1,1,3\}$ and $y \in \{-4,-2,2,4\}$, and compare two $4$-bit archive branches: a *retained* branch storing $(x,y)$ and a *dropped* branch storing $(x,z)$ where $z$ is independent with $y$'s marginal law. Both branches exhibit identical signs, power/covariance marginals, and identical native host error under the $\mathrm{sign}(x)$ decision rule ($3/8$ and $1/8$ for slopes $a=1$ and $a=3$ on $q_\pm = a x \pm y$). Yet a privileged budget-matched diagnostic reader of the $4$-bit archive attains error $0$ on the retained branch and $\{3/8, 1/8\}$ on the dropped branch—falsifying any inference from pooled native accuracy alone that the retained branch discarded the $y$ contrast.
- **Two-commit shadow stopping frontier (R224):** Comparing R223 gauge twins ($H=1$ physical shift vs. $H=0$ frame reflection) with two binary verifier tickets ($P_0(1)=1/4$, $P_1(1)=3/4$) before two commits of fair bits $(Y_1, Y_2)$ under false-escalation cap $\alpha \le 1/8$: with $B=0$ shadow bits, randomizing escalation on first verdict $1$ with probability $1/3$ and on $11$ otherwise yields early power $1/4$, ever power $5/8$, expected recovered bits $E = 7/8$, and mean query error $(2-E)/4 = 9/32$, proved optimal by the price-$5$ dual $E - 5P_0(\text{ever}) \le 1/4$ (showing the individually optimal prefix powers $3/8$ and $5/8$ are jointly unattainable). With $B=1$ shadow bit, retaining $Y_1$ and waiting for both verdicts (using the Neyman–Pearson test (1933) escalating on $11$ and $1/3$ of $10$) attains exact error $(1-5/8)/4 = 3/32$, compared with $5/32$ (at most $1$ ticket) and $7/32$ (no ticket).

**Table 5: Proved R215–R229 boundary map under the unified cognitive resource contract.**

| Round | Interface / Model | Exact Resource Law | Boundary / Non-Substitutability |
|---|---|---|---|
| R215 | Full-vector Gaussian spike list ($r\le B\le d/2$) | $\Theta_r(\lambda^{-2}[\log(d/B)+\log(1/\alpha)])$ roots; $d$ scalars/root; $\lvert U\rvert$ hard bits | Streaming $1$-bit threshold $1[\lvert Y_j\rvert > 1]$ suffices; omitted axis cannot be rescued by late reference |
| R216 | One scalar/root Gaussian spike list | Adaptive $\Theta_r(d\lambda^{-2}\log(1/\alpha))$ vs. nonadaptive $\Theta_r(d\lambda^{-2}[\log(d/B)+\log(1/\alpha)])$ | Wrong-address shuffle produces identical mixture across all rank-$r$ supports |
| R217 | $\le k$ adaptive linear scalars/root | $Q = \Theta_r(d\lambda^{-2}\log(1/\alpha))$ scalars, $T = \Theta_r(\lambda^{-2}[\frac{d}{k}\log\frac{1}{\alpha}+\log\frac{d}{B}])$ roots | Within-root Gram–Schmidt reverse KL charges observed rank $\sum_j \ell_j \le k$, not fixed span |
| R218 | Known rank-$r\ge 2$ Gaussian subspace | $\Theta(r\log(1/\varepsilon))$ bits without shared rotation seed (stochastic rounding) | Fails for deterministic per-$(X,q)$ worst-case; polarity delivery $a$ adds $(1-a)/2$ |
| R219 | Rank-$r$ cone of principal angle $\theta$ | Fixed linear front floor $\theta/\pi$ ($r\le b<d$) or $1/2$ ($b<r$); full seal $\Theta(r\log\frac{1}{\varepsilon} + (d-r)\log\frac{\tan\theta}{\varepsilon})$ ($\varepsilon \ll \tan\theta$) | Downstream bits cannot repair discarded projection; broader upstream seal preserves residual |
| R220 | Pooled-readout causal falsifier | $(x,y)$ vs. $(x,z)$ ($4$ bits each): identical marginals and native error, diagnostic $0$ vs. $\{3/8,1/8\}$ | Native score cannot distinguish representation loss from native misrouting |
| R221 | Rotated spike inside certified cone $\rho\le 1/4$ | Local scalar $\Theta(m(m+\log(1/\alpha))/(\lambda^2\varepsilon^2))$ vs. global $\Omega(d^2\lambda^{-2}\log(1/\alpha))$ | Opposite tilts $(e_0\pm e_j)/\sqrt{2}$ resolve signs; global savings when $\log(1/\alpha)\gg d$ |
| R222 | Global cone acquisition + validation | $\Theta(d^2\lambda^{-2}\log(1/\alpha))$ roots via scalar $Z(aa^T-I/d)$ exploration + validation + R221 | Explicit $d^2$-accumulator workspace and $\rho$-net; not free full-vector PCA (Cai–Ma–Wu 2013) |
| R223 | Drift $D$ vs. frame reflection $G$ | Cheap queries identify only $D\oplus G$; anchored + ordinary $\Theta((\lambda\sin 2\theta)^{-2}\log(1/\alpha))$ | Equal marginal power cannot authorize erasure; requires anchored roots |
| R224 | Two-commit shadow + stopping gauge | $B=0$: $\{7/16,5/16,9/32\}$; $B=1$: $\{7/32,5/32,3/32\}$; $B=2$: $0$ at $\alpha\le 1/8$ | Separate prefix optima ($3/8,5/8$) incompatible; $B=1$ buys deferral without losing $Y_1$ |
| R225 | Weighted literal shadow martingale | $\inf_{\lambda\ge 0}[\lambda\alpha + \mathbb{E}_0 V_1(Z)]$, $R_t = \sum_{i\ge t} w_i + \mathrm{top}_B(w_1,\dots,w_{t-1})$ | Holds for literal addressed shadow; nonlinear $(Y_1\wedge Y_2)\vee Y_3$ beats $1/3$ with $7/24$ |
| R226–229 | $1$-bit terminal archive writers | Width $2$ or warm/cold rev. homog. $3$: $\Theta(1/N)$; phase-aware $3$: $\Theta(\log N/N)$; $4$: $\Theta(\log^2 N/N)$ | Phase boundary, reversibility, and state width are non-substitutable resources |

> **Fail-Closed Physical Qualification Gate (`PHYSICAL_IQ_ELIGIBILITY.md`, R42)**  
> Primary-source screening of three public laboratory RF releases found **zero** verified complete physical timing/phase intervention datasets, and zero raw waveform bytes were downloaded or inspected:
> - **Antwerp–imec DASH7 (Zenodo DOI 10.5281/zenodo.10961311):** Closest bounded offline packet-level lead (USRP SigMF, 10 locations, repeated counter $0$–$9$), but repeated counters do not yield independent joins, gateway logs are not measured phase/reset truth, and no independent early/late physical intervention is recorded.
> - **mmWave Analog Radio-over-Fiber (`mmWave-AROF-Dataset`):** Conducted/electro-optic link (108 settings, 4 Tx templates) rather than free-space OTA; full-file waveform alignment uses outside-aperture data, and day/phase-reset metadata is absent.
> - **UCLA CORES WiSig:** Disqualified because receivers are explicitly unsynchronized and transmitter identity does not supply independent per-packet phase/reference truth.
>
> If an eligible independent dataset ever passes admission (locked parent-root splits, externally attested truth/phase/reset linkage, charged alignment and preamble apertures), the frozen asymmetric three-arm diagnostic protocol compares (i) budget-matched raw comparator, (ii) independent frozen-state readout, and (iii) untouched native host across matched, swapped, and independently tagged absent controls. **Non-Claims:** No physical RF waveform experiment, hardware energy measurement, or native Qwen/LLM empirical evaluation is claimed or reported in this monograph.

---

## 8. Verification Inventory and Concluding Summary

Every finite construction, rational bound, and exact enumeration in Paper 02 is verified deterministically by pure-standard-library Python audits pinned under `research/lv5-open-dec17/` and executed in CI (`lv5-dec18-lean-and-audit.yml`), as summarized in Table 6. Analytic asymptotic and continuous-noise theorems (Mills' tail bounds, GKV/Nayak–Rose compound capacities, the general residual-scan/Hall proofs over arbitrary finite trees, Krentel metric reductions, active vs. passive context testing, and R226–R229 spectral/Fourier bounds) are established mathematically in full above and are not extrapolated from finite audits.

**Table 6: Complete Python exact-rational and discrete fixture verification inventory for Paper 02.**

| Module | Script / Artifact | Exact Deterministic Verification |
|---|---|---|
| Continuous local | `continuous-local/audit.py` | $80{,}000$ discrete fixed-list calls, $4{,}000$ synthetic continuous Gaussian calls ($0$ errors, max $3$ reads), analytic $3\delta \le 0.0055571 < 1/160$ and $\sigma=0.11$ margins |
| Shared-seed supplement | `shared-seal/audit_sigma15.py` | $32$-slot palette ($512$ archive labels, $12{,}288$ trials), uniform latent risk $113/20000$, analog bound $0.0061133 < 1/160$ |
| Tree-unequal causal recorder | `tree-unequal/audit.py` | Merge/clip/drop and grow-merged transitions, $48+30+15+96+72 = 261$ recoveries, fine-prefix invariants, deliberate wrong-clip rank failure |
| Certified GF compiler | `gf-compiler/audit.py` | $\mathbb{F}_{256}$ (`0b100011011`), $51$ minors ($D=86$), $255$ inverses, singular table rejection, $168$ recoveries, $510$ trusted reads |
| Succinct support complexity | `succinct-support-complexity/audit.py` | $4$ adaptive SAT-transcript circuits ($152$–$159$ gates, $4{,}096$ tapes each), $1$-vs-$8$ SAT gap, $625$ additive bitset checks, DAG $\{0,2\}$ |
| Conditional auditing | `conditional-audit/audit.py` | $30$ exact pair-null checks, $2{,}500$ triple likelihood checks, exact rational $\chi^2$ (`7825/62208`, `579969/250000`, `2101/1024`) |
| Resource non-substitutability | `resource-nonsubstitutability/audit.py` | $A=5..10$ hit-capacity table (Table 4), $386$ spread subsets, $2{,}048$ $A=5$ selector-mask paths, $8{,}192$ incidences |
| Signed contract | `r230_cognitive_resource_contract/audit.py` | Byte-exact `audit.json`: unsigned $1/18$ vs. $3/32$, multiplier $9/16$, matched $1/32$ vs. $27/512$, wrong-root $0$ |

---

## 9. References

1. S. A. Cook, *The complexity of theorem-proving procedures*, Proc. 3rd ACM Symp. Theory of Computing (STOC), pp. 151–158, 1971.
2. L. Gargano, J. Körner, and U. Vaccaro, *Capacities: from information theory to extremal set theory*, J. Combin. Theory Ser. A 68(2):296–316, 1994.
3. P. Hall, *On representatives of subsets*, J. London Math. Soc. 10:26–30, 1935.
4. M. W. Krentel, *The complexity of optimization problems*, J. Comput. Syst. Sci. 36(3):490–509, 1988.
5. L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inf. Theory 25(1):1–7, 1979.
6. J. Nayak and K. Rose, *Graph capacities and zero-error transmission over compound channels*, Proc. IEEE Int. Symp. Inf. Theory (ISIT), 2004.
7. J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical hypotheses*, Philos. Trans. R. Soc. Lond. Ser. A 231:289–337, 1933.
8. I. S. Reed and G. Solomon, *Polynomial codes over certain finite fields*, J. SIAM 8(2):300–304, 1960.
9. O. Reingold, T. Steinke, and S. Vadhan, *Pseudorandomness for regular branching programs via Fourier analysis*, Proc. RANDOM, LNCS 8096, pp. 655–670, 2013.
10. J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*, J. ACM 27(4):701–717, 1980.
11. A. Shamir, *How to share a secret*, Commun. ACM 22(11):612–613, 1979.
12. T. Steinke, S. Vadhan, and A. Wan, *Pseudorandomness and Fourier-growth bounds for width-3 branching programs*, Theory of Computing 13(12):1–50, 2017.
13. A. Wald, *Sequential tests of statistical hypotheses*, Ann. Math. Statist. 16(2):117–186, 1945.
14. T. T. Cai, Z. Ma, and Y. Wu, *Sparse PCA: optimal rates and adaptive estimation*, Ann. Statist. 41(6):3074–3110, 2013.
