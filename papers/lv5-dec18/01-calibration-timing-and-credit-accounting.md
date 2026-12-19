# Calibration Timing, Private Timing Randomization, and Online Credit Accounting Under Irreversible Memory Bottlenecks

**《不可逆记忆瓶颈下的校准时机、私有随机化选时与在线额度记账》**

*EM-FloatFormer LV5 Research Suite · Paper 01 of 05 · December 2026*  
*Canonical source tree:* [`research/lv5-open-dec17/`](../../research/lv5-open-dec17/README.md) (`information/`, `intervention/`, `adaptation/`, `MenuBinaryCore.lean`)

---

## Abstract

When a finite agent must irreversibly compress an incoming data record before learning which coordinate or future task will be queried, the minimum retained archive width depends not only on *how much* diagnostic evidence is available, but on *when* calibration arrives relative to the memory bottleneck and *where* unused experiment credits are remembered. We establish three closely coupled, exact resource laws in finite synthetic models under strict worst-case accounting across four non-collapsible resource axes: sealed archive bits $B$, post-seal local reads $r$, persistent cross-tick boundary state $U$, and installed payload-independent codebooks.

First (**calibration timing and adaptive side-reads**, §2), in a one-failed-track binary archive with $n$ frames, $k$ tracks, and up to $r$ adaptive exact reads on surviving tracks, we prove an Adaptive Replay Lemma yielding exact leading storage rates by padding adaptive read paths to $t = \min(r, |D|-1)$ so that replay occurs on an observable event of exact probability $1/(t+1)$. Under a symmetric noisy early pilot of error $p$, a three-phase adaptive disclosure converse proves that the required width transitions sharply at $p = 2\epsilon$: inside the critical scaling window $p = 2\epsilon + c/\sqrt{K}$ with $K = (k-1)/(r+1) \to \infty$, the necessary and sufficient sealed bits per frame converge to $1 + (\max\{c,0\})^2 / (8\epsilon^2 \ln 2)$. Moreover, we construct two early calibration channels having **identical** Shannon mutual information $I(\theta; Z)$ under a uniform world prior and **identical** optimal worst-world MAP identification accuracy ($1/2$), yet separating the required sealed memory by a polynomial factor $\Theta_\epsilon(k^a)$—demonstrating that neither scalar summary nor their pair measures the operational value of knowledge for forgetting. We document a constructive $n=k=7$, $r=2$, $p=1/2$ witness compressing $49$ payload bits into $21$ sealed bits (including a charged $3$-bit dither seed) and systematically develop the co-failure graph, affine/inversive $3$-design, saturated-metadata rigidity, read–action-width–upload joint frontier, and two-pass/nested blind-space extensions.

Second (**one-shot active calibration and private timing randomization**, §3), under stochastic failure drift and a single noisy $\mathrm{BSC}(p)$ local terminal read on a repair graph $G$, we prove a finite deterministic menu-packing law $B = n - \nu$ (without assuming linearity) and derive exact asymptotic randomized rate-distortion regions $R_E(\epsilon)$ (early calibration) and $R_L(\epsilon)$ (late calibration) via a posterior-induced directed-graph cycle-breaking converse that *derives* XOR pairing rather than imposing it. Remarkably, while data-dependent timing selection cannot improve the asymptotic rate region, **privately randomizing calibration timing** strictly beats both fixed early and fixed late timing under a uniform hard seal budget: at $d=4, p=0.01, \epsilon=0.035, q=0.42$, mixing early (probability $3/8$) and late timing achieves rate $< 0.29945$ bits/slot versus fixed lower bounds $> 0.30933$ (early) and $> 0.33559$ (late). We extend this theory to directed repair graphs, general alphabets under hidden versus exposed stopping, second-order Hermite-root marginal synthesis, multi-stage composition, $k$-query reuse, and weak conditional audit channels governed by the Hellinger–Kakutani criterion $\sum J_t$.

Third (**online credit accounting and persistent-state pricing**, §4), in an oblivious repeated-packet fallback game with mode change rate $\kappa$, pathwise safety scope $\beta \ge \kappa$, and hard prefix read cap $A_j \le aj$, we prove exact long-run error infima $V_{\mathrm{bank}} = p F_B(a/p)$ for growing-state controllers versus $V_{\mathrm{fin}} = p F_B(a/d)$ for fixed finite-state autonomous controllers ($p = \min(\kappa, \gamma)$, $d = \min(\beta, \gamma)$, $\gamma = 1 - 1/m$). Any uniform strict improvement over $V_{\mathrm{fin}}$ forces $\Omega(T)$ reachable persistent states ($\log_2 T - O(1)$ bits) via a quiet-prefix cycle-deletion converse. Virtual-debt Lyapunov control attains $V_{\mathrm{bank}}$ and $V_{\mathrm{fin}}$ without knowing truth errors. In the repeated binary task at $\kappa = 1/4, \beta = 1, a = 1/16, m = 2$, removing the growing credit ledger shifts the vanishing-error sealing threshold from $3/4$ to $7/8$; and in a $3$-class asymmetric task, content-dependent representation updates strictly beat all content-independent (even time-varying) encoding schedules ($1/20$ vs. $5/82$). We further establish exact multi-tier drift Pareto frontiers, continuum exposure-integral characterizations, priced and noisy-telemetry handoff bounds, blinded Horvitz–Thompson confidence sequences, and joint bundle-coverage frontiers.

All finite discrete structural lemmas are kernel-checked in Lean 4.19.0 with zero `sorry` across $15$ formal modules (`MenuBinaryCore.lean`, ten files in `information/*.lean`, three files in `information/matrix-chain/*.lean`, and `adaptation/Credit.lean`), and every finite witness is reproduced by zero-dependency Python audits. No claim is made about physical RF hardware, measured energy, or learned neural host models.

## 中文摘要

当有限智能体必须在得知未来查询位置或具体任务之前，对输入记录执行不可逆记忆压缩时，所需最小封存带宽不仅取决于诊断证据的“总量”，更取决于**校准信息相对于记忆瓶颈的到达时机**，以及**未用实验额度的记账状态保存在何处**。本文在严格最坏情况四轴核算下，于三组相互衔接的有限合成模型中建立了精确资源律：

1. **早晚校准时机与自适应旁路补读（第 2 节）**：在单轨失效二元档案模型（$n$ 帧、$k$ 轨、最多 $r$ 次存活轨自适应精确补读）中，通过将补读路径确定性填充至 $t = \min(r, |D|-1)$ 证明了自适应重放引理（Adaptive Replay Lemma），并利用三阶段自适应披露反证法证明对称带噪早校准误差 $p$ 在临界点 $p = 2\epsilon$ 处发生精确相变，在临界窗口 $p = 2\epsilon + c/\sqrt{K}$ 内的精确极限存储率为 $1 + (\max\{c,0\})^2/(8\epsilon^2 \ln 2)$。进一步构造出两个在均匀先验下具有**完全相同**香农互信息 $I(\theta;Z)$ 与**完全相同**最优最坏世界 MAP 识别率（$1/2$）的早校准通道，其所需封存记忆却呈现多项式级分离 $\Theta_\epsilon(k^a)$，表明标量信息量与识别精度均不足以刻画“支撑安全遗忘的知识价值”。全文亦给出 $49 \to 21$ 比特有限构造性见证及共失效图、仿射/反演 $3$-设计、饱和元数据刚性、读出–动作宽度–上传联合前沿与双遍/嵌套盲空间扩展。
2. **一次性主动校准与私有随机化选时（第 3 节）**：在随机故障漂移与单次 $\mathrm{BSC}(p)$ 局部终端读出模型下，无须假设线性编码即证明了有限确定性菜单装填律 $B = n - \nu$，并通过后验诱导有向图破环反证法（自然导出异或配对结构）精确刻画了早校准率 $R_E(\epsilon)$ 与晚校准率 $R_L(\epsilon)$。更出人意料的是，数据依赖的选时策略无法改善渐近可达域，但**私有随机化选择校准时机**在统一硬封存预算下可以严格击败任何固定早校准与固定晚校准（在 $d=4, p=0.01, \epsilon=0.035, q=0.42$ 处，混合率 $< 0.29945$，严格低于固定早校准下界 $> 0.30933$ 与固定晚校准下界 $> 0.33559$）。进一步将其推广至有向修复图、一般字母表隐式与显式停时、二阶 Hermite 根有限边际合成、$k$ 次自适应复用及弱条件审计的 Kakutani–Hellinger 二分律。
3. **在线额度记账与持久状态定价（第 4 节）**：在重复数据包回退博弈（模式切换率 $\kappa$、逐路径安全域 $\beta \ge \kappa$、硬前缀读出上限 $A_j \le aj$）中，通过静默前缀去环反证法与虚拟债务 Lyapunov 控制证明了可扩展状态控制器与固定有限状态自治控制器的精确长期误差下确界分别为 $V_{\mathrm{bank}} = p F_B(a/p)$ 与 $V_{\mathrm{fin}} = p F_B(a/d)$；任何相对 $V_{\mathrm{fin}}$ 的一致严格改进都强制要求 $\Omega(T)$ 个可达持久状态（至少 $\log_2 T - O(1)$ 比特）。同时证明，即使允许时变编码表，内容依赖的表征更新仍严格优于全部内容无关编码计划（$1/20$ 对比 $5/82$），并建立了未知漂移多级 Pareto 前沿、连续暴露积分判据、带噪交接、盲 Horvitz–Thompson 置信序列与联合差分探针覆盖前沿。

所有有限离散结构引理均通过无 `sorry` 的 Lean 4.19.0 跨 15 个模块内核验证，所有有限数值见证均经零外部依赖 Python 复算脚本校验；全文仅陈述所声明有限数学接口的结论，不涉及真实射频硬件、物理能耗或神经网络宿主实测宣称。

---

## 1. Unified Four-Axis Resource Ledger, Notation, and Scope

A recurring methodological flaw in informal analyses of memory-bounded cognition and adaptive sensing is collapsing distinct operational resources into a single scalar bit count, or pooling passive mutual information across mismatched causal cuts. An agent that retains an uncharged lookup table, consults an external credit meter for free, or breaks ties using an uncounted common random tape can appear to beat fundamental bottlenecks only because a hidden resource was moved off the balance sheet. Throughout this monograph, every protocol explicitly declares and prices four separate, non-collapsible resource axes (Table 1).

**Table 1:** Strict four-axis accounting ledger enforced across all three model families.

| **Resource axis** | **Operational meaning in this paper** | **Explicitly excluded as free** |
|---|---|---|
| $B$ (sealed archive bits) | Hard worst-case bits crossing the irreversible record cut (at most $2^B$ labels), including action tags, dither/codebook indices, and retained calibration bits | Uncharged common random tapes; variable-length timing side channels; uncounted side registers |
| $r$ / $q_{\mathrm{read}}$ (post-seal reads) | Bounded live reads on surviving coordinates, noisy $\mathrm{BSC}(p)$ terminal probes, or paid second reads after a tagged miss | Free raw history rewind; replaying a cached table as a fresh independent observation |
| $U$ (persistent boundary state) | All mutable cross-tick state (counters, credit ledgers, clocks, learned parameters, seeds, epoch indices) | External budget meters, attempt-then-refuse gates, or uncharged wall clocks |
| Installed program / codebook | Fixed public algorithm or codebook independent of realized payload, world, and pilot | Data-dependent tables hidden outside $B$ or $U$ |

### 1.1 Worst-Case versus Test-Distribution Semantics

Every achievability guarantee in this paper is *worst-case* (pointwise) over the adversarial payload $x$, the unknown world parameter $\theta$, and the delayed query index $(i,j)$ or $(g,i)$, unless explicitly stated otherwise. Whenever a probabilistic prior on payloads (such as $X \sim \mathrm{Unif}(\{0,1\}^{nk})$), a prior on worlds (such as uniform $\theta \in \mathbb{Z}_k$), or a dual minimax distribution $\mu_\lambda$ appears in a proof, its role is strictly one of two legitimate mathematical instruments:

1. **Converse instrument:** Since the maximum over inputs/worlds of an expected error cannot be smaller than the average under any test distribution fixed independently of the controller's private coins, lower bounds derived on a uniform or dual test prior automatically lower-bound the worst-case minimax cost.
2. **Channel comparison instrument:** When comparing two early calibration channels (such as $w^A$ and $w^B$ in Theorem 2.7, or co-failure graphs with identical marginals in Section 2.7), a uniform prior on worlds serves to align classical scalar summaries like $I(\theta; Z)$ and MAP accuracy, while the recovery requirement itself remains worst-case over every realized world, payload, and target.

### 1.2 Non-Collapsibility Principles and Notation

Three structural principles unify Sections 2–4:

- *Timing relativity:* Information acquired before an irreversible bottleneck and the identical information acquired after it are not interchangeable; moreover, the marginal quality of a noisy signal does not determine its operational value for forgetting once tail geometry or co-failure structure enters (Section 2).
- *Charged private timing:* Even when data-dependent timing selection is asymptotically useless, privately randomizing the calibration timing decision (while charging the timing bit inside $B$) strictly improves the uniform hard-seal rate–risk frontier (Section 3).
- *Boundary pricing of unused credits:* In sequential problems with pathwise safety constraints, remembering unused measurement credits across time is a genuine boundary-state resource $U$ whose removal shifts asymptotic thresholds and imposes an $\Omega(T)$-state ($\log_2 T - O(1)$ bits) barrier (Section 4).

Throughout, logarithms in entropy and bit rates are base $2$, with binary entropy $h_2(d) = -d\log_2 d - (1-d)\log_2(1-d)$ for $d \in [0,1]$ (taking $0\log_2 0 = 0$), while $\ln$ denotes the natural logarithm. We write $R(d) = 1 - h_2(d)$ on $[0,1/2]$ and $R_+(d) = R(\min\{d,1/2\})$ on $d \ge 0$. Both $R$ and $R_+$ are convex and nonincreasing on their respective domains. For real $u$, we write $(u)_+ = \max\{u,0\}$. For an integer $m \ge 1$, $[m] = \{1,\dots,m\}$ (or $\{0,\dots,m-1\}$ when indexed modulo $m$, as clear from context).

---

## 2. Calibration Timing and Adaptive Side-Reads

In this section we develop the one-failed-track archive theory from `information/README.md` and its structural generalizations.

### 2.1 Protocol and Finite Private-Coin Primitive

Let $n \ge 1$ be the number of frames and $k \ge 2$ the number of tracks indexed by $\mathbb{Z}_k$. The encoder receives an arbitrary binary array $x = (x_{ij}) \in \{0,1\}^{nk}$. A fixed unknown track $\theta \in \mathbb{Z}_k$ becomes completely unreadable after sealing; every world $\theta$ permits every payload $x \in \{0,1\}^{nk}$, and the initial payload reveals nothing about $\theta$.

An optional calibration pilot is $Z = \theta + E \pmod k$, where the additive noise $E$ has known distribution $\Pr(E=e) = w_e$, independent of $x$ and all private coins, and common to the entire $n$-frame archive (not redrawn per frame). In the **early** experiment the encoder observes $(x,Z)$ before sealing a message $M \in \{0,1\}^B$; in the **late** experiment the encoder observes only $x$. After sealing, the true failed track $\theta$ and a single target index $(i,j) \in \{1,\dots,n\} \times \mathbb{Z}_k$ are revealed to the decoder. Crucially, the decoder does *not* receive a free copy of early $Z$ unless $Z$ (or a digest of it) is stored inside $M$.

If $j \ne \theta$, the decoder reads $x_{ij}$ directly. If $j = \theta$, the decoder may make up to $r \in \{0,\dots,k-1\}$ **adaptive exact bit probes** anywhere on the surviving tracks $\mathbb{Z}_k \setminus \{\theta\}$, including across other frames $i' \ne i$. For $r \ge 1$, the worst-case number of live reads including the surviving-target case is at most $r$; $r=0$ is the *target-only* regime. Fresh private randomization is permitted at both encoder and decoder, with no uncharged shared random tape crossing the seal. Pointwise admissibility requires

$$
\max_{x \in \{0,1\}^{nk},  \theta \in \mathbb{Z}_k,  i \in [n],  j \in \mathbb{Z}_k} \Pr(\widehat{x}_{ij} \ne x_{ij}) \le \epsilon,  \qquad  0 < \epsilon < \frac{1}{2}. \tag{1}
$$

We write $N = nk$, $s = r+1$, $L = k-1$, and $K = L/s = (k-1)/(r+1)$.

To ensure every bit of randomization crossing the bottleneck is charged inside $B$, we construct an explicit finite-overhead random-access code (RAC) following Ambainis, Nayak, Ta-Shma, and Vazirani [1], with all seed bits explicitly transmitted.

**Proposition 2.1 (Finite Private-Coin RAC Primitive).** 
For any integer $m \ge 0$ and target error $d \in [0,1/2]$, define the integer width $C(m,d)$ as follows: set $C(0,d)=0$, $C(m,1/2)=0$ (fair coin flip), and $C(m,0)=m$. For $0 < d < 1/2$, set $t = \lfloor md \rfloor - 1$; if $t \le 0$, set $C(m,d)=m$. Otherwise ($t > 0$), define

$$
V = \sum_{j=0}^{t}\binom{m}{j},   \qquad  
  Q = \left\lceil (m\ln 2 + 1) \frac{2^m}{V} \right\rceil,   \qquad  
  J = \left\lceil \frac{(m\ln 2 + \ln m + 1)m^2}{2} \right\rceil, \tag{2}
$$

and set $C(m,d) = \min\{m, \lceil\log_2(JQ)\rceil\}$. Then there exists a fixed public codebook of width $C(m,d)$ (with no free shared randomness) answering any single queried coordinate of any $x \in \{0,1\}^m$ with pointwise error at most $d$, and uniformly over $d \in [0,1/2]$ and $m \ge 1$,

$$
m R(d) \le C(m,d) \le m R(d) + O(\log(m+1)). \tag{3}
$$

*Proof.* For $C(m,d)=m$ or $d=1/2$, achievability is trivial. Assume $t = \lfloor md \rfloor - 1 > 0$ and $JQ < 2^m$ (otherwise $C(m,d)=m$). First, we show existence of a radius-$t$ Hamming cover of $\{0,1\}^m$ with at most $Q$ centers. Sampling $Q$ centers independently and uniformly from $\{0,1\}^m$, a fixed word $y \in \{0,1\}^m$ fails to lie within Hamming distance $t$ of every center with probability $(1 - V/2^m)^Q \le \exp(-Q V / 2^m)$. By the choice of $Q$, $Q V / 2^m \ge m\ln 2 + 1$, so by a union bound over all $2^m$ words the failure probability is at most $2^m \exp(-(m\ln 2 + 1)) = e^{-1} < 1$. Hence a deterministic radius-$t$ cover $\mathcal{C} \subseteq \{0,1\}^m$ of size $|\mathcal{C}| \le Q$ exists; fix one and break ties to nearest centers deterministically.

Second, let $\pi$ be a uniformly random coordinate permutation of $[m]$ and $u \sim \mathrm{Unif}(\{0,1\}^m)$ an independent XOR mask. For any fixed $x \in \{0,1\}^m$ and target index $i \in [m]$, define $\tilde{x} = \pi(x \oplus u)$. Then $\tilde{x}$ is uniformly distributed on $\{0,1\}^m$, and its nearest center $\hat{c} \in \mathcal{C}$ differs from $\tilde{x}$ in at most $t$ coordinates. Because $\pi$ is independent of the mask values modulo permutation and acts transitively on $[m]$, the rotated target position $\pi(i)$ is uniformly distributed on $[m]$ *independently* of $\tilde{x}$ (hence independently of $\tilde{x} \oplus \hat{c}$). Therefore, outputting $\hat{c}_{\pi(i)} \oplus u_i$ errs on $(x,i)$ with probability at most $t/m \le (md - 1)/m = d - 1/m$.

Third, sample $J$ independent pairs $(\pi_1,u_1),\dots,(\pi_J,u_J)$ to form a public roster. For each fixed $(x,i) \in \{0,1\}^m \times [m]$, the empirical error fraction $\bar{e}_J(x,i)$ over the $J$ transformations has expectation $\le d - 1/m$. By Hoeffding's inequality,

$$
\Pr\big(\bar{e}_J(x,i) > d\big)
  \le \Pr\big(\bar{e}_J(x,i) - \mathbb{E}[\bar{e}_J(x,i)] > 1/m\big)
  \le \exp\left(-\frac{2J}{m^2}\right).
$$

Summing over all $m 2^m$ pairs $(x,i)$, our choice $J = \lceil (m\ln 2 + \ln m + 1)m^2 / 2 \rceil$ ensures the union bound is at most $m 2^m \exp(-(m\ln 2 + \ln m + 1)) = e^{-1} < 1$. Thus a deterministic public list of $J$ transformations exists achieving empirical error $\le d$ simultaneously on all $m 2^m$ pairs. The encoder draws $j \in [J]$ uniformly using private coins, computes the nearest center index $c \in [Q]$ for $(\pi_j, u_j)$, and transmits $(j,c)$ inside $M$ using $\lceil \log_2(JQ) \rceil$ bits.

For the asymptotic width bound (3), the lower bound $mR(d)$ follows by testing on $X \sim \mathrm{Unif}(\{0,1\}^m)$: by subadditivity and binary Fano's inequality, $B \ge I(X; M) = m - H(X \mid M) \ge m - \sum_{i=1}^m H(X_i \mid M) \ge m(1 - h_2(d)) = mR(d)$. For the upper bound when $t > 0$, use the standard binomial volume lower bound $V \ge \binom{m}{t} \ge 2^{m h_2(t/m)}/(m+1)$. Thus

$$
\log_2(JQ) \le \log_2 J + \log_2(m\ln 2 + 1) + \log_2(m+1) + m\big(1 - h_2(t/m)\big) + 1.
$$

Since $0 \le d - t/m < 2/m$ and $h_2$ has modulus of continuity $|h_2(d) - h_2(t/m)| \le h_2(2/m)$ on $[0,1/2]$ (as $h_2$ is concave and $h_2(0)=0$), we have $m|h_2(d) - h_2(t/m)| \le m h_2(2/m) = O(\log(m+1))$ (for $m \ge 4$, and bounded $m$ contribute $O(1)$). Since $\log_2 J = O(\log(m+1))$, this gives $C(m,d) \le mR(d) + O(\log(m+1))$. When $t \le 0$ and $0 < d < 1/2$, we have $d < 2/m$, so $mR(d) \ge m(1 - h_2(2/m)) = m - O(\log(m+1))$, and hence $C(m,d) = m \le mR(d) + O(\log(m+1))$ uniformly as well. $\square$

### 2.2 The Adaptive Replay Lemma and Endpoint Rates

To lower-bound $B$ against decoders that make data-dependent adaptive side-reads on surviving tracks, we adapt the random-order recovery-set method of Tamo and Barg [3, Lemma 2.1] to adaptive trees and nonzero distortion, eliminating early-stopping selection bias via deterministic helper padding.

**Lemma 2.2 (Adaptive Replay Lemma).** 
Let $X \sim \mathrm{Unif}(\{0,1\}^{nk})$ be a test input distribution, and fix any subset of coordinates $D \subseteq [n]\times \mathbb{Z}_k$ of size $m \ge 1$. Grant all bits $X_{D^c}$ outside $D$ to a hypothetical reader for free, and set $t = \min(r, m-1)$. For each coordinate $a \in D$, simulate its actual decoder in the hypothetical world where $a$'s track fails, using an independent private tape for each $a$ (conditional on $M$, $z$, and prior disclosures). In an entropy chain-rule expansion along a uniformly random ordering $\Pi$ of $D$, each $a \in D$ can be predicted strictly from $M$, $X_{D^c}$, the values preceding $a$ in $\Pi$, and the simulation tapes on an observable event $E_a$ of exact probability $1/(t+1)$, independent of the prediction error. Consequently, if the average reader error over the members of $D$ is at most $d$,

$$
H(X_D \mid M, X_{D^c}, \text{prior disclosures}, \text{tapes}, \Pi) \le m - \frac{m}{t+1} R_+(d). \tag{4}
$$

*Proof.* Fix the entire payload $X$, sealed message $M$, pilot realization $z$ (if any), prior disclosures determining $D$, and independent reader random tapes $\omega = (\omega_a)_{a \in D}$ for all coordinates. Once $(M, z, \omega_a)$ and the target $a \in D$ (with failed track equal to $a$'s track) are fixed, the decoder reduces to a deterministic binary decision tree $T_a$ querying coordinates in surviving tracks. Disregard any repeated queries and any queries outside $D$ (whose values are already available in $X_{D^c}$). Along its true execution path on $X$, the tree $T_a$ queries at most $t = \min(r, m-1)$ distinct other coordinates inside $D$, say $S_a(X) \subseteq D \setminus \{a\}$ with $|S_a(X)| \le t$.

To eliminate early-stopping bias, deterministically append the first $t - |S_a(X)|$ unused elements of $D \setminus (\{a\} \cup S_a(X))$ in a fixed canonical order on $D$ to form a padded helper set $\widetilde{S}_a(X) \subseteq D \setminus \{a\}$ of cardinality *exactly* $t$. Now draw a fresh uniform permutation $\Pi$ of $D$ independently of $(X, M, z, \omega)$. Let $E_a$ be the event that all $t$ elements of $\widetilde{S}_a(X)$ precede $a$ in the ordering $\Pi$. Since $|\{a\} \cup \widetilde{S}_a(X)| = t+1$ and $\Pi$ induces a uniform relative ordering on any $(t+1)$-subset, the rank of $a$ among $\{a\} \cup \widetilde{S}_a(X)$ is uniform on $\{0,\dots,t\}$, so

$$
\Pr\big(E_a \mid X, M, z, \omega\big) = \frac{1}{t+1}
$$

identically for every fixed $(X, M, z, \omega)$—and hence independently of whether the decoder's prediction $\widehat{X}_a$ equals $X_a$ or not.

Crucially, the event $E_a$ and the prediction $\widehat{X}_a$ (when $E_a$ holds) are *observable strictly from the conditioning prefix* $\mathrm{Pref}_\Pi(a) = (X_{b} : b \prec_\Pi a)$ together with $(M, X_{D^c}, \omega_a)$ in the entropy chain rule:

1. Simulate $T_a$ step by step from the root: whenever $T_a$ queries a coordinate $b \notin D$, supply $X_b$ from $X_{D^c}$; whenever $T_a$ queries $b \in D$, check whether $b \prec_\Pi a$. If not, abort immediately. Otherwise supply $X_b$ from $\mathrm{Pref}_\Pi(a)$ and continue.
2. If $T_a$ reaches a leaf without aborting, identify the set $S \subseteq \mathrm{Pref}_\Pi(a)$ of distinct elements of $D$ queried along this simulated path, append the first $t - |S|$ elements of $D \setminus (\{a\} \cup S)$ in the canonical order, and check whether every padded element lies in $\mathrm{Pref}_\Pi(a)$. Abort if any padded element is absent.

Until an abort, the simulated partial path coincides identically with the true execution path of $T_a$ on $X$ (formally verified in Lean 4 by `EarlyPilot.Tree.replay_exact` and `EarlyPilot.Tree.transcript` in `information/Replay.lean`). Thus, this prefix-only simulator succeeds if and only if $E_a$ occurs, and on $E_a$ it outputs the exact true prediction $\widehat{X}_a$. Notice why unpadded early stopping fails: if $T_a$ stops after $0$ queries when $X$ makes an easy branch and after $2$ queries otherwise, then without padding the replay probability would be $1$ on easy branches and $1/3$ on hard branches, biasing the conditioned error sample (verified as an explicit negative control in `information/audit.py`, where an unpadded branch jumps from $1/3$ to $1/2$).

Now expand the conditional entropy along the random order $\Pi = (\Pi_1,\dots,\Pi_m)$:

$$
\begin{aligned}
H(X_D \mid M, X_{D^c}, \text{prior}, \omega, \Pi)
  &= \sum_{k=1}^{m} H\big(X_{\Pi_k} \mid X_{\Pi_{<k}}, M, X_{D^c}, \text{prior}, \omega, \Pi\big) \\
  &= \sum_{a \in D} \sum_{k=1}^m \Pr(\Pi_k = a)  H\big(X_a \mid \mathrm{Pref}_\Pi(a), M, X_{D^c}, \text{prior}, \omega, \Pi\big).
\end{aligned}
$$

For each $a \in D$, condition further on the prefix-observable indicator $\mathbf{1}_{E_a}$. On $E_a^c$ (probability $t/(t+1)$), the conditional entropy of the binary variable $X_a$ is at most $1$. On $E_a$ (probability $1/(t+1)$), the prefix determines $\widehat{X}_a$, and by independence of $E_a$ from the error event $\{\widehat{X}_a \ne X_a\}$, the conditional error probability given $E_a$ equals the unconditional reader error $d_a = \Pr(\widehat{X}_a \ne X_a)$. By binary Fano's inequality, $H(X_a \mid \mathrm{Pref}_\Pi(a), \dots, E_a = 1) \le h_2(\min\{d_a, 1/2\})$. Summing over $a \in D$ and applying Jensen's inequality to the concave function $x \mapsto h_2(\min\{x,1/2\})$ gives

$$
\begin{aligned}
H(X_D \mid M, X_{D^c}, \text{prior}, \omega, \Pi)
  &\le \sum_{a \in D} \left( \frac{t}{t+1} + \frac{1}{t+1} h_2(\min\{d_a, 1/2\}) \right) \\
  &\le m - \frac{m}{t+1} R_+\left(\frac{1}{m}\sum_{a\in D} d_a\right)
   \le m - \frac{m}{t+1} R_+(d),
\end{aligned}
$$

where the last step uses monotonicity of $R_+$ and the hypothesis $\frac{1}{m}\sum_{a\in D} d_a \le d$. $\square$

**Corollary 2.3 (Late and Perfect-Early Endpoints).** 
In the late-only protocol ($Z$ absent) and perfect-early protocol ($Z = \theta$),

$$
\frac{nk}{r+1} R(\epsilon) \le B_{\mathrm{late}} \le C\left(\left\lceil\frac{nk}{r+1}\right\rceil,\epsilon\right),
    \qquad  
  n R(\epsilon) \le B_{\mathrm{perfect}} \le C(n,\epsilon). \tag{5}
$$

In particular, at zero error ($\epsilon=0$), $B_{\mathrm{late}} = \lceil nk/(r+1)\rceil$ and $B_{\mathrm{perfect}} = n$.

*Proof.* For $B_{\mathrm{late}}$, take $D$ to be all $N=nk$ coordinates in Lemma 2.2 with $t = \min(r, N-1) = r$ (since $r \le k-1 \le nk-1$ for $n \ge 1$). Since $X \sim \mathrm{Unif}(\{0,1\}^{nk})$ is independent of $\omega$ and $\Pi$, $H(X \mid M) \ge H(X \mid M, \omega, \Pi) \le nk - \frac{nk}{r+1} R(\epsilon)$, giving $B_{\mathrm{late}} \ge I(X;M) \ge \frac{nk}{r+1}R(\epsilon)$. For the upper bound, order all $nk$ cells in time-major order $(1,0),\dots,(1,k-1),(2,0),\dots,(n,k-1)$ and partition them into $m = \lceil nk/(r+1)\rceil$ consecutive blocks of size $s = r+1$ (padding the final block with known zeros if $s \nmid nk$). Because $s \le k$, no block can contain the same track index twice; hence if track $\theta$ fails, at most one cell in any block is lost, and its remaining at most $r$ cells lie on distinct surviving tracks. Storing the $m$-bit vector of block XOR parities via the private-coin RAC primitive (Proposition 2.1) at distortion $\epsilon$ costs $C(m,\epsilon)$ bits. To decode a lost cell $x_{ij}$, the decoder queries its block parity at error $\le \epsilon$ and reads the at most $r$ surviving mates in its block, returning their XOR (parity error transfers one-to-one, verified by `EarlyPilot.parity_transfer`).

For $B_{\mathrm{perfect}}$, taking $D$ to be the $n$ cells of a fixed track $\theta_0$ and granting $X_{D^c}$ gives $t=0$ (no surviving reads on $\theta_0$ can probe $\theta_0$) and $B_{\mathrm{perfect}} \ge nR(\epsilon)$. Conversely, since the encoder knows $\theta$, it compresses only the $n$-bit track $x_{\cdot,\theta}$ using $C(n,\epsilon)$ bits; the decoder knows $\theta$ after sealing and reads the RAC directly. $\square$

### 2.3 General Calibration Profiles

Now consider a general early calibration noise law $\Pr(E = e) = w_e$ on $\mathbb{Z}_k$. For each pilot outcome $z \in \mathbb{Z}_k$ with $\Pr(Z=z)>0$ and each candidate failed track $j \in \mathbb{Z}_k$, let $d_{z,j}$ be the average bit error over the $n$ cells of track $j$ under $X \sim \mathrm{Unif}(\{0,1\}^{nk})$ when $Z=z$ and $\theta=j$, relaxed to $\min\{d_{z,j}, 1/2\}$ (a fair guess only lowers conditional error above $1/2$). For $\Pr(Z=z)=0$, set $d_{z,j}=1/2$. Define the offset-averaged error $d_e = k^{-1}\sum_{z\in\mathbb{Z}_k} d_{z, z-e}$ (indices modulo $k$). Averaging pointwise admissibility (1) first over uniform $X$ and frame $i \in [n]$, and then over uniform $\theta \in \mathbb{Z}_k$ (for which $Z = \theta + E$ is uniform and $\Pr(\theta = z - e \mid Z = z) = w_e$), yields

$$
\sum_{e \in \mathbb{Z}_k} w_e d_e \le \epsilon. \tag{6}
$$

**Proposition 2.4 (General-Profile Bounds for $r=0$ and $r>0$).** 
Let $0 \le d_e \le 1/2$ range over $[0,1/2]^k$ subject to $\sum_{e\in\mathbb{Z}_k} w_e d_e \le \epsilon$.

1. When $r=0$ (target-only), the minimum archive width satisfies

    
$$
n \min_{\sum w_e d_e \le \epsilon} \sum_{e\in\mathbb{Z}_k} R(d_e)
        \le B_{\mathrm{early}}
        \le \lceil \log_2 k \rceil + \min_{\sum w_e d_e \le \epsilon} \sum_{e\in\mathbb{Z}_k} C(n, d_e).
$$

      At any nontrivial interior optimum, the KKT conditions yield $d_e = 1/(1 + 2^{\lambda w_e})$ (ignoring $w_e = 0$ tracks, which take $d_e=1/2$) with $\lambda > 0$ chosen for equality in (6).
2. When $r > 0$, any admissible encoder satisfies

    
$$
\frac{B_{\mathrm{early}}}{n} \ge \min_{\sum w_e d_e \le \epsilon} \max\left\{ \max_{e \in \mathbb{Z}_k} R(d_e),  \frac{1}{r+1} \sum_{e \in \mathbb{Z}_k} R(d_e) \right\},
$$

      and sorting offsets by decreasing $R(d_e)$ into consecutive parity groups of size at most $s = r+1$ gives an upper bound within a factor of $2$ of this lower bound plus $O(\lceil k/s\rceil \log(n+1) + \log k)$ coding overhead.

*Proof.* For the lower bound, fix $z \in \mathbb{Z}_k$. For any subset of offsets $F \subseteq \mathbb{Z}_k$, grant all tracks outside $D_z(F) = [n] \times \{z - e : e \in F\}$ for free. Applying Lemma 2.2 to $D_z(F)$ (and retaining the individual track error terms $d_{z,z-e}$ prior to Jensen inside each track) gives $H(X_{D_z(F)} \mid M, X_{D_z(F)^c}, Z=z) \le n|F| - \frac{n}{s}\sum_{e\in F} R(d_{z,z-e})$, where $s=r+1$ (or $s=1$ when $|F|=1$, since a single track has no surviving cells of its own). Subtracting from $n|F|$ and averaging over uniform $z$ by convexity of $R$ yields

$$
\frac{B_{\mathrm{early}}}{n} \ge \frac{I(X; M \mid Z)}{n} \ge \max\left\{ \max_{e\in\mathbb{Z}_k} R(d_e),  \frac{1}{r+1}\sum_{e\in\mathbb{Z}_k} R(d_e) \right\}.
$$

For $r=0$, $F = \mathbb{Z}_k$ gives $\sum_e R(d_e)$ directly; solving the convex program $\min \sum_e (1 - h_2(d_e))$ subject to $\sum_e w_e d_e \le \epsilon$ with multiplier $\lambda \ge 0$ sets $-h_2'(d_e) + \lambda w_e = \log_2\frac{d_e}{1-d_e} + \lambda w_e = 0$, giving $d_e = 1/(1+2^{\lambda w_e})$. Coding each track $z-e$ separately with $C(n,d_e)$ bits and transmitting $z$ ($\lceil\log_2 k\rceil$ bits) matches the lower bound up to $O(k\log(n+1)+\log k)$.

For $r > 0$, sort the offsets $e_1,\dots,e_k$ so that $R(d_{e_1}) \ge R(d_{e_2}) \ge \dots \ge R(d_{e_k})$, and partition them into $g = \lceil k/s\rceil$ consecutive groups $G_1,\dots,G_g$ of size at most $s = r+1$. In group $G_j$, store the framewise parity of its tracks at distortion $d^*_j = \min_{e\in G_j} d_e$ (the largest rate $R(d^*_j) = \max_{e\in G_j} R(d_e)$ in $G_j$) using $C(n, d^*_j)$ bits, plus $\lceil\log_2 k\rceil$ bits for $z$. When $\theta = z - e$ with $e \in G_j$, the decoder reads the at most $r$ surviving tracks in $G_j$ and recovers $x_{i,\theta}$ with error $\le d^*_j \le d_e$, meeting pointwise risk $\sum_e w_e d_e \le \epsilon$. Because $R(d^*_1) = \max_e R(d_e)$ and each subsequent group maximum $R(d^*_j)$ ($j \ge 2$) is at most the average of $R(d_e)$ over the preceding full group $G_{j-1}$ of size $s$, we obtain

$$
\sum_{j=1}^{g} R(d^*_j) \le \max_{e\in\mathbb{Z}_k} R(d_e) + \frac{1}{s}\sum_{e\in\mathbb{Z}_k} R(d_e) \le 2 \max\left\{\max_e R(d_e),  \frac{1}{s}\sum_e R(d_e)\right\},
$$

proving the factor-$2$ approximation up to the $O(\lceil k/s\rceil \log(n+1) + \log k)$ RAC overhead. $\square$

### 2.4 Two-Group Converse and Sharp Crossover at $p = 2\epsilon$

We now specialize to the symmetric noisy early pilot $w_0 = 1 - p$ and $w_e = p / L$ for $e \ne 0$, where $p \in [0,1]$, $L = k-1$, $s = r+1$, $K = L/s$, and $0 \le r \le k-2$ (recall $r=k-1$ collapses to $n R(\epsilon)$ even without an early pilot). Define the feasible error domain

$$
\mathcal{D} = \big\{(u,v) \in [0,1/2]^2 : (1-p)u + p v \le \epsilon\big\}.
$$

**Theorem 2.5 (Two-Group Converse and Exact Phase Transition).** 
Let $0 \le r \le k-2$. Every admissible early-pilot encoder induces a *single common pair* $(u,v) \in \mathcal{D}$ (representing averaged predicted-track error $u = k^{-1}\sum_z d_{z,z}$ and averaged off-track error $v = (kL)^{-1}\sum_z \sum_{j\ne z} d_{z,j}$) satisfying

$$
\frac{B_{\mathrm{early}}}{n} \ge \max\left\{ R(\epsilon),  K R(v),  R(u) + \frac{L-r}{s} R_+\left(\frac{L v}{L-r}\right) \right\}, \tag{7}
$$

while conversely

$$
B_{\mathrm{early}} \le \lceil \log_2 k \rceil + \min_{(u,v) \in \mathcal{D}} \left[ C(n, u) + C\left(\left\lceil \frac{nL}{s} \right\rceil, v\right) \right]. \tag{8}
$$

Fixing $\epsilon \in (0, 1/2)$ and letting $K = (k-1)/(r+1) \to \infty$ (where $r$ may grow with $k$) while $\log(nk) = o(n)$, the minimum sealed width exhibits a sharp phase transition at $p = 2\epsilon$:

$$
\begin{aligned}
0 \le p < 2\epsilon \text{ fixed}:&  \qquad   \frac{B_{\mathrm{early}}}{n} \longrightarrow R\left(\frac{\epsilon - p/2}{1-p}\right), \\
  p = 2\epsilon + \frac{c}{\sqrt{K}},\ c \in \mathbb{R} \text{ fixed}:&  \qquad   \frac{B_{\mathrm{early}}}{n} \longrightarrow 1 + \frac{(\max\{c,0\})^2}{8\epsilon^2 \ln 2}, \\
  2\epsilon < p \le 1 \text{ fixed}:&  \qquad   \frac{B_{\mathrm{early}}}{nK} \longrightarrow R\left(\frac{\epsilon}{p}\right).
\end{aligned}
$$

Furthermore, uniformly for all $p \in [0,1]$ (whenever $\log(nk) = O(n)$), $B_{\mathrm{early}} = \Theta_\epsilon\big(n[1 + K(p - 2\epsilon)_+^2]\big)$.

*Proof.* For the upper bound (8), given $(u,v) \in \mathcal{D}$, the encoder transmits $Z$ ($\lceil \log_2 k\rceil$ bits), compresses the $n$ bits of predicted track $Z$ at error $u$ via $C(n,u)$ bits, and arranges the $nL$ bits of the remaining $L$ tracks in time-major cyclic order, grouping them into $\lceil nL/s \rceil$ parity blocks of size at most $s = r+1$ (each containing distinct tracks since $s \le k-1 = L$) and storing their parities at error $v$ via a single RAC of width $C(\lceil nL/s\rceil, v)$. If $\theta = Z$, the decoder uses the predicted-track RAC (error $\le u$); if $\theta \ne Z$, the decoder reads the at most $r$ surviving mates in the target's parity group and XORs with the group parity RAC (error $\le v$). Total pointwise error is at most $(1-p)u + pv \le \epsilon$.

For the lower bound (7), test on $X \sim \mathrm{Unif}(\{0,1\}^{nk})$. Set $u_z = d_{z,z}$ and $v_z = L^{-1}\sum_{j\ne z} d_{z,j}$, so $u = k^{-1}\sum_z u_z$, $v = k^{-1}\sum_z v_z$, and $(1-p)u + pv \le \epsilon$ by (6). The first term $R(\epsilon)$ follows from Corollary 2.3 (perfect early calibration dominates any noisy pilot). The second term $KR(v)$ follows from Proposition 2.4 with $F = \mathbb{Z}_k \setminus \{0\}$ (granting the predicted track $Z=z$ for free and applying Lemma 2.2 to the $nL$ off-track cells, giving $B/n \ge (L/s) R(v) = KR(v)$).

The third term requires a three-phase **adaptive disclosure** argument. Fix $z \in \mathbb{Z}_k$ and independent reader tapes $\omega = (\omega_a)$ for every cell. Rearrange the entire $nk$-bit payload $X$ conditionally on $(M, Z=z, \omega)$ in three phases:

1. *Phase 1 (Predicted-track simulation):* Sequentially simulate all $n$ readers of the predicted track $z$ under the hypothesis $\theta = z$. Whenever a reader queries an off-track cell not yet disclosed, disclose its value and reuse previously disclosed values for any repeat or cross-reader hit. Since each of the $n$ readers makes at most $r$ queries, this discloses at most $nr$ distinct off-track cells. Pad the disclosed list with unused off-track cells in a fixed canonical order to reach *exactly* $nr$ bits. Crucially, each next queried address is a deterministic function of $(M, z, \omega)$ and the already-disclosed values (verified in Lean 4 by `EarlyPilot.Tree.injective_disclosure`), so the resulting transcript $Y^{(1)}$ has conditional entropy $H(Y^{(1)} \mid M, Z=z, \omega) \le nr$.
2. *Phase 2 (Predicted-track values):* Disclose all $n$ bits $Y^{(2)}$ of the predicted track $z$. Since Phase 1 already executed all $n$ readers for $\theta=z$, every bit $x_{i,z}$ has a known prediction from $(M, z, \omega, Y^{(1)})$ with average error $u_z$, so $H(Y^{(2)} \mid M, Z=z, \omega, Y^{(1)}) \le n h_2(u_z)$.
3. *Phase 3 (Residual off-track replay):* Let $D$ be the remaining $m = n(L-r)$ undisclosed off-track cells. Draw a fresh uniform ordering $\Pi$ of $D$ and apply Lemma 2.2 (granting $Y^{(1)}, Y^{(2)}$ to the residual readers for free, and padding each reader's residual path using only unused cells of $D$ to $\min(r, m-1) \le r$). For every realization of $(X, \omega)$, the number of errors over the $m$ cells in $D$ is at most the total number of errors across all $nL$ off-track cells, so the average reader error on $D$ is at most $nL v_z / m = L v_z / (L-r)$. By Lemma 2.2,

    
$$
H(X_D \mid M, Z=z, \omega, Y^{(1)}, Y^{(2)}, \Pi) \le m - \frac{m}{s} R_+\left(\frac{L v_z}{L-r}\right).
$$

Because $(Y^{(1)}, Y^{(2)}, X_D)$ is a bijective (deterministic-index) rearrangement of $X$ given $(M, Z=z, \omega, \Pi)$, we have $H(X \mid M, Z=z) \le nr + n h_2(u_z) + n(L-r) - \frac{n(L-r)}{s} R_+\big(\frac{L v_z}{L-r}\big)$. Subtracting from $nk = n + nr + n(L-r)$ gives

$$
\frac{I(X; M \mid Z=z)}{n} \ge \big(1 - h_2(u_z)\big) + \frac{L-r}{s} R_+\left(\frac{L v_z}{L-r}\right) = R(u_z) + \frac{L-r}{s} R_+\left(\frac{L v_z}{L-r}\right).
$$

Averaging over $z$ and using convexity of $R$ and $R_+$ yields (7).

We now derive the three limits (9)–(9) as $K \to \infty$ with $\log(nk) = o(n)$:

- *Subcritical ($0 \le p < 2\epsilon$):* Setting $v = 1/2$ and $u = (\epsilon - p/2)/(1-p) \in (0, 1/2)$ in (8) gives $\limsup B_{\mathrm{early}}/n \le R((\epsilon - p/2)/(1-p))$. Conversely, any sequence achieving a bounded rate $B/n = O(1)$ forces $K R(v) \le B/n \implies R(v) \to 0 \implies v \to 1/2$. Then $(1-p)u + pv \le \epsilon$ forces $\liminf u \ge (\epsilon - p/2)/(1-p)$ (if bounded away, $(1-p)u + pv$ would approach $> \epsilon$ or violate the constraint), so the third term $R(u)$ in (7) lower-bounds $\liminf B/n$ by $R((\epsilon - p/2)/(1-p))$.
- *Critical scaling window ($p = 2\epsilon + c/\sqrt{K}$):* Set $u = 0$ and $v = \min(1/2, \epsilon/p)$ in (8). When $c \le 0$, $p \le 2\epsilon$ so $v = 1/2$ and $B/n \le 1 + o(1)$. When $c > 0$,

    
$$
\frac{\epsilon}{p} = \frac{1}{2 + c/(\epsilon\sqrt{K})} = \frac{1}{2} - \frac{c}{4\epsilon\sqrt{K}} + O\left(\frac{1}{K}\right).
$$

      Using the quadratic Taylor expansion $R(1/2 - t) = 1 - h_2(1/2 - t) = \frac{2t^2}{\ln 2} + O(t^4)$ gives

    
$$
K R(v) = K \cdot \frac{2}{\ln 2}\left(\frac{c}{4\epsilon\sqrt{K}} + O\left(\frac{1}{K}\right)\right)^2 = \frac{c^2}{8\epsilon^2 \ln 2} + O(K^{-1/2}),
$$

      yielding $\limsup B_{\mathrm{early}}/n \le 1 + (\max\{c,0\})^2/(8\epsilon^2\ln 2)$. For the matching lower bound, any bounded-rate sequence still satisfies $v \to 1/2$ (by $KR(v) \le B/n$). Since $p \to 2\epsilon < 1$, $(1-p)u + pv \le \epsilon$ forces $u \to 0$, so $R(u) \to 1$. For $c \le 0$, $R(u) \to 1$ suffices. For $c > 0$, notice that $r/L = (s-1)/L \le s/L = 1/K$, so the adaptive inflation factor $(1 - r/L)^{-1}$ satisfies

    
$$
\frac{L v}{L-r} \le \frac{\epsilon}{p(1-r/L)} = \left(\frac{1}{2} - \frac{c}{4\epsilon\sqrt{K}} + O(K^{-1})\right)\left(1 + O(K^{-1})\right) = \frac{1}{2} - \frac{c}{4\epsilon\sqrt{K}} + O(K^{-1}).
$$

      Thus the $O(1/K)$ adaptive helper inflation is strictly smaller than the $\Theta(1/\sqrt{K})$ transition width. Since $(L-r)/s = K - r/s = K - O(1)$, the third term of (7) gives

    
$$
R(u) + \frac{L-r}{s} R_+\left(\frac{L v}{L-r}\right) \ge (1 - o(1)) + \big(K - O(1)\big)\left(\frac{c^2}{8\epsilon^2 K \ln 2} - O(K^{-3/2})\right) \longrightarrow 1 + \frac{c^2}{8\epsilon^2 \ln 2}.
$$

- *Supercritical ($2\epsilon < p \le 1$):* Choose $u = 0$ and $v = \epsilon/p < 1/2$ in (8) for $\limsup B/(nK) \le R(\epsilon/p)$. Conversely, $u \ge 0$ forces $pv \le \epsilon$, i.e. $v \le \epsilon/p$, so $KR(v) \ge KR(\epsilon/p)$ in (7).

Finally, for uniform order $\Theta_\epsilon(n[1 + K(p-2\epsilon)_+^2])$, the lower bound uses $\max\{R(\epsilon), KR_+(\epsilon/p)\}$ and the upper bound uses $u=0$, $v=\min(1/2, \epsilon/p)$ together with the elementary sandwich $c_1(\epsilon) (p - 2\epsilon)_+^2 \le R_+(\epsilon/p) \le c_2(\epsilon)(p-2\epsilon)_+^2$ on $[0,1]$ for fixed $\epsilon \in (0,1/2)$. $\square$

**Remark 2.6 (Role of the Additive Constant $1$ in the Critical Window).** A naive global averaging argument applies Lemma 2.2 once to all $nk$ cells, yielding $K R(\epsilon/p)$ without the additive $+1$ term. The three-phase adaptive disclosure converse captures the $+1$ bit/frame needed to protect the single predicted failed track $Z$, which carries vanishing weight $1/k$ globally yet cannot be repaired by adaptive side-reads when $\theta = Z$.

### 2.5 Equal Mutual Information, Equal MAP Accuracy, Polynomially Different Memory

**Theorem 2.7 (Failure of Scalar Information Summaries).** 
Fix $0 < \epsilon < 1/4$, $0 < a < 4\epsilon$, and $m = \lfloor k^a \rfloor$. For all sufficiently large $k$, consider two additive pilot laws $Z^A = \theta + E^A \pmod k$ and $Z^B = \theta + E^B \pmod k$ on $\mathbb{Z}_k$:

$$
w^A = \Big(\frac{1}{2},  \underbrace{\frac{1}{2m},\dots,\frac{1}{2m}}_{m},  0,\dots,0\Big),
    \qquad  
  w^B = \Big(\frac{1}{2},  \frac{1}{2}-q,  \underbrace{\frac{q}{k-2},\dots,\frac{q}{k-2}}_{k-2}\Big), \tag{10}
$$

where $q \in (0, 1/2)$ lies on the increasing branch solving $h_2(2q) + 2q\log_2(k-2) = \log_2 m$ (so $q \to a/2 < 2\epsilon$ as $k\to\infty$). Then:

1. Under a uniform world prior $\theta \sim \mathrm{Unif}(\mathbb{Z}_k)$, both pilots have *identical* Shannon mutual information

    
$$
I(\theta; Z^A) = I(\theta; Z^B) = \log_2 k - 1 - \frac{1}{2}\log_2 m
$$

      and *identical* optimal worst-world exact MAP identification probability $1/2$.
2. Yet for fixed $r$ and $\log k = O(n)$,

    
$$
B_A \ge \frac{nm}{r+1} R(2\epsilon),   \qquad  
        B_B \le \lceil\log_2 k\rceil + \begin{cases} 2n & \text{if } r=0,\\ n & \text{if } r \ge 1, \end{cases}
$$

      yielding a polynomial sealed-memory separation $B_A / B_B = \Theta_\epsilon(k^a)$ (and for growing $r = o(m)$, a separation of order $\Theta_\epsilon(m/(r+1))$).

*Proof.* First verify existence and asymptotics of $q$: define $\psi(q) = h_2(2q) + 2q\log_2(k-2)$ for $0 \le 2q \le (k-2)/(k-1)$. Notice that $\psi'(q) = 2\log_2\frac{1-2q}{2q} + 2\log_2(k-2) = 2\log_2\frac{(1-2q)(k-2)}{2q} \ge 0$ on $2q \le (k-2)/(k-1)$, so $\psi$ is strictly increasing from $\psi(0)=0$ to $\psi(\frac{k-2}{2(k-1)}) = \log_2(k-1)$. Since $0 < a < 4\epsilon < 1$, for large $k$ we have $\log_2 m = a\log_2 k + O(1) < \log_2(k-1)$, so a unique solution $q \in (0, \frac{k-2}{2(k-1)})$ exists. Dividing by $\log_2 k$ gives $2q = \frac{\log_2 m - h_2(2q)}{\log_2(k-2)} \to a$, hence $q \to a/2 < 2\epsilon$.

For (1), under $\theta \sim \mathrm{Unif}(\mathbb{Z}_k)$, both $Z^A$ and $Z^B$ are uniform on $\mathbb{Z}_k$, so $I(\theta; Z) = H(Z) - H(E) = \log_2 k - H(w)$. Direct calculation gives

$$
H(w^A) = -\frac{1}{2}\log_2\frac{1}{2} - m\cdot \frac{1}{2m}\log_2\frac{1}{2m} = \frac{1}{2} + \frac{1}{2}(1 + \log_2 m) = 1 + \frac{1}{2}\log_2 m,
$$

and since $1/2 - q > 0$ for large $k$ (as $q \to a/2 < 1/2$), decomposing $w^B$ into the two-atom event $\{0,1\}$ (mass $1-q$) versus tail $\{2,\dots,k-1\}$ (mass $q$) or $\{0\}$ vs. $\{1,\dots,k-1\}$ directly gives

$$
H(w^B) = 1 + \frac{1}{2}h_2(2q) + q\log_2(k-2) = 1 + \frac{1}{2}\big(h_2(2q) + 2q\log_2(k-2)\big) = 1 + \frac{1}{2}\log_2 m = H(w^A).
$$

For optimal worst-world identification success, outputting $\widehat{\theta} = Z$ achieves $\Pr(\widehat{\theta}=\theta) = w_0 = 1/2$ for every $\theta \in \mathbb{Z}_k$. Conversely, any estimator $\widehat{\theta}(Z)$ has average accuracy under uniform $\theta$ bounded by $\max_e w_e = 1/2$ (since $q \to a/2 < 1/2$, the largest atom in both $w^A$ and $w^B$ is $1/2$), so worst-world accuracy cannot exceed $1/2$.

For (2), under Pilot $A$, admissibility (6) implies $\frac{1}{2}d_0 + \frac{1}{2m}\sum_{e=1}^m d_e \le \epsilon$, whence $\frac{1}{m}\sum_{e=1}^m d_e \le 2\epsilon$. Applying Proposition 2.4 with $F = \{1,\dots,m\}$ (revealing all tracks outside $\{z-1,\dots,z-m\}$ for free) gives $B_A \ge \frac{nm}{r+1} R(2\epsilon)$. Conversely, for $r < m$, saving $Z$, the predicted track $x_{\cdot,Z}$, and grouped parities of size $r+1$ over the $m$ alternative tracks at distortion $2\epsilon$ gives $B_A \le \lceil\log_2 k\rceil + n + C(\lceil nm/(r+1)\rceil, 2\epsilon)$.

Under Pilot $B$, the encoder transmits $Z$ ($\lceil\log_2 k\rceil$ bits). If $r = 0$, it stores both top candidate tracks $x_{\cdot,Z}$ and $x_{\cdot,Z-1}$ verbatim ($2n$ bits); if $r \ge 1$, it stores only their framewise XOR $x_{\cdot,Z} \oplus x_{\cdot,Z-1}$ ($n$ bits), because when $\theta \in \{Z, Z-1\}$ the other candidate track survives and can be read in $1 \le r$ live probes. For every fixed world $\theta \in \mathbb{Z}_k$ and payload $x$, the offset $E^B = Z - \theta$ lies in $\{0,1\}$ with probability $1-q$ (allowing exact recovery of $x_{i,\theta}$ from the saved bits and at most one surviving probe) and lies in $\{2,\dots,k-1\}$ with probability $q$, on which the decoder outputs a fair coin guess (error $1/2$). Consequently, for *every* fixed $\theta, x, i, j$, the decoding error probability equals $q/2$. Since $q \to a/2 < 2\epsilon$, for all large $k$ we have $q/2 \le \epsilon$. Thus $B_B \le \lceil\log_2 k\rceil + 2n$ (or $+n$ when $r \ge 1$), while $B_B \ge n R(\epsilon)$ by Corollary 2.3. Dividing gives $B_A / B_B = \Theta_\epsilon(k^a)$ at fixed $r$ and $\log k = O(n)$. $\square$

### 2.6 Worked Finite Witness and Unknown-Horizon Streaming

**Proposition 2.8 (Finite $49 \to 21$ Bit Witness, `information/audit.py`).** 
At $n = k = 7$, $r = 2$, and symmetric noisy pilot error $p = 1/2$, an explicit controller compresses $49$ payload bits into exactly **21 sealed bits** with exact worst-case error $1/16$ on every missing coordinate across all $2^{49}$ binary arrays and all $7$ worlds.

*Proof.* The encoder transmits $Z \in \mathbb{Z}_7$ ($3$ bits) and the predicted track $x_{\cdot,Z}$ verbatim ($7$ bits). The remaining $n(k-1) = 7 \times 6 = 42$ off-track cells are grouped in time-major order into $14$ triple parities of size $s = r+1 = 3$ (since $3 \le 6$, no triple repeats a track). Partition these $14$ parities into two $7$-bit vectors $v^{(1)}, v^{(2)} \in \{0,1\}^7$. The encoder draws *one* uniformly random $3$-bit dither seed $s_0 \in \{0,\dots,7\}$, transmits $s_0$ inside the seal ($3$ bits), and encodes each $v^{(\ell)}$ ($4$ bits each, $8$ bits total) as follows:

1. For a $7$-bit vector $v \in \{0,1\}^7$, define the $[7,4,3]$ Hamming syndrome $S(v) = \bigoplus_{t=1}^{7} v_t \cdot t \in \{0,\dots,7\}$ (identifying $0,\dots,7$ with $\{0,1\}^3$, where $0$ is the zero vector).
2. Flip bit $s_0$ of $v$ (if $s_0 = 0$, flip nothing) to form $w = v \oplus e_{s_0}$.
3. Compute $j = S(w) \in \{0,\dots,7\}$ and flip bit $j$ of $w$ to form the zero-syndrome Hamming codeword $c = w \oplus e_j$. Store the $4$ non-syndrome (information) coordinates of $c$.

Total sealed width is $3 + 7 + 4 + 4 + 3 = 21$ bits. To decode a missing bit when $\theta = Z$, the decoder reads $x_{\cdot,Z}$ directly from the seal (error $0$). When $\theta \ne Z$, the decoder identifies which $v^{(\ell)}$ and coordinate $t \in \{1,\dots,7\}$ holds the target's triple parity, reconstructs $c$ from the $4$ stored bits using the Hamming parity-check equations, undoes the first flip to output $\hat{v} = c \oplus e_{s_0}$, and XORs $\hat{v}_t$ with the $r=2$ surviving bits of that triple.

By linearity of $S$ over $\mathbb{F}_2^3$, $S(w) = S(v) \oplus s_0$ and $S(c) = 0$. The reconstructed estimate $\hat{v} = (v \oplus e_{s_0} \oplus e_{S(w)}) \oplus e_{s_0} = v \oplus e_{S(v) \oplus s_0}$ differs from $v$ at the single coordinate $S(v) \oplus s_0$ (or at no coordinate if $S(v) \oplus s_0 = 0$). Because $s_0 \sim \mathrm{Unif}(\{0,\dots,7\})$ independently of $v$, $S(v) \oplus s_0$ is uniform on $\{0,\dots,7\}$ for *every* fixed $v \in \{0,1\}^7$, so $\Pr(\hat{v}_t \ne v_t) = 1/8$ identically for every $t \in \{1,\dots,7\}$. Since $\Pr(\theta \ne Z) = p = 1/2$, the overall worst-case error on every missing cell is $(1/2)(1/8) = 1/16$. (Conversely, fixing $s_0 = 0$ makes coordinate $S(v)$ err with probability $1$ on that parity.) Note that reusing $s_0$ across $v^{(1)}$ and $v^{(2)}$ correlates errors across queries, which is admissible under the single-query contract. $\square$

**Proposition 2.9 (Unknown-Horizon Streaming Overhead).** 
For fixed $k,r$ and a fixed early-pilot operating point $(p, \epsilon)$, if frames arrive in a stream of unknown final length $n$, partitioning time into completed blocks of lengths $1, 2, 3, \dots$, applying the two-group primitive of Theorem 2.5 to each completed block, and keeping the current incomplete block raw achieves the asymptotic rate of Theorem 2.5 with worst-case pointwise risk $\le \epsilon$ at every externally chosen stop $n$, at total sealed overhead $O(\sqrt{n}\log(n+1))$ bits.

*Proof.* At frame $n$, the number of completed blocks $m$ satisfies $m(m+1)/2 \le n < (m+1)(m+2)/2$, so $m = \Theta(\sqrt{n})$. The incomplete buffer holds at most $k(m+1) = O(\sqrt{n})$ raw bits (yielding error $0$ if queried), and the $m$ completed blocks incur $O(\log(j+1))$ RAC overhead per block $j \le m$, summing to $\sum_{j=1}^m O(\log(j+1)) = O(\sqrt{n}\log(n+1))$ bits (plus $O(\log n)$ length/index counters). Note that this bounds sealed bits, not transient codebook-synthesis compute. $\square$

> **Figure 1 (PDF vector figure):** Three canonical phase phenomena established in Paper 01: (a) the sharp early-pilot storage transition at $p=2\epsilon$ (Theorem 2.5); (b) private timing randomization beating both fixed early and fixed late timing under a uniform hard seal budget ($d=4$, $p=0.01$, $\epsilon=0.035$, $q=0.42$; Theorem 3.4); (c) qualitative vanishing-error threshold shift from $R=3/4$ (growing credit bank) to $R=7/8$ (finite autonomous state) at $\kappa=1/4$, $\beta=1$, $a=1/16$, $m=2$ (Corollary 4.3).

### 2.7 Structural Extensions of the Information Model

The single-track archive model generalizes in five orthogonal directions documented in `information/`; their exact bounds and relationships are summarized in Table 2. Below we state and prove the core structural theorems for each extension.

**Theorem 2.10 (Co-Failure Graphs and Equal-Marginal Separation, `COFAILURE.md`).** 
Let $F = \{i,j\}$ be a pair of simultaneously failing tracks drawn from the nonempty edge set of a public simple graph $G$ on $[k]$, and let $G'$ be the induced subgraph on nonisolated tracks with $\chi = \chi(G')$.

1. At $n=1$ with all surviving bits accessible: (a) zero-error recovery requires and achieves exactly $B_0 = \lceil\log_2(\chi+1)\rceil$ bits; (b) for fixed $0<\epsilon<1/2$ with private coins and counted seed state, $B_\epsilon = \log_2\log_2\chi + O_\epsilon(1)$.
2. For general $n \ge 1$ and $r \ge 0$ adaptive surviving-track reads, setting $s_* = \min(r+1, k)$, the complete co-failure graph $K_k$ requires $B_{\mathrm{all}} = \Theta_\epsilon(nk/s_* + 1 + \log_2\log_2 k)$, whereas a perfect-matching co-failure graph (even $k$, identical marginal track failure probability $2/k$) requires $B_{\mathrm{match}} = \Theta_\epsilon(nk/s_*)$.
3. At $r=1$ and $\epsilon=0$, setting $N' = n|V(G')|$, exact minimum width is $B_0 = N' - \Gamma$, where $\Gamma$ is the maximum number of disjoint legal pairs (distinct tracks not sharing an edge of $G'$) and legal triples (three distinct tracks).

*Proof.* For (1a), on the zero archive $0$ and unit vectors $e_i$ ($i \in V(G')$), any edge $\{i,j\} \in E(G')$ makes $e_i$ and $e_j$ coincide on all surviving tracks while differing on target $i$, and similarly $0$ differs from $e_i$ on $i$. Thus $\{M(e_i)\}$ must be a proper $\chi$-coloring avoiding $M(0)$, giving $2^{B_0} \ge \chi+1$. Conversely, assigning each color a distinct nonzero vector in $\mathbb{F}_2^{B_0}$ and storing the linear syndrome separates every pair of columns (two distinct nonzero binary vectors are linearly independent).

For (1b), let $P_i$ be the unconditional distribution of the counted message $M(e_i)$. Any $\{i,j\}\in E(G')$ forces $\operatorname{TV}(P_i,P_j) \ge \Delta := 1 - 2\epsilon$ since the decoder distinguishes $e_i$ from $e_j$ given all survivors. Quantizing $P_i$ into compositions $(\lfloor T P_i(m)\rfloor)_{m\in[Q]}$ with $Q=2^B$ and $T = \lceil Q/\Delta\rceil$ produces at most $\binom{T+Q}{Q} \le [e(2+1/\Delta)]^Q$ tuples; if two agree, their TV distance is $\le Q/(2T) \le \Delta/2$, so the tuples properly color $G'$, giving $B \ge \log_2\log_2\chi - O_\epsilon(1)$. For sufficiency, sample $J = \lceil(\ln\binom{\chi}{2}+1)/(2\epsilon^2)\rceil$ random hash maps from the $\chi$ colors to $h \ge \lceil 1/\epsilon \rceil$ nonzero binary columns; by Hoeffding and a union bound, some public roster has collision fraction $\le 2\epsilon$ on every edge, and storing a uniform roster index ($\lceil\log_2 J\rceil$ bits) plus the syndrome ($\lceil\log_2(h+1)\rceil$ bits) and guessing fairly on collision meets pointwise error $\le \epsilon$.

For (2), applying Lemma 2.2 with $D$ all $nk$ cells gives $B \ge \frac{nk}{\min(r,nk-1)+1}R(\epsilon)$, and fixing one edge gives $B \ge 2nR(\epsilon)$, yielding $\Omega_\epsilon(nk/s_*)$ for both graphs; $K_k$ adds $\log_2\log_2 k - O_\epsilon(1)$ from (1b). Conversely, for a perfect matching (or any bipartite $G'$), partitioning into the two bipartition sides and grouping each side into blocks of size $\le r+1$ gives $2n\lceil(k/2)/(r+1)\rceil$ zero-error bits. For $K_k$, set $s = \min(r+1, 1+\lfloor\epsilon(k-1)\rfloor)$: a random uniform permutation cut into blocks of size $\le s$ collides on a fixed pair with probability $\le (s-1)/(k-1) \le \epsilon$, so a public roster of $J = \lceil(\ln\binom{k}{2}+1)/(2\epsilon^2)\rceil$ layouts achieves width $n\lceil k/s\rceil + \lceil\log_2 J\rceil$.

For (3), in any fiber of a deterministic zero-error seal (fixing isolated tracks), a nonconstant coordinate $a$ under $r=1$ can only query one surviving coordinate equal or complementary to $a$, so its equivalence class cannot lie inside a single edge of $G'$ and hence contains a legal pair or triple; disjointness caps free bits per fiber at $\Gamma$. Storing $d-1$ relative XORs per group attains $N' - \Gamma$. $\square$

**Theorem 2.11 (Equal-3-Marginal Inversive Separation and Uniform Uncertainty Order, `GEOMETRY.md`).** 
Let $q$ be a prime power, $k = q^2+1$, and $d = q+1$. Identify tracks with $\mathbb{F}_{q^2}\cup\{\infty\}$, write $\bar{x} = x^q$, $N(x) = x\bar{x} \in \mathbb{F}_q$, and let $\langle g \rangle = \mathbb{F}_{q^2}^\times$.

1. The uniform circle of the Miquelian inversive plane (extended $\mathbb{F}_q$-lines with $\infty$ and norm circles $\{x : N(x-a)=c\}$ for $a\in\mathbb{F}_{q^2}, c\in\mathbb{F}_q^\times$) forms a $3$-$(q^2+1, q+1, 1)$ design matching all $\le 3$-track joint presence/absence laws of uniform $(q+1)$-subsets.
2. Using the two involutions $R_1(v)=\bar{v}$ and $R_2(v)=(g/\bar{g})\bar{v}$ with projections $P_j = I + R_j$, storing both stripe parities (minus one redundant total parity) plus the $\infty$ bit uses $2q$ bits and recovers any erased target in at most $r_{\mathrm{inv}} = (q-1)\lceil(q+1)/2\rceil$ side reads.
3. For uniform $d$-subset erasures ($2 \le d \le k$), full surviving reads, and $0 < \epsilon \le \epsilon_0 < 1/2$,

    
$$
B_{\mathrm{all},d}(\epsilon) = \Theta_{\epsilon_0}\Big(\min\big\{d\log_2(1+k/d),  d+1+\log_2\log_2 k + \log_2(1/\epsilon)\big\}\Big),
$$

      yielding $B_{\mathrm{all}}/B_{\mathrm{geom}} = \Theta_{\epsilon_0}(1 + \min\{\log_2 q, \log_2(1/\epsilon)/q\})$.

*Proof.* For (1), any triple with $\infty$ determines a unique extended line, while three noncollinear finite points $x_1,x_2,x_3$ uniquely solve $\operatorname{Tr}((x_i-x_1)\bar{a}) = N(x_i) - N(x_1)$ ($i=2,3$) by nondegeneracy of $\operatorname{Tr}(u)=u+\bar{u}$ (valid in both odd and even characteristic), so $q(q^2+1)$ blocks form a $3$-design. For (2), $P_1, P_2$ have rank $1$ over $\mathbb{F}_q$ with distinct kernels ($\mathbb{F}_q$ and $g\mathbb{F}_q$ in characteristic $2$, or the two negative eigenspaces in odd characteristic), so every extended line is injective on at least one projection. On a norm circle centered at $a$, $x \mapsto a + R_j(x-a)$ preserves the norm and $P_j$-stripe; $R_2 R_1$ multiplies by $g/\bar{g}$ (transitive on the norm-$1$ subgroup), and at least one reflection has a fixed-point singleton stripe (the norm circle meets $\mathbb{F}_q$ or $g\mathbb{F}_q$ in a singleton). Thus the bipartite stripe-incidence graph of the $q+1$ erased points is a single path of $q+1$ edges with a degree-$1$ anchor; propagating parities from the nearer endpoint uses $\le \lceil(q+1)/2\rceil$ stripes of $q-1$ surviving reads each. For (3), the lower bound maximizes Fano ($d[1-h_2(\epsilon)]$), the TV-composition coloring bound ($\log_2\log_2 L - O_{\epsilon_0}(1)$ on $L = \sum_{j=0}^{\lfloor d/2\rfloor}\binom{k}{j}$), and the small-overlap bound ($\min\{\log_2 L, \log_2(1/(2\epsilon))\}$, since if $2^B < 1/(2\epsilon)$ every modal label has mass $> 2\epsilon$ and the $L$ radius-$\lfloor d/2\rfloor$ words must occupy distinct labels). The matching upper bound uses greedy confusion-graph coloring ($O(d\log_2(1+k/d))$) or a random roster of $J = \lceil(\ln\binom{k}{d}+1)/(2\epsilon^2)\rceil$ matrices of $t = d + \lceil\log_2(2/\epsilon)\rceil$ parity-check rows. Moreover, `MOMENTS.md` extends this separation up to $t = \lfloor cq/\log_2 q\rfloor$-wise equal joint failure laws via $L^2(U)$ symmetry projections ($\|f\|_\infty \le \sqrt{D}\|f\|_2$) and rational Carathéodory deletion of rank-deficient erasures, and proves a $2^{q+o(q)}$ full-sample calibration lower bound. $\square$

**Theorem 2.12 (Saturated Metadata Rigidity, `METADATA.md`).** 
Let $k = q^2$ ($q \ge 2$) tracks be partitioned into an unknown balanced partition $\Pi$ of $q$ groups of size $q$. Any deterministic or private-coin zero-error encoder $E:\{0,1\}^{q^2}\to [2^q]$ supporting every transversal of $\Pi$ (with all surviving bits supplied) supports *at most one* balanced partition $\Pi$. Consequently, when $\Pi$ is unknown at sealing and supplied via external late metadata for a realized transversal $F_0$, a shared metadata label for all targets in $F_0$ requires exact width $T_{\mathrm{shared}} = \lceil\log_2 \frac{(q^2-q)!}{((q-1)!)^q}\rceil = (1+o(1))q^2\log_2 q$ bits, whereas a target-specific label requires $(1+o(1))q\log_2 q$ bits (even at positive error for fixed linear writers).

*Proof.* Fix any permissible transversal $F$ and surviving assignment $x_{\bar{F}}$. The $2^q$ erased assignments must map injectively (and with disjoint supports even under private coins) into $2^q$ labels, so every fiber is a singleton support and projects bijectively onto $\{0,1\}^q$ on every transversal $F$ (*saturation*). Suppose $E$ supports two distinct balanced partitions $\Pi \ne \Pi'$. In their $q$-regular bipartite intersection multigraph, Hall's theorem extracts a perfect matching $M$ and a second perfect matching containing a nonparallel edge, whose symmetric difference contains an alternating cycle $(A_1, B_1, \dots, A_m, B_m)$ ($m \ge 2$). Fixing the remaining common $M$-edges as $O$ and arbitrary values outside the cycle except $O$, fiber saturation makes the cycle projection a bijection $b = f(a)$ on $\{0,1\}^m$ whose principal subcube restrictions are all bijective, with guaranteed self-flips ($a_i \to f_i$) and cyclic successor flips ($a_{i+1} \to f_i$). Choose a minimal-dimension counterexample $m \ge 2$. If any $f_i$ essentially depends on a variable outside $\{a_i, a_{i+1}\}$, take the minimum backward distance $1 \le \ell \le m-2$ of an essential edge $a_{i-\ell} \to f_i$ and restrict to the face $(i-\ell,\dots,i)$ fixing outside variables to the witness. By minimality of $\ell$, $f_i$ cannot essentially depend on any internal variable $(i-\ell+1,\dots,i-1)$, and by `Metadata.witness_becomes_guaranteed`, the self-flip promotes the witnessed dependence on $a_{i-\ell}$ to a guaranteed flip, giving a smaller counterexample of dimension $\ell+1 < m$. Thus no backward influence exists, forcing $f_i = a_i \oplus a_{i+1} \oplus c_i$, whose global complement collides (`Metadata.cycle_is_not_injective`), contradiction. Since each of the $K = (q^2-q)!/((q-1)!)^q$ partitions compatible with $F_0$ yields a distinct inverse map on $(M, x_{\bar{F}_0})$, shared metadata needs $\lceil\log_2 K\rceil$ bits, while target-specific metadata satisfies $\prod_{i\in F_0} Q_i \ge K$ (and $\sum \log_2 Q_i \ge \log_2 K + 2q\log_2(1-2\epsilon)$ for fixed linear writers via Parseval orthogonality of Boolean linear forms). $\square$

**Theorem 2.13 (Reads vs. Structural Action Width vs. Upload Frontiers, `ACTION.md`, `ACTION_ERROR.md`, `JOINT_FRONTIER.md`).** 
In the $q$-group parity repair task $y = m_0 \oplus \bigoplus_{j\in S} x_j$ with unknown $g$-subset $S \subseteq [N]$ ($g = q-1$, $N = q(q-1)$) held by a structure-only oracle:

1. *Zero error:* For $g \le r < N$ live reads, minimum single-bit membership replies (and minimum total address occurrences across arbitrary-width parity queries) equal $Q^\star_{\mathrm{mem}}(N,g,r) = N - 1 - \lfloor(r-g)/2\rfloor$. At $r=N$, $(Q,A)$ is feasible iff $\min(A,QL)\ge\lfloor N/2\rfloor$; one arbitrary-predicate reply requires $N-1$ uploaded bits ($N\ge 3$) while many replies attain $\lceil\log_2\binom{N}{g}\rceil$. At $N=6,g=2,L=2,r=4$, $Q_{\min}=3$ and $A_{\min}=4$ conflict strictly ($Q=3 \implies A \ge 6$).
2. *Positive error $\epsilon \in (0,1/2)$ ($\delta = 1-2\epsilon$, $c_\varepsilon = -\frac{1}{2}\ln\delta$):* Separate marginal optima satisfy $r_* = N - (2c_\varepsilon+o(1))q$, $A_* = N/2 - (c_\varepsilon+o(1))q$, and $b_* = N - (c_\varepsilon+o(1))q\log_2 q$. Under simultaneous constraints $r = N - \lfloor\tau q\rfloor$ and $A = N/2 - \lfloor aq\rfloor$, the optimal worst-input sign correlation tends to $\rho_*(\tau,a) \to \exp[-\Psi(\tau,a)]$, where $\Psi(0,a)=2a$ and for $\tau>0, k=a/\tau$:

    
$$
\Psi(\tau,a) = \begin{cases}
          \tau, & 0 \le k \le 1/4,\\
          a + \tau/2 + \tau^2/(16a), & 1/4 \le k \le (1+\sqrt{2})/4,\\
          2a, & k \ge (1+\sqrt{2})/4.
        \end{cases}
$$

      At separate optima ($\tau = T := -\ln\delta$, $a = T/2$), the joint exponent is $9T/8 > T$, strictly violating $\epsilon$.

*Proof.* For (1) (zero-error regime, `ACTION.md`), pre-reading $2s-2$ bits ($s = \lfloor(r-g)/2\rfloor + 1$) reveals at least $s$ monochromatic coordinates directly (if either value reaches count $s$) or after one additional tie-breaking read $u$ when counts sit at $(s-1, s-1)$. Withholding those $s$ monochromatic bits from the oracle reply leaves at most $N - s = Q^\star_{\mathrm{mem}}(N,g,r)$ queried addresses, and supplying the $s$-bit value after observing the parity of the remaining $N-s$ bits incurs zero error. Conversely, an adversary answering exploratory reads alternately $0,1,0,1,\dots$ and filling designated positive slots $P$ up to size $g-1$ before revealing them forces $r \ge (g-1) + (2|U|-1)$ on any unqueried coordinate set $U$, so $|U| \le \lfloor(r-g)/2\rfloor + 1 = s$ and $Q \ge N - s$. At $r = N$, deterministic pairing shows $(Q,A)$ is feasible iff $\min(A,QL) \ge \lfloor N/2\rfloor$; uploading a single arbitrary predicate leaves at least two surviving inputs with identical reply on some non-empty disagreement edge set unless $Q \ge N-1$ ($N \ge 3$), whereas sequential binary replies identify $S$ in $\lceil\log_2\binom{N}{g}\rceil$ bits. At $N=6$, $g=2$, $L=2$, $r=4$, we have $s=2$ and $Q_{\min}=3$, $A_{\min}=4$, yet saturation forces $Q=3$ to leave $3$ singletons outside pairs, giving $|U|\ge 2$ on some surviving pattern and requiring $A \ge 6$.

For (2a) (positive-error marginals, `ACTION_ERROR.md`), evaluating a uniform random $g$-subset $S$ against a $k$-bit probe set $D$ yields the exact Krawtchouk identity $K_{u,k}(d) = \mathbb{E}(-1)^{|S\cap D|} = e^{-2kd/u} + o(1)$ for $u = \Theta(q^2)$ and $k,d = O(q)$. Random-pair and folded-cube lower bounds match randomized parity-pair constructions to give $r_* = N - (2c_\varepsilon + o(1))q$ and $A_* = N/2 - (c_\varepsilon + o(1))q$. For the single-reply upload $b_*$, bounding the $2\ell$-th symmetric moment $\sum_x f_h(x)^{2\ell} \le Z_\ell = \exp[o(q\ln q)]$ at $\ell = \lceil(1+\kappa)q\ln q/4\rceil$ eliminates any sub-$b_*$ compression, while storing an $(1 - c_\varepsilon q\log_2 q / N)$-fraction codebook of $S$ matches $b_*$.

For (2b) (joint $(r,A)$ frontier, `JOINT_FRONTIER.md`), evaluate any protocol under $r = N - \lfloor\tau q\rfloor$ and $A = N/2 - \lfloor aq\rfloor$ on a skewed input having $N/2 - \lfloor sq\rfloor$ minority-color coordinates paired with a $\mathrm{Binomial}(g,\beta)$-tilted support distribution. Even when granting all unread coordinates after the oracle reply, without-replacement hypergeometric concentration across adaptive pre-reply reads caps the achievable sign correlation exponent at $2\min(F(\beta, a-\tau/2-s), F(1-\beta, a-\tau/2+s))$. Optimizing over $(s,\beta)$ gives $\Psi(\tau,a)$ (which equals $9T/8 > T$ at the separate optima $\tau = T, a = T/2$), and a two-orientation randomized parity action matches $\Psi(\tau,a)$ everywhere (with the integer-scaled finite witness certified in `information/JointFront.lean`). $\square$

**Theorem 2.14 (Two-Pass Sparsity and Nested Blind Spaces).** 
The following two obstructions govern sparse grid measurements (`TWO_PASS.md`) and nested blind subspaces (`SAFE_FORGETTING.md`):

1. On a $q \times (q-1)$ grid ($N=q(q-1)$, $g=q-1$) returning all $2q-1$ row and column XORs, no procedure (even under a privately randomized grid permutation) can output an $r$-element superset of $S$ of density $\beta = r/N < c_*^2 \approx 0.21953$ (where $c_* = 1 - \exp(-(1-e^{-1})) \approx 0.46854$) with nonvanishing worst-case probability.
2. For linear late observations $H_i x + e_i$ with noise subspaces $W_i$, blind spaces $U_i = H_i^{-1}(W_i)$ satisfying $U_1 \subseteq \dots \subseteq U_m$ ($U_0 = \{0\}$), and arbitrary linear targets $T_i$ (stacking $T_{\ge j} = (T_j,\dots,T_m)^\top$), the exact minimum zero-error common seal (over all nonlinear encoders) is

    
$$
b_* = \sum_{j=1}^{m} \big[\operatorname{rank}(T_{\ge j}|_{U_j}) - \operatorname{rank}(T_{\ge j}|_{U_{j-1}})\big],
$$

      achieved by a linear seal (verified in Lean 4 on the $5$-bit nested chain in `MatrixChain.lean`, where $b_* = 2$ and $4$ labels are necessary and sufficient).

*Proof.* For (1), reveal a two-stage witness: one uniform edge per occupied row ($W$, exposing $A = S \setminus W$) and one uniform edge per occupied column of $W$ ($V$, exposing $D = W \setminus V$ and the $m \times m$ endpoint rectangle of $V$). Conditional on this disclosure, $V$ is uniform over $A$-avoiding matchings, whose fraction among all $m!$ matchings is $\ge 1/\mathrm{poly}(q)$ via bounded-degree $O(\log q)$ repair swaps; since $m/q \to c_*$ in probability and any fixed-density cover $< c_*^2$ has density $<1$ on the $m \times m$ rectangle, a matching-cover bound $\exp(-\Omega(m))$ beats the polynomial conditioning factor. For (2), set $C_j = U_j \cap \ker T_{\ge j}$. Inside each $U_j$ coset, equal-label payloads can differ only inside $C_j$, contributing at most $2^{\dim C_j - \dim(C_j \cap U_{j-1})}$ distinct $U_{j-1}$ subcosets per $U_j$ coset; multiplying across levels $1\dots m$ plus $2^{n-\dim U_m}$ top cosets and applying rank–nullity yields $b_*$, while choosing direct complements of $C_j \cap U_{j-1}$ inside $C_j$ level by level constructs an attaining linear kernel. $\square$

**Table 2:** Summary of structural extensions in `research/lv5-open-dec17/information/`.

| **Module** | **Setting / Extension** | **Sharp Exact or Asymptotic Law** |
|---|---|---|
| `COFAILURE.md` | Co-failure graph $G'$ on $k$ tracks | $B_0 = \lceil\log_2(\chi(G')+1)\rceil$ ($n=1$); $B_\epsilon = \log_2\log_2\chi + O_\epsilon(1)$; $r=1$ gives $B_0 = N' - \Gamma$; $K_k$ vs. matching $\Theta_\epsilon(nk/s_* + \log_2\log_2 k)$ vs. $\Theta_\epsilon(nk/s_*)$ |
| `GEOMETRY.md` | Affine / inversive $3$-designs | Equal $\le 3$-track marginals; $2q$ vs. $\Theta(q\log q)$ bits at $\epsilon=0$; $\Theta_{\epsilon_0}(1+\min\{\log_2 q, \log_2(1/\epsilon)/q\})$ |
| `MOMENTS.md` | $t$-moment match | $t = \Theta(q/\log q)$ matching laws separate $O(q)$ vs. $\Theta(q\log q)$; $2^{q+o(q)}$ full-sample calibration threshold |
| `METADATA.md` | Saturated $q$-bit seal on $q^2$ tracks | Unique $\Pi$ rigidity; $T_{\mathrm{shared}} = \lceil\log_2((q^2-q)!/((q-1)!)^q)\rceil$ vs. $(1+o(1))q\log_2 q$ per target |
| `ACTION.md` | Zero-error structure oracle | $Q^\star_{\mathrm{mem}} = N - 1 - \lfloor(r-g)/2\rfloor$ (holds for $A^\star$); $r=N$ iff $\min(A,QL)\ge\lfloor N/2\rfloor$; $N-1$ upload for $1$ reply |
| `ACTION_ERROR.md` | $1$-bit positive-error oracle | $r_* = N-(2c_\varepsilon+o(1))q$, $A_* = N/2-(c_\varepsilon+o(1))q$, $b_* = N-(c_\varepsilon+o(1))q\log_2 q$ |
| `JOINT_FRONTIER.md` | Joint $(r,A)$ frontier | $\rho_*(\tau,a) \to e^{-\Psi(\tau,a)}$; separate optima $(\tau=T,a=T/2)$ degrade exponent to $9T/8$ |
| `TWO_PASS.md` | $q\times(q-1)$ grid XORs | Exponential cover failure for all densities $\beta < c_*^2 \approx 0.21953$ under random orthogonal permutations |
| `SAFE_FORGETTING.md` | Nested blind spaces $U_1\subseteq\dots\subseteq U_m$ | $b_* = \sum_j [\operatorname{rank}(T_{\ge j}\|_{U_j}) - \operatorname{rank}(T_{\ge j}\|_{U_{j-1}})]$; `MatrixChain.lean` checks $b_*=2$ |

---

## 3. One-Shot Active Calibration and Private Timing Randomization

We now turn to `intervention/`, where calibration is a single disposable choice between early and late observation, failure slots drift stochastically between sealing and querying, and the terminal decoder makes one noisy local probe.

### 3.1 Protocol and Finite Deterministic Menu-Packing Law

Consider $m$ groups of $d \ge 2$ binary slots ($n = md$), an arbitrary payload $X \in \{0,1\}^n$, and an unknown initial dead slot $\theta \in [d]$ shared across all $m$ groups. Independently of $X$, the dead slot drifts after sealing to a realization $K \in [d]$: it remains at $\theta$ with probability $h = 1-q$, and moves uniformly to any other slot with probability $l = q/(d-1)$, where $0 \le q \le (d-1)/d$ (so $h \ge l$).

The controller spends **one disposable calibration opportunity**:

- **Early calibration** reveals $\theta$ before sealing, forfeiting any post-seal observation of $K$.
- **Late calibration** reveals $K$ after sealing (into a current working register of $\lceil\log_2 d\rceil$ bits, not pre-seal memory) and before the terminal read, never revealing $\theta$ directly.

After sealing, an adversarial query $(g,i) \in [m] \times [d]$ arrives. The decoder makes *one* fresh local read at slot $j \in \{i\} \cup N_G(i)$ on a known undirected repair graph $G$ on $[d]$ (complete by default): if $j = K$, it returns a distinguishable blank; if $j \ne K$, it returns $X_{g,j} \oplus \mathrm{Bern}(p)$, where $0 \le p < 1/2$. All bits crossing the seal—including any timing-choice bit, dither index, or retained calibration—count inside $B$.

> **Figure 2 (PDF vector figure):** (a) Architecture of one-shot calibration timing across the seal cut $B$ and $\mathrm{BSC}(p)$ local terminal sensing. (b) Posterior-induced directed graph $i \to j$ for fixed seal label $u$: deleting the minimum-$f(t_i)$ arc in each directed cycle reduces the residual components to an undirected XOR matching plus singletons (Theorem 3.3).

**Theorem 3.1 (Menu-Packing Lemma).** 
Consider $n$ binary coordinates and arbitrary nonempty revealed live menus $J(w,i) \subseteq [n]$ under an unknown world $w$, with one fresh $\mathrm{BSC}(p)$ terminal read on any $j \in J(w,i)$. Call a nonempty subset $S \subseteq [n]$ *admissible* if $J(w,i) \cap S \ne \emptyset$ for all $i \in S$ and all $w$, and let $\nu$ be the maximum number of pairwise disjoint admissible groups. Under deterministic sealing and arbitrary randomized decoding, whenever $p \le \epsilon < 1/2$ and

$$
\eta = \frac{\epsilon - p}{1/2 - p} < \frac{1}{\max_{w,i} |J(w,i)|},
$$

the exact minimum archive width is

$$
B = n - \nu. \tag{11}
$$

*Proof.* Fix any deterministic seal $E:\{0,1\}^n \to \{0,1\}^B$ and any fiber $\mathcal{F} = E^{-1}(u)$. For each coordinate $i \in [n]$ that is nonconstant on $\mathcal{F}$ and each world $w$, consider any pair $x, y \in \mathcal{F}$ differing at target $i$ ($x_i \ne y_i$). On uniform choice of $\{x,y\}$, the decoder selects a probe $j \in J(w,i)$ (independently of whether the hidden input is $x$ or $y$, since $u$ is identical for both!). A probe $j$ with $x_j \ne y_j$ has minimum Bayes risk $p$, whereas an uninformative probe with $x_j = y_j$ has Bayes risk $1/2$. Writing $q_{\mathrm{bad}}$ for the total probability mass of probes $j \in J(w,i)$ with $x_j = y_j$, pointwise error $\le \epsilon$ on both $x$ and $y$ requires

$$
p(1 - q_{\mathrm{bad}}) + \frac{1}{2} q_{\mathrm{bad}} \le \epsilon
  \iff q_{\mathrm{bad}} \le \frac{\epsilon - p}{1/2 - p} = \eta.
$$

Let $j^* \in J(w,i)$ maximize the decoder's probe selection probability (which depends only on $(u,w,i)$, not on the hidden row in $\mathcal{F}$). Then its probability is at least $1/|J(w,i)| > \eta$, so $j^*$ cannot belong to the uninformative set for *any* pair $(x,y) \in \mathcal{F}^2$ with $x_i \ne y_i$. Hence, for every $x, y \in \mathcal{F}$, $x_i \ne y_i \implies x_{j^*} \ne y_{j^*}$. By Lean 4 lemma `binary_probe_eq_or_complement` in `MenuBinaryCore.lean`, because coordinate $i$ is nonconstant on $\mathcal{F}$, the binary column $j^*$ coincides with column $i$ up to global complement on $\mathcal{F}$ ($x_{j^*} = x_i \oplus c$ for all $x \in \mathcal{F}$).

Partition the nonconstant columns on $\mathcal{F}$ into equivalence classes under equality-or-complement. For each class $S$ and every $i \in S$ and world $w$, the separating probe $j^* \in J(w,i)$ belongs to $S$, so every equivalence class $S$ is admissible! Because every column in $S$ is determined up to complement by any single representative of $S$, each admissible class contributes at most $1$ free bit of variation within $\mathcal{F}$, and constant columns contribute $0$. Since the equivalence classes are pairwise disjoint, there are at most $\nu$ classes, so $|\mathcal{F}| \le 2^\nu$. Summing over at most $2^B$ fibers gives $2^n \le 2^{B+\nu}$, so $B \ge n - \nu$.

For achievability, fix $\nu$ disjoint admissible groups $S_1,\dots,S_\nu$. In each $S_a$, pick an anchor $i_a \in S_a$ and store the $|S_a|-1$ relative XORs $X_j \oplus X_{i_a}$ ($j \in S_a \setminus \{i_a\}$); store all uncovered bits $X_k$ ($k \notin \bigcup_a S_a$) raw. Total width is $\sum_a (|S_a|-1) + (n - \sum_a |S_a|) = n - \nu$. At decode time, if $i \notin \bigcup_a S_a$, return the raw bit (error $0$); if $i \in S_a$, choose any $j \in J(w,i) \cap S_a$, probe $j$ (error $p$), and XOR with the stored relative parity $(X_i \oplus X_{i_a}) \oplus (X_j \oplus X_{i_a}) = X_i \oplus X_j$, giving error $p \le \epsilon$. $\square$

### 3.2 Stochastic Drift Deterministic Sealing

Specializing Theorem 3.1 to complete $G$ and stochastic drift $(h, l)$ yields a sharp deterministic timing reversal.

**Proposition 3.2 (Deterministic Early vs. Late Reversal).** 
Suppose $G = K_d$, $p \le \epsilon$, $\eta = (\epsilon-p)/(1/2-p) < h/(d-1)$ (satisfied uniformly across all $0 \le q \le (d-1)/d$ whenever $\eta < 1/[d(d-1)]$).

1. **Fixed late timing** attains exact width $B_{\mathrm{late}} = m\lceil d/2 \rceil$ across all $q$ (via adjacent XOR pairing in each group, incurring error $\le p$).
2. **Fixed early timing** satisfies

    
$$
m \le B_{\mathrm{early}} \le m + \lceil \log_2 d \rceil   \quad   \text{when } q \le (d-1)\eta,
          \qquad  
        B_{\mathrm{early}} = md   \quad   \text{when } q > (d-1)\eta.
$$

      Specifically, $B_{\mathrm{early}} = m$ when $p + (1-p)l \le \epsilon$; and at the opposite endpoint $l = \eta > 0$ with $h > l$ and $d \le 2^m$, the tagged upper bound is exact: $B_{\mathrm{early}} = m + \lceil\log_2 d\rceil$.

*Proof.* For fixed late timing, take any fiber of a deterministic seal and suppose some target column $(g,i)$ is nonconstant on the fiber and has no same-group mate equal up to complement. Evaluate the decoder in world $\theta = i$. Conditional on $K = i$ (which occurs with probability $h$), choose an action $j \in [d] \setminus \{i\}$ maximizing the decoder's probe selection probability under $K = i$; by pigeonhole over the $d-1$ remaining coordinates, its selection probability is at least $1/(d-1)$. Because $(g,i)$ has no same-group mate equal up to complement on the fiber, there exists a pair in the fiber differing at $(g,i)$ while agreeing at $(g,j)$. Under $K = i$ (probability $h$), selecting $j$ yields Bayes error $1/2$ with probability at least $1/(d-1)$ and at least $p$ on every other probe, while under every realization $K \ne i$ (probability $1-h$), any probe still has Bayes error at least $p$. Total error on that differing pair is therefore at least $p + (1/2 - p)\frac{h}{d-1}$, which strictly exceeds $\epsilon$ since $\eta < h/(d-1)$. Hence every nonconstant column $(g,i)$ must have a same-group mate equal up to complement, so every equivalence class inside a fiber is either a singleton or has size $\ge 2$ within one group. Thus each group has at most $\lfloor d/2 \rfloor$ free bits, bounding every fiber by $2^{m\lfloor d/2\rfloor}$ and forcing $B_{\mathrm{late}} \ge md - m\lfloor d/2\rfloor = m\lceil d/2\rceil$. Adjacent XOR pairing (leaving one bit raw if $d$ is odd) attains error $\le p$ everywhere.

For fixed early timing, first assume $h > \eta$ (guaranteed since $h \ge 1/d > 1/[d(d-1)] > \eta$). Inside a fixed $(u, \theta)$ cell, two rows agreeing on all $m(d-1)$ light columns ($j \ne \theta$) but differing at a heavy coordinate $(g,\theta)$ cannot be separated except by probing $(g,\theta)$, which erases with probability $h > \eta$ and incurs risk $\ge p + (1/2-p)h > \epsilon$. Hence the light columns uniquely determine the heavy bits in a fixed $(u,\theta)$ cell, so $B_{\mathrm{early}} \ge m$. If $q > (d-1)\eta$, then $l = q/(d-1) > \eta$, so even every light probe has erasure probability $\ge l > \eta$, forcing every single coordinate to be constant on each $(u,\theta)$ cell and yielding $B_{\mathrm{early}} = md$.

When $q \le (d-1)\eta$, we have $l \le \eta$: storing $\theta$ ($\lceil\log_2 d\rceil$ bits) and the $m$ heavy bits $X_{g,\theta}$ gives error $0$ on heavy targets and error $p + (1/2-p)l \le \epsilon$ on light targets (probe self, guess fairly on erasure). In the stricter band $p + (1-p)l \le \epsilon$, omit the $\theta$ tag and store only the $m$ heavy bits $X_{g,\theta}$; always probe the requested coordinate $(g,i)$ directly and return the saved bit $X_{g,\theta}$ whenever the probe returns an erasure. On a heavy target ($i = \theta$), trusting the saved bit yields error $0$ regardless of erasure. On a light target ($i \ne \theta$), erasure ($K = i$) occurs with probability $l$ (incurring error at most $1$ when $X_{g,\theta} \ne X_{g,i}$) and success ($K \ne i$) occurs with probability $1-l$ (direct $\mathrm{BSC}(p)$ self-read, incurring error $p$), so worst-case error is at most $l + (1-l)p = p + (1-p)l \le \epsilon$.

Finally, at $l = \eta > 0$, $h > l$, $d \le 2^m$, examine any label $u$ shared between two distinct worlds $\theta \ne \theta'$. In world $\theta$, consider light column $\theta'$ in any group $g$. If it is nonconstant on the $(u,\theta)$ cell, any differing pair has risk $\ge p + (1/2-p)l = \epsilon$, forcing every supported action under $K=\theta'$ to distinguish it; if no other light column agrees up to complement, the decoder must probe $\theta'$ itself, report successes faithfully, and guess fairly on blanks. That same decoder fails in world $\theta'$ since $h > l$! Thus in every group $g$, column $\theta'$ is either constant or equal up to complement to another light column on the $(u,\theta)$ cell, which caps the $(u,\theta)$ cell size at $2^{m(d-2)}$. Summing over $d$ worlds bounds any shared label by $d 2^{m(d-2)}$ world-history pairs, whereas a single-world label covers at most $2^{m(d-1)}$ pairs. Since $d 2^{m(d-2)} \le 2^{m(d-1)}$ (as $d \le 2^m$), covering all $d 2^{md}$ world-history pairs requires at least $d 2^m$ labels, or $m + \lceil\log_2 d\rceil$ bits. $\square$

### 3.3 Exact Asymptotic Randomized Rates via Cycle-Breaking Converse

We now take $m \to \infty$ at fixed $d$ and permit randomized encoding and decoding. Write $f(t) = 1 - h_2(t)$ for $t \in [0,1/2]$, and define the singleton and XOR-pair risk functions at erasure probability $a \in [0,1]$:

$$
S_a(t) = a t + (1-a)\min(p, t),  \qquad 
  P_a(t) = p + a(1-2p)t.
$$

A singleton record of distortion $t$ costs rate $f(t)$ and achieves risk $S_a(t)$ (trust the stored bit on erasure; take the better of stored bit vs. fresh read on success). A pair record of the XOR $X_{g,i} \oplus X_{g,j}$ at distortion $t$ costs $f(t)$ total ($f(t)/2$ per bit) and achieves risk $P_a(t)$ at an end with erasure rate $a$ (on live target, read self for error $p$; on dead target, read live mate and XOR with stored bit for error $p(1-t)+(1-p)t = p + (1-2p)t$).

**Theorem 3.3 (Exact Asymptotic Early and Late Rate Regions).** 
Let $s_a(e)$ be the lower convex hull of $(S_a(t), f(t))$ for $t \in [0,1/2]$. As $m \to \infty$ at fixed $d$, the minimum asymptotic sealed rates per input bit (with vanishing slack, or zero error slack via a vanishing raw mixture) are:

1. **Fixed early timing:**

    
$$
R_E(\epsilon) = \frac{s_h(\epsilon) + (d-1)s_l(\epsilon)}{d}.
$$

2. **Fixed late timing:** Over all undirected matchings in $G$ (assigning parameter $t \in [0,1/2]$ independently to each matched edge and unmatched singleton), form the convex hull of rate-and-risk vectors $(r, \{\mathrm{risk}_i(\theta)\}_{i,\theta\in[d]})$, where $r$ is the average rate per slot and $\mathrm{risk}_i(\theta)$ assigns $S_a(t)$ or $P_a(t)$ with $a = \Pr(K=i\mid \theta)$ ($a=h$ if $i=\theta$, $a=l$ otherwise). Then $R_L(\epsilon)$ is the minimum $r$ with $\max_{i,\theta}\mathrm{risk}_i(\theta) \le \epsilon$. On complete $G$, $R_L(\epsilon)$ is the lower hull of singleton $(S_h(t), f(t))$ and pair-per-bit $(P_h(t), f(t)/2)$ options with total paired coordinate fraction at most $2\lfloor d/2\rfloor / d$.

*Proof.* **Early converse.** Test on $X \sim \mathrm{Unif}(\{0,1\}^n)$ and grant $\theta$ to the decoder as a genie. Fix a positive-probability seal label $u$ and world $\theta$. The conditional erasure rates $a_i = \Pr(K=i\mid \theta)$ are unchanged. Order the $n$ coordinates by nondecreasing erasure rate $a_i$, breaking ties arbitrarily, and apply the entropy chain rule. At coordinate $i$, condition also on all earlier coordinates $X_{<i}$ (denoting the conditional minority posterior probability of $X_i$ given $(u, X_{<i})$ by $t \in [0,1/2]$). Probing any earlier coordinate $j < i$ conveys no unknown payload information and incurs risk $\ge t$. Probing any later or equal coordinate $j \ge i$ (which has $a_j \ge a_i$) is dominated by a direct noisy read of $i$ followed by the post-processing kernel: writing $r_b = \Pr(X_j = 1 \mid X_i = b, u, X_{<i})$ for $b \in \{0,1\}$, define rows

$$
b_0 = p + (1-p)r_0 - p r_1,   \qquad  
  b_1 = p + (1-p)r_1 - p r_0. \tag{12}
$$

Since $r_0, r_1 \in [0,1]$ and $p \in [0,1/2)$, we have $b_0 = p(1 - r_1) + (1-p)r_0 \in [0,1]$ and $b_1 = p(1 - r_0) + (1-p)r_1 \in [0,1]$. When $X_i = b \in \{0,1\}$, the $\mathrm{BSC}(p)$ observation $\tilde{X}_i$ equals $b$ with probability $1-p$ and $1-b$ with probability $p$. Passing $\tilde{X}_i$ through the stochastic post-processing kernel $\Pr(\text{out}=1 \mid \tilde{X}_i = c) = b_c$ ($c \in \{0,1\}$) yields output probability

$$
(1-p)b_0 + p b_1 = p + (1-2p)r_0  \quad  (X_i = 0),  \qquad 
  p b_0 + (1-p)b_1 = p + (1-2p)r_1  \quad  (X_i = 1),
$$

matching the exact conditional distribution of a $\mathrm{BSC}(p)$ read $\tilde{X}_j$ given $(u, X_{<i}, X_i)$. Thinning live successes of $i$ independently to probability $1-a_j \le 1-a_i$ matches the erasure rate $a_j$. And on a direct live read of $i$, the only deterministic binary decision rules are constants, identity, and complement, yielding minimum risk $\min(p,t)$. Thus conditional risk given $(u, X_{<i})$ is at least $S_{a_i}(t)$, while conditional entropy contribution is $h_2(t)$. Summing over coordinates gives $B \ge I(X;M\mid\theta) = n - H(X\mid M,\theta) \ge \sum_i f(t_i)$, and averaging over $u$, coordinates, and revealed prefixes proves the convexified lower bound $R_E(\epsilon)$.

**Late converse (posterior-induced digraph cycle breaking).** Fix any seal label $u$. Because $M$ is independent of $(K,\theta)$, the posterior distribution of $X$ given $M=u$ is identical across all $(K,\theta)$. On a live target $i \ne K$, probing $i$ itself is Bayes-optimal with conditional error $\min(p, \mu_i)$, where $\mu_i \in [0,1/2]$ is the conditional minority mass of $X_i$ given $u$. On a dead target $K = i$, the Bayes-optimal rule is either a constant (error $\mu_i$) or a cross-read of an allowed neighbor $j \in N_G(i)$ (possibly complemented). Reorienting the cross-read to minimize disagreement $t_i = \Pr(X_i \ne \widetilde{X}_j \mid u) \le 1/2$, its error on $K=i$ is $p + (1-2p)t_i \le \mu_i$ (so on $K \ne i$, self-read has error $p$, giving total risk $P_{a_i}(t_i)$ on world $\theta$).

Within each group $g \in [m]$, draw a directed arc $i \to j$ for every coordinate $i$ whose Bayes-optimal rule upon $K=i$ cross-reads neighbor $j$ (with parameter $t_i \le 1/2$). Every vertex has out-degree $\le 1$, so every weakly connected component terminates in either a constant-response root (out-degree $0$) or a directed cycle (Figure 2(b)). Break each directed cycle by deleting an arc $i_* \to j_*$ minimizing $f(t_i)$ over the cycle, paying at most $1$ bit of conditional entropy at that new root $i_*$, and order the remaining vertices in each tree from the root outward. The root contributes at most $h_2(\mu_i)$ (or $1$ if broken from a cycle), and every remaining arc $i \to j$ contributes at most $h_2(t_i)$ by conditioning on its parent $j$. By subadditivity of conditional entropy across groups, the conditional information $d - H(X_g \mid M=u)$ in group $g$ is bounded below by

$$
\sum_{\text{roots}} f(\mu_i) + \sum_{\text{arcs}} f(t_i) - \sum_{\text{cycles}} \min_{i \in \text{cycle}} f(t_i). \tag{13}
$$

Now convert this digraph into a valid undirected matching plus singletons without increasing either rate or risk:

- In each cycle (of length $\ge 2$), pick any two consecutive vertices $i, j$ and form an undirected XOR pair with parameter $t = \min(t_i, t_j)$. Its total rate cost is $f(t) = \max\{f(t_i), f(t_j)\} \le f(t_i) + f(t_j) - \min_{c \in \text{cycle}} f(t_c)$, matching the cycle's remaining contribution in (13), and its risk at both $i$ and $j$ is $P_a(t) \le P_a(t_i), P_a(t_j)$ since both reads are legal on the undirected edge $\{i,j\} \in E(G)$.
- Replace every other cross-reading vertex $i$ (either on a tree path or remaining on a broken cycle) by a singleton with parameter $t'_i = p + (1-2p)t_i \in [p, 1/2]$. Observe that $t'_i \ge t_i$ (so $f(t'_i) \le f(t_i)$) and

    
$$
S_a(t'_i) = a t'_i + (1-a)\min(p, t'_i) = a(p + (1-2p)t_i) + (1-a)p = p + a(1-2p)t_i = P_a(t_i)
$$

      identically for every $a \in [0,1]$.
- Keep all original constant roots as singletons at $\mu_i$ (risk $S_a(\mu_i)$).

Summing over groups and averaging over $u$ proves the convex-hull converse for $R_L(\epsilon)$—thus *deriving* the XOR-pair matching architecture from scratch rather than imposing it.

**Achievability and charged finite-list randomization.** Given any finite mixture of designs in the early or late hull, allocate proportional slices of the $m$ groups to each design (charging $\lceil\log_2 d\rceil$ bits for $\theta$ in the early case). Each length-$m'$ vector of singletons or pair XORs at distortion $t$ is compressed within Hamming radius $\lfloor m't \rfloor$ using $m' f(t) + O(\log m')$ bits via a fixed uniform covering codebook. To convert average distortion into pointwise worst-case guarantees over all $X, \theta, g, i$, apply a uniformly random group permutation and XOR mask (and a common slot permutation for complete-$G$ symmetrization). Sample a public roster of $L$ such transformations independently. By Hoeffding's inequality and a union bound over at most $2^n \cdot d \cdot n$ tests $(X,g,i)$ (note $\theta$ enters through the invariant drift law), taking

$$
L > \frac{n\ln 2 + \ln(dn) + 1}{2\delta^2}
$$

guarantees simultaneous slack $\delta$. Storing the uniformly drawn list index inside $B$ costs $\lceil\log_2 L\rceil = O(\log m)$ bits for polynomially small $\delta$ (and $\delta \to 0$ is absorbed by a vanishing mixture of exact raw bits). $\square$

### 3.4 Strict Advantage of Private Timing Randomization

Suppose now the encoder may select timing $T \in \{\mathrm{early}, \mathrm{late}\}$ before observing $\theta$ (charging the $1$-bit timing record inside $B$), subject to a **hard uniform per-branch rate cap** $R$ (i.e., $B \le nR$ in *both* timing branches, so bits cannot be borrowed across early and late realizations).

**Theorem 3.4 (Timing Mixing Separation).** 
Under symmetric drift $(h,l)$ on $G = K_d$ and a hard per-branch rate cap $R$:

1. Adaptive dependence of $T$ on the payload $X$ cannot enlarge the limiting rate–risk region beyond independent private timing randomization.
2. Form the early hull of $(S_h(u), S_l(v), [f(u)+(d-1)f(v)]/d)$ and the late hull of $(S_h(t), S_l(t), f(t))$ and $(P_h(t), P_l(t), f(t)/2)$ (with pair fraction $\le 2\lfloor d/2\rfloor/d$). First truncate *each* hull at rate $r \le R$ and project onto the two-dimensional $(\text{high-orbit risk},  \text{low-orbit risk})$ plane. The attainable limiting risk upper set at hard rate $R$ is the upward closure of the convex hull of these two rate-$R$-truncated projections.
3. Private timing mixing **strictly** beats both fixed early and fixed late timing: at $d=4$, $p=0.01$, $\epsilon=0.035$, $q=0.42$, mixing early (probability $3/8$) and late (probability $5/8$) achieves worst-case risk $\le 0.03471 < 0.035$ at hard rate $< \mathbf{0.29945}$ bits/slot, whereas every fixed early policy requires $> \mathbf{0.30933}$ bits/slot and every fixed late policy requires $> \mathbf{0.33559}$ bits/slot.

*Proof.* For necessity, test on $X \sim \mathrm{Unif}(\{0,1\}^n)$. Because $T$ is chosen before $\theta$ or $K$ is observed, for any timing branch $t \in \{\mathrm{early},\mathrm{late}\}$ occurring with probability $b_t > 0$, no conditional atom of $X$ given $T=t$ exceeds $2^{-n}/b_t$, so

$$
H(X \mid T = t) \ge n - \log_2(1/b_t).
$$

Along any converging subsequence of policies, any branch with $b_t \to 0$ contributes zero to the limiting risk, while every branch with $b_t \ge c > 0$ incurs only $O(1) = o(n)$ entropy loss in the early and late converses of Theorem 3.3. Because the hard seal cap $R$ applies on *every* realization, each surviving branch $t$ must lie in its own rate-$R$-truncated hull, and convexifying across the two branches yields the convex hull of the two truncated projections. Conversely, drawing $T$ privately via an independent coin (paying $1$ bit in $B$) and executing the respective symmetric construction at rate $R$ attains any convex combination.

For the explicit witness ($d=4$, $p=0.01$, $\epsilon=0.035$, $q=0.42$), we have $h = 1 - 0.42 = 0.58$ and $l = 0.42/3 = 0.14$.

- *Mixed policy:* With probability $3/8$, choose early timing, storing the heavy slot exact ($u=0$) and the three light slots as singletons at $t=0.35$. Its branch rate is $\frac{1}{4}[1 + 3(1-h_2(0.35))] \approx 0.299449 < 0.29945$ bits/slot, high-orbit risk $S_h(0) = 0$, and low-orbit risk $S_l(0.35) = 0.14(0.35) + 0.86(0.01) = 0.0576$. With probability $5/8$, choose late timing with two disjoint XOR pairs at $t=0.08$. Its branch rate is $(1-h_2(0.08))/2 \approx 0.298910 < 0.29945$ bits/slot, high-orbit risk $P_h(0.08) = 0.01 + 0.58(0.98)(0.08) = 0.055472$, and low-orbit risk $P_l(0.08) = 0.01 + 0.14(0.98)(0.08) = 0.020976$. The convex combination yields high-orbit risk $\frac{3}{8}(0) + \frac{5}{8}(0.055472) = 0.03467 \le 0.035$ and low-orbit risk $\frac{3}{8}(0.0576) + \frac{5}{8}(0.020976) = 0.03471 \le 0.035$.
- *Fixed early lower bound:* Because $S_a(t) \ge a t$, convexity and nonincreasing monotonicity of $f$ force $s_h(\epsilon) \ge f(\epsilon/h)$ and $s_l(\epsilon) \ge f(\epsilon/l)$, giving $R_E(\epsilon) \ge [f(0.035/0.58) + 3 f(0.035/0.14)]/4 > 0.30933$ bits/slot.
- *Fixed late lower bound:* Both singleton $(S_h(t), f(t))$ and pair $(P_h(t), f(t)/2)$ options satisfy rate $\ge f(t)/2$ and high-orbit risk $\ge ht$: trivially $S_h(t) \ge ht$, while for every $t \in [0, 1/2]$ at $p = 0.01$ and $h = 0.58$, $P_h(t) - ht = p - 2pht = 0.01 - 0.0116t > 0$. By convexity and nonincreasing monotonicity of $f$, every convex combination achieving high-orbit risk $\le \epsilon$ requires $R_L(\epsilon) \ge f(\epsilon/h)/2 > 0.33559$ bits/slot.

 $\square$

Note that in `intervention/replay.py`, across $27{,}456$ exact small risk evaluations ($d \in \{2,3,4,5\}$, $p \in \{0, 0.01\}$) and $540{,}000$ generated $52$-bit histories ($m=13, d=4, p=0.01, \epsilon=0.035$), both the deterministic drift jump ($13 \to 15 \to 52$ vs. $26$ at $q \in \{0.03, 15/98, 0.75\}$) and the stochastic early-vs-late endpoints ($\le 0.25$ vs. $\ge 0.38798$ at low drift; $\ge 0.41576$ vs. $\le 0.26229$ at high drift) are verified to exact precision.

### 3.5 Intervention Extensions: Directed Graphs, General Alphabets, Reuse, and Audits

Eight companion modules under `intervention/` generalize Theorems 3.3 and 3.4 (Table 3):

1. **Directed repair graphs (`DIRECTED.md`):** When repair permissions $i \to j$ form an arbitrary directed graph, the posterior cycle-breaking converse extends by retaining *vertex-disjoint directed cycles* of length $k \ge 2$ with an even-parity error distribution $P$ on $\{0,1\}^k$ at rate $k - 1 - H(P)$ and risk $p + a_i(1-2p)t_i$. Odd-parity error laws $b=1$ are dominated by even-parity laws $b=0$ via the Gibbs maximum-entropy dual $\Phi_b(t) = \inf_{\lambda_i \ge 0} [\lambda\cdot t + \log_2 Z_b(\lambda)]$, where $Z_b(\lambda) = [\prod_i(1+2^{-\lambda_i}) + (-1)^b \prod_i(1-2^{-\lambda_i})]/2$ satisfies $Z_0 \ge Z_1$.
2. **General alphabets, exposed vs. hidden stopping (`ONLINE.md`, `FAMILIES.md`):** On arbitrary finite alphabets $A$, worlds $\Theta$, and pre-stream context $c \sim \pi_\theta(c)$:

    - Under a *hidden stop* (observer does not see memory labels), the exact minimum rate is $R_{\mathrm{hidden}} = \sup_P \inf_{(W_c) \text{ satisfying (H)}} \max_c I_P(X; U_c)$, attained in unknown-horizon streaming using $O(\mathrm{polylog} m)$ working bits and $m \mathrm{polylog}(m)$ time via growing microblocks with greedy covering. Notice the minimax order $\sup_P \inf_{(W_c)}$ cannot in general be swapped: `FAMILIES.md` §4 constructs a two-context erasure channel where fixed type-independent kernels incur $>0.40292$ bits/input versus the exact hidden optimum $0.393780\dots$.
    - Under an *exposed stop* (observer sees $c$ and the current memory state before deciding when to stop), the exact rate is the least $R$ admitting $z_c \in \operatorname{conv}\{v \in [0,1]^{\Theta_c} : \log_2 \tau^*(H_c(v)) \le R\}$ with $\sum_c \pi_\theta(c) z_{c\theta} \le e_\theta$, where $\tau^*(H_c(v))$ is the fractional covering number of safe cells $C \subseteq A$. In the one-outage calibration problem ($d=4, p=0.01, \epsilon=0.035, q=0.75$), hidden stopping costs $\le 0.26229$ bits/input while exposed stopping costs $0.5$ bits/input (rising to $1.0$ vs. $0.393780\dots$ in the two-context binary channel).
3. **Second-order finite-marginal synthesis (`MARGINALS.md`):** Requiring a single $B$-bit message to synthesize an output $Y^n$ whose every $k$-coordinate marginal ($|J| \le k$ fixed) matches $\prod_{i\in J} W(y_i \mid x_i)$ *exactly* for every $x^n$ yields $B_n(\mu) = n I(\mu) + r_j\sqrt{n V(\mu)} + o(\sqrt{n})$ and $B_n = nC + r_j\sqrt{n V_{\max}} + o(\sqrt{n})$, where $j = \lceil k/2\rceil$ and $r_j$ is the largest root of the monic probabilists' Hermite polynomial $\mathrm{He}_j$ ($0$ for $k=1,2$; $1$ for $k=3,4$; $\sqrt{3}$ for $k=5,6$; $\sqrt{3+\sqrt{6}}$ for $k=7,8$), proved via Gaussian quadrature on $\mathrm{He}_j$ and halfspace moment-hull interpolation.
4. **Adaptive $k$-query reuse (`REUSE.md`):** Answering $k$ distinct adaptive queries on the *same* $n$-bit record with joint success criterion (all $k$ correct) and finite mode transitions $P_{b,a,y,e}$ gives exact limiting optimal success $S_k(R) = \min_\lambda \max_{\pi:\int f(d)\pi(dd)\le R} V_k(\lambda, b_0; \pi)$ via $k$-step Bellman recursion and random-conditioning total-correlation control $k(k-1)/(2t)$. For $k=2, L=1$ at $R=1/2$, heterogeneous distortion coding gives optimal joint error $\in (0.08211794, 0.08211795)$ versus $0.11002786\dots$ for a homogeneous precision code.
5. **Multi-deadline composition and boundary signals (`COMPOSE.md`, `SIGNALS.md`):** Across $T$ sequential stages with boundary state $(h,c)$ ($h$ hidden, $c$ public to controller) and finite boundary signal $y$ to the questioner, backward convex-homogeneous Bellman operators $F_t(p)$ (Theorem H, uniting Theorems F and G) characterize exact feasibility across arbitrary mixed hidden/exposed stages, demonstrating that exposing intermediate boundaries or questioner-only side signals can double worst-case losses ($1/2$ vs. $1$; and $0.05045590$ vs. $0.125$ in `SIGNALS.md` §4).
6. **Weak conditional audits (`AUDIT.md`):** If the stopping observer does not see the checkpoint directly, but receives independent conditional samples $Z_t \sim (1-\rho_t)P_{0,t} + \rho_t P_{1,t}$ of true conditional risk $\rho_t$, let $J_t = \mathbb{E}_{Q_t}[((P_{1,t}-P_{0,t})/Q_t)^2]$ ($Q_t = (P_{0,t}+P_{1,t})/2$). By a predictable multiplicative-weights stopping subroutine and Snell-envelope epoch smoothing, $\sum_t J_t = \infty$ collapses the rate to the *full checkpoint exposure* region, whereas $\sum_t J_t < \infty$ recovers the hidden-label region via Pinsker's inequality on $\sum_{t>N} J_t / 8$. For symmetric noise $b_t = c t^{-\gamma}$, the transition occurs at $\gamma = 1/2$, whereas for rare positive-only alarms ($a_t=0$), it shifts to $\gamma = 1$.

**Table 3:** Summary of structural extensions in `research/lv5-open-dec17/intervention/`.

| **Module** | **Extension Axis** | **Exact Law / Characterization** |
|---|---|---|
| `DIRECTED.md` | Directed repair graphs $G$ | Vertex-disjoint directed $k$-cycles with even-parity Gibbs dual $\Phi_b(t) = \inf_\lambda [\lambda\cdot t + \log_2 Z_b(\lambda)]$; $Z_0 \ge Z_1$ eliminates odd parity |
| `ONLINE.md` | Streaming & exposed stopping | Hidden unknown-horizon streaming in $O(\mathrm{polylog} m)$ work bits; exposed rate via $\operatorname{conv}(V_L(R)\cup V_E(R))$ and fractional cover $\tau^*$ |
| `FAMILIES.md` | Arbitrary alphabets & context $c$ | $R_{\mathrm{hidden}} = \sup_P \inf_{W_c} \max_c I_P(X;U_c)$ vs. exposed $\operatorname{conv} D_c(R)$; type-adaptive vs. fixed kernel ($0.393780$ vs. $>0.40292$) |
| `MARGINALS.md` | Exact $k$-marginal synthesis | $B_n(\mu) = nI(\mu) + r_{\lceil k/2\rceil}\sqrt{nV(\mu)} + o(\sqrt{n})$, Hermite roots $r_j$ |
| `REUSE.md` | $k$ adaptive distinct queries | $S_k(R) = \min_\lambda \max_{\int f\le R} V_k(\lambda, b_0; \pi)$; $k=2, L=1, R=1/2$ yields $(0.08211794, 0.08211795)$ vs. $0.11002786\dots$ |
| `COMPOSE.md` / `SIGNALS.md` | $T$-stage deadlines & signals $y$ | Backward convex-homogeneous operator $F_t(p)$ (Theorems F, G, H) |
| `AUDIT.md` | Weak conditional audit $Z_t$ | Kakutani–Hellinger dichotomy: $\sum J_t = \infty \implies$ full exposure rate; $\sum J_t < \infty \implies$ hidden rate |

---

## 4. Online Credit Accounting and Persistent-State Pricing

In Sections 2 and 3, calibration and reads served a single delayed query. We now investigate what happens over an infinite horizon of repeated packets when unused experiment credits accrue over time, proving that **where the credit ledger is stored** governs the achievable error frontier.

### 4.1 Protocol, Pathwise Safety, and Single-Packet LP Duality

Fix a finite task alphabet of admissible pairs $u = (x,i)$ (record $x$, query $i$), a deterministic target $g(x,i)$, and bounded loss $\ell \in [0,1]$ for ordinary answers (with loss $0$ on $g(x,i)$). Nature fixes an oblivious sequence $(x_t, i_t, \theta_t)_{t \ge 1}$ with hidden mode $\theta_t \in [m]$ ($m \ge 2$) and public initialization $\theta_0$. Let $K_j$ count mode switches in prefix $1\dots j$ (including any transition from $\theta_0$ at $t=1$).

At each tick $t \ge 1$ (Figure 3(a)):

1. Carrying persistent boundary state $U_{t-1}$ (which accounts for *all* mutable cross-tick state: counters, credit ledgers, clocks, seeds, epoch indices, and learned parameters), the controller observes $x_t$ and seals a $B$-bit label $M_t \in \{0,1\}^B$ before $i_t$ arrives (retaining $U_{t-1}$ read-only until query $i_t$).
2. After seeing $i_t$, the controller picks a first sensor in $[m]$: matching $\theta_t$ returns $g(x_t,i_t)$ for free; missing returns an unmistakable erasure flag and reveals $\theta_t$ (automatic for $m=2$, explicit telemetry for $m > 2$). Upon a miss, the controller may either output an ordinary answer from memory or spend **one credit** for a guaranteed exact second read.
3. The controller updates $U_{t-1} \to U_t$ using $(M_t, i_t, \text{miss flag}, \theta_t, \text{action})$ and fresh private coins. Crucially, there is *no* external budget meter, wall clock, query archive, or attempt-then-refuse service: the controller itself must admit every paid read before issuing it.

Fix rational contracts $0 < \kappa \le \beta \le 1$ and $0 \le a \le 1$:

- **Performance scope ($K_j \le \kappa j$):** Evaluated on every sequence with $K_j \le \kappa j$ for all prefixes $j \ge 1$, measuring

    $$
    J = \limsup_{T \to \infty} \sup_{\text{perf.\ seqs}} \frac{1}{T}\mathbb{E}\sum_{t=1}^T \ell_t.
    $$
- **Physical safety scope ($K_j \le \beta j$):** Hard prefix spending $A_j \le a j$ must hold **pathwise** on every supported trajectory and every sequence with $K_j \le \beta j$ for all prefixes $j \ge 1$, where $A_j$ counts paid second reads through tick $j$.

Let $V_{\mathrm{bank}}$ be the infimum of $J$ over autonomous controllers with growing persistent state $U$, and $V_{\mathrm{fin}}$ the infimum over autonomous controllers whose boundary state set $U$ is fixed and finite (independent of $T$).

> **Figure 3 (PDF vector figure):** (a) Autonomous boundary loop separating packet cut $B$, persistent credit/debt state $U$, and pathwise safety admission $A_j \le aj$. (b) Quiet-prefix cycle erasure (Theorem 4.1): deleting boundary-state cycles after the first $h$ quiet ticks preserves the exact distribution of the $L$-tick suffix while remaining inside the safety drift cap $\beta$.

Define a deterministic *fallback code* $c$ as an encoder $\{0,1\}^* \to \{0,1\}^B$ and decoder outputting either an ordinary answer (loss $e_c(u) \in [0,1]$, $z_c(u)=0$) or a second-read request ($z_c(u)=1$, $e_c(u)=0$). Over mixed codes $\pi \in \Delta(\mathrm{codes})$, define the single-packet minimax price curve and its Fenchel–Legendre conjugate:

$$
L_B(\lambda) = \min_{\pi \in \Delta(\mathrm{codes})} \max_u \mathbb{E}_{c \sim \pi}\big[e_c(u) + \lambda z_c(u)\big],
   \qquad 
  F_B(s) = \sup_{\lambda \ge 0}\big\{ L_B(\lambda) - \lambda s \big\}. \tag{14}
$$

Because a never-request code is always feasible and $L_B(\lambda) \le 1$ (so $\lambda > 1$ is dominated by $\lambda = 1$), finite minimax and linear programming duality give

$$
F_B(s) = \sup_{\mu \in \Delta(\mathcal{U})} \min_{\pi :  \mathbb{E}_{\mu,\pi}[z] \le s} \mathbb{E}_{\mu,\pi}[e].
$$

Thus $F_B$ is nonnegative, nonincreasing, convex, $1$-Lipschitz, bounded by $1$, and vanishes for $s \ge 1$.

### 4.2 Credit-Ledger versus Finite-State Frontier

**Theorem 4.1 (Credit-Ledger vs. Finite-State Frontier).** 
Set $\gamma = 1 - 1/m$, $p = \min(\kappa, \gamma)$, and $d = \min(\beta, \gamma)$. Then

$$
V_{\mathrm{bank}} = p F_B(a/p),   \qquad   V_{\mathrm{fin}} = p F_B(a/d). \tag{15}
$$

For fixed task alphabet and rational costs, $V_{\mathrm{bank}}$ is attained using $O(\log T)$ persistent bits through tick $T$ (plus fixed code-index storage). Conversely, any autonomous controller achieving a uniform strict improvement over $V_{\mathrm{fin}}$ for all sufficiently large $T$ must have $\Omega(T)$ distinct reachable boundary states through tick $T$ (at least $\log_2 T - O(1)$ persistent bits).

*Complete Proof of the Path-Shortening Converse.* First observe it suffices to analyze $\kappa \le \gamma$ (so $p = \kappa$): if $\kappa > \gamma$, the class of sequences with $K_j \le \gamma j$ is a subset of the performance class (yielding the lower bound), and the finite-state controller below for $\beta \ge \gamma$ attains $\gamma F_B(a/\gamma)$ even on unrestricted sequences (yielding the upper bound).

Fix any $\lambda \ge 0$ and let $\mu_\lambda$ be a dual worst-case prior on task pairs $u = (x,i)$ attaining $L_B(\lambda)$ in the finite single-packet game. Take a large horizon $T$, set $w = T^{2/3}$, $L = \lfloor (pT - w)/\gamma \rfloor$, and $N = T - L$. Construct a random oblivious sequence as follows:

- For ticks $t = 1,\dots,N$ (*quiet prefix*), set $\theta_t = \theta_0$ with a fixed dummy pair $(x_0, i_0)$.
- For ticks $t = N+1,\dots,T$ (*i.i.d. suffix*), draw modes $\theta_t \sim \mathrm{Unif}([m])$ and pairs $u_t \sim \mu_\lambda$, all mutually independent and independent of the controller's private coins.

Notice that the mode-change indicators $\mathbf{1}\{\theta_t \ne \theta_{t-1}\}$ in the suffix are i.i.d. $\mathrm{Bernoulli}(\gamma)$. By Hoeffding's inequality and a union bound over all $L$ suffix prefixes $j \in [L]$, with probability $1 - L e^{-2 w^2 / L} = 1 - o(1)$, every suffix prefix of length $j$ has at most $\gamma j + w$ mode changes (the good event $\mathcal{G}$). On $\mathcal{G}$, for any $t = N + j$ ($j \le L$), total switches satisfy

$$
K_{N+j} \le \gamma j + w = p(N+j) + (\gamma - p)j - pN + w \le p(N+j) + (\gamma - p)L - pN + w \le p(N+j),
$$

because $L \gamma \le pT - w \implies (\gamma - p)L - pN + w = \gamma L - pT + w \le 0$. Hence on $\mathcal{G}$ every sequence belongs to the performance class $K_t \le \kappa t$ (and can be continued past $T$ quietly).

On every suffix tick $t > N$, regardless of which sensor the controller picks first, the miss probability is $\gamma$, independent of $(x_t, i_t)$, the sealed label, and the past; conditional on a miss, $\theta_t$ is uniform over the other $m-1$ modes. A hypothetical decoder can simulate that exact miss-telemetry distribution using fresh private coins and no extra knowledge of $\theta_t$, defining a valid single-packet fallback code on each tick. Hence for every $\lambda \ge 0$,

$$
\mathbb{E}[\text{suffix loss} + \lambda A_{\mathrm{suffix}}] \ge L \gamma L_B(\lambda), \tag{16}
$$

and discarding the bad event $\mathcal{G}^c$ loses at most $(1+\lambda) L \Pr(\mathcal{G}^c) = o(T)$ (since no conditioning on $\mathcal{G}$ was needed in simulating misses).

For any growing-state bank controller, on $\mathcal{G}$ pathwise safety caps $A_{\mathrm{suffix}} \le A_T \le aT$, so dividing (16) by $T$ and letting $T \to \infty$ (with $L\gamma / T \to p$) gives $J \ge p L_B(\lambda) - a\lambda$. Taking $\sup_{\lambda \ge 0}$ yields $V_{\mathrm{bank}} \ge p F_B(a/p)$.

Now suppose the controller has at most $S_T$ reachable boundary states through tick $T$. If $p = d$, then $p F_B(a/d) = p F_B(a/p) = V_{\mathrm{bank}}$, so the growing-bank converse above already yields $V_{\mathrm{fin}} \ge p F_B(a/d)$ and no controller can improve over $V_{\mathrm{fin}}$. To establish the finite-state lower bound and $\Omega(T)$-state converse when $V_{\mathrm{fin}} > V_{\mathrm{bank}}$, assume without loss of generality that $p < d = \min(\beta, \gamma)$, so in particular $p < \beta$. Define

$$
h = \left\lceil \frac{(\gamma - \beta)_+ L + w}{\beta} \right\rceil.
$$

For all sufficiently large $T$, $h \le N$ strictly: when $\beta \ge \gamma$, we have $h = \lceil w/\beta\rceil = O(T^{2/3}) < (1 - p/\gamma)T - O(T^{2/3}) = N$ (as $p < d = \gamma$); when $\beta < \gamma$, we have $N - h = \big[(1 - p/\gamma) - \frac{\gamma-\beta}{\beta}\frac{p}{\gamma}\big]T - O(T^{2/3}) = \frac{\beta-p}{\beta}T - O(T^{2/3}) > 0$.

Consider any realized state trajectory along the $N$-tick quiet prefix. Keep the first $h$ quiet ticks intact, and iteratively delete all boundary-state cycles in the remaining $N-h$ quiet ticks (Figure 3(b), formally verified in Lean 4 by `Credit.eraseCycles`, `Credit.distinctBound`, and `Credit.shortenedBudget` in `adaptation/Credit.lean`). This yields a supported shortened quiet prefix of length $N' \le h + S_T - 1$ arriving at the **identical** boundary state $U_N$. Because the controller is autonomous (its transitions and suffix behavior depend only on $U_N$, not on an uncharged clock or past random tape), the suffix conditional distribution given $U_N$ is unchanged. Moreover, on the shortened path, for any prefix of length $N' + j$ ($j \le L$) under $\mathcal{G}$, the total switches satisfy

$$
K_{N'+j}^{\mathrm{short}} \le \gamma j + w \le \beta h + \beta j \le \beta(N' + j),
$$

because $\beta h \ge (\gamma - \beta)_+ L + w \ge (\gamma - \beta)j + w$ for all $j \le L$. Thus the shortened path satisfies the **safety** drift cap $\beta$ (even if it violates the narrower performance cap $\kappa$). Pathwise safety on the shortened trajectory therefore enforces $A_{\mathrm{suffix}} \le a(L + h + S_T - 1)$ on $\mathcal{G}$. Dividing (16) by $T$, using $L\gamma/T \to p$ and $(L+h)/T \to p/d$ (since $\beta \ge \gamma \implies d = \gamma$ and $h/T \to 0$, whereas $\beta < \gamma \implies d = \beta$ and $(L+h)/T \to \frac{p}{\gamma} + \frac{\gamma-\beta}{\beta}\frac{p}{\gamma} = \frac{p}{\beta}$), we obtain

$$
J \ge p L_B(\lambda) - \frac{p}{d} a\lambda - \frac{a\lambda S_T}{T} - o(1).
$$

For fixed finite $S$, $S/T \to 0$ and taking $\sup_{\lambda \ge 0}$ proves $V_{\mathrm{fin}} \ge p F_B(a/d)$. For $T$-dependent state count $S_T$, if a controller improves uniformly over $V_{\mathrm{fin}}$ by $\Delta > 0$ for all large $T$, pick a finite $\lambda \ge 0$ achieving $p L_B(\lambda) - (p/d)a\lambda \ge V_{\mathrm{fin}} - \Delta/2$; then $a\lambda > 0$ and $a\lambda S_T / T \ge \Delta/2 - o(1)$, forcing $S_T = \Omega(T)$ (at least $\log_2 T - O(1)$ persistent bits). $\square$

### 4.3 Virtual Debt Achievability Across All Three Regimes

To prove matching upper bounds for (15) across all three controller regimes without oracle feedback on true answer errors, we introduce a virtual debt queue updated solely on first-read misses.

**Lemma 4.2 (Virtual Debt Potential and Epoch Tail Bound).** 
Fix a service ratio $s \in [0,1]$ and an epoch of at most $b \ge 1$ misses with step size $\eta = 1/\lceil\sqrt{b}\rceil$. Start at $Q_0 = 0$. Before each packet, select a mixed fallback code $\pi_t$ minimizing $L_B(\eta Q)$ independently of the forecast coin; if $\eta Q \ge 1$, select a never-request minimizer. On a hit, do not update $Q$; on the $j$-th miss ($1 \le j \le r \le b$), let $e_j, z_j$ be the realized intended ordinary error and intended request indicator, and update

$$
Q_j = (Q_{j-1} + z_j - s)_+,
$$

even if the physical ledger refuses the request. Then on any oblivious sequence with fixed miss times:

1. **One-step Lyapunov drift:** $\mathbb{E}[e_j + \frac{\eta}{2}(Q_j^2 - Q_{j-1}^2) \mid \text{past}] \le F_B(s) + \eta/2$.
2. **Maximal request discrepancy:** Every prefix discrepancy $\sum_{\ell=1}^k (z_\ell - s)$ is bounded above by $Q_k$, and

    
$$
\mathbb{E}\left[\max_{1 \le k \le r} Q_k\right] \le 2\sqrt{b(1 + 2/\eta)} = O(b^{3/4}).
$$

      (Moreover, if $s > 0$, using $M = 1/(\eta s)$ and $Y = (Q-M)_+^2$ sharpens this to $\mathbb{E}\max_{k\le r} Q_k \le M + 2\sqrt{b} = O_s(\sqrt{b})$ and $\mathbb{E}\max_{k\le r}[\sum_{j\le k} e_j - k F_B(s)]_+ = O_s(\sqrt{b})$ via Doob's $L^2$ maximal inequality, as proved in `STRONG_STOP.md`.)

*Proof.* Since $Q_j = \max(0, Q_{j-1} + z_j - s)$ and $|z_j - s| \le 1$, we have $Q_j^2 \le (Q_{j-1} + z_j - s)^2 \le Q_{j-1}^2 + 2 Q_{j-1}(z_j - s) + 1$ (verified in integer-scaled arithmetic by `Credit.debtBound` in `adaptation/Credit.lean`). Multiplying by $\eta/2$ and taking conditional expectation given the past yields

$$
\mathbb{E}\left[e_j + \frac{\eta}{2}(Q_j^2 - Q_{j-1}^2)  \Big|  \text{past}\right]
  \le \mathbb{E}\big[e_j + \eta Q_{j-1} z_j \mid \text{past}\big] - \eta Q_{j-1} s + \frac{\eta}{2}
  \le L_B(\eta Q_{j-1}) - \eta Q_{j-1} s + \frac{\eta}{2}
  \le F_B(s) + \frac{\eta}{2}.
$$

Summing over $j = 1,\dots,r$ and noting $Q_r^2 \ge 0$ bounds total expected intended loss by $r(F_B(s) + \eta/2)$.

For the maximal bound, since $Q_k - Q_{k-1} \ge z_k - s$, induction gives $\sum_{\ell=1}^k (z_\ell - s) \le Q_k$. Moreover, $Q_j^2 - Q_{j-1}^2 \le 2 Q_{j-1}(z_j - s) + 1 \le 2/\eta + 1$ whenever $Q_{j-1} \le 1/\eta$ (and whenever $\eta Q_{j-1} \ge 1$, the never-request minimizer sets $z_j = 0$ so $Q_j \le Q_{j-1}$). Let $\tau$ be the first miss $k \le r$ with $Q_k \ge y > 0$ (or $r$ if none). Then $\mathbb{E}[Q_\tau^2] \le r(1 + 2/\eta) \le b(1 + 2/\eta)$, so by Markov's inequality $\Pr(\max_{k\le r} Q_k \ge y) \le \min\{1, \frac{b(1+2/\eta)}{y^2}\}$. Integrating over $y \in (0,\infty)$ gives

$$
\mathbb{E}\left[\max_{1 \le k \le r} Q_k\right] \le \int_0^{\sqrt{b(1+2/\eta)}} 1 dy + \int_{\sqrt{b(1+2/\eta)}}^{\infty} \frac{b(1+2/\eta)}{y^2} dy = 2\sqrt{b(1+2/\eta)} = O(b^{3/4}).
$$
 $\square$

*Completion of Theorem 4.1 (Achievability in All Three Regimes).* Note first that a greedy physical ledger that accrues $a$ credits per tick and admits an intended request whenever balance $\ge 1$ guarantees $A_j \le aj$ pathwise on *every* trajectory, and its cumulative number of refused requests through tick $T$ equals the largest positive prefix excess $\max_{1\le t\le T} (\sum_{h=1}^t z_h - \lfloor a t \rfloor)_+$ (by the greedy admission recursion, adding at most $1$ to actual loss per refusal).

1. **Growing bank ($V_{\mathrm{bank}} \le p F_B(a/p)$):** Assume $\kappa \le \gamma$ (so $p=\kappa$). Predict the last observed mode $\theta_{t-1}$; its miss count at every prefix $j$ equals $K_j \le pj$ on performance paths. Run Lemma 4.2 with $s = \min(1, a/p)$ across doubling miss epochs of lengths $b_\ell = 2^{\ell-1}$ ($\ell = 1,2,4,\dots$). Because $s K_j \le a j$ on every performance prefix, expected total refusals through $T$ are bounded by $1 + \sum_{\ell : \sum < T} O(b_\ell^{3/4}) = O(T^{3/4}) = o(T)$, and total expected intended loss is at most $K_T F_B(s) + O(T^{3/4}) \le p T F_B(a/p) + O(T^{3/4})$. All counters, epoch lengths, and rational LP solutions at price $\eta Q$ require $O(\log T)$ persistent bits (plus fixed finite code index storage).
2. **Finite controller, $\beta < \gamma$ ($d = \beta$):** Predict the last observed mode. Partition misses into consecutive fixed-size blocks of $b$ misses (for an arbitrarily large fixed constant $b$). Issue zero paid reads in miss-group $1$, and allow at most $\lfloor s b \rfloor$ paid reads in each subsequent miss-group $j \ge 2$ where $s = \min(1, a/\beta)$. On any safety path ($K_t \le \beta t$), during miss-group $j$ the total number of misses is at least $(j-1)b + 1$, so $(j-1)sb \le s K_t \le s\beta t \le a t$; thus the hard physical cap $A_t \le at$ holds pathwise. Running one $b$-miss virtual debt epoch of Lemma 4.2 per group yields expected denials $\le O(b^{3/4}) + 1$ per completed paid group, and the first and final partial groups cost at most $2b$. Dividing by $T \to \infty$ gives $J \le p F_B(a/\beta) + O(b^{-1/4})$; taking $\inf_b$ matches $V_{\mathrm{fin}} = p F_B(a/d)$.
3. **Finite controller, $\beta \ge \gamma$ ($d = \gamma$):** Partition time into fixed-length calendar blocks of $b$ ticks, allowing zero paid reads in block $1$ and at most $\lfloor ab \rfloor$ paid reads in each subsequent block (trivially safe pathwise on every trajectory, even with arbitrary switches). Within each $b$-tick block, independently of the packet and code draws, maintain $v \in [0,1]$ (initialized at $v=0$) and predict the uniform mode with probability $v$ and the last mode with probability $1-v$. After observing the true switch indicator $k \in \{0,1\}$, update by projected online gradient descent [23]:

    
$$
v' = \mathrm{clip}_{[0,1]}\big(v - \eta(\gamma - k)\big),   \qquad   \eta = \frac{1}{\lceil\sqrt{b}\rceil}.
$$

      Conditional expected miss probability is $k + v(\gamma - k)$. Comparing $(v' - v_*)^2$ to both constant comparators $v_* \in \{0,1\}$ telescopes to bound the expected block miss count $M$ by $\mathbb{E} M \le \min(K_{\mathrm{block}}, \gamma b) + O(\sqrt{b})$. Moreover, because $v$ updates purely from actual switches $k$ (not private prediction draws), on any fixed mode sequence the realized miss indicators in a block are independent Bernoulli variables, so $\operatorname{Var}(M) \le b/4$ and $\mathbb{E}(M - \gamma b)_+ \le \sqrt{\mathbb{E}[(M-\gamma b)_+^2]} = O(\sqrt{b})$ (using $\mathbb{E} M \le \gamma b + O(\sqrt{b})$). Running one virtual debt epoch of Lemma 4.2 at $s = \min(1, a/\gamma)$ on the realized misses in each $b$-tick block caps expected denials per block at $O(b^{3/4}) + 1 + s\mathbb{E}(M - \gamma b)_+ = O(b^{3/4})$ (since $s\gamma \le a$). Summing over blocks and using $\min(K_{\mathrm{block}}, \gamma b) \le \min(\kappa T, \gamma T) = pT$ yields $J \le p F_B(a/\gamma) + O(b^{-1/4})$; taking $\inf_b$ matches $V_{\mathrm{fin}}$.

 $\square$

### 4.4 Many-Bit Threshold Shift and Content-Dependent Representation Value

**Corollary 4.3 (Many-Bit Binary Sealing Threshold).** 
In the repeated $n$-bit coordinate-query task ($x_t \in \{0,1\}^n$, delayed query $i_t \in [n]$, zero-one loss, $B = \lfloor nR \rfloor$), for $0 \le s < 1$,

$$
\lim_{n \to \infty} F_B(s) = (1-s) h_2^{-1}\left(\left[1 - \frac{R}{1-s}\right]_+\right), \tag{17}
$$

where $h_2^{-1}$ maps $[0,1] \to [0,1/2]$. Consequently, at $\kappa = 1/4$, $\beta = 1$, $a = 1/16$, and $m = 2$ ($\gamma = 1/2$, $p = 1/4$, $d = 1/2$, so $a/p = 1/4$ and $a/d = 1/8$):

- A growing-credit-ledger controller achieves vanishing error ($\lim F_B(1/4) = 0$) at sealing rate $R \ge 1 - 1/4 = \mathbf{3/4}$.
- Every fixed finite-state autonomous controller forces $\lim F_B(1/8) > 0$ until sealing rate reaches $R \ge 1 - 1/8 = \mathbf{7/8}$ (and at $R = 3/4$, $\lim V_{\mathrm{fin}}/p = \lim F_B(1/8) = \frac{7}{8} h_2^{-1}(1/7) \approx 0.00443028 > 0$).

*Proof.* For the lower bound, test on uniform independent $X \sim \mathrm{Unif}(\{0,1\}^n)$ and $I \sim \mathrm{Unif}([n])$ with a dual code mixture $\pi$ satisfying $\mathbb{E}[z] \le s$ and $\mathbb{E}[e] = F_B(s)$. Conditioning on the shared code index and sealed message $M$, each coordinate $i \in [n]$ is either requested ($z_i$) or guessed ($1-z_i$, error $e_i$). Setting $w_i = \min\{e_i, (1-z_i)/2\}$ and $z = \frac{1}{n}\sum_{i=1}^n z_i \le s$, $e = \frac{1}{n}\sum_{i=1}^n e_i$, $w = \frac{1}{n}\sum_{i=1}^n w_i \le e$, subadditivity of conditional entropy and binary Fano yield

$$
\begin{aligned}
R \ge \frac{B}{n}
  &\ge \frac{1}{n}\sum_{i=1}^n (1-z_i)\left(1 - h_2\left(\frac{w_i}{1-z_i}\right)\right) \\
  &\ge (1-z)\left(1 - h_2\left(\frac{w}{1-z}\right)\right)
  \ge (1-z)\left(1 - h_2\left(\min\left\{\frac{e}{1-z},\frac{1}{2}\right\}\right)\right),
\end{aligned}
$$

where the second inequality applies Jensen's inequality to the jointly convex perspective function $\phi(u,w) = (1-u)(1 - h_2(w/(1-u)))$ on $\{(u,w): 0 \le u < 1, 0 \le w \le (1-u)/2\}$ (extended continuously by $\phi(1,0) = 0$). Inverting $1 - h_2$ gives $e \ge (1-z)  h_2^{-1}([1 - R/(1-z)]_+)$, and nonincreasing monotonicity in $z \le s$ proves $\liminf F_B(s)$ is at least the RHS of (17).

For achievability, reserve $\lfloor sn \rfloor$ erased coordinates and Hamming-cover the remaining coordinates using blocks of length $\ell = \lfloor\log_2 n\rfloor$ and radius $\lfloor D\ell \rfloor$, choosing a fixed public list of $\lceil (\ell+1) 2^\ell / V_\ell(D) \rceil$ centers (size $2^{\ell(1 - h_2(D)) + o(\ell)}$). Keep the short tail of length $< \ell$ raw. Before encoding, rotate the $n$-bit vector by a uniformly random cyclic offset in $[n]$ and XOR every retained full block with the *same* uniform $\ell$-bit dither (storing both seeds in $O(\log n)$ boundary state bits, or taking $T \to \infty$ first at fixed $n$ and allocating $O(\log n)$ shared code selection bits in $U$). Every fixed $(x, i)$ then lands uniformly in a uniformly masked block, ensuring uniform pointwise request rate $s$ and pointwise error $D$ on non-erased positions, matching (17) as $n \to \infty$ and $D \downarrow h_2^{-1}([1 - R/(1-s)]_+)$. $\square$

**Theorem 4.4 (Strict Value of Content-Dependent Representation Updates).** 
Consider a $3$-class packet ($x \in \{0,1,2\}$, single classification query, $B = 1$, wrong-answer losses $(1, 1, 1/5)$ on classes $(0,1,2)$, effective credit ratio $s = 1/4$). Adaptive virtual-debt switching between two $1$-bit codes achieves $F_1(1/4) = \mathbf{1/20}$ per miss. By contrast, *every* content-independent encoding schedule (allowing arbitrary time-varying, randomized, and mode-dependent encoding maps whose distribution does not adapt to past packet content or decoder requests, even when paired with an omniscient adapting decoder) incurs per-miss loss at least

$$
\min_{0 \le r \le 1} \max\left(\frac{13}{140} - \frac{3r}{35},  \frac{r}{2} - \frac{1}{8}\right) = \frac{5}{82} > \frac{1}{20}, \tag{18}
$$

yielding a strict gap of at least $\frac{5}{82} - \frac{1}{20} = \frac{9}{820}$ per miss (i.e. $\ge 9p/820$ overall).

*Proof.* Set $c = 1/5$. Define two deterministic $1$-bit codes:

- **Code A:** Map $\{0,1,2\} \mapsto \{0,1\}$ by $0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto 1$; decode $0 \mapsto 0$, $1 \mapsto 1$ (zero requests, loss $1/5$ on class $2$, $0$ on classes $0,1$).
- **Code B:** Isolate class $2$: map $2 \mapsto 0$, $\{0,1\} \mapsto 1$; on label $0$ output $2$ (loss $0$), on label $1$ request a second read ($z=1$, loss $0$).

At any price $\lambda \ge 0$, mixing Code A with probability $\frac{\lambda}{\lambda + c}$ and Code B with probability $\frac{c}{\lambda + c}$ incurs cost $\frac{c\lambda}{\lambda + c}$ on class $2$ (from A) and $\frac{c\lambda}{\lambda + c}$ on classes $0,1$ (from B's request). Thus $L_1(\lambda) \le \frac{c\lambda}{\lambda + c}$. Subtracting $\lambda/4$ gives $\frac{c\lambda}{\lambda + c} - \frac{\lambda}{4} \le \frac{c}{4} = \frac{1}{20}$ identically because $\frac{1}{4}(c+\lambda)^2 - c\lambda \ge 0 \iff (\lambda-c)^2 \ge 0$ (verified in Lean 4 by `Credit.adaptiveUpper`). Conversely, at $\lambda = 1/5$ and prior $\mu = (1/4, 1/4, 1/2)$, any deterministic $1$-bit code must merge two classes into one label; merging $\{0,1\}$ pays $1/4$ (or $\lambda/2 = 1/10$ to request), while merging $2$ with $0$ or $1$ pays $\min(1/4, (1/2)\cdot(1/5)) = 1/10$ (or $\lambda(1/4+1/2) = 3/20$ to request). Thus $L_1(1/5) = 1/10$, so $F_1(1/4) = 1/10 - (1/5)(1/4) = 1/20$.

Now consider any content-independent encoding schedule in the i.i.d. uniform-mode suffix of the path-shortening converse (Theorem 4.1). Because the encoder map distribution on any fixed mode path is independent of past packets and requests, let $r \in [0,1]$ be the expected fraction of suffix ticks on which the encoder's $1$-bit map isolates class $2$ from $\{0,1\}$ (i.e. maps $2$ to one label and $\{0,1\}$ to the other). Crucially, $r$ is *common* to both packet test distributions below because the mode sequence distribution is identical.

1. *Test 1 ($\lambda_1 = 1/5$, prior $\mu_1 = (1/7, 1/7, 5/7)$):* Every class has weighted error mass $1/7$ (since $(5/7)(1/5) = 1/7$). On a tick where class $2$ is isolated, class $2$ pays $0$ while the merged pair $\{0,1\}$ pays at least $\min(1/7, 2\lambda_1/7) = 2/35$ (requesting on both costs $2/35$, answering one costs $1/7$). On a tick where class $2$ is merged with $0$ or $1$, the ambiguous label must contain one of $\{0,1\}$ and $2$, costing at least $\min(1/7, 1/7, \lambda_1(1/7 + 5/7)) = 1/7$. Thus expected price-weighted cost per miss is at least $r(2/35) + (1-r)(1/7) = 1/7 - 3r/35$. Subtracting $\lambda_1 s = 1/20$ gives per-miss loss $\ge 1/7 - 1/20 - 3r/35 = 13/140 - 3r/35$.
2. *Test 2 ($\lambda_2 = 1/2$, prior $\mu_2 = (1/2, 1/2, 0)$):* Whenever class $2$ is isolated ($r$), classes $0$ and $1$ share a label, incurring cost $\min(1/2, \lambda_2) = 1/2$. Thus expected price-weighted cost is at least $r/2$; subtracting $\lambda_2 s = 1/8$ gives per-miss loss $\ge r/2 - 1/8$.

Both lower bounds hold simultaneously even if the decoder adapts arbitrarily to all past history. Taking the maximum of the two bounds and minimizing over $r \in [0,1]$ equates $13/140 - 3r/35 = r/2 - 1/8$, giving intersection $r = 61/164$ and minimum $5/82 > 1/20$ (verified in Lean 4 by `Credit.scalarCodeCertificate`, `Credit.staticLower`, and `Credit.dynamicStrict`). $\square$

### 4.5 Adaptation Extensions: Drift Pareto, Handoffs, Audits, and Bundle Coverage

The remaining modules under `adaptation/` develop four major extensions of the credit-accounting framework (Table 4):

1. **Unknown-drift Pareto, multi-tier menus, and continuum regret (`PARETO.md`, `TIERS.md`, `CONTINUUM.md`, `DRIFT_REGRET.md`):** When the controller does not know which drift promise $p_j \in \{p_1 < \dots < p_k\} \subset (0,\gamma)$ holds, define the exposure coordinate $x_j = \frac{\gamma p_j}{\gamma - p_j}$ ($x_0 = 0$), spacing $w_i = x_i - x_{i-1}$, budget cap $b_j = a(1+x_j/\gamma)$, and loss cap $d_j = J_j(1+x_j/\gamma)$. By a multi-segment quiet-prefix burst converse and a priority-tier virtual-queue scheduler using quiet counter $N_t = \max_{u\le t}(u - M_u/\gamma)$, targets $(J_1,\dots,J_k)$ are simultaneously achievable iff there exist $1 \ge s_1 \ge \dots \ge s_k \ge 0$ satisfying

    $$
    \sum_{i\le j} w_i s_i \le b_j  \qquad  \text{and}  \qquad  \sum_{i\le j} w_i F_B(s_i) \le d_j  \qquad  (\forall j \in [k]).
    $$

      In the two-cap case ($k=2$), this simplifies to the exact Pareto curve $H(s) = r p F_B(s) + (1-r)\gamma F_B(\sigma)$ ($r = (\gamma-q)/(\gamma-p)$, $\sigma = (a-rps)/((1-r)\gamma)$), which in the $3$-class packet ($a=1/18, p=1/8, q=2/9, \gamma=1/2$) gives an irreducible ignorance price of $1/405$ ($1/360$ low forces $11/810$ high vs. $1/90$ informed) and minimax excess in $(0.00097780275, 0.00097780276)$. In the three-tier witness ($p=(1/8,2/9,1/3)$), the middle constraint $143/1944$ strictly binds past the endpoints ($1/18$ and $43/648$). Over the continuum $p \in [0,\gamma]$, letting $g$ be the greatest nonnegative convex minorant of $J$ with $g(0)=0, g(\gamma)\le \gamma f_0$ and $E(x) = (1+x/\gamma)g(\frac{\gamma x}{\gamma+x})$ with left derivative $e(x)$, a single controller attains $J(p)$ uniformly iff $\int_0^\infty [G(e(y)) - b]_+ dy \le a$, where $G$ is the left inverse of $F_B$ and $b = \min(1, a/\gamma)$. On the $3$-class task ($a=1/18, \gamma=1/2$), uniform additive drift regret $D_*$ satisfies $0.00171225021 < D_* < 0.00171225024$ (vanishing iff $F_B$ is affine on $[b,s_*]$).
2. **Priced handoff (`COMPOSITION.md`):** When an initial $N$-tick quiet preamble spends $C_N = \lfloor cN\rfloor$ units for an early calibration reading $y(p)$ and hands a deterministic tag $z=h(y)$ to the late-query controller, each tag cluster $S = \{p_1<\dots<p_k\}$ is jointly feasible iff $\sum_{j=1}^k w_j [G(e_j) - a'/\gamma]_+ \le a' - c'$ ($a'=a/r$, $c'=c/r$). On the $3$-class task ($a=1/20, r=1$), $I(\{1,2,3\}) = 1391/27000 > 1/20$ even with a free silent arm, whereas a $1$-bit coarse arm ($c=1/1000$) succeeds while an expensive full-identification arm ($c=1/25$) fails—and no private randomization between skipping and full calibration can cure the deficit.
3. **Noisy-telemetry robust handoff, priced blind audits, and fallible references (`ROBUST_HANDOFF.md`, `PRICED_AUDIT.md`, `FALLIBLE_REFERENCE.md`):** When the first-read flag $f_t$ and imputed mode telemetry $\widetilde{\theta}_t$ are noisy and paid repeats only certify truth with conditional probability $q$, substituting the certified-receipt curve $F_q$ yields a pathwise-safe controller with an explicit additive error decomposition in $D_T$ (mode errors), $E_T^+, E_T^-$ (false erasures and silent mismatches), $W_T^{(1)}, W_T^{(2)}$ (wrong accepted first/reference replies), and signed shortage $S_T(q) = \sum b_h(q - I_h^{\mathrm{good}})$. A blinded, separately escrowed Horvitz–Thompson confidence sequence ($\pi_t$ locked before the draw) bounds these audit metrics uniformly over all stopping times, and for a fallible reference kernel $Q_v(z\mid x)$, target loss $\ell$ is identifiable iff $\ell \in \operatorname{range}(Q_v^\top)$ (with binary score range $|\ell(1)-\ell(0)|/\operatorname{TV}(Q_0, Q_1)$), exposing a common-mode counterexample where marginal calibration agrees ($1/10$) while conditional primary error jumps from $0$ to $1/5$.
4. **Joint and asymmetric bundle coverage (`COMPLEMENTARY_BUNDLES.md`, `JOINT_BUNDLES.md`, `ASYMMETRIC_BUNDLES.md`, `FREE_PURCHASE.md`, `GRAPH_BUNDLES.md`, `FOREST_COVERAGE.md`, `UNICYCLE_COVERAGE.md`):** For precommitted differential probe bundles $Y_j = X_j \oplus U$ (common unknown mask $U$ within each acquisition window) under zero-wrong-answer abstention:

    - Single $m$-point group ($k$ probes, $B$-bit seal): exact worst-pair coverage is $\binom{\min(k,B+1)}{2}/\binom{m}{2}$, giving long-run hard-budget rate $\rho_{\mathrm{late}} = \frac{\binom{L}{2}}{\binom{m}{2}}\min(1,a/L)$ ($L=\min(m,K,B+1)$) versus $\min(1,a/2)$ (early) and $\min(1,a/m)\phi_B(m)$ (exposed label).
    - Two-group joint seals and asymmetric weights: for equal capacities $u=v$ (or large weights), linear relative bitmaps are optimal ($H(r)$ obeys dyadic concavity $\Delta_{r+1} \le 2\Delta_r$). For unequal widths $(k_1,k_2) = (3,5)$, $B=3$, and weights $(8/5, 1)$, dyadic concavity breaks and a nonlinear $8$-label partition achieves $61/10 > 6$ (and $241/40 > 6$ under free subset purchase at average cost $5$).
    - Arbitrary effective graphs $H$: rank-constrained edge density $h(r) = \max\{|F| : F \subseteq E(H), r_H(F) \le r\}$ yields exact bitmap characterizations on forests (uniform matroid polytope with DP oracle), unicycles, and cactus graphs ($h(r) = s + \max\{j : \sum_{\ell=1}^j d_\ell \le s\}$).

**Proposition 4.5 (Synthetic $4{,}194{,}304$-Packet Replay Verification, `adaptation/replay.py`).** 
At the binary repeated-packet test point ($\kappa=1/4$, $\beta=1$, $a=1/16$, $m=2$), across $16$ oblivious stress paths totaling $4{,}194{,}304$ generated $4{,}096$-bit packets per policy, an explicit non-optimal cyclic omission code incurred $425$ errors ($0.0101\%$) under the growing-bank virtual-debt controller, $65{,}093$ errors ($1.5519\%$) under wide-safety fixed time blocks, and $4{,}809$ errors ($0.1147\%$) under narrow-safety fixed miss blocks, while every audited prefix obeyed its declared physical cap (and running the narrow-safety policy on an all-switches all-requests out-of-class path violated the broad cap at tick $1{,}093$).

**Table 4:** Summary of structural extensions in `research/lv5-open-dec17/adaptation/`.

| **Module** | **Setting** | **Key Exact Result / Witness** |
|---|---|---|
| `PARETO.md` | Two nested drift caps $p<q$ | $H(s) = r p F_B(s) + (1-r)\gamma F_B(\sigma)$; gap $1/405$ ($1/360 \to 11/810$); minimax excess $\in (0.00097780275, 0.00097780276)$ |
| `TIERS.md` | $k$-tier drift menu $p_1<\dots<p_k$ | $\sum_{i\le j} w_i s_i \le b_j$, $\sum_{i\le j} w_i F_B(s_i) \le d_j$; interior binding $143/1944$ at $p_2$ |
| `CONTINUUM.md` / `DRIFT_REGRET.md` | Continuum $p\in[0,\gamma]$ | $\int_0^\infty [G(e(y))-b]_+ dy \le a$; $D_* \in (0.00171225021, 0.00171225024)$ |
| `COMPOSITION.md` | Priced early calibration handoff | $I(S) \le a'-c'$; $1$-bit arm ($c=1/1000$) beats full arm ($c=1/25$) on $1391/27000 > 1/20$ |
| `ROBUST_HANDOFF.md` / `PRICED_AUDIT.md` / `FALLIBLE_REFERENCE.md` | Noisy telemetry, blind audits, fallible references | Pathwise safety + $D_T,E_T^\pm,W_T^{(1,2)},S_T(q)$ error split; Horvitz–Thompson CS; $\ell \in \operatorname{range}(Q^\top)$ and $0$ vs. $1/5$ common-mode trap |
| `COMPLEMENTARY_BUNDLES.md` / `JOINT_BUNDLES.md` / `ASYMMETRIC_BUNDLES.md` / `FREE_PURCHASE.md` | Differential mask bundles | $\binom{\min(k,B+1)}{2}/\binom{m}{2}$; equal-width linear bitmap optimality vs. asymmetric nonlinear gap $61/10 > 6$ and $241/40 > 6$ |
| `GRAPH_BUNDLES.md` / `FOREST_COVERAGE.md` / `UNICYCLE_COVERAGE.md` | Effective graph $H$ coverage | Exact dyadic-concave rank frontiers for forests, unicycles, and cactus graphs |

---

## 5. Lean 4.19.0 Verification Inventory, Exact Audits, and Non-Claims

Every finite discrete algebraic and combinatorial step underlying Paper 01 is formalized in Lean 4.19.0 with **zero `sorry`** across all **15** Paper-01 Lean files verified in Cloud CI job `lean-r1-r47-core` (Table 5), and every finite numerical witness is reproduced by zero-dependency CPU audits (Table 6).

**Table 5:** Complete Lean 4.19.0 formal verification inventory across all 15 Paper-01 modules (0 `sorry`).

| **Lean 4.19.0 Module** | **Core Theorems** | **Kernel-Checked Statement Scope** |
|---|---|---|
| `MenuBinaryCore.lean` | `binary_probe_eq_or_complement` | Any binary probe separating all opposite-target pairs of a nonconstant target equals the target or its complement (axiom `propext`). |
| `information/Replay.lean` | `replay_exact`, `transcript`, `injective_disclosure`, `one_last_rank`, `counted_errors`, `parity_transfer` | Prefix visibility equivalence for adaptive read trees, transcript path/output determinism, disclosure injectivity, exact $r+1$ last-rank counting, and XOR parity error transfer. |
| `information/SafeTree.lean` | `path_inj`, `nodup_subset_length`, `capacity`, `seal_capacity`, `xor_child_sep`, `accumulated_safe`, `local_reuse`, `no_collapsed_branch` | Relative coset-tree certificates allowing local code reuse across parents, cardinal injection capacity bound, XOR reference cancellation, nested chain safety, and $4$-history $[2,1]$ impossibility control. |
| `information/XorBasis.lean` | `repr_unique`, `join_unique`, `quotient_transversal`, `phase_code_sep`, `duplicate_iff_dependent`, `span_safe`, `reject_distinct_but_dependent` | Linear independence of bitvector generators, exact $2^r$ quotient transversals, computable quotient-code separation, span closure of safety predicates, and dependent triple rejection. |
| `information/matrix-chain/SafeTree.lean` | (Mirrors `SafeTree`) | Self-contained coset-tree capacity library for the `matrix-chain` Lean package. |
| `information/matrix-chain/XorBasis.lean` | (Mirrors `XorBasis`) | Self-contained $\mathbb{F}_2$ basis and quotient transversal library for the `matrix-chain` Lean package. |
| `information/matrix-chain/MatrixChain.lean` | `obs1_fibre`, `obs2_fibre`, `small_fibre`, `large_fibre`, `executable_restore1/2`, `archive_safe`, `arbitrary_decoder_needs_four`, `reject_wrong_kernel`, `reject_wrong_blind_rank` | Exact $5$-bit nested blind-space model ($U_1 \subset U_2$), $2$-bit executable linear archive restoration, $4$-label lower bound for arbitrary nonlinear decoders, and rank-mismatch negative controls. |
| `information/Cofailure.lean` | `two_erasure_syndrome`, `same_side_distinguishes`, `edge_endpoint_exists` | Identifiability of two erased bits from distinct nonzero $\mathbb{F}_2$ syndrome columns, message separation under identical side values, and disjoint incident endpoint existence for distinct edges. |
| `information/Geometry.lean` | `orbit_preserved`, `anchored_transitive_kernel`, `loss_path_decode`, `different_modes` | Orbit invariance under involutions, triviality of transitive reflection kernels with a singleton anchor, stripe-path XOR decoding, and modal-label separation under small overlap. |
| `information/Metadata.lean` | `witness_becomes_guaranteed`, `full_flip_collides`, `cycle_is_not_injective`, `toggle_preserved_by_extension` | Conversion from witnessed to guaranteed two-variable dependence, non-injectivity of pure cyclic XOR maps, and preservation of guaranteed toggles under commuting face extensions. |
| `information/ActionWidth.lean` | `unread_pair_collision`, `opposite_support_choices`, `partial_budget_lower`, `complement_normalisation` | Stored-parity collision under target/mate flip, cross-color swap contradiction, alternating-read lower-bound arithmetic, and complement-normalized mask cancellation. |
| `information/ActionError.lean` | `product_natAbs_bound`, `filtered_product_upper`, `fair_flip_averages`, `paid_seed_charge` | Even-moment bounded-product domination, all-plus coefficient maximality, fair-flip parity averaging, and exact shared-$m$-bit seed charge accounting. |
| `information/JointFront.lean` | `light_min`, `heavy_min`, `minima_attained`, `intensity_mix`, `positive_gap` | Integer-scaled $16\times$ light/heavy witness minima ($=9$), exact $3:1$ mixture slope cancellation ($=36$), and strict $9/8 > 1$ joint exponent gap. |
| `information/Partition.lean` | `saturated_common_decoder`, `any_screen_change_at_tested_group` | Saturated-fiber decoder equality across partitions and localization of active screening updates to the tested group. |
| `adaptation/Credit.lean` | `suffix`, `eraseCycles`, `distinctBound`, `shortenedBudget`, `scalarCodeCertificate`, `staticLower`, `dynamicStrict`, `amgmAux`, `adaptiveUpper`, `debtBound` | Quiet-prefix walk cycle erasure, $S$-state shortened-budget bound, exhaustive $128$-case $3$-class certificate, static $5/82$ vs. dynamic $1/20$ separation, and integer virtual-debt potential inequality. |

**Table 6:** Zero-dependency deterministic CPU audits reproducing Paper 01 finite witnesses.

| **Audit Script** | **Deterministic CPU Verification Scope** |
|---|---|
| `check_menu_core.mjs` | Exhausts $2{,}947{,}203$ pruned menu cells across $53$ $n=4$ fixtures matching $2^\nu$ exactly. |
| `information/audit.py` | Checks $140$ ($k=4$) and $534{,}105$ ($k=5$) partition subsets; $552{,}960$ ordinary + $2{,}304$ post-extraction replay traces ($1/3$ padded vs. $1/2$ unpadded); $48$ crossover points ($K \le 1{,}048{,}576$, gap $< 0.095$); $49 \to 21$-bit witness across all $128 \times 8$ block–seed pairs and $24{,}696$ controller calls. |
| `intervention/replay.py` | Evaluates $27{,}456$ exact small intervention risks ($d=2\dots 5, p\in\{0,0.01\}$), $540{,}000$ synthetic $52$-bit histories ($m=13$), and rational enclosures for the $d=4, q=0.42$ mixing witness. |
| `adaptation/replay.py` | Checks $128$ scalar fallback codes, $66{,}066$ OGD forecast paths, $530$ pumping graphs ($1{,}570$ start cases), $0.00443028$ finite-state limit at $R=3/4$, and $4{,}194{,}304$ synthetic $4{,}096$-bit packets per policy ($0.0101\%$ bank, $1.5519\%$ finite-time, $0.1147\%$ finite-miss, out-of-class failure at tick $1{,}093$). |

> **Scope and Explicit Non-Claims**  
> The Lean 4.19.0 modules formalize finite discrete, combinatorial, and accounting lemmas; they do *not* formalize the continuous entropy inequalities, random covering-code theorems, or asymptotic limits, which remain analytic proofs in this monograph. Every model is a synthetic mathematical interface with declared hard bounds. No physical RF waveform dataset, measured device energy (joules), or learned neural/LLM host evaluation is claimed.

---

## References

1. A. Ambainis, A. Nayak, A. Ta-Shma, and U. Vazirani, *Dense quantum coding and quantum finite automata*, arXiv:quant-ph/9804043, 1998.
2. A. Nayak, *Optimal lower bounds for quantum automata and random access codes*, Proc. FOCS, 1999 (arXiv:quant-ph/9904093).
3. I. Tamo and A. Barg, *A family of optimal locally recoverable codes*, IEEE Trans. Inf. Theory 60(8):4661–4676, 2014 (arXiv:1402.0916).
4. I. Tamo, A. Barg, and A. Frolov, *Bounds on the parameters of locally recoverable codes*, IEEE Trans. Inf. Theory 62(6):3070–3083, 2016 (arXiv:1506.07196).
5. P. Gopalan, C. Huang, H. Simitci, and S. Yekhanin, *On the locality of codeword symbols*, IEEE Trans. Inf. Theory 58(11):6925–6934, 2012 (arXiv:1106.3625).
6. A. S. Rawat, A. Mazumdar, and S. Vishwanath, *Cooperative local repair in distributed storage*, EURASIP J. Adv. Signal Process., 2015 (arXiv:1409.3900).
7. C. E. Shannon, *Coding theorems for a discrete source with a fidelity criterion*, IRE Nat. Conv. Rec., 1959.
8. E. Martinian, G. W. Wornell, and R. Zamir, *Source coding with distortion side information*, IEEE Trans. Inf. Theory 54(10):4638–4660, 2008 (arXiv:cs/0412112).
9. D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist. 24(2):265–272, 1953.
10. D. Blackwell, *An analog of the minimax theorem for vector payoffs*, Pacific J. Math. 6(1):1–8, 1956.
11. H. Permuter and T. Weissman, *Source coding with a side information “vending machine”*, IEEE Trans. Inf. Theory 57(7):4530–4544, 2011 (arXiv:0904.2311).
12. L. Ong, C. K. Ho, and F. Lim, *The single-uniprior index-coding problem*, IEEE Trans. Inf. Theory 62(6):3165–3182, 2016 (arXiv:1412.1520).
13. F. Arbabjolfaei and Y.-H. Kim, *Structural properties of index coding capacity using fractional graph theory*, Proc. ISIT, 2015 (arXiv:1511.01050).
14. L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13(4):383–390, 1975.
15. H. S. Witsenhausen, *The zero-error side information problem and chromatic numbers*, IEEE Trans. Inf. Theory 22(5):592–593, 1976.
16. R. W. Hamming, *Error detecting and error correcting codes*, Bell Syst. Tech. J. 29(2):147–160, 1950.
17. E. N. Gilbert, *A comparison of signalling alphabets*, Bell Syst. Tech. J. 31(3):504–522, 1952.
18. I. Newman, *Private vs. common random bits in communication complexity*, Inf. Process. Lett. 39(2):67–71, 1991.
19. F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977.
20. T. Szabó and E. Welzl, *Unique sink orientations of cubes*, Proc. FOCS, 2001.
21. T. Penttila, *Uniqueness of the inversive plane of order sixty-four*, Des. Codes Cryptogr. 90:827–834, 2022.
22. D. Dubhashi and D. Ranjan, *Balls and bins: A study in negative dependence*, Random Struct. Algorithms 13(2):99–124, 1998.
23. M. Zinkevich, *Online convex programming and generalized infinitesimal gradient ascent*, Proc. ICML, 2003.
24. M. Feder, N. Merhav, and M. Gutman, *Universal prediction of individual sequences*, IEEE Trans. Inf. Theory 38(4):1258–1270, 1992.
25. D. Shaviv, P.-M. Nguyen, and A. Özgür, *Capacity of the energy-harvesting channel with a finite battery*, IEEE Trans. Inf. Theory 62(11):6436–6458, 2016.
26. S. Kakutani, *On equivalence of infinite product measures*, Ann. Math. 49(1):214–224, 1948.
27. J. L. Snell, *Applications of martingale system theorems*, Trans. Amer. Math. Soc. 73(2):293–312, 1952.
28. R. D. Smallwood and E. J. Sondik, *The optimal control of partially observable Markov processes over a finite horizon*, Oper. Res. 21(5):1071–1088, 1973.
29. D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite universe*, J. Amer. Statist. Assoc. 47(260):663–685, 1952.
30. D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3(1):100–118, 1975.
31. W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. 58(301):13–30, 1963.
32. S. R. Howard, A. Ramdas, J. McAuliffe, and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2):1055–1080, 2021.
33. I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge Univ. Press, 2011.
34. O. Besbes, Y. Gur, and A. Zeevi, *Non-stationary stochastic optimization*, Oper. Res. 63(5):1227–1244, 2015.
35. N. Natarajan, I. S. Dhillon, P. Ravikumar, and A. Tewari, *Learning with noisy labels*, Proc. NeurIPS, 2013.
36. S. L. Hui and S. D. Walter, *Estimating the error rates of diagnostic tests*, Biometrics 36(1):167–171, 1980.
37. J. Edmonds and D. R. Fulkerson, *Transversals and matroid partition*, J. Res. Natl. Bur. Stand. B 69B(3):147–153, 1965.
