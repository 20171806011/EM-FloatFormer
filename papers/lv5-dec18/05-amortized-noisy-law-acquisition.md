# Amortized Noisy Linear Law Acquisition Under Hard Persistent Memory and Autonomous Clocks

**《硬持久记忆与自主时钟下的带噪线性规律摊销获取》**

*EM-FloatFormer LV5 Research Suite · Paper 05 of 05 (Flagship) · Base `882c3a5f` · 19 December 2026*  
*Canonical source monograph:* [`research/lv5-open-dec17/r201_noisy_amortization_persistent/NOISY_AMORTIZATION_FRONTIER.md`](https://github.com/20171806011/EM-FloatFormer/blob/882c3a5f/research/lv5-open-dec17/r201_noisy_amortization_persistent/NOISY_AMORTIZATION_FRONTIER.md) (13 chapters, 12,386 lines), [`PREDICTIONS.md`](https://github.com/20171806011/EM-FloatFormer/blob/882c3a5f/research/lv5-open-dec17/r201_noisy_amortization_persistent/PREDICTIONS.md), [`audit.py`](https://github.com/20171806011/EM-FloatFormer/blob/882c3a5f/research/lv5-open-dec17/r201_noisy_amortization_persistent/audit.py) (482 KB exact rational replay), and [`NoisyAmortizationCore.lean`](https://github.com/20171806011/EM-FloatFormer/blob/882c3a5f/research/lv5-open-dec17/r201_noisy_amortization_persistent/NoisyAmortizationCore.lean) (162 Lean 4.36.0 theorems, 0 `sorry`; [CI workflow](https://github.com/20171806011/EM-FloatFormer/actions/workflows/lv5-dec18-lean-and-audit.yml))

---

## Abstract

We resolve the Priority Open Question of R200: how does a resource-bounded agent operating under hard persistent cross-root memory $W$, hard total noisy query budget $Q$, and hard per-root cap $q$ trade off **global law acquisition** (Endpoint A), **independent per-root repetition** (Endpoint B), and **bounded-memory intermediate strategies** across $N$ independent production deadlines? At each root $i \in \{1, \dots, N\}$, a fixed unknown binary law $\theta \in \mathbb{F}_2^k$ persists across all deadlines; the sealed archive holds $(b_i, w_i) \sim \mathrm{Unif}(\mathbb{F}_2 \times \mathbb{F}_2^k)$ ($B = k + 1$ bits) alongside a late matched reference $Z_i \sim \mathrm{Unif}(\mathbb{F}_2)$, and the controller must emit $\widehat{Y}_i$ predicting $Y_i = b_i \oplus Z_i \oplus \langle \theta, w_i \rangle$ and update persistent state $S_{i+1} \in [2^W]$ before advancing, with no truth feedback or archive rewind. Each paid call selects an adaptive direction $u \in \mathbb{F}_2^k$ (one return and a $k$-bit header) and receives $\langle \theta, u \rangle \oplus F$ with fresh independent $F \sim \mathrm{Bern}(p)$, $p \in [1/4, 1/2)$. All surviving cross-root information—partial law estimates, budget counters, seeds, and timing or phase flags under autonomy—must fit inside $W$ bits.

We settle **both** sides of the R200 dichotomy and chart the complete phase diagram across $(k, N, Q, q, W, p)$, distinguishing **warm** ($T_{\mathrm{pre}} \le Q$) from **cold** ($T_{\mathrm{pre}} = 0$), **public clock** (index $i$ supplied) from **autonomous** (time-homogeneous root kernel), and **private coins** from **deterministic** controllers:

1. **Forced global acquisition:** Whenever worst-law average risk obeys $R = o(e_h)$ (where $e_h$ is the $h$-vote majority error, $h = \min(q, T)$), or vanishes at bounded average per-root information $\Delta^2 T / N$, an explicit extractor recovers the **entire** law $\theta$ from a uniformly sampled incoming state $S_I$, uniformly over all $\theta \in \mathbb{F}_2^k$.
2. **Exact finite switches and five-call reversal:** For $1 \le Q \le k$, $W \ge Q$, $k > 1$, $q > 0$, public B ties global A at $N_* = Q\Delta(2^k - 1)/((1+\Delta)^Q - 1)$, whereas autonomous B switches immediately after $N = Q$. At $(2, 2, 5, 3)$, $p = 1/4$, adaptive $3$-bit A ($149/1024$) beats public B ($156/1024$), which beats both $2$-bit adaptive A and fixed-list $3$-bit A ($161/1024$), reversing at $p_* \in (0.310601649935, 0.310601649936)$.
3. **Exact four-way minimax hierarchy:** At $(k, N, Q, q, W, p) = (2, 2, 4, 2, 1, 1/4)$, a single persistent bit strictly beats both endpoints and cleanly separates clocks from private coins:
   $$\frac{177}{1024}\ (\text{pub., rand.}) < \frac{1419}{8192}\ (\text{pub., det.}) < \frac{3739}{21504}\ (\text{aut., rand.}) < \frac{11631}{65536}\ (\text{aut., det.}) < \frac{3}{16}\ (\text{B}) < R_A\ (\text{A}).$$
   At $Q = q = 1$, **two autonomous bits** attain the unrestricted-memory optimum for every $k \ge 2$, whereas one bit strictly fails.
4. **Unified phase diagram and cold capacity transition:** For $W < k$, $\mathcal{L}(R^*) = \ln(1/R^*) = \Theta(1 + x)$ uniformly in $p$, yet public time strictly separates from autonomy in leading exponents—even at $W = 1$ ($v_2^{\mathrm{aut}} \in (1.55975, 1.55977)$ vs. $V_2^{\mathrm{pub}} \in (1.5600857, 1.56192)$ at $p = 1/4$), and the least public width beating $Dr$ at high spend is $\max\{k/2, k - \log_2(N/\ln(eN))\} + O(1)$. For warm $W \ge k$, $\mathcal{L}(R^*) = \Theta(1 + \max\{x, g\})$ uniformly, attaining Burnashev's zero-rate exponent $F_p = E_p - \ln\cosh(\lambda/6)$ via adaptive parity trees. Across cold $L \ge A_0 k$ ($\Theta(1 + \min\{L, H+z\})$) and the cold capacity transition $k < L < A_0 k$, one unified formula $V_W = 1 + \max\{x, \min(g, H+z, H+g_W, m)\}$ matches $\mathcal{L}(R^*)$ within $(\ln(ek))^{1+o(1)}$ at fixed noise.
5. **Computability and vanishing-bias obstructions:** A finite algorithm computes $R^*$ within factor $1+\epsilon$ in time polynomial in $T, 1/\epsilon, \ln(N+2)$ at fixed $(k, W)$, while Matveev's linear-forms-in-logarithms bound yields a strict deterministic cap separation at tiny bias $\Delta$.

The finite core is machine-checked in **162 Lean 4 theorems with zero `sorry`** (Lean 4.36.0, standard axioms only) and a **482 KB zero-float pure-stdlib Python audit** passing byte-for-byte in cloud CI.

## 中文摘要

本文系统解决了 R200 末尾提出的优先开放问题：在跨记录硬持久记忆上限 $W$、硬总查询预算 $Q$ 与单根查询上限 $q$ 的共同约束下，智能体如何在 $N$ 个独立生产截止期上权衡**全局规律获取**（端点 A）、**逐根独立重复投票**（端点 B）与**有限记忆中间策略**？未知固定规律 $\theta \in \mathbb{F}_2^k$ 跨全部 $N$ 根保持不变；每根封存 $(b_i, w_i)$（$B = k+1$ 比特）并配以同根参考 $Z_i$，智能体须在推进至下一根前输出 $Y_i = b_i \oplus Z_i \oplus \langle\theta, w_i\rangle$，无真值反馈且不可回读旧档案。每次付费查询可选任意自适应方向 $u \in \mathbb{F}_2^k$ 并获得独立新噪 $\mathrm{BSC}(p)$ 返回值（$p \in [1/4, 1/2)$）。所有跨根状态（包括部分估计、剩余预算、随机种子及自治模式下的时钟/阶段位）均须计入 $W$ 比特。

本文同时闭合了 R200 二分问题的两端，并绘制了覆盖参数空间 $(k, N, Q, q, W, p)$ 的完整相图，严格区分**预热/冷启动**、**公开时钟/自治时钟**与**私有随机化/确定性控制**：

1. **强制全局获取（提取器定理）**：只要最坏固定规律下的平均风险满足 $R = o(e_h)$（$e_h$ 为单根 $h$ 次直接多数投票误差），或每根平均信息有界且风险趋零，显式提取器即可从均匀抽取的入根状态 $S_I$ 中对所有固定规律 $\theta$ 一致地恢复整条规律。
2. **精确有限端点切换与五次查询翻转**：在 $1 \le Q \le k, W \ge Q, k > 1, q > 0$ 时，公开时钟下端点 B 与 A 的精确切换点为 $N_* = Q\Delta(2^k-1)/((1+\Delta)^Q - 1)$，而自治 B 在 $N = Q$ 之后立即失效。在 $(2,2,5,3), p=1/4$ 处，3 比特自适应 A（$149/1024$）严胜公开 B（$156/1024$），后者又严胜 2 比特自适应 A 与固定列表 3 比特 A（$161/1024$），且前者在 $p_* \in (0.310601649935, 0.310601649936)$ 处反转。
3. **低记忆严格胜出与精确四路极小极大层级**：仅用 $W = 1$ 个自治比特即可严格击败 A 与 B 两个纯端点。在 $(2,2,4,2,1,1/4)$ 处精确解出全部四个极小极大值：
   $$\frac{177}{1024}\text{（公开随机）} < \frac{1419}{8192}\text{（公开确定）} < \frac{3739}{21504}\text{（自治随机）} < \frac{11631}{65536}\text{（自治确定）} < \frac{3}{16}\text{（端点 B）} < R_A\text{（端点 A）}。$$
   当全程仅允许单次查询（$Q = q = 1$）时，对任意 $k \ge 2$，**仅 2 个自治比特**即可精确达到无记忆限制的全局最优风险（1 比特则严格劣于最优）。
4. **完整相图与冷启动容量相变统一公式**：记 $\mathcal{L}(R^*) = \ln(1/R^*)$，则 $W < k$ 时在全部时钟与噪声下尺度均为 $\Theta(1+x)$（饱和时 B 的风险比不超过 $8/3$），但公开时钟可在主导误差指数上严格分离自治控制（甚至在 $W=1$ 处，$p=1/4$ 时 $v_2 \in (1.55975, 1.55977) < 1.5600857 < V_2 < 1.56192$），且大预算下超越二元散度 $Dr$ 所需的最小公开宽度为 $\max\{k/2, k - \log_2(N/\ln(eN))\} + O(1)$。预热 $W \ge k$ 的尺度为 $\Theta(1 + \max\{x, g\})$，零码率下自适应校验树达到 Burnashev 无限制反馈指数 $F_p = E_p - \ln\cosh(\lambda/6)$。冷启动大预算尺度为 $\Theta(1 + \min\{L, H + z\})$（自治稀疏区为 $\min(L, H+z, \max(z, z^{3/4})\sqrt{2^{W-k}})$）；在冷启动容量过渡区 $k < L < A_0 k$ 内，统一公式 $V_W = 1 + \max\{x, \min(g, H+z, H+g_W, m)\}$ 在固定噪声下于对数因子 $(\ln(ek))^{1+o(1)}$ 内刻画所有元组。
5. **有限前沿算法与微弱偏置数论障碍**：在固定 $(k, W)$ 下给出关于 $\ln(N+2)$ 多项式时间的 $(1+\epsilon)$ 相对精度有限算法；在极微弱偏置 $\Delta$ 下调用 Matveev 双对数线性型下界证明固定总预算下抬高单根上限可改变确定性一比特机器的主导首项增益阶。

全部核心离散引理与有限精确见证由 **162 条无 `sorry` 的 Lean 4 定理**机检认证，并配以 **482 KB 零浮点纯标准库 Python 精确有理数复算**（全量字节精确通过）。本文同时诚实列明剩余常数、风险比与渐近零偏置区的未闭合边界。

---

## 1. Exact Contract, Control Dimensions, and Canonical Scales

### 1.1 The Production Game and Pathwise Resource Ledger

Fix positive integers $k, N \ge 1$, nonnegative integer resource bounds $Q, q, W \ge 0$, and a known binary crossover parameter $p \in [1/4, 1/2)$. Before any coins are tossed or queries made, Nature fixes a single binary linear law $\theta \in \mathbb{F}_2^k$. Processing proceeds sequentially across $N$ independent production roots $i \in \{1,\dots,N\}$:

1. At root $i$, a literal archive seal $(b_i, w_i) \sim \mathrm{Unif}(\mathbb{F}_2 \times \mathbb{F}_2^k)$ occupying $B = k+1$ bits and a late, independently matched reference bit $Z_i \sim \mathrm{Unif}(\mathbb{F}_2)$ (at unit cost $a = 1$) arrive simultaneously with the incoming persistent state $S_i \in [2^W]$, where $[m] := \{0,1,\dots,m-1\}$.
2. Before advancing to root $i+1$, the controller may perform $T_i$ adaptive paid qualification queries and must emit a prediction $\widehat{Y}_i \in \mathbb{F}_2$ for the target label
   $$Y_i = b_i \oplus Z_i \oplus \langle \theta, w_i \rangle, \qquad (1)$$
   along with an updated persistent state $S_{i+1} \in [2^W]$.
3. No truth value $Y_i$, incurred loss, old archive $(b_j,w_j)$, reply transcript, address history, reference $Z_j$, or timing trace for $j < i$ survives into root $i+1$ outside the $W$-bit register $S_{i+1}$. Since $b_i$ and $Z_i$ are observable at root $i$, predicting $Y_i$ given $(b_i,w_i,Z_i,S_i)$ has the same error as predicting $\langle \theta, w_i \rangle$; in particular, the zero direction $w_i = 0$ is free of law uncertainty. A known-law comparator pays the identical archive and reference costs and incurs risk zero.

Each paid qualification call chooses an arbitrary address $u \in \mathbb{F}_2^k$ before querying a *fresh, independently matched* qualification trial. Its normalized reply is
$$R_{\mathrm{call}}(u) = \langle \theta, u \rangle \oplus F, \qquad F \sim \mathrm{Bern}(p),$$
where $F$ is independent of all preceding variables conditional on the chosen address $u$ and law $\theta$—even if the same $u$ is queried repeatedly within the same root. This formalizes the reset-capable trusted join of R198 and the full routed menu of R199. Every call (including a dummy query $u=0$) consumes one channel return and one $k$-bit address header, so at most $kQ$ header bits are transmitted across the entire execution. Within a single root, the address $u$ may be chosen adaptively from $(b_i, w_i, S_i)$ and earlier replies at root $i$, and may coincide with $w_i$ or differ from it.

*Hard pathwise budgets* must hold on *every supported trajectory* of coins and noise:
$$0 \le T_i \le q \quad (\forall i \in \{1,\dots,N\}), \qquad T_{\mathrm{pre}} + \sum_{i=1}^N T_i \le Q. \qquad (2)$$
All cross-root mutable state—posterior summaries, partial law estimates, residual budget counters, carried seeds, and phase/step flags—must be encoded inside $S_i \in [2^W]$. Scratch memory within a single root may be arbitrarily large, but is completely erased upon exiting root $i$; no uncharged peripheral may maintain a remaining-budget balance.

For any admissible policy $\pi$ in a specified control class, the fixed-law average risk and minimax risk are
$$R_\theta(\pi) = \frac{1}{N}\sum_{i=1}^N \Pr_\theta\{\widehat{Y}_i \ne Y_i\}, \qquad R(\pi) = \max_{\theta \in \mathbb{F}_2^k} R_\theta(\pi), \qquad R^* = \inf_\pi R(\pi). \qquad (3)$$
Notice the quantifier order: the worst *fixed* law $\theta$ sits outside the time average over $i=1,\dots,N$. Uniform-prior Bayes error $\bar{R} = 2^{-k}\sum_{\theta} R_\theta$ serves as a lower benchmark in converses, whereas every upper bound in this monograph is proved for the worst fixed law $\max_\theta R_\theta$.

### 1.2 Timing, Clocks, Randomness, and Pure Endpoints

We systematically partition the policy space along three orthogonal control axes:
- **Cold vs. Warm Timing:** *Cold* operation enforces $T_{\mathrm{pre}} = 0$; every root—including early acquisition roots—must answer on deadline and counts in (3), with no inter-root gap for extra calls. *Warm* operation permits a single pre-root session of $T_{\mathrm{pre}} \le Q$ paid calls using unrestricted session scratch, with only $S_1 \in [2^W]$ surviving into production; $T_{\mathrm{pre}}$ counts against $Q$ (outside the per-root cap $q$), and if $T_{\mathrm{pre}}$ varies across paths, any residual budget information needed later must fit in $S_1$.
- **Public Clock vs. Autonomous Kernel:** Under a *public clock*, the root index $i \in \{1,\dots,N\}$ and deterministic functions of $i$ are supplied freely to the controller, though past realized call counts $T_1,\dots,T_{i-1}$ are never supplied. Under an *autonomous* kernel, one single time-homogeneous transition/decision kernel executes at every root: there is no root counter, first-root indicator, progress clock, residual-budget oracle, or last-root flag. Any special initial state $S_1$ consumes one of the $2^W$ labels, and all phase or step tracking must reside in $W$.
- **Private Coins vs. Deterministic Control:** *Private* policies may draw fresh independent coins during initialization and inside each root/pre-session; persisting a coin across roots consumes space in $W$. *Deterministic* policies have no extra coins, though they may still use the observed fair seal bit $b_i$ locally for tie-breaking (and then XOR $b_i$ back into $\widehat{Y}_i$ to restore the sign). Where noted, certain converses allow a public mixture over programs chosen independently of $\theta$ at the start; however, a time-indexed public random tape is forbidden under autonomy because it leaks clock index $i$.

Installed read-only code, integer design constants, matrices, and transition/decoder tables are fixed independently of $\theta$ and realized data; we track their sizes separately from the mutable register $W$.

**Definition 1.1 (Pure Endpoints A and B).** Pure **Endpoint A** is a warm global-only policy: it executes at most $Q$ paid calls during the pre-session, forwards a $W$-bit message $S_1$, and makes zero paid calls during production ($T_i = 0$ for all $i$). Postprocessing $S_1$ online (via $S_{i+1}$) is permitted, though without new calls it yields no extra law information. Pure **Endpoint B** has zero persistent cross-root memory ($W = 0$) and thus no useful pre-session; we optimize $B$ over all single-root query trees of depth $\le q$ under (2) (which by Lemma 2.1 reduces to repeating $w_i$).

### 1.3 Canonical Scales and Elementary Estimates

Throughout the monograph we use base-$2$ bits for entropies and capacities and nats for error exponents ($\ln$). Set $M = 2^k$, $K = 2^W$, $d = 1 - 1/M$, $\Delta = 1 - 2p \in (0, 1/2]$, and $D_* = 2^{W-k} = K/M$. Define the single-channel information quantities:
$$C = 1 - h_2(p), \qquad \lambda = \ln\!\left(\frac{1-p}{p}\right), \qquad D = \Delta\lambda, \qquad E_p = -\ln\!\left(2\sqrt{p(1-p)}\right),$$
where $h_2(p) = -p\log_2 p - (1-p)\log_2(1-p)$ is binary entropy in bits, $D = \mathrm{KL}(\mathrm{Bern}(1-p)\,\|\,\mathrm{Bern}(p))$ is the binary KL divergence in nats, and $E_p$ is the Bhattacharyya exponent of $\mathrm{BSC}(p)$. Let $e_j$ denote the Bayes error of $j$ direct $\mathrm{BSC}(p)$ observations of an unbiased bit with fair tie-breaking:
$$e_j = \Pr\!\left(\mathrm{Bin}(j,p) > \frac{j}{2}\right) + \frac{1}{2}\Pr\!\left(\mathrm{Bin}(j,p) = \frac{j}{2}\right), \qquad e_0 = \frac{1}{2}.$$
Conditioning on the last observation at an even count $2j$ shows that $e_{2j} = e_{2j-1}$ for all $j \ge 1$.

Define the effective total budget $T$, per-root max depth $h$, average spend $r$, and information scales:
$$T = \begin{cases} Q & \text{warm},\\ \min(Q, Nq) & \text{cold},\end{cases} \quad h = \min(q,T), \quad r = \min\!\left(q, \frac{T}{N}\right), \quad x = Cr, \quad z = Ch, \quad L = CT, \quad g = \frac{(L-k)_+^2}{L},$$
with $g = 0$ at $L = 0$ and $(u)_+ := \max(u,0)$. For cold operation, define the acquisition-fraction factor $f$, log-horizon $H$, and early-root floor $P$:
$$f = \min\!\left\{1,\; \frac{1 + k/z}{N}\right\}, \qquad H = \ln\!\left(\frac{1}{f}\right), \qquad P = f e_h,$$
with $f = 1$ at $z = 0$. Write $\mathcal{L}(R) := \ln(1/R)$ for log-inverse risk. Matching $\mathcal{L}(R^*)$ up to constant or polylogarithmic factors equates error exponents up to those factors, and does *not* imply bounded ratios of tiny risks unless explicitly stated.

**Lemma 1.2 (Elementary Channel Inequalities).** *For every $p \in [1/4, 1/2)$ (so $0 < \Delta \le 1/2$):*
$$\frac{\Delta^2}{2\ln 2} \le C \le \Delta^2, \qquad 2\Delta \le \lambda \le (2\ln 3)\Delta \le \frac{8}{3}\Delta, \qquad \frac{1}{2}\Delta^2 \le E_p \le \frac{7}{12}\Delta^2, \qquad \frac{1}{4} e^{-2jE_p} \le e_j \le \frac{1}{2} e^{-jE_p},$$
*and moreover, letting $U_j$ be the sum of $j$ independent Rademacher ($\pm 1$) variables,*
$$e_j = \frac{1}{2} e^{-jE_p}\,\mathbb{E}_{\mathrm{fair}}\!\left[\exp\!\left(-\frac{\lambda |U_j|}{2}\right)\right] \ge \frac{1}{2}\exp\!\left(-jE_p - \frac{\lambda\sqrt{j}}{2}\right).$$

*Proof.* Expanding $1 - h_2((1-\Delta)/2) = \sum_{\ell\ge 1} \frac{\Delta^{2\ell}}{2\ell(2\ell-1)\ln 2}$ yields $\Delta^2/(2\ln 2) \le C \le \Delta^2$; $\lambda = 2\,\mathrm{artanh}(\Delta) = \sum_{\ell\ge 0} \frac{2\Delta^{2\ell+1}}{2\ell+1}$ shows $\lambda/\Delta$ increases strictly from $2$ to $2\ln 3 < 8/3$ on $(0, 1/2]$, giving $\lambda^2 \le \frac{64}{9}\Delta^2 < 15 E_p$ and $\lambda^2 \le 10C$; and $2E_p = -\ln(1-\Delta^2)$ gives $\frac{1}{2}\Delta^2 \le E_p \le \frac{7}{12}\Delta^2$ at $\Delta \le 1/2$. For $e_j$, comparing $P_0 = \mathrm{Bern}(p)^{\otimes j}$ and $P_1 = \mathrm{Bern}(1-p)^{\otimes j}$ via Bhattacharyya affinity $A = e^{-jE_p}$ and $\mathrm{TV}(P_0,P_1) \le \sqrt{1-A^2}$ gives $\frac{1}{4}e^{-2jE_p} \le e_j \le \frac{1}{2}e^{-jE_p}$. Summing $\min(p^{(j+u)/2}(1-p)^{(j-u)/2}, p^{(j-u)/2}(1-p)^{(j+u)/2}) = 2^{-j}e^{-jE_p}e^{-\lambda|u|/2}$ over $\{0,1\}^j$ and applying Jensen's inequality with $\mathbb{E}[|U_j|] \le \sqrt{j}$ yields the lower bound. $\square$

---

## 2. Core Converse Tools, Exact Endpoint Switches, and Forced Extraction

### 2.1 Active Binary Experiment Lemma and Exact Endpoint B

**Lemma 2.1 (Active Binary Experiment).** *Fix any pre-call information and a target bit $X \in \mathbb{F}_2$ whose prior minority probability is $m \in [0, 1/2]$. Any adaptive query tree of depth at most $h$ over arbitrary directions $u \in \mathbb{F}_2^k$ (even when all nuisance coordinates of $\theta$ remain unknown) incurs Bayes error at least that of $h$ direct $\mathrm{BSC}(p)$ observations of $X$, and hence at least $2m e_h$. Moreover, if the conditional expected number of calls under at least one value of $X$ is at most $\tau$, the Bayes error is also at least*
$$\frac{m}{2} e^{-D\tau} \;\ge\; \frac{4m(1-m)}{8} e^{-D\tau}.$$

*Proof.* Assume $m > 0$. Conditional on any internal transcript node and on $X \in \{0,1\}$, the next query $u$ yields reply $1$ with conditional probabilities $(v_0, v_1) \in [p, 1-p]^2$ (convex combinations of $p$ and $1-p$ over nuisance values). The four corners of $[p,1-p]^2$ are single-bit post-processings of one direct observation $Z = X \oplus F$: $(p, 1-p) \leftrightarrow Z$, $(1-p, p) \leftrightarrow 1 \oplus Z$, $(p, p) \leftrightarrow \mathrm{Bern}(p)$, and $(1-p, 1-p) \leftrightarrow \mathrm{Bern}(1-p)$. Mixing those four kernels simulates the entire adaptive tree from $h$ fresh direct observations of $X$, so Blackwell dominance yields $\Pr(\text{err}) \ge m(\alpha + \beta) \ge 2m e_h$. For the KL bound, along any path the conditional KL between two distributions in $[p, 1-p]$ is maximized at $(p, 1-p)$ with value $D$; the chain rule gives $\mathrm{KL}(Q_x \,\|\, Q_{1-x}) \le D \mathbb{E}_x[T_{\mathrm{tree}}] \le D\tau$. Setting $A = \sum_t \sqrt{Q_0(t)Q_1(t)} \ge e^{-\mathrm{KL}/2}$ and $\alpha + \beta \ge 1 - \sqrt{1-A^2} \ge \frac{1}{2}A^2 \ge \frac{1}{2}e^{-D\tau}$ yields $\frac{m}{2}e^{-D\tau}$. $\square$

**Proposition 2.2 (Exact Endpoint B).** *Under zero persistent memory ($W = 0$), the exact minimax risks under public clock and autonomy are*
$$R_{B,\mathrm{pub}} = \frac{d}{N}\min_{\substack{j_i \in \{0,\dots,q\} \cap \mathbb{Z} \\ \sum_{i=1}^N j_i \le Q}} \sum_{i=1}^N e_{j_i}, \qquad R_{B,\mathrm{aut}} = d\,e_{\lfloor r \rfloor},$$
*where $r = \min(q, T/N) = \min(q, Q/N)$.*

*Proof.* Under uniform prior on $\theta$, $w_i = 0$ (prob. $1/M$) has zero uncertainty while $w_i \ne 0$ (prob. $d$) has uniform target $X_i = \langle\theta, w_i\rangle$ ($m = 1/2$) conditional on past states since $W = 0$. Lemma 2.1 lower-bounds each root error by $e_{j_i}$, where $j_i \le q$ and $\sum j_i \le Q$ (forced to $j_i \equiv j \le \lfloor r \rfloor$ under autonomy). Conversely, repeating $u = w_i$ directly $j_i$ times (breaking ties with $b_i$) attains $e_{j_i}$ uniformly for every $\theta \in \mathbb{F}_2^k$. For $Q < N, q \ge 1$, autonomous B makes zero calls ($d/2$) while public B achieves $d\bigl(\frac{1}{2} - \frac{Q\Delta}{2N}\bigr)$. $\square$

### 2.2 Exact Finite Endpoint Switches and the Five-Call Reversal

Write $d_j = 1 - 2e_j$, $u_A = 1 - 2R_A/d$, and $H_A = 1 + (M-1)u_A = M(1 - 2R_A)$. Under Endpoint B, the marginal gains of odd votes satisfy $d_1 = \Delta$ and, for $j \ge 1$,
$$d_{2j+1} - d_{2j-1} = \Delta \binom{2j}{j} [p(1-p)]^j,$$
strictly decreasing in $j$ for $p \in [1/4, 1/2)$ since $\frac{4j+2}{j+1}p(1-p) < 1$. Hence public B first assigns one vote to as many roots as possible and then distributes pairs evenly up to the largest odd cap $\le q$.

**Theorem 2.3 (Short-Budget Switch and Five-Call Reversal).**
1. *(Exact budget-to-dimension switch.)* For $1 \le Q \le k$ and any $W \ge 0$, Endpoint A satisfies
   $$H_A \le (1+\Delta)^Q - \Delta^{\max(1,Q-1)}\!\left(1 - \frac{K}{2^Q}\right)_+,$$
   with equality $H_A = (1+\Delta)^Q$ attained **if and only if** $W \ge Q$. When $W \ge Q$, $k > 1$, and $q > 0$, public B ties global A at
   $$N_* = \frac{Q\Delta(2^k - 1)}{(1+\Delta)^Q - 1},$$
   with public B strictly winning for $N < N_*$ and global A strictly winning for $N > N_*$ (e.g. $N_* = 12$ at $k=4, Q=2, p=1/4$ for every $q > 0$). Under autonomy, B wins through $N = Q$ and strictly loses for every $N > Q$.
2. *(First redundant check $Q = k+1$.)* For $Q = k+1$ ($k \ge 1$),
   $$H_A \le H_*^{\mathrm{check}} := \sum_{j=0}^k \binom{k}{j}\Delta^{\min(j,\, k+1-j)},$$
   which for $k \ge 2$ is attained **if and only if** $W \ge k+1$ (at $k=1$, $W=1$ suffices and is necessary). For $Q = k+d'$ ($d'\ge 0$) and $W \ge Q$, an optimal policy front-loads all $k$ coordinate directions and adapts only the $d'$ check queries via
   $$L(G,z) = \sum_{w\in\mathbb{F}_2^k}\left|\sum_{a\in\mathbb{F}_2^{d'}} (-1)^{\langle a,z\rangle} \Delta^{|a| + |w \oplus G^\mathsf{T} a|}\right|.$$
3. *(Five-call reversal across storage, adaptivity, and noise.)* Set $(k,N,Q,q) = (2,2,5,3)$ and $x = \Delta = 1-2p$. With $H_B = 4(1-2R_{B,\mathrm{pub}}) = 4 - 3(e_1+e_3)$ and
   $$a = x(1-x^2)(2x-1), \quad b = x(1-x)(x^3+3x^2+4x-2), \quad c = x(1-x)(x^3+5x^2+4x-4), \quad g = -x(1-x^2),$$
   the exact minimax gap $4(H_A - H_B)$ equals $\max(a,b)$ for $W \ge 3$ adaptive A, $\max(g,c)$ for $W \ge 3$ fixed-list A, and $c$ for $W = 2$ adaptive A (allowing private coins on both sides, attained deterministically). At $p = 1/4$ ($x = 1/2$),
   $$\underbrace{\frac{149}{1024}}_{W=3,\ \text{adaptive A}} \;<\; \underbrace{\frac{156}{1024}}_{\text{public B}} \;<\; \underbrace{\frac{161}{1024}}_{W=2\ \text{or fixed-list }W\ge 3\text{ A}},$$
   where the optimal fixed list $(1,2,1,2,3)$ matches Dong–Yang's $(2,2,1)$ linear block code. The ranking between $W=3$ adaptive A and public B reverses exactly at $p_* = (1-x_*)/2$, where $x_*^3+3x_*^2+4x_*-2 = 0$, satisfying $0.310601649935 < p_* < 0.310601649936$.

*Proof sketch.* For Part 1, tracking the Walsh $\ell_1$ potential $S = \sum_w |\beta_w|$ under query $u$ gives $\mathbb{E}[S' \mid \text{past}] = (1+\Delta)S - \sum_w \min\{|\beta_w|, \Delta|\beta_{w\oplus u}|\}$. Linearly independent basis queries incur zero overlap penalty and multiply $S$ by $1+\Delta$, attaining $H_A = (1+\Delta)^Q$ iff $W \ge Q$; any dependent call or $W < Q$ compression loses at least $\Delta^{\max(1,Q-1)}(1 - K/2^Q)_+$. Strict convexity of $f(\Delta) = (1+\Delta)^k - 1 - (2^k-1)\Delta$ implies $u_A < \Delta$ for $k > 1$, yielding $N_*$. Part 2 evaluates normalized check penalties $D_\ell = (1+\Delta)e_{\ell+1}(\frac{\Delta}{1+\Delta})$, uniquely minimized by all-ones check $\ell = k$ ($k \ge 2$, forcing $W \ge k+1$), and front-loads a dynamic coordinate basis for general $Q = k+d'$. Part 3 prunes coordinatewise-dominated vectors in Bernstein basis $\{v^i(1-v)^{5-i}\}_{i=0}^5$ ($v = 2x$) across all 8 output tables, all 56 length-5 multisets, and all 70 four-table menus, giving exact attaining tree $(1,(2,(0,0,0),(2,0,6)),(1,(3,0,4),(3,1,5)))$ for $149/1024$ and $(1,2,1,2,3)$ for $161/1024$. $\square$

### 2.3 Information at the State Boundary and Forced Global Law Extraction

Let $\mu$ be the posterior on $\theta \in \mathbb{F}_2^k$ conditioned on $S_i$ under the uniform prior, with Walsh coefficients $\beta_w$ and minority probabilities $m_w = (1 - |\beta_w|)/2$. Freshness of $w_i$ implies
$$\mathbb{E}_w[\beta_w^2] = \sum_t \mu(t)^2 \le \max_t \mu(t), \qquad \frac{1 - \max_t \mu(t)}{4} \le \mathbb{E}_w[m_w] \le \frac{1 - \max_t \mu(t)}{2}.$$
Setting $\eta_i = 1 - \min\{1, K/M, G_k(n_i, p)\}$ (where $G_k(n, p)$ is the BSC sphere-packing success sum of the $2^{n-k}$ largest noise strings) and $\eta = \frac{1}{N}\sum_{i=1}^N \eta_i$, $\bar{s} = 1 - \eta$:

**Proposition 2.4 (Universal Finite Cut).** *Every policy (warm or cold, public or autonomous, randomized or deterministic) satisfies*
$$R \;\ge\; \max\!\left\{d e_T,\;\; \frac{\eta e_h}{2},\;\; \frac{\eta}{8}\exp\!\left(-\frac{DT}{N\eta}\right),\;\; \frac{\eta}{4} - \frac{T}{2N},\;\; \frac{1-\sqrt{\bar{s}}}{2} - \sqrt{\frac{(\ln 2)CT}{2N}}\right\}.$$

**Theorem 2.5 (Forced Global Law Extractor; eq. (8)).** *Given incoming state $S$ (and index $i$ if public), let $l_t(S, i)$ be the expected root error under hypothetical law $t \in \mathbb{F}_2^k$ and define $\widehat{t}(S, i) = \arg\min_t l_t(S, i)$. Draw $I \sim \mathrm{Unif}(\{1,\dots,N\})$ and set $\delta_t = \Pr_t\{\widehat{t}(S_I, I) \ne t\}$. Then for every fixed law $t \in \mathbb{F}_2^k$,*
$$R_t \;\ge\; \max\!\left\{\frac{\delta_t e_h}{2},\;\;\; \frac{\delta_t}{8}\exp\!\left(-\frac{2DT}{N\delta_t}\right)\right\}, \qquad \delta_t \le 4R_t + \frac{2T}{N}.$$
*Consequently, whenever $R = o(e_h)$, or $R \to 0$ with bounded average information $\Delta^2 T / N = O(1)$, we have $\max_{t \in \mathbb{F}_2^k} \Pr_t\{\widehat{t}(S_I, I) \ne t\} \to 0$.*

*Proof.* Distinct laws $t$ and $\widehat{t}$ disagree on $2^{k-1}$ directions $w$. On each disagreeing direction, Lemma 2.1 with $m=1/2$ bounds $l_t(S,i) \ge \frac{1}{2}(l_t + l_{\widehat{t}}) \ge \frac{e_h}{2}$ and $\ge \frac{1}{8}\exp(-2D\tau_t(S,i))$; averaging over $I$ and applying Jensen's inequality gives eq. (8). In `NoisyAmortizationCore.lean`, the two-law comparison is formalized directly over integers as $4\sum_{w} L(w) \ge 2^k J_h(1, 1)$. $\square$

---

## 3. Warm and Cold Global Acquisition, Capacity Transitions, Quadratic Memory, and Zero-Rate Feedback

We now develop the global acquisition phase diagram (Chapters 3–5 of the canonical source monograph), covering warm operation ($W \ge k$), normal- and moderate-deviation reserve pricing, the sharp quadratic-memory boundary at $q = 1, 2$, high-rate multiplicative risk matching, Burnashev's zero-rate feedback exponent, cold charged-counter prefix trees, and near-capacity call sharing.

### 3.1 Warm Uniform Scale, Global Codes, and Moderate-Deviation Dispersion

**Theorem 3.1 (Warm Uniform Scale and Dispersion; Theorems 1(a), 1(a)-disp.).**
1. *(Uniform scale in $p$.)* In the warm game with $W \ge k$, under either clock (public or autonomous) and already deterministically,
   $$\mathcal{L}(R^*) = \Theta(1 + \max\{x, g\})$$
   uniformly over $p \in [1/4, 1/2)$. Global A alone satisfies $\mathcal{L}(R_A) = \Theta(1 + g)$, while Endpoint B satisfies $\mathcal{L}(R_B) = \Theta(1 + x)$ by Proposition 2.2, Lemma 1.2, and Jensen's inequality. The lower bound on *risk* holds verbatim in the cold game using the cold value of $T$.
2. *(Moderate-deviation dispersion.)* Suppose $s := L - k > 0$, $s/L \to 0$, $g = s^2/L \to \infty$, and $V := p(1-p)(\lambda/\ln 2)^2$. For Endpoint A with $W \ge k$, and for the full warm game with $W \ge k$ and $x = o(g)$ (or cold with the split buffer when $H/g \to \infty$), uniformly in $p \in [1/4, 1/2)$,
   $$\mathcal{L}(R^*) = (1 + o(1)) \frac{s^2}{2TV}.$$

*Proof.* For $n$ calls ($L_n = nC \ge k$), sampling a random $n \times k$ binary matrix with i.i.d. fair entries and minimum-Hamming-distance decoding, setting $J = n + \log_2 P(F^n)$ ($\mathbb{E}[J] = L_n$, increment range $\le 4\Delta$), and splitting at $J = (L_n + k)/2$ via union bound above and Hoeffding below ($n(4\Delta)^2 \le 32 L_n$) yields expected block error at most
$$U_k(n) := \min\!\left\{1,\; \exp\!\left(-\frac{(L_n-k)^2}{64 L_n}\right) + 2^{-(L_n-k)/2}\right\}.$$
Picking the lexicographically first minimizing matrix makes this uniform over all $\theta \in \mathbb{F}_2^k$, giving $R_A \le U_k(Q)/2 \le \frac{1}{2}e^{-g/64}$ ($L_Q \ge k$). For the converse across the capacity window, we evaluate the exact same controller kernels at a noisier channel crossover $p' \in [p, 1/2]$ satisfying $L' := TC(p') = \min\{L, (k - 8\sqrt{k})_+\}$ (where $G_k(T, p') < 1/2$ gives $\eta \ge 1/2$ in Proposition 2.4). Applying Cauchy–Schwarz to the $T$-bit padded noise tape likelihood ratio between $p$ and $p'$ yields the uniform lower bound
$$R \;\ge\; \frac{1}{256}\exp\!\left(-\frac{32}{3}\Delta^2 r - \frac{8}{3}(\sqrt{g}+8)^2\right).$$
For dispersion, shifting $k$ by $a = \sqrt{gs}$ in $U_k(n)$ and matching Chernoff binomial tails at $p' - p = (1+o(1))s/(T\lambda/\ln 2)$ ($T\,\mathrm{KL}(\mathrm{Bern}(p')\|\mathrm{Bern}(p)) = (1+o(1))s^2/(2TV)$) establishes the exact dispersion constant. $\square$

### 3.2 Normal-Window Transitions, Erasures, and Exact $k$-Bit Pricing

Write $J_n = n + \log_2 P(F^n)$ and $t_n(a) = \Pr\{J_n \le k - a\}$ ($a > 0$). Conditioning on $\{J_{n_i} \le k - a\}$ (which uses only independent fictitious padding flips), Cauchy–Schwarz and Lemma 2.1 give the finite conditional cut
$$R \;\ge\; \frac{e_h}{N}\sum_{i=1}^N \big(t_{n_i}(a) - \sqrt{2^{-a}t_{n_i}(a)}\big)_+.$$
Let $F_* = \Phi((k-L)/\sqrt{TV})$ when $L \to \infty$ and $(k-L)/\sqrt{TV}$ stays bounded. When $W \ge k + 1$ and $Nz(1+z) = o(L)$ (warm), an *erasure linear decoder* with $n = T - Nq$ pre-calls saves a law estimate only if $J_n \ge k + a$ is unique and emits a single fallback label otherwise (invoking $q$ votes per root): choosing $1 + z \ll a \ll \sqrt{L}$ gives
$$R \;\le\; d e_q \Pr(J_n < k+a) + 2^{-a}, \qquad R^* = e_q(F_* + o(1)),$$
strictly beating both Endpoint A ($F_*/2$) and Endpoint B ($d e_q$) whenever $F_* \in (0, 2e_q)$. By contrast, at $W = k$, cold with $x = o(1)$ gives $R^* = \frac{1}{2}[\ell + (1-\ell)F_*] + o(1)$ ($\ell = T/(Nh)$). In the moderate-deviation window with $W \ge k+1$ and $Nz(g+z) = o(s^2)$, the exponents add: $\mathcal{L}(R^*) = \ln(1/e_q) + (1+o(1))\frac{s^2}{2TV}$.

When $W = k$ ($K = M$), there is no free erasure label. Writing $e = e_h$ and letting $(\alpha, \beta)$ be Type I/II errors of a binary test on $h$ direct votes against a candidate owner, define
$$G(a) = \min_{\alpha \le a}\frac{\alpha+\beta}{2}, \qquad r_c(t) = t G(c\,r_c(t)), \qquad \Psi_c(t) = \max\!\left\{t e,\; \min\!\left(\frac{e}{2c},\, r_c(t)\right)\right\}.$$
Setting $c = 1$ (autonomous) and $c = N$ (public) gives the finite $W = k$ converse $R \ge \Psi_c(t_T(a)) - \frac{1}{2}\sqrt{2^{-a}t_T(a)}$.

**Theorem 3.2 (Exact $k$-Bit Normal and Moderate Windows; §3).**
1. *(Normal window at $W = k$.)* Under $L \to \infty$, $(k-L)/\sqrt{TV} = O(1)$, $Nz(1+z) = o(L)$: $R^*_{\mathrm{aut}} = \Psi_1(F_*) + o(e)$ and $\Psi_N(F_*) - o(e) \le R^*_{\mathrm{pub}} \le \Psi_1(F_*) + o(e)$ (matching $\Psi_N(F_*) + o(e)$ whenever $N \to \infty$, $z \to 0$, or $z \to \infty$). For bounded $N, z$, $R^*_{\mathrm{pub}} = I(F_*) + o(1)$ via a finite-dimension $j_*$ limit game with one fair source $\perp$; at $N = 2, q = 1, p = 1/4$, $I(1/4) = 55/608$ (with plateaus $1/16$ on $[32/211, 8/49]$ and $1/8$ on $[16/43, 1/2]$), yet $I(1/40) = 1/82 > 1/84 = \Psi_2(1/40)$ because moving $\perp$ across owners incurs transition cost.
2. *(Moderate window at $W = k$.)* With $J_0' = s^2/(2TV)$, $t = e^{-J_0'}$, $u_c = (J_0' - \ln c)_+$, and $A_c = \ln(1/r_c(t)) = J_0' + B_c$, $\mathcal{L}(R^*_{\mathrm{aut}}) = A_1 + o(g)$ and $A_1 - o(g) \le \mathcal{L}(R^*_{\mathrm{pub}}) \le A_N + o(g)$. In the displaced-owner public regime ($\frac{\ln N}{m} \to a \in (0,1)$, $\frac{qD}{m} \to d \in (1-a, \infty)$, $m = J_0'$), $\lim \mathcal{L}(R^*_{\mathrm{pub}})/m = a + v_*$ ($1 < 1.009903 < 1.029179$ at $p=1/4, a=0.9, d=0.27$).
3. *(Path-selective two-block reserve.)* Splitting off $b = \max(0, \lfloor Nz - a \rfloor)$ coordinates when $D_0 = Nq \le T$ and spending $D_0$ in pretraining on the $b$ suffix bits only upon acceptance yields for $W \ge k+1$:
   $$R \;\le\; d e_q \Pr(J_n < k - b + a) + 2^{-a} + \frac{1}{2}U_b(D_0),$$
   relaxing the reserve conditions to $Nz(1+z) = o(L)$ (normal) and $Nz(g+z) = o(s^2)$ (moderate).

### 3.3 Normal Stopping Problem and Quadratic Memory Thresholds ($q = 1, 2$)

When $q = O(1)$ and $N \asymp k/C$ ($L = k + c\sqrt{TV} + o(\sqrt{L})$, $T/N \to \nu \in (0,\infty)$), at subquadratic memory $W = o(k^2)$ (cold $W/(k\ln^2(ek)) \to \infty$ or public $W=k$ batch rotation), Theorem 1(b)–(c) characterizes $1 - 2R^*$ via a continuous Gaussian stopping problem $\mathcal{V}(A, B; c)$. At $q = 1$ and quadratic memory $W = \Omega(kT)$, the learner can additionally *store the fresh directions $w_i$ and replies* on early roots while answering directly (earning $\Delta$ immediately) and decode the remaining bits at the end.

**Theorem 3.3 (Sharp Quadratic Coefficient at $q = 1$ and Intermediate Widths; Theorems 1(d)–(f)).** *Let $L = k + c\sqrt{TV} + o(\sqrt{L})$, $q = 1$, $p \in [1/4, 1/2)$ fixed, and $T/N \to \nu \in (0, \infty)$. Set $P = \Phi(-c)$, $t_0 = (1-\nu)_+$, $K_0(y) = (1+y^2)\Phi(-y) - y\varphi(y)$, contact point $b < \Phi^{-1}(\Delta)$ solving $\varphi(b)K_0(b) = -(\Delta - \Phi(b))K_0'(b)$, and $v(y) = \Delta - \Phi(y)$ ($y \le b$) vs. $K_0(y)(\Delta-\Phi(b))/K_0(b)$ ($y > b$).*
1. *(Unrestricted $q=1$ limit.)* The unrestricted limiting correlation $U = \lim(1 - 2R^*)$ equals $\frac{\Delta}{\nu} + (1 - \frac{1}{\nu})P$ (cold, $\nu \ge 1$) and $P + \frac{1-t_0}{\nu}\mathbb{E}[v((\sqrt{t_0}Z - c)/\sqrt{1-t_0})]$ (warm), governed by heat-equation potential $V(t,x) = (1-t)v((x-c)/\sqrt{1-t})$.
2. *(Necessary and sufficient quadratic width; Theorem 1(e).)* Whenever there is a strict gain over the subquadratic value $V_0$,
   $$1 - 2R^* = U + o(1) \quad\Longleftrightarrow\quad \liminf \frac{W}{kT} \ge \min(1, \nu)^2,$$
   under either clock (necessity holds even under an independent public choice of program). At $p = 1/4, q = 1, T \approx k/C, N = 2T$ ($\nu = 2, c = 0$):
   - $W = o(k^2)$ (normal stopping $V_0$): cold $[0.35632, 0.35985]$, warm $[0.23815, 0.24168]$.
   - $\liminf W/(kT) \ge 1$: cold $1/4$, warm $[0.2260630161, 0.2260630162]$.
3. *(Intermediate quadratic widths; Theorem 1(f).)* If $W/(kT) \to \beta > 0$, then cold satisfies $V_+ \le A_0 + P(B - A_0(1 - \min(1, 2\sqrt{\beta/\Delta})))_+$ (zero gain for $0 < \beta \le \frac{(1+\Delta-\nu)^2}{4\Delta}$ when $1 \le \nu < 1+\Delta$; e.g. $\nu=5/4, 0<\beta\le 1/32$ stays at $3/10$), while $V_0 > A_0$ guarantees $V_- - V_0 \ge \frac{\Delta}{\nu}\sqrt{\beta}\frac{V_0 - A_0}{B}$ (at $p=1/4, \nu=2, c=0, W = \lceil kT/16 \rceil$: $0.2683 < \liminf R^* \le \limsup R^* < 0.3332$).

*Proof structure.* Achievability stores $k - d$ free coordinates and $(1-t)T$ unresolved fresh directions in $kT((1-t)^2 + o_P(1))$ bits; the converse applies a two-list posterior support-counting lemma via zero-sum $\ell$-tuples in $\mathcal{H}^\ell$ and subexponentially rare sampling from decoder lists $\mathcal{D}_s$ of size $\le 2^{m - Cj + o(k)}$. $\square$

**Theorem 3.4 (Two-Call Adaptive Payment Separation; Theorem 1(g)).** *In the cold game (either clock) with $p = 1/4, q = 2, N = Q = T = \lfloor k/C \rceil \to \infty$, and $\beta_k = W/(kT)$:*
1. *If the total number of second payments is independent of the noise tape (any $W$), $\lim R^*_{\mathrm{restricted}} = 1/4$.*
2. *Without restriction, if $\limsup \beta_k < 2^{-31}$, still $\lim R^* = 1/4$ (via Blais–Tan–Wan's weight-$1,2$ affine-leaf rank lemma).*
3. *If $\liminf \beta_k > (1-C)/4$, then $7/32 \le \liminf R^* \le \limsup R^* < 1/4$; and if $\liminf \beta_k \ge 0.753$, then $7/32 \le \liminf R^* \le \limsup R^* < 0.23603$.*

### 3.4 High-Rate Multiplicative Error Matching and Horizon Tests

Set $n = T$, $D_0 = 2^{n-k}$, $V_j = \sum_{i=0}^j \binom{n}{i}$, $m = \min\{j : V_j \ge D_0\}$, $w_j = p^j(1-p)^{n-j}$, $\rho = 1 - G_k(n, p)$, $Z = \rho + D_0 w_m$, and $y = L/N$.

**Theorem 3.5 (High-Rate Multiplicative Matching and Horizon Tests; Theorems 1(h)–(o)).**
1. *(High-rate risk matching; Theorem 1(h).)* Above the critical rate ($L \to \infty$, $(L-k)/\sqrt{L} \to \infty$, $2\lambda_b \ge (1+\zeta)\lambda$) with $\frac{y}{g}\ln(e + \min\{z, g\}) \to 0$ (or $x = O(1)$), uniformly in $p$: $R_A \asymp_\zeta \rho$, warm $W \ge k$ satisfies $R^* \asymp_\zeta \rho$ ($R^*/\rho \to 1/2$ as $s \to 0$), and cold bounded $z$ gives $R^* \asymp \rho + f$. Using the capped noise law $\widetilde{P}(v) = Z^{-1}\min\{P(v), w_m\}$ at $p=1/4, k=1600, T=10000$ ($10^9\rho \in [4148, 4149)$), cold risk satisfies $10^6 R^* \in (1.968, 2.448)$ at $(10^{10}, 10000, 1600)$ (aut. $1601$) and $(1.968, 2.453)$ at $(10^{12}, 1, 10000)$ (aut. $10014$).
2. *(Sharp horizon transition at $Cq \asymp 1$; Theorems 1(i)–(k).)* In the warm moderate window ($s \to 0^+, g \to \infty$) with $W \ge k+1$, $R^*/\rho \to e_q$ iff $Ns^2 \to 0$ and $R^*/\rho \to 1/2$ iff $Ns^2 \to \infty$ (more generally $\ln(1+sx) + \ln(1 + \frac{W-k}{N^2}) = o(Ns^2)$). When $Ns^2 \to \sigma_0^2 \in (0, \infty)$, $R^*/\rho = \mathcal{R}_0 + o(1)$ for $W-k = o(N^2)$, dropping to $\mathcal{R}_1 < \mathcal{R}_0$ at $q=1$ iff $\liminf \frac{W-k}{CN^2} \ge 1$ (certified at $p=1/4, q=1, \sigma_0=1$: $[0.400264, 0.404714]$ vs. $[0.3871089186, 0.3871089187]$). At $W=k$ (fixed $p,q$), $R^*/\rho = \min\{\frac{1}{2}, \max(\mathcal{R}_0, \frac{B_\infty}{N\rho})\} + o(1)$ ($B_\infty = \frac{1}{2}\sum_{\ell\ge 1} e_{\ell q}$).
3. *(Single deadline $N = 1$ and confidence levels; Theorems 1(l)–(m).)* At $N = 1$ warm ($n = Q-h$) and $W \ge Q-h$, $R^* = \mathcal{P}_k(n,h)$. Confidence-leveled decoding achieves $R^* \sim \rho_n e_h$ at $W \ge k + O(1 + \log_2(1 + \frac{\ln(1+\min(g',Ch))}{\ln(1/s')}))$, and $\frac{R^*}{\rho e_q} = (1+o(1))\exp(\frac{C}{V} sCq)$ ($sCq = O(1), W \ge k+1$; $10^{20} R^* \in (7.018, 13.166)$ at $k=1600, N=1, Q=10200, q=200, W=1602, p=1/4$).
4. *(Retaining the vote factor at every horizon; Theorems 1(n)–(o).)* For $Y = sz\sqrt{N}$, $A = \min(Y,z,g)$, and $W \ge k+1$: $R^*/(\rho e_h) \to 1 \iff \min(z, Y) \to 0$; $\ln(R^*/(\rho e_h)) \asymp A$ when $A \to \infty$ and $Nh \le Q$; and at $z \to \infty, Y \to y \in (0,\infty)$, $\ln(R^*/(\rho e_h)) = (c_p + o(1))Y$ with $c_p = \sqrt{2E_p^2/(VD)}$ ($c_{1/4} \in (0.3999179935, 0.3999179936)$).

### 3.5 Zero-Rate Burnashev Feedback Exponent and Intermediate Cold Caps

**Theorem 3.6 (Zero-Rate Adaptive Parity Tree and Three-Law Converse; Theorem 1(p)).** *Set $a_0 = \lambda/2$, $F_p = E_p - \ln\cosh(a_0/3) = -\ln(p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3})$, and $d_M = \frac{M}{2(M-1)}$. For $k \ge 2$ ($d_M \le 2/3 < F_p/E_p < 1$) and $k = o(L)$:*
1. *(Global A and warm optimum.)* At $W \ge k$, $\mathcal{L}(R_A) = F_p T + o(T E_p)$, and for $N \ge 2$ the full warm minimax risk (and cold at $h=T$) satisfies $\mathcal{L}(R^*) = F_p T + o(T E_p)$. Every predetermined address list is capped at $d_M E_p T + o(T E_p)$ (e.g. at $k=W=2, p=1/4$: $1955/16384 < 2097/16384$ at $T=7$, and $\mathcal{L} > 1130$ vs. $< 971$ at $T=10{,}000$).
2. *(Cold $h = o(T)$.)* With workspace $W \ge 1 + \max(W_{\mathrm{walk}}, W_{\mathrm{batch}})$, $\mathcal{L}(R^*) \sim \min\{H + \ln(1/e_h),\, F_p T\}$.

*Proof.* Using the smooth second-maximum majorant $f_b(S) = \frac{1}{3b}\ln(2U^2/Z) \ge S_{[2]}$ ($z_t = e^{b S_t}, Z = \sum z_t, U = \sum_{t<v} z_t z_v$), analyzing $p_i = z_i/Z$ shows no coordinate of $\nabla f_b(S)$ exceeds another by more than $1/3$. If every nonzero character $\chi_u$ had $|\nabla f_b(S)\cdot \chi_u| > 1/3$, intersecting $> 2/3$-mass sets on $u, v, u\oplus v$ would identify a linear character $t_*$ contradicting the $1/3$ difference bound (verified in Lean via `separatingParity` and `gradientParity`). Choosing a balanced parity at each step yields $\Pr_t(\text{wrong}) \le \exp(-n F_p + O(\sqrt{n E_p k}))$. Conversely, tilting a three-law preference-majority account walk $A_s - 2B_t(s)$ to step mean $\rho = \tanh(a_0/3)$ forces both surviving terminal accounts $\ge A_n/3 - O(1/a_0)$ and risk $\ge c e^{-F_p T}/\sqrt{1 + T E_p}$. $\square$

In the intermediate cold-cap regime $c = h/T \in (0,1)$, Theorem 1(q) bridges $[\min(c+\nu, \ell_p - \xi_p c), \min(c+\nu, \ell_p)]$ via a finite block min-max game $V_{s,m,J}$, complemented by an explicit $20$-bit autonomous deterministic witness at $(2, 1000, 100000, 60000, 20, 1/4)$ yielding $R^* \in [\frac{3e_{60000}}{4000}, (1 + 10^{-63})\frac{3e_{60000}}{4000}]$.

### 3.6 Cold Charged-Counter Prefix Trees and Near-Capacity Call Sharing

For $L \ge A_0 k$ ($A_0 = 4 \cdot 10^6$), Chapter 4 establishes $cP + c e^{-aL} \le R^* \le A P + A e^{-bL}$, hence $\mathcal{L}(R^*) = \Theta(1 + \min\{L, H+z\})$, attained via backtracking unary-chain prefix trees with $b_* \le 41/\Delta^2$ calls per step packed into $W_{\mathrm{walk}} = k + \lceil\log_2[2(s_*+2)b_*(b_*+1)c_J]\rceil$ bits (sharpened to $k/(R_1 z)$ early paid roots, $R_1 > 0.771$, via masked block-code frames). Inside $k < L < A_0 k$, a deterministic split buffer gives $1 + \max\{x, \min(g, H+zs)\} \lesssim \mathcal{L}(R^*) \lesssim 1 + \max\{x, \min(g, H+z)\}$, while nested complementary-half parity bisections of length $A = 2^{\ell+1} - 1$ (Chapter 5) close the gap at fixed noise ($zs \ge 10^5$) to $\mathcal{L}(R^*) \gtrsim_p 1 + \max\{x, \min(g, H + z/[\ln(e/s)]^{\nu_p})\}$ ($\nu_p = 1 + 2\log_2(1/\Delta)$), reusing unfilled coordinate buffers in $k + O(\log(T+2) + \log(1/\Delta))$ bits.

---

## 4. Sub-Law Persistent Memory ($W < k$), Clock-Dependent Exponents, and Exact Low-Memory Separations

### 4.1 Sub-Law Uniform Scale, Finite Horizons, and Sharp Saturation

**Theorem 4.1 (Sub-Law Uniform Scale and Prior No-Call Floor; Theorem 2(a)).** *For every $W < k$ ($\eta_0 := 1 - K/M \ge 1/2$), under either clock (public or autonomous) and either timing (warm or cold), uniformly in $p \in [1/4, 1/2)$,*
$$\max\!\left\{\frac{3}{4}\eta_0 e_h,\;\; (1-\sqrt{K/M})e_h,\;\; \frac{\eta_0}{8}e^{-DT/(N\eta_0)},\;\; \frac{3}{8}\eta_0 - \frac{T}{2N}\right\} \;\le\; R^* \;\le\; d\,e_{\lfloor r\rfloor}.$$
*Hence $\mathcal{L}(R^*) = \Theta(1 + x)$ uniformly in $p$, and at saturation ($Q \ge Nq$) Endpoint B is within a risk factor of at most $8/3$. Under autonomy without a shared seed, the floor also includes $e_h/2$ and $1/4 - T/(2N)$.*

*Proof.* Every $n$-law decoder cell $A$ has Walsh sum bound $4\mathbb{E}|\sum_{t\in A}(-1)^{\langle t,w\rangle}| \le n + 3$ (checked case-by-case for odd $n$, even $n \ge 8$, and $n = 2, 4, 6$), summing to $B_K \ge \frac{3}{8}(1 - K/M)$. Applying Lemma 2.1 and Proposition 2.4 yields all four lower terms. $\square$

For fixed $N \ge 2$ and $W < k$ (Theorem 2(a1)), reducing to $j$ sequential fair-bit tests gives $c_N[e_h + G_J(T)e^{c_N Z/K^2}] \le R^* \le C_N[e_h + G_N(T)e^{C_N Z/K^2}]$, proving $K \gtrsim \sqrt{1+L}$ necessary and sufficient for $R^* \asymp_N e_h + G_N(T)$. At $N = 2$, $R^* \asymp_K e_h + (1+Z)^{-\gamma_K} e^{-\rho_K Z}$ ($\rho_1=1/2, \rho_2 \in (0.6093383949, 0.6093383951), \rho_4 \in (0.6827844166, 0.6827844169)$ at $p=1/4$). At $(N, Q, q, W) = (2, 5, 3, 1)$, an autonomous $1$-bit spending flag (storing zero law bits) achieves $R_{\mathrm{flag}} = d[e_3 + d p(1-p)(p - e_3)] < R_{B,\mathrm{pub}}$: **$1041/8192 < 39/256$** ($k=2$) and **$4921/32768 < 91/512$** ($k=3$) at $p=1/4$, beating both A and B for every $k \ge 2, p \in [1/4, 1/2)$.

At saturation ($Q \ge Nq, u = q\Delta^2 \to \infty, (1+k/u)/N \to 0$), partition values $D_{\mathrm{aut}}(k,W) = \min_{\mathcal{P}}\max_{A\in\mathcal{P}} a_q(A)$ and $D_{\mathrm{pub}}(k,W) = \min_{\mathcal{P}}\sum_{A\in\mathcal{P}} \frac{|A|}{M} F_q(\mathrm{Unif}(A))$ satisfy $R^*_{\mathrm{aut}} = D_{\mathrm{aut}} + o(e_q)$ and $R^*_{\mathrm{pub}} = D_{\mathrm{pub}} + o(e_q)$ (attained without a validity flag). By Gruslys' binary-cube tiling theorem and rational LP dual majorants (at $p=1/4$, even $q$), $D_{\mathrm{pub}}/e_q \to \frac{15}{32}, \frac{45}{64}, \frac{105}{128}, \frac{4503}{5120}$ vs. $D_{\mathrm{aut}}/e_q \to \frac{1}{2}, \frac{3}{4}, \frac{27}{32}, \frac{57}{64}$ for $s = 2^{k-W} \in \{2, 4, 8, 16\}$ (and $t_3 \oplus t_1 t_2$ gives $11/64 < 3/16$ at $W = k-2$).

### 4.2 Clock-Dependent Exponents at Binding Total and High Spend (§§6.4–6.5)

**Theorem 4.2 (Binding-Total Exponents and Clock Gap; Theorems 2(c), 2(c1)–(c7), 2(d)).** *Assume $W < k$, $N \to \infty$, and $x = Cr \to \infty$. Write $D_0 = D/E_p$ and $X_0 = E_p r$.*
1. *(Diverging width $W \to \infty$.)* Under autonomy, $\mathcal{L}(R^*_{\mathrm{aut}}) = (1+o(1))\min\{E_p q, D r\}$ via an $O(\epsilon^{-3})$-label finite reservoir ($R \le e^{-\lambda\lfloor(1-\epsilon)\Delta r'\rfloor} + e_{h'} + 2e^{-100\Delta^2 r'}$) and an acyclic path-safety converse. Under public time, $\mathcal{L}(R^*_{\mathrm{pub}}) = (1+o(1))\min\{E_p q, D r/\eta_0\}$ when $k = o(Nx)$ (e.g. a $2\times$ gap at $p=1/4, W=k-1, N=k^2, Q=kN, q=10k$), plus an explicit 5-state balance witness at $(4, 16, 52, 7, 3, 1/4)$ below $9195/65536 < 3/16$.
2. *(Fixed $W < k$ and $W = 1$ leading clock gap.)* With autonomous $v_j = \Phi(1, v_{j-1})$ and public menu infimum $V_K = 1/\tau_K$, $\mathcal{L}(R^*_{\mathrm{aut}}) \sim \min(E_p q, v_K X_0)$ and $\mathcal{L}(R^*_{\mathrm{pub}}) \sim \min(E_p q, V_K X_0)$. At $W = 1, p = 1/4, q/r \ge 2$:
   $$1.55975 < v_2^{\mathrm{aut}} < 1.55977 \;<\; 1.5600857 < V_2^{\mathrm{pub}} < 1.56192.$$
3. *(Joint memory-horizon correction.)* Under autonomy ($m = \min(N, K) \to \infty$, $X_0/(m^2 \ln(em)) \to \infty$, $q \ge 5r$), with $A = 2p(1-p)\lambda^2/E_p$:
   $$D_0 - \frac{\mathcal{L}(R^*_{\mathrm{aut}})}{X_0} = (A + o(1))\!\left(\frac{4}{K} + \frac{\ln N}{N}\right).$$
4. *(Width threshold to beat $Dr$.)* For public $k, N \to \infty, q \ge 20r, X_0 \ge C_* 2^k$:
   $$W_* = \max\!\left\{\frac{k}{2},\; k - \log_2\!\left(\frac{N}{\ln(eN)}\right)\right\} + O(1),$$
   certified explicitly via mechanical calendars at $(k,W) = (6,5)$ ($> 4.11 X_0$ vs. $< 3.89 X_0$) and $(18,15)$ ($> 3.987 X_0$ vs. $< 3.821 X_0$).
5. *(Fixed-$k$ variational optimum and positive acquisition fraction.)* $\mathcal{L}(R^*_{\mathrm{pub}})/X_0 = \mathcal{V}_{k,K}(p, r/q) + o(1)$ via Colcombet–Daviaud distance automata; for fixed $k - W = d_0 \ge 1$ and $k/L \to \alpha \in (0,1)$, Theorem 2(d) brackets $\mathcal{L}(R^*_{\mathrm{pub}})/(Dr)$ within ratio $\le 1.275$ (warm) and $\le 1.42$ (cold).

### 4.3 Exact Finite Separations: Low Memory Beats Both Pure Endpoints (§7)

**Theorem 4.3 (Exact Four-Way Minimax Hierarchy and Low-Memory Witnesses; Theorem 2(b) / §7).**
1. *(Exact four-way hierarchy at $(k, N, Q, q, W, p) = (2, 2, 4, 2, 1, 1/4)$.)* Cold minimax risks obey
   $$\underbrace{\frac{177}{1024}}_{\text{public, priv.}} \;<\; \underbrace{\frac{1419}{8192}}_{\text{public, det.}} \;<\; \underbrace{\frac{3739}{21504}}_{\text{auton., priv.}} \;<\; \underbrace{\frac{11631}{65536}}_{\text{auton., det.}} \;<\; \underbrace{\frac{93}{512}}_{\text{det. rule}} \;<\; \underbrace{\frac{3}{16}}_{\text{Endpoint B}} \;<\; R_A.$$
   General-$p$ exact formulas give $d p - R^*_{\mathrm{pub,priv}} = \frac{\tau c_2}{16}$ ($c_2 = \Delta + \Delta^2/2$, equalizing all $4$ laws), $R^*_{\mathrm{aut,priv}} = \frac{3p}{4} - \frac{\tau}{16}\frac{4c_2 - 6\epsilon U}{4-\epsilon}$ (initial minus prob. $88/189$ at $p=1/4$), and autonomous zero-start deterministic $R_t = dp - \frac{\tau\Delta}{8M}$ for every $k \ge 2$ ($93/512$ at $k=2, p=1/4$) via querying $w$ then $e_1$ and predicting $1 \iff 4b + 2Z + u < 3 + 4s$ on $w = e_1$ splits. Deterministic optimality ($1419/8192$ and $11631/65536$) is proved by exhaustive vector-array pruning certified in `audit.py` and `NoisyAmortizationCore.lean`.
2. *(Cold zero-start tie rule and nonlinear warm witness.)* Querying $e_1$ $q$ times on $w \in \{0, e_1\}$ (keeping $s$ on a tie) and $w$ $q-1$ times elsewhere yields at $(2,8,16,2,1,1/4)$ exact risk **$25022900109/137438953472 < 3/16$** (crossing B between $N=6$ and $7$; reusing a wrong flip restores $3/16$). At $(3, 8, 91, 2, 1, 1/4)$ warm, storing only $t_3 \oplus t_1 t_2$ after $25$ votes per coordinate (latency $77$) gives worst risk in $(0.17281, 0.17282) < 3/16$.
3. *(Two autonomous bits attain the unrestricted $Q = q = 1$ optimum for every $k \ge 2$.)* Using quadratic sign $v_w = (-1)^{w_1 w_2 + \dots + w_{k-1}w_k}$ (adjusted at $e_k$ for odd $k$) and punctured-cube transition probabilities $(x_0, x_1, x_r)$ over $4$ autonomous states ($W = 2$) vanishes every nonconstant Walsh coefficient $\chi_u$ ($u \ne 0$) and achieves exact unrestricted minimax $R^* = \frac{d}{2} - \frac{\Delta V_N}{2N}$ uniformly over all $2^k$ laws (e.g. $1008966444517742055/2305843009213693952 < 29/64$ at $(4, 15, 1, 1, 2, 1/4)$), whereas $W = 1$ strictly fails ($M(U_* - V_{\mathrm{bit}}) \le 353$).
4. *(Exact 18-call 139-state witness.)* At $(2, 256, 18, 1, 8, 1/4)$, a $139$-state cold autonomous deterministic controller taking $9$ votes per coordinate across $18$ training roots achieves **$311124462449/4398046511104 < 39/256$** (hard lower bound for all $W < 2$, vs. public B $741/2048$).

---

## 5. Charged Clocks, Cold Capacity Transition ($V_W$), and Sparse Public Schedules

### 5.1 Charged Autonomous Clocks and Exact Square-Width Separations

At exact law memory $W = k$ ($K = M = 2^k$, $D_* = 1$), a cold learner can store one complete candidate law in its $K$ labels, leaving zero uncommitted state bits for an internal clock, validity flag, or retry balance.

**Proposition 5.1 (Cold Autonomous $W = k$: Fixed-Noise Collapse and Noise-Uniform Rate).** *In the cold game at exact law width $W = k$ with autonomous clocks:*
1. *(Fixed-noise collapse.)* For any fixed $p \in (0, 1/2)$ and any total budget $Q \ge 0$, every autonomous controller (including private initialization and randomization) obeys $1 + F(N/k) \lesssim \mathcal{L}(R^*_{\mathrm{aut}}) \lesssim 1 + F(N)$ ($F(x) \asymp_p \min\{x, L_{\mathrm{call}}\}$), giving $\mathcal{L}(R^*_{\mathrm{aut}}) = \Theta_p(1 + x)$: storing the law yields no order improvement over the single-root per-capita scale $x$ at *any* total budget.
2. *(Noise-uniform private rate.)* Varying $p \in (0, 1/2)$ with private randomization, setting $v = \Delta^2 r$, $s = (L - k)_+/L$, and $t_* = \ln(1 + (1 + \min(z, k))N/k)$,
   $$\mathcal{L}(R^*_{\mathrm{aut,priv}}) \;\asymp\; 1 + v + \min\{s\Delta r,\, \sqrt{s v t_*}\},$$
   attained via a Hamming-syndrome group tree partitioning the $M$ labels using one-error Hamming syndromes.

**Theorem 5.2 (Autonomous vs. Public Saturation and Exact $k = W = 1$ Service).** *For fixed $p \in (0, 1/2)$ in the cold game with $W \ge k$ ($D_* = 2^{W-k}$, $H = \ln_+(N/(1 + k/z))$):*
1. *(Cold width saturation.)* Under autonomous clocks, $\mathcal{L}(R^*_{\mathrm{aut}}) = \Theta_p(1 + z + \min\{H, z D_*\})$ (attained via a capped random-walk test of depth $O_p(z D_*)$ with unanimous refresh resets), whereas a public clock attains $\Theta_p(1 + z + \min\{H, k\})$ ($W = k$) and $\Theta_p(1 + z + H)$ ($W \ge k+1$).
2. *(Exact $k = W = 1$ binary service.)* At $k = W = 1$, public time reduces leading error beyond autonomous time whenever $\ln N = hD + o(hD)$ ($hD \to \infty$), adding $h E_p$ to the leading exponent $hD$. In the finite instance $(k, N, Q, q, W, p) = (1, 6, 12, 2, 1, 1/4)$, four-count transition optimization yields exact deterministic risks
   $$R^*_{\mathrm{aut,det}} = \frac{1234503179}{17179869184} \approx 0.0718575 \;>\; R^*_{\mathrm{pub,det}} \le \frac{36671}{524288} \approx 0.0699444.$$
3. *(Sparse cold autonomy.)* Whenever $N \ge (T + 2)K$ and $W \ge k + 1$, letting $\zeta = \max(z, z^{3/4})$ and accounting for acyclic graph area via curvature potential $\mathcal{A}(g)$ and budget-potential rounding with margin $\frac{e_h}{512(T+1)}e^{-2m_*}$, uniformly across all noise levels and budgets (up to additive $O(1 + \ln(T+1))$):
   $$\mathcal{L}(R^*_{\mathrm{aut}}) = \Theta\bigl(1 + \min\{L,\, H + z,\, \zeta\sqrt{D_*}\}\bigr).$$

Inside the non-sparse autonomous retry band $B_c = rK \asymp k$ ($a = \ln(T/k) \to \infty, a = o(k)$), placing $l = \lceil J/r \rceil$ silent delay roots before each reset induces a sharp subexponential threshold between $U_h(m_h + F_1)$ and $U_h(m_h + F_0)$ (matching the latter for $a \le c_p k / [\ln(ek)]^{\nu_p}$ via projected exact-type prefix checks; witnessed at $q=1, T=\lceil A_0 k/C\rceil, N=\lceil k^3\rceil, W=k+\lceil \log_2 \ln(ek)\rceil$, attaining $\Theta(\ln k)$ vs. acyclic $\sqrt{\ln k}$, and across the threshold at $q=1, W=k+\lfloor \frac{4}{5}\log_2 k\rfloor, T=\lceil \exp(k^{3/5})\rceil$).

### 5.2 The Cold Capacity Transition ($V_W$) and Adaptive Address Necessity

Between $L = k$ and $L = A_0 k$ ($A_0 = 4 \cdot 10^6$), set $S = L - k$, $J_0 = T/h$, $\beta = z s$, $\omega = W / (k J_0)$, $b = J_0/L$, $w_* = (1-b)_+^2/4$,
$$F = S - J_0 + 2\min\Bigl\{\sqrt{\frac{W}{z}},\, \frac{J_0}{2}\Bigr\}, \qquad g_W = \frac{(F_+)^2}{L}, \qquad m = \begin{cases} \infty & \text{public time,} \\ \max(z, z^{3/4})\sqrt{D_*} & \text{autonomous time,} \end{cases}$$
and define the unified cold transition scale
$$V_W \;=\; 1 + \max\bigl\{x,\, \min(g,\, H + z,\, H + g_W,\, m)\bigr\}.$$

**Theorem 5.3 (Theorem 3: Cold Capacity Transition and Shorter-Parities Construction).**
1. *(Shorter-parities lemma.)* For any block dimension $P \ge 1$ and noise bias $\Delta$, linear parity checks conditioned on a projected fair nuisance transcript admit a calibrated shorter-parity schedule of overhead
   $$L_{\mathrm{sh}} = P\exp\Bigl(C_0\bigl[\sqrt{\ln(eP)} + \Delta^{-1}\ln(e/\Delta)\bigr]\Bigr),$$
   requiring initialization $n\Delta^2 \ge (3 - 2\sqrt{2} - o(1))\ln(1/(\mathcal{D}+\Delta^2))$ from discrepancy $\mathcal{D}$.
2. *(Unified matching bounds.)* For public $W \ge k$ or autonomous $W \ge k+1$, whenever $\Delta^{-1}\ln(e/\Delta) = o(\ln\ln k)$ (in particular at any fixed $p \in (0, 1/2)$),
   $$\frac{V_W}{[\ln(ek)]^{1+o(1)}} \;\lesssim\; \mathcal{L}(R^*) \;\lesssim\; V_W + \ln(ek),$$
   with no promised margin from capacity and no assumed relation between $N$ and $k$ (within $k^{o(1)}$ down to $\ln(1/\Delta) = o(\ln k)$ using a second expired-target estimate and RREF equation saving).
3. *(One-bit surplus example.)* At $N = k, Q = \lceil (k + k^{2/3})/C \rceil, q = \lceil c k^{1/3}/C \rceil$, and public $W = k$ at fixed $p$, $\mathcal{L}(R^*) = \Theta(\ln k)$ for every fixed $0 < c \le 1$, jumping to $\ge k^{1/3}/(\ln k)^{1+o(1)}$ whenever $c > 1$.

The converse uses a finite-field polynomial argument on adaptive lines (extending Dvir and Li to evolving $d$-row projection matrices where losing bases incurs factor $(j+1)2d\rho^{1/d}$ per Walsh kill) paired with exact raw-word removal. Moreover, adaptive *within-root* address switching is provably mandatory:

**Proposition 5.4 (Strict Necessity of Adaptive Within-Root Addresses).** *In the cold regime $k < L < A_0 k$, any policy whose within-root address list is fixed before observing current-root replies (allowing arbitrary between-root adaptivity, randomized list design, and within-root stopping) satisfies*
$$\mathcal{L}(R_{\mathrm{list}}) \;\lesssim\; 1 + x + H + \ln(1 + z) + \sqrt{z}\min(\beta, \sqrt{\beta}).$$
*On $k = N = n^3, Q = \lceil (n^3 + 2n^2)/C \rceil, q = \lceil n/C \rceil$ at fixed $p$ (or $\Delta = \exp(-(\ln k)^{4/5})$), every fixed-list strategy is capped at $O(\sqrt{n})$, whereas adaptive within-root queries at public $W = k$ or autonomous $W = k+1$ attain $\ge n/(\ln n)^{1+o(1)}$ ($n^{1+o(1)}$ at weak bias).*

### 5.3 Public Clocks with $N \gg Q$: Width Descent, Integer Frontier, and Weak-Bias Startup

**Theorem 5.5 (Theorem 4: Width–Path Length Trade-off and Two-Parameter Integer Frontier).** *Work cold with $K = 2^W$, $1 \le h \le T$, $B = 1 + \ln(eT)$, and $\alpha_p = \frac{\lambda}{|\ln p| + \lambda}$.*
1. *(Universal width–length bound.)* Across both clocks and private randomization, $\mathcal{L}(R^*) \le \ln 4 + C_K \ln(1/p)\sqrt{hT}\, B^{2(K-1)}$, proved via backwards geometric area descent $F_K(T) \le c_K hT B^{4(K-1)}$ on capped log-error rectangles.
2. *(Fixed public width and exact four-label exponent.)* For fixed $(p, k, W)$ with $W \ge k+1, K \ge 8$, $\mathcal{L}(R^*)$ lies between $1 + \min\{H+z, \sqrt{hT}/B^{1/(2\alpha_p)}\}$ and $1 + \min\{H+z, \sqrt{hT} B^{2(K-1)}\}$. At $K = 4, k = 1, W = 2$, exact binomial-tail postprocessing gives
   $$\kappa_h = \frac{\ln(1-p^h)}{\ln(1-(1-p)^h)}, \qquad \gamma = 1 - \kappa_h, \qquad \alpha_{p,h} = \frac{\gamma}{1 + \gamma},$$
   placing $\mathcal{L}(R^*)$ within powers of $\ln(eT)$ of $1 + \min\{H+z, h(T/h)^{\alpha_{p,h}}\}$ (at $p=1/4, h=1$, $\alpha_{1/4,1} = \ln 3 / \ln 12 < 1/2$).
3. *(Two-parameter integer frontier; Theorem 4.)* For fixed $p, L \ge A_0 k, W \ge k+1, K \ge 8, n = \lceil T/h \rceil, w = K - M + 2$, initialize permanent exits $(0, n, 0), (n, 0, 0)$ and iterate at most $w$ triples per layer under
   $$(u, v, t) = \bigl(\min(u_0, 1+u_1),\, \min(1+v_0, v_1),\, 1 + \max(t_0, t_1)\bigr), \qquad t \le n,$$
   with $D_w(n)$ the maximum $\min(u, v)$ reached. Putting $V = 1 + \min\{H+z, h D_w(n)\}$ and $a_p = 200 + 4/\alpha_p$,
   $$\frac{V}{C_p B^{a_p}} \;\le\; \mathcal{L}(R^*_{\mathrm{pub}}) \;\le\; C_p V.$$
   Quantized binary vote trees attain the full scale $1 + \min(L, H+z)$ once $K \ge [1 + \ln(1 + \min(H, L))]^{2+\epsilon}$.
4. *(Noise-uniform catalog and weak-bias startup threshold.)* An $N$-independent grid closure $A_K$ matches the noise-uniform public scale within $O(b)$ ($b \in \{\mathcal{B}, \mathcal{B}^4, \mathcal{B}^2\}$). At vanishing bias $U = \max(1, z^{-1/2})$, setting $n_* = 1 + k/z + U^3/D_*$, $H_* = (\ln(N/n_*))_+$, and $Y = \min(L, H_* + z)$ yields (for $K \ge U^\epsilon$):
   $$\mathcal{L}(R^*_{\mathrm{pub}}) = \begin{cases} \Theta_\epsilon\bigl(1 + z + \min(H_*, k + \min(h\Delta, \sqrt{z\ln\lfloor T/h\rfloor}))\bigr) & (W = k), \\ \Theta_\epsilon(1 + Y) & (W \ge k+1,\, K \ge [\ln(1+Y)]^{2+\epsilon}). \end{cases}$$
   At $k = n, \Delta = 2^{-n}, q = 1, Q = N = \lceil 2^{cn}\rceil$ ($c > 2$), $W = n + \lfloor bn\rfloor$, risk stays $\Omega(1)$ for $c \le 3 - b$ despite $L \gg k$, and vanishes exponentially in $n$ for $c > 3 - b$.

---

## 6. Finite Optimization, Vanishing-Bias Obstructions, Phase Diagram, Verification, and Literature

### 6.1 Relative $(1+\epsilon)$ Approximation in Bit-Polynomial Horizon Time (Theorem 5)

**Lemma 6.1 (Relative Finite-Width Variation Estimate).** *For any inhomogeneous layered Markov chain of width $w \ge 2$ over $n$ transitions with terminal payoff in $[0,1]$, conditional remaining expectation $Z_i$, and $r_0 = Z_0 > 0$, setting $d_n = \lceil 1 + 2\log_2 n\rceil$ and $G = 4(2d_n)^{w-2}$, Steinke–Vadhan–Wan Fourier half-splits give $\sum_{i<n}\mathbb{E}|Z_{i+1}-Z_i| \le G$, and dyadic-band tilting yields*
$$\sum_{i<n}\mathbb{E}|Z_{i+1}-Z_i| \;\le\; 6 G\, r_0\bigl(3 + \log_2(1/r_0)\bigr).$$
*Thus simultaneous entrywise perturbations $|v - v'| \le \eta\min(v, v') + \tau$ for terminal rewards in $[a, 1]$ satisfy $|\ln r_{\mathrm{new}} - \ln r_{\mathrm{old}}| \le 6 G \eta(3 + \log_2(1/a)) + \frac{nw\tau}{a}$.*

**Theorem 6.2 (Theorem 5: Bit-Polynomial Relative Minimax Approximation).** *Under either clock, either timing, and either deterministic or private policies, given rational $p \in (0, 1/2)$ of bit length $l_p$ and any $0 < \epsilon \le 1$, a deterministic dynamic program over geometrically rounded block summaries $(P_\theta, e_\theta, c)$ (combining via $e_{12} = \alpha e_1 + (1-\alpha)P_1 e_2$ and exact path-max spend $c_{12}(s,t) = \max_u\{c_1(s,u) + c_2(u,t)\}$) returns a feasible program and rational certificate $U$ obeying*
$$\frac{U}{1+\epsilon} \;\le\; R^* \;\le\; R_{\mathrm{program}} \;\le\; U$$
*in at most $(3 + T + l_p + \lceil\log_2(N+2)\rceil + K + M + 1/\epsilon)^{O((K+M)^8)}$ bit operations (polynomial in $T$ and polylogarithmic in $N$ at fixed $k, W$).*

### 6.2 Exact Dynamic Programs and Vanishing-Bias Obstructions (Theorem 6)

**Theorem 6.3 (Theorem 6: First Advantage Over Chance at Fixed Width).** *In the cold game with $T, h > 0$ and $K = 2^W \ge 2$, write $B(a, n) = \sqrt{a\min\{a, 1+\ln n\}}$, $n_0 = T/h$, $U = B(h, n_0)(1+\ln n_0)^{K-2}$, and $V = B(T/N, N)$. Uniformly in $(N, T, h, p)$ up to $(k, K)$-dependent constants, the advantage $I = d/2 - R^*$ obeys:*

| Policy class | $I \asymp_{k,K}$ |
|---|---|
| Public clock, deterministic or private | $\min\{1,\; \Delta U\}$ |
| Autonomous, $K \ge 4$, deterministic or private | $\min\{1,\; \Delta(\sqrt{h} + V)\}$ |
| Autonomous private, $K = 2, T \ge \lfloor N/2\rfloor$ | $\min\{1,\; \Delta V\}$ |
| Autonomous, $K = 2, T < \lfloor N/2\rfloor$, either | $N^{-1}\min\{1,\; \Delta\sqrt{h}\}$ |

For deterministic autonomous $W = 1$: (i) when $T = Nh, h = q \ge 1, N \ge 2^{2h+2k+5}$, $I_{\mathrm{det}} \asymp_k \min\{1, \Delta B(h, 1 + N\Delta\sqrt{h})\}$ vs. $I_{\mathrm{priv}} \asymp_k \min\{1, \Delta h\}$ (explicit separation at $(1, 2^{39}, 16\cdot 2^{39}, 16, 1, \frac{1-N^{-4}}{2})$: $I_{\mathrm{det}} \le 3.1\Delta < 3.9\Delta \le I_{\mathrm{priv}}$); (ii) for arbitrary $T \ge N$, an exact integer recurrence tracking values and first $\Delta$-derivatives defines $\Lambda = \max\min_\theta[G_\theta(0) + \Delta G_\theta'(0)]$ with $|I_{\mathrm{det}} - \Lambda| \lesssim r\Delta^2\ln(eN)$; and (iii) applying **Matveev's theorem (Corollary 2.3)** on linear forms in two logarithms to $N\ln(1-\gamma) - \ln(-u/v)$ rules out transient cancellation when $n \le r \le h = o(N)$ and $A = \ln(1/\delta) \gg (h+\ln N)^2\ln N$, giving $I_{\mathrm{det}} \asymp_k \Delta B(r, 1 + N/A)$ and a pure cap separation at fixed $Q = 2nN, N = 2^n, \Delta = 2^{-N}$ ($\Theta_k(\Delta\sqrt{n})$ at $q=2n$ vs. $\Theta_k(\Delta n)$ at $q=N$).

For small parameters, the full-history Bayes dynamic program uses unnormalized weights $v_{u,y}(a)=v(a)\Pr(y\mid a,u)$ and stopping loss $m(v,w)=\min_{z\in\{0,1\}}\sum_{a:a\cdot w=z}v(a)$.

$$
\begin{aligned}
  S(v,0,t) &= 0, \qquad S(v,n,t) = M^{-1}\sum_w A(v,w,\min(q,t),n,t), \\
  A(v,w,0,n,t) &= m(v,w) + S(v,n-1,t), \\
  A(v,w,j,n,t) &= \min\Bigl\{ A(v,w,0,n,t),\; \min_u \sum_{y=0}^1 A(v_{u,y},w,j-1,n,t-1) \Bigr\}.
\end{aligned}
$$

For $n\ge 1$, the agent must stop on the current task when $j=0$. The last line applies only for $1\le j\le\min(q,t)$. Table 1 gives the full-history values. Separately, `one_bit_bayes` gives $177/1024$ at $(k,N,q,Q,W,p)=(2,2,2,4,1,1/4)$.

**Table 1: Exact full-history dynamic programming values vs. universal cut and Endpoint B at $p = 1/4$.**

| $(k, N, T, q)$ at $p = 1/4$ | Universal cut | Full-history optimum | Endpoint B (public) |
|---|---:|---:|---:|
| $(1, 5, 5, 1)$ | $53/1024$ | $469/5120$ | $1/8$ |
| $(2, 4, 4, 1)$ | $15/128$ | $363/2048$ | $3/16$ |
| $(2, 3, 5, 2)$ | $159/2048$ | $305/2048$ | $3/16$ |
| $(3, 2, 2, 1)$ | $7/32$ | $7/32$ | $7/32$ |

### 6.3 Unified Phase Diagram, Open Gaps, and Fail-Closed Non-Claims

Edge boundaries across all widths: $Q = 0$ gives $d/2$; cold $q = 0$ gives $d/2$; $p = 1/2$ gives $d/2$; cold $N = 1$ gives $d e_h$. Throughout Table 2, a scale $a$ means $\mathcal{L}(R^*) = \Theta(1 + a)$.

**Table 2: Complete unified phase diagram across timing, clock, width, and call-budget slices.**

| Parameter slice | Minimax logarithmic scale $\mathcal{L}(R^*)$, exact limits, or bounding equations |
|---|---|
| $W = 0$, every horizon | Exact Prop. 2.2; finite A/B switches & 5-call reversal $p_* \in (0.3106016, 0.3106017)$ (Theorem 2.3). Public B spends on $Q < N$; autonomous B cannot call. |
| $W < k$, all timings/clocks | Uniform scale $\Theta(1 + x)$; at $Q \ge Nq$, Endpoint B is within risk factor $8/3$ (Theorem 4.1). Sharp high-confidence $R^*_{\mathrm{aut}} \sim e_q/2$ at $W = k-1$. |
| $W < k$, fixed $N \ge 2$ | Finite-$N$ deficit in §4.1; at $K, x \to \infty$, $\mathcal{L} \sim \min(E_p h, \alpha_N E_p T)$ with pooled penalty $\exp(\Theta_N(L/K^2))$. |
| $W < k$, fixed $W$, $N, x \to \infty$ | Strict clock gap: at $W=1, p=1/4, q/r \ge 2$, $\mathcal{L}/(E_p r) \in [1.55975, 1.55977]$ (aut.) vs. $[1.5600857, 1.56192]$ (pub.); reservoir cost $A(4/K + \ln N/N)$. |
| $W < k$, $W, N, x \to \infty$ | Aut.: $\sim \min(E_p q, Dr)$; pub.: $\sim \min(E_p q, Dr/\eta_0)$ when $k = o(Nx)$; least width beating $Dr$ is $\max(k/2, k - \log_2(N/\ln(eN))) + O(1)$. |
| Warm, $W \ge k$ | Uniform scale $\Theta(1 + \max(x, g))$; normal switch at $F_* = 2e_q$; private $W = k$ transfers uncertain laws at explicit boundary cost (Theorem 3.1). |
| Zero rate, $k \ge 2, k = o(L)$ | Burnashev exponent $F_p = E_p - \ln\cosh(\lambda/6)$: warm $W \ge k, N \ge 2$ gives $\mathcal{L} \sim F_p T$; cold $h = o(T)$ gives $\min(F_p T, H + \ln(1/e_h))$ (Theorem 3.6). |
| Warm moderate surplus, $s \to 0^+$ | $R^*/(\rho_Q e_h) \to 1 \iff \min(sz\sqrt{N}, z) \to 0$; quadratic width threshold $W-k \asymp C N^2$ at $q=1$; global ratio sharp at $Ns^2 \to \infty$. |
| Normal window + production | At $p=1/4, q=1, T \approx k/C, N=2T$: $W=2k$ gives cold $[0.35632, 0.35985]$, warm $[0.23815, 0.24168]$; $W=kT$ gives warm $[0.2260630161, 0.2260630162]$ (Theorems 3.3–3.4). |
| Cold $L \le k$, every width | Uniform scale $\Theta(1+x)$; global acquisition cannot beat immediate per-root majority. |
| Cold $W = k$, autonomous | Fixed-$p$: $\Theta_p(1+x)$ for *all* $Q$; uniform-$p$ private: $\Theta(1 + v + \min\{s\Delta r, \sqrt{s v t_*}\})$ via Hamming-syndrome group tree (Proposition 5.1). |
| Cold saturation, fixed $p$, $W \ge k$ | Aut.: $\Theta_p(1 + z + \min(H, z D_*))$; Pub.: $\Theta_p(1 + z + \min(H, k))$ at $W=k$, $\Theta_p(1 + z + H)$ at $W \ge k+1$ (Theorem 5.2). |
| Cold $L \ge A_0 k$, sparse aut. | At $N \ge (T+2)K, W \ge k+1$: $\Theta(1 + \min(L, H+z, \zeta\sqrt{D_*}))$ uniformly up to $O(1+\ln(T+1))$. Inside retry band $B_c \asymp k$: $U_h(m_h + F_0)$ (Theorem 5.2). |
| Cold $L \ge A_0 k$, public $K \ge 8$ | Fixed $p$: $\Theta_p(1 + \min(H+z, h D_{K-M+2}(\lceil T/h\rceil)))$ within $B^{a_p}$ (Theorem 5.5); attains $1 + \min(L, H+z)$ at $K \ge [\ln(1 + \min(H, L))]^{2+\epsilon}$. |
| Cold $K=4, k=1, W=2$, public | Exact exponent $\alpha_{p,h} = (1-\kappa_h)/(2-\kappa_h)$ with $\kappa_h = \ln(1-p^h)/\ln(1-(1-p)^h)$; at $p=1/4, h=1$, $\alpha_{1/4,1} = \ln 3/\ln 12 < 1/2$. |
| Cold $k < L < A_0 k$ (capacity trans.) | Public $W \ge k$ or autonomous $W \ge k+1$: $\mathcal{L} \in [V_W/(\ln(ek))^{1+o(1)}, O(V_W + \ln(ek))]$ when $\Delta^{-1}\ln(e/\Delta) = o(\ln\ln k)$ (Theorem 5.3). Fixed within-root lists capped at $O(\sqrt{n})$ vs. $\ge n/(\ln n)^{1+o(1)}$ adaptive (Proposition 5.4). |
| Cold weak-bias startup ($U = z^{-1/2}$) | Threshold $n_* = 1 + k/z + U^3/D_*$: matched at $W=k$ and above $k$ when $K \ge [\ln(1+Y)]^{2+\epsilon}$; strict cutoff $c = 3 - b$ at $Q=N=2^{cn}, \Delta=2^{-n}$ (Theorem 5.5). |
| Vanishing-bias advantage ($I = d/2 - R^*$) | Four-regime minimax table; Matveev obstruction $I_{\mathrm{det}} \asymp_k \Delta B(r, 1 + N/A)$ separates $q=2n$ vs. $q=N$ at fixed $Q = 2nN, \Delta = 2^{-N}$ (Theorem 6.3). |
| General finite tuples | Bit-polynomial $(1+\epsilon)$ certificate $U$ in time $(3 + T + l_p + \log N + K + M + 1/\epsilon)^{O((K+M)^8)}$ (Theorem 6.2); exact full-history DP. |

> **Explicit Open Analytic Gaps and Fail-Closed Non-Claims**
> - **Remaining analytic gaps:** Near capacity with rapidly vanishing bias ($\ln(1/\Delta) \gtrsim \ln k$) and $z \gg H$, $s \to 0$, uniform gaps in $V_W$ may exceed $k^{o(1)}$; intermediate quadratic-width limiting risks at $q = 2$ (bracketed in $[7/32, 0.23603)$) and intermediate-width public exponents between fixed $K$ and $K \ge B^3$ (implicit in $D_w(n)$) remain open; full reliability functions outside the stated normal/moderate/zero-rate limits are not claimed.
> - **Fail-closed non-claims:** All theorems, finite fractions, and machine-checked bounds govern solely the synthetic hard-budget BSC linear-functional game defined in Section 1. Nothing in this monograph asserts or simulates empirical evaluation on physical neural architectures (such as Qwen or large language models), Monte Carlo estimates, hardware traces, wall-clock execution efficiency, or fast practical solvers for general POMDPs.

### 6.4 Primary-Literature Stress Test and Comparative Provenance

Following our comparative provenance audit across adjacent fields, the thematic synthesis below delineates exact mathematical overlaps from genuine structural boundaries under our hard-budget persistent contract:

- **Streaming parity learning vs. controlled informative queries.** Passive bounded-memory lower bounds—Raz [53, 54], Garg, Raz, and Tal [32], and the noisy matrix-extractor lower bounds of Garg, Kothari, Liu, and Raz [31] ($\Omega(k^2/\varepsilon)$ bits)—assume uniformly sampled passive rows. Importing those lower bounds directly would fail even on a scheduled coordinate learner ($O(k)$ bits): here production directions $w_i$ are uniform, yet informative queries $u$ are actively chosen. The one-state cut relies only on uniformity of the next requested functional, whereas the fiber-rank converse in Theorem 5.3 exploits joint uniformity of earlier requested production directions and the learner's own accuracy on them. Similarly, Blais, Tan, and Wan [9] isolate weight-$1,2$ correlations at parity decision-tree leaves by depth; Theorem 3.4 augments this with orientation-rank control and an early-loss cumulative payment cut.
- **Ultrasmall codes, hypercube tilings, and finite-field polynomials.** In the five-call switch (Theorem 2.3), Dong and Yang [26] (building on Chen, Lin, and Moser [16]) show the $(2,2,1)$ linear code is ML-optimal among 4-message length-5 BSC codes, which matches our fixed list+decoder line ($161/1024$); our theorem further characterizes adaptive four-table menus and the exact $p_*$ reversal. In Section 4, Gruslys' hypercube isomorphism tiling [33], MacWilliams identities [44], Delsarte scheme bounds [25], Bland pivoting [10], Rothaus bent functions [55], and Maiorana–McFarland vectorial maps [3] appear as structural building blocks for punctured-cube and $W=1$ equalizers, while the directional optimization over missing zero rows and exact worst-law balance under hard caps is specific to this contract. The vanishing-polynomial method of Dvir [28] and Li [42] underlies our evolving-matrix projection converse, adapted to adaptive line choices and basis-loss counts.
- **Finite-memory testing, group testing, and Hamming partitions.** Classical finite-statistic hypothesis testing (Cover [21], Hellman–Cover [37] whose 2-state formula yields $\alpha = p^2/(p^2+(1-p)^2)$, Cover–Freedman–Hellman [22], and deterministic restrictions in Berg–Ordentlich–Shayevitz [6]) studies two hypotheses under i.i.d. stationary streams without per-root query budgets or independent evaluation rows. Hamming's one-error syndrome decomposition [35] furnishes the exact $W=k$ autonomous group tree in Proposition 5.1, while Blackwell's comparison of experiments [8], Wald–Wolfowitz [63], and Nitinawarat–Atia–Veeravalli [49] underpin Lemma 2.1 and capped SPRT stopping. Group-testing and twenty-questions models—Feige, Raghavan, Peleg, and Upfal [29], Jedynak, Frazier, and Sznitman [39], Chung, Sadler, Zheng, and Hero [19], Scarlett [56], Kim and Chung [40], Zhou and Hero [67], and Permuter and Weissman [50]—differ either in query class (OR/membership vs. binary parity), feedback timing, or the absence of charged finite autonomous labels.
- **Coding, stopping, feedback, and zero-rate finite caution.** Resource-allocation and crowd-labeling frameworks (Wei [65], Chen–Lin–Zhou [17]), Sturmian mechanical words (Lothaire [43]), finite-blocklength and unequal-error-protection feedback bounds (Polyanskiy–Poor–Verdú [51, 52], Borade–Nakiboğlu–Zheng [11], Nakiboğlu–Gorantla–Zheng–Coleman [47], Nakiboğlu–Zheng [48], Hayashi–Tan [36], Altuğ–Wagner [1, 2]), rateless and polarized coding (Applebaum–David–Even [4], Arıkan [5], Zhou–Bruck [66], Shayevitz–Feder [57]), diffusion optimal stopping (Dayanik–Karatzas [24], du Toit–Peskir–Shiryaev [27]), cube inequalities (Ivanisvili–Li–van Handel–Volberg [38]), and differential testing games (Komiyama–Tsuchiya–Honda [41], Vijayan [61], Vijayan–Mandal [62]) provide foundational tools. Crucially, under zero-rate feedback (Berlekamp [7], Burnashev [14, 15], Gupta–Zhang [34]), we document a verified finite prefactor caution in Burnashev [15, Theorem 1, Eq. (11)]: read literally for finite $n$, its lower bound $\tfrac{1}{2}e^{-n F_p}$ fails at $p=1/4, n=2$ (since three equiprobable messages $\{00, 01, 10\}$ achieve error $3/8$, whereas $(3^{1/3} + 3^{2/3})^2 / 32 > 3/8$, machine-checked in `lengthTwoPrefactor`), while the asymptotic exponent $F_p$ remains valid. Finally, continual-learning memory bounds (Tripuraneni–Jin–Jordan [60], Chen–Papadimitriou–Peng [18]), concatenated reliability (Forney [30]), branching-program coin problems (Braverman–Garg–Zamir [12], Brody–Verbin [13], Steinberger [58], Steinke–Vadhan–Wan [59]), deterministic streaming counters (Wang [64]), distance automata (Colcombet–Daviaud [20], Daviaud–Guillon–Merlet [23]), finite POMDP search (Meuleau–Kim–Kaelbling–Cassandra [46]), and Matveev's linear-forms theorem [45] round out the boundary comparison; none implies our hard-budget persistent memory or clock separations without the stated game reductions.

### 6.5 Machine-Checked Lean 4.36.0 Inventory and Exact Rational Audit

All discrete combinatorial inequalities, finite minimax separations, potential telescoping identities, Walsh-convolution cancellations, integer frontier reductions, and exact rational counterexamples cited in this monograph are backed by two independent machine-checked artifacts in `research/lv5-open-dec17/r201_noisy_amortization_persistent/`:

1. **Lean 4.36.0 formal kernel (`NoisyAmortizationCore.lean`):** Importing strictly `Std` across 2,564 lines with zero `sorry` placeholders, the file establishes **162 theorems** verified via `#print axioms` to depend solely on the standard Lean axiom union `{propext, Classical.choice, Quot.sound}` (with finite enumerations, equalizer counts, weighted bias squares, and self-loop caps using zero axioms). Table 3 catalogs all 162 theorems by line span and mathematical role.
2. **Pure-stdlib exact rational audit (`audit.py` and `audit.json`):** Spanning 482,608 bytes (11,446 lines) with zero floating-point arithmetic and zero Monte Carlo estimates, `audit.py` deterministically replays all 103 structured certificates recorded in `audit.json` (120,031 bytes), verifying byte-for-byte reproducibility under `python -B audit.py --check`. Table 4 summarizes representative replay suites alongside broken-contract control diagnostics.

**Table 3: Complete 162-theorem Lean 4.36.0 inventory in `NoisyAmortizationCore.lean` (2,564 lines, `import Std`, 0 `sorry`).**

| Lines (Count) | Theorem Identifiers | Formal Role in Proof Architecture |
|---|---|---|
| 7–125 (7) | `mapDistinct`, `exactUnitRowsNeedWidth`, `costPotential`, `extendLoop`, `loopCap`, `menuBudget`, `allPartitions` | Width $W \ge k$ necessity for unit rows, potential telescoping, self-loop/cycle spend caps, 7-state menu bound. |
| 128–251 (9) | `oracleFloor`, `repetitionFloor`, `oneStepCounts`, `aggregate`, `massDenom`, `eightRootSeparation`, `twoRootSeparation`, `spareCounts`, `deterministicTwoRoots` | Omniscient encoder floor, two-/eight-root fresh-noise separation (denominator 64, losses 9, 15, outgoing masses 2, 46). |
| 277–410 (8) | `weightedTransition`, `equalizerCounts`, `equalizerRisk`, `detRawCounts`, `detRisks`, `detComparisons`, `detLastBoxes`, `detPublicLattice` | Homogeneous equalizer (384-denom, weights 101, 88) and 4-way minimax rational chain (Theorem 4.3). |
| 469–519 (4) | `depthThreePair`, `balancedGate`, `lastBlockLower`, `peakEquationCount` | Depth-three BSC joint count ($p=1/4$), balanced gates, end-block and peak quadratic inequalities (§5.2). |
| 520–627 (8) | `appendPaths`, `repeatCycle`, `supportedCycleCap`, `insertedHoldingCost`, `witnessedReturn`, `creditAccounting`, `positiveFinalStock`, `sixteenRootBudget` | Cycle insertion before costly suffix, charged credit potential with final stock, 52-call/16-root budget checks. |
| 628–765 (9) | `distanceGuarantee`, `failureAtDistance`, `meshStability`, `meshSpacing`, `stripBarrier`, `levelReturn`, `basisLoss`, `overflowUnion`, `projectionStep` | Integer frontier distances (Theorem 5.5), 2-coordinate spacing, strip barrier, basis-loss & projection bounds. |
| 836–1007 (13) | `idealScale`, `idealSuperadd`, `directAttains`, `directDominates`, `sumConst`, `sumAdd`, `sumScale`, `sumOrder`, `halfDirections`, `mixedPairBound`, `extractionFloor`, `wrongDecodeCost`, `averageExtraction` | All-depth two-law comparison, direct-test optimality via homogeneity/superadditivity, half-cube disagreement, Extractor eq. (8) sum. |
| 1042–1187 (11) | `peakBudget`, `replaceJoined`, `capOverflow`, `linearZero`, `ownCopy`, `separator`, `outsideCopy`, `fairOutsideCopy`, `absorbingBudget`, `remainingPair`, `allLabelsOwned` | Path safety & cost-domination closure (Theorem 6.2), suffix separator over arbitrary dimensions, displaced-owner uniqueness. |
| 1239–1388 (16) | `signedSumAdd`, `signedSumNeg`, `walshAdd`, `walshButterfly`, `convolutionSplit`, `walshConvolution`, `walshPuncture`, `fixedLawEqualizer`, `spectrumTotal`, `walshWord`, `zeroSumMoments`, `xorZeroLeft`, `squareMoment`, `signedMonotone`, `signedScale`, `heavyAddresses` | Arbitrary-dimension XOR convolution, punctured-cube missing-zero cancellation (Theorem 4.3), zero-sum moments & heavy address bounds (Theorem 3.4). |
| 1412–1477 (6) | `vanishingSpectrum`, `translatedHalf`, `singleFlipDepth`, `chainInvariant`, `groupLower`, `translateSupport` | Vanishing Walsh spectrum bisection, single-flip depth, and disjoint-group chain support invariants. |
| 1513–1833 (25) | `costScale`, `costSuperadd`, `costOneClass`, `costMixed`, `splitDominates`, `idealFloor`, `signedConst`, `signedSwap`, `signedCauchy`, `magnitudeSquare`, `walshAbsSquare`, `arrayBiasSquare`, `noisePermutes`, `tapeSecondMoment`, `signedCast`, `rowAtMost`, `columnSquares`, `linearizeBias`, `messageBias`, `targetTotal`, `targetDiff`, `targetRisk`, `stateRisk`, `totalMass`, `boundedWidthFloor` | General `SplitLoss` direct-test dominance, global $(1-K/M)e_h/2$ floor (`boundedWidthFloor`), causal `noisePermutes` invariance, and `tapeSecondMoment` for $b_*$. |
| 1864–2019 (13) | `flagPath`, `flagCounts`, `flagComparison`, `gridLength`, `gridComplements`, `gridRowCount`, `gridIdentity`, `gridExponent`, `referenceReduction`, `flowSum`, `tailIncrement`, `calendarPrices`, `calendarClip` | Two-root 5-call flag check ($1041/8192$ vs. $39/256$ and $3/16$), multi-axis tag multiplicity, calendar review ratio $\ge 7/2$ & clip potential. |
| 2034–2340 (22) | `linearXorLeft`, `linearZeroLeft`, `xorDifference`, `majorityCharacter`, `walshNegative`, `walshInvolution`, `walshFlat`, `orientedSum`, `threeSigns`, `largeSigns`, `signedInterval`, `majorityGap`, `separatingParity`, `signedRemainder`, `signedTerm`, `signedDistinct`, `signedArgmax`, `signedRunner`, `cutTotal`, `pairBounds`, `weightGap`, `gradientParity` | Majority-character Walsh inversion, strict coordinate gap (`separatingParity`), and zero-rate gradient balance (`gradientParity`). |
| 2391–2553 (11) | `lengthTwoPrefactor`, `pairBarrier`, `survivorScores`, `releasePacking`, `releaseSpend`, `roundingSpread`, `breakOrder`, `breakBest`, `priceRepair`, `chainService`, `chainMistake` | Burnashev $n=2$ finite caution ($36/25 < 3^{1/3}$), surviving-account barriers, 20-bit release rounding, ordered `Fin K` price repair. |

**Table 4: Selected exact rational replay suites in `audit.py` (482,608 bytes, 103 JSON modules) and broken-contract controls.**

| Verification Suite | Exact Scope and Verified Rational Outcome |
|---|---|
| Endpoint switches | $1{,}260$ allocations, $15{,}120$ switch inequalities, $80{,}790$ posterior entries; all $70$ four-table 5-call menus replayed on $384$ tapes; $p_* \in (0.310601649935, 0.310601649936)$. |
| Full-history DP & cuts | $270$ full-history DPs at $p \in \{1/4, 1/3, 49/100\}$, $2{,}976$ posterior trees, exact rational rows of Table 1 ($469/5120$, $363/2048$, $305/2048$, $7/32$). |
| Quadratic & normal transitions | $64$-step / $8{,}193$-node Gaussian grid; $53{,}760$ zero-sum tuples; $197{,}424$ nested-check noise words; warm/cold normal & $q=1$ intervals certified via outward rational bounds. |
| Low-memory & clock splits | $1{,}383{,}642$ public vs. $155{,}155$ autonomous gain arrays; 4-way $(2,2,4,2,1,1/4)$ chain; $(1,6,12,2,1,1/4)$ four-count optimum; $k=3, W=1$ nonlinear witness in $(0.17281, 0.17282)$. |
| Public schedules & calendars | $22{,}627{,}672$ transitions for $k=6, W=5$; $164{,}990$ review thresholds and $2{,}097{,}152$ boundary cases for $k=18, W=15$; $30{,}367$ pruned frontier sets for $D_w(n)$. |
| Zero-rate, weak-bias & 512-bit | $1{,}183{,}302$ signed account updates; rational Matveev-inspired $N=2^{39}, \Delta=N^{-4}$ separation; $64$-label calendar tree + 512-bit integer ledger $< 2^{-30}$ error. |
| Broken-contract controls | Duplicate flip restores $3/16$; unrelated fair replies zero-start gives $3/8$ avg and $845407/2097152$ worst ($3/8$ uniform under fair init); wrong reference gives $1/2$. |

---

## References

1. Y. Altuğ and A. B. Wagner, "Moderate Deviations in Channel Coding," *IEEE Trans. Inf. Theory*, vol. 60, no. 8, 2014, https://arxiv.org/pdf/1208.1924.
2. Y. Altuğ and A. B. Wagner, "On exact asymptotics of the error probability in channel coding – symmetric channels," *IEEE Trans. Inf. Theory*, 2021, https://arxiv.org/pdf/1908.11419.
3. N. Anbar, T. Kalaycı, and W. Meidl, "Determining the Walsh spectra of Maiorana–McFarland functions," Sabancı Univ. preprint, 2021, https://research.sabanciuniv.edu/id/eprint/41561/1/Maiorana_McFarland_akm.pdf.
4. L. Applebaum, O. David, and G. Even, "Explicit Rateless Codes for Memoryless Binary-Input Output-Symmetric Channels," *Theory of Computing*, vol. 14, no. 4, 2018, https://www.theoryofcomputing.org/articles/v014a004/v014a004.pdf.
5. E. Arıkan, "Source Polarization," *ISIT*, 2010, https://arxiv.org/pdf/1001.3087.
6. T. Berg, O. Ordentlich, and O. Shayevitz, "Deterministic Finite-Memory Hypothesis Testing," *IEEE Trans. Inf. Theory*, 2020, https://arxiv.org/pdf/2005.07445.
7. E. R. Berlekamp, "Block Coding with Noiseless Feedback," Ph.D. thesis, MIT, 1964, https://dspace.mit.edu/entities/publication/915c31ef-47f7-48f6-bf18-495b379054a0.
8. D. Blackwell, "Comparison of Experiments," *Proc. Second Berkeley Symp. Math. Statist. Probab.*, 1951, https://doi.org/10.1214/aoms/1177729032.
9. E. Blais, L.-Y. Tan, and A. Wan, "An inequality for the Fourier spectrum of parity decision trees," *Random Structures & Algorithms*, 2015, https://arxiv.org/pdf/1506.01055.
10. R. G. Bland, "New Finite Pivoting Rules for the Simplex Method," *Math. Oper. Res.*, vol. 2, no. 2, 1977, https://web.ist.utl.pt/mcasquilho/acad/or/ftp/1977MathOR_Bland.pdf.
11. S. Borade, B. Nakiboğlu, and L. Zheng, "Unequal Error Protection: An Information-Theoretic Perspective," *IEEE Trans. Inf. Theory*, 2009, https://arxiv.org/pdf/0803.2570.
12. M. Braverman, S. Garg, and O. Zamir, "Tight Space Complexity of the Coin Problem," *FOCS*, 2021, https://www.ias.edu/sites/default/files/BrGaZa21.pdf.
13. J. Brody and E. Verbin, "The Coin Problem, and Pseudorandomness for Branching Programs," 2010 (revised 2017), https://www.cs.swarthmore.edu/~brody/papers/CoinProblemFullVersion.pdf.
14. M. V. Burnashev, "Data Transmission over a Discrete Channel with Feedback. Random Transmission Time," *Probl. Inf. Transm.*, vol. 12, no. 4, 1976, https://m.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=1706.
15. M. V. Burnashev, "On the Reliability Function for a BSC with Noiseless Feedback at Zero Rate," arXiv:2210.06751 (Oct. 2022), https://arxiv.org/pdf/2210.06751.
16. P.-N. Chen, H.-Y. Lin, and S. M. Moser, "Optimal Ultrasmall Block-Codes for Binary Discrete Memoryless Channels," *IEEE Trans. Inf. Theory*, 2013, https://moser-isi.ethz.ch/docs/papers/chen-lin-smos-2013-1.pdf.
17. X. Chen, Q. Lin, and D. Zhou, "Statistical Decision Making for Optimal Budget Allocation in Crowd Labeling," *JMLR*, 2015, https://arxiv.org/pdf/1403.3080.
18. X. Chen, C. Papadimitriou, and B. Peng, "Memory Bounds for Continual Learning," *FOCS*, 2022, https://ieee-focs.org/FOCS-2022-Papers/pdfs/FOCS2022-4Bu7jGV9xIcveUWYj3oWoi/551900a519/551900a519.pdf.
19. H. W. Chung, B. M. Sadler, L. Zheng, and A. O. Hero, "Unequal Error Protection Querying Policies for the Noisy 20 Questions Problem," *IEEE Trans. Inf. Theory*, 2018, https://arxiv.org/pdf/1606.09233.
20. T. Colcombet and L. Daviaud, "Approximate Comparison of Distance Automata," *STACS*, 2013, https://drops.dagstuhl.de/storage/00lipics/lipics-vol020-stacs2013/LIPIcs.STACS.2013.574/LIPIcs.STACS.2013.574.pdf.
21. T. M. Cover, "Hypothesis Testing with Finite Statistics," *Ann. Math. Statist.*, vol. 40, no. 3, 1969, https://isl.stanford.edu/~cover/papers/paper014.pdf.
22. T. M. Cover, M. A. Freedman, and M. E. Hellman, "Optimal Finite Memory Learning Algorithms for the Finite Sample Problem," *Inf. Control*, vol. 30, 1976, https://isl.stanford.edu/~cover/papers/paper39.pdf.
23. L. Daviaud, P. Guillon, and G. Merlet, "Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices," *MFCS*, 2017, https://drops.dagstuhl.de/storage/00lipics/lipics-vol083-mfcs2017/LIPIcs.MFCS.2017.19/LIPIcs.MFCS.2017.19.pdf.
24. S. Dayanik and I. Karatzas, "On the Optimal Stopping Problem for One-dimensional Diffusions," *Stochastic Process. Appl.*, vol. 107, 2003, https://www.math.columbia.edu/~ik/DayKar.pdf.
25. P. Delsarte, "An Algebraic Approach to the Association Schemes of Coding Theory," *Philips Res. Rep. Suppl.*, 1973, https://ir.cwi.nl/pub/13078/13078D.pdf.
26. D. Dong and S. Yang, "On Optimal Finite-length Block Codes of Size Four for Binary Symmetric Channels," 2020, https://arxiv.org/pdf/2006.07603.
27. J. du Toit, G. Peskir, and A. N. Shiryaev, "Predicting the Last Zero of Brownian Motion with Drift," *Stochastics*, 2008, https://arxiv.org/pdf/0712.3415.
28. Z. Dvir, "On the Size of Kakeya Sets in Finite Fields," *J. Amer. Math. Soc.*, 2009, https://arxiv.org/pdf/0803.2336.
29. U. Feige, P. Raghavan, D. Peleg, and E. Upfal, "Computing with Noisy Information," *SIAM J. Comput.*, vol. 23, no. 5, 1994, https://cadmo.ethz.ch/education/lectures/HS18/SAADS/papers/computing_noisy_information.pdf.
30. G. D. Forney, Jr., *Concatenated Codes*, MIT Press, 1966, https://ntrs.nasa.gov/api/citations/19660011586/downloads/19660011586.pdf.
31. S. Garg, P. K. Kothari, P. Liu, and R. Raz, "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory / Noisy Parity," *APPROX/RANDOM*, 2021, https://drops.dagstuhl.de/storage/00lipics/lipics-vol207-approx-random2021/LIPIcs.APPROX-RANDOM.2021.60/LIPIcs.APPROX-RANDOM.2021.60.pdf.
32. S. Garg, R. Raz, and A. Tal, "Extractor-Based Time-Space Lower Bounds for Learning," *STOC*, 2018, https://par.nsf.gov/servlets/purl/10064463.
33. V. Gruslys, "Decomposing the vertex set of a hypercube into isomorphic subgraphs," 2016, https://arxiv.org/pdf/1611.02021.
34. S. Gupta and R. Zhang, "Noiseless Feedback Coding at Zero Rate," *ITCS*, 2025, https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/LIPIcs.ITCS.2025.60/LIPIcs.ITCS.2025.60.pdf.
35. R. W. Hamming, "Error Detecting and Error Correcting Codes," *Bell Syst. Tech. J.*, vol. 29, no. 2, 1950, https://zoo.cs.yale.edu/classes/cs323/doc/Hamming.pdf.
36. M. Hayashi and V. Y. F. Tan, "Asymmetric Evaluations of Erasure and Undetected Error Probabilities," *IEEE Trans. Inf. Theory*, 2015, https://arxiv.org/pdf/1407.0142.
37. M. E. Hellman and T. M. Cover, "Learning with Finite Memory," *Ann. Math. Statist.*, vol. 41, no. 3, 1970, https://www-ee.stanford.edu/~hellman/publications/04.pdf.
38. P. Ivanisvili, S. Li, R. van Handel, and A. Volberg, "Improving the cube inequality," 2020, https://arxiv.org/pdf/1811.05584.
39. B. Jedynak, P. I. Frazier, and R. Sznitman, "Twenty Questions with Noise: Bayes Optimal Policies for Entropy Loss," *J. Appl. Probab.*, vol. 49, 2012, https://www.cis.jhu.edu/~bruno/JedynakPaper-02-2011.pdf.
40. H. Kim and H. W. Chung, "Binary Classification with XOR Queries," *IEEE Trans. Inf. Theory*, 2020, https://arxiv.org/pdf/2001.11775.
41. J. Komiyama, T. Tsuchiya, and J. Honda, "Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification," *NeurIPS*, 2022, https://papers.neurips.cc/paper_files/paper/2022/file/43c18853329c7504996b255252b6cb1f-Paper-Conference.pdf.
42. X. Li, "On the Size of Nikodym Sets in Finite Fields," 2008, https://arxiv.org/pdf/0803.3525.
43. M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge Univ. Press, 2002 (ch. 2), https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf.
44. F. J. MacWilliams, "A Theorem on the Distribution of Weights in a Systematic Code," *Bell Syst. Tech. J.*, vol. 42, no. 1, 1963, https://onlinelibrary.wiley.com/doi/abs/10.1002/j.1538-7305.1963.tb04003.x.
45. E. M. Matveev, "An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers. II," *Izv. Math.*, vol. 64, no. 6, 2000, https://www.mathnet.ru/eng/im314.
46. N. Meuleau, K.-E. Kim, L. P. Kaelbling, and A. R. Cassandra, "Solving POMDPs by Searching the Space of Finite Policies," *UAI*, 1999, https://www.cassandra.org/arc/papers/uai99.pdf.
47. B. Nakiboğlu, S. K. Gorantla, L. Zheng, and T. P. Coleman, "Bit-wise Unequal Error Protection for Variable Length Block Codes with Feedback," 2011, https://arxiv.org/pdf/1101.1934.
48. B. Nakiboğlu and L. Zheng, "Error-and-Erasure Decoding for Block Codes with Feedback," *IEEE Trans. Inf. Theory*, 2012, https://arxiv.org/pdf/0903.4386.
49. S. Nitinawarat, G. K. Atia, and V. V. Veeravalli, "Controlled Sensing for Multihypothesis Testing," *IEEE Trans. Autom. Control*, 2013, https://arxiv.org/pdf/1205.0858.
50. H. H. Permuter and T. Weissman, "Source Coding With a Side Information 'Vending Machine'," *IEEE Trans. Inf. Theory*, 2011, https://web.stanford.edu/~tsachy/pdf_files/Source%20Coding%20with%20a%20Side%20Information%20Vending%20Machine.pdf.
51. Y. Polyanskiy, H. V. Poor, and S. Verdú, "Channel Coding Rate in the Finite Blocklength Regime," *IEEE Trans. Inf. Theory*, vol. 56, no. 5, 2010, https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf.
52. Y. Polyanskiy, H. V. Poor, and S. Verdú, "Feedback in the Non-Asymptotic Regime," *IEEE Trans. Inf. Theory*, vol. 57, no. 8, 2011, https://web.mit.edu/6.454/www/papers/vbf_journal.pdf.
53. R. Raz, "Fast Learning Requires Good Memory," IAS Technical Report, 2016, https://www.ias.edu/sites/default/files/math/csdm/15-16/Raz2016.pdf.
54. R. Raz, "Fast Learning Requires Good Memory," *J. ACM*, vol. 66, no. 1, 2019, https://doi.org/10.1145/3186563.
55. O. S. Rothaus, "On 'bent' functions," *J. Combin. Theory Ser. A*, vol. 20, no. 3, 1976, https://doi.org/10.1016/0097-3165(76)90024-8.
56. J. Scarlett, "Noisy Adaptive Group Testing: Bounds and Algorithms," *IEEE Trans. Inf. Theory*, 2019, https://arxiv.org/pdf/1803.05099.
57. O. Shayevitz and M. Feder, "Optimal Feedback Communication via Posterior Matching," *IEEE Trans. Inf. Theory*, 2011, https://arxiv.org/abs/0909.4828.
58. J. Steinberger, "The Distinguishability of Product Distributions by Read-Once Branching Programs," *CCC*, 2013, https://doi.org/10.1109/CCC.2013.33.
59. T. Steinke, S. Vadhan, and A. Wan, "Pseudorandomness and Fourier-Growth Bounds for Width-3 Branching Programs," *Theory of Computing*, vol. 13, no. 12, 2017, https://theoryofcomputing.org/articles/v013a012/v013a012.pdf.
60. N. Tripuraneni, C. Jin, and M. I. Jordan, "Provable Meta-Learning of Linear Representations," *ICML*, 2021, https://proceedings.mlr.press/v139/tripuraneni21a/tripuraneni21a.pdf.
61. N. Vijayan, "Active Hypothesis Testing via Differential Games," 2025, https://arxiv.org/pdf/2504.19014.
62. N. Vijayan and S. Mandal, "Minimax Optimal Order-Statistic Differential Games for Hypothesis Testing," 2026, https://arxiv.org/pdf/2610.36657.
63. A. Wald and J. Wolfowitz, "Optimum Character of the Sequential Probability Ratio Test," *Ann. Math. Statist.*, vol. 19, no. 3, 1948, https://www.barkerstats.com/PDFs/COVID/%24AllfilesMax/perm_Wald_SPRT_Optimality.pdf.
64. Y. Wang, "Tight Streaming Lower Bounds for Deterministic Approximate Counting," *SODA*, 2025, https://doi.org/10.1137/1.9781611978322.66.
65. D. Wei, "Adaptive Sensing Resource Allocation Over Multiple Hypothesis Tests," *IEEE Trans. Signal Process.*, 2015, https://arxiv.org/pdf/1410.0950.
66. H. Zhou and J. Bruck, "Linear Extractors for Extracting Randomness from Noisy Sources," *ISIT*, 2012, https://arxiv.org/pdf/1209.0732.
67. L. Zhou and A. O. Hero, "Resolution Limits for Non-Adaptive Noisy Twenty Questions," *IEEE Trans. Inf. Theory*, 2021, https://arxiv.org/pdf/2004.07231.
