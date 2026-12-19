# Minimax Coherent-Aperture Delay Limits and Non-Divisible Multi-Block Harmonic Archives

**《相干孔径延迟的极小极大极限与非整除多块谐波档案》**

*EM-FloatFormer LV5 Research Suite · Paper 03 of 05 · December 2026*  
*Primary sources:* [`fourier-exposure/`](../../research/lv5-open-dec17/fourier-exposure/FOURIER_EXPOSURE.md), [`unknown-harmonic-menu/`](../../research/lv5-open-dec17/unknown-harmonic-menu/HARMONIC_ARCHIVE_MENU.md), [`harmonic-block-archive/`](../../research/lv5-open-dec17/harmonic-block-archive/HARMONIC_BLOCK_ARCHIVE.md), [`r92`–`r100/`](../../research/lv5-open-dec17/r100_timing_milestone/MILESTONE.md)  
*Verification workflow:* [`.github/workflows/lv5-dec18-lean-and-audit.yml`](../../.github/workflows/lv5-dec18-lean-and-audit.yml)

---

## Abstract

When observations live in continuous complex phase or frequency space—or when a compressed archive must serve delayed harmonic and geometric queries—three distinct structural mechanisms govern minimum signal exposure and archive width: **gauge-invariant aperture geometry**, **weakly dependent multi-scale harmonic packing**, and **projective common-refinement and rewrite timing**. We establish complete minimax theorems and deterministic finite audits across all three regimes.

First (**coherent-aperture delay estimation**), we consider testing two candidate delays $t_0, t_1$ separated by $\delta = t_1 - t_0$ ($0 < |\delta| \le 1/(2L)$) via arbitrary adaptive banks of calibrated complex observations within an integer frequency aperture $[k_{\min}, k_{\max}]$ of width $L = k_{\max} - k_{\min} > 0$, subject to a hard pathwise squared-amplitude exposure cap $E$, independent $\mathcal{N}(0, \sigma^2)$ noise per quadrature component, and one unknown coherent frame phase $\phi$. Embedding any finite adaptive experiment into drifted Brownian motion via predictable stopping increments and the strong Markov property yields the exact finite minimax lower bound $\Phi(-\sqrt{E}\sin(\pi L|\delta|/2)/\sigma)$—strictly sharper than KL-to-Pinsker conversion. For fixed exposures, the phase-profiled squared separation expands as $4\pi^2 E\,\mathrm{Var}_w(k)\,\delta^2 + O(E L^4 \delta^4)$, establishing that delay information originates strictly from **frequency variance**, never carrier height. Splitting $E$ equally between $k_{\min}$ and $k_{\max}$ and applying the gauge-invariant rule $\mathrm{sgn}\,\mathrm{Re}(U^* V)$ is minimax for that allocation, satisfies an explicit Rayleigh-tail disk bound, and attains the exact local exposure constant $E^* = (4/\pi^2)[\Phi^{-1}(1-\epsilon)]^2 \sigma^2 / (L^2 \delta^2)\cdot(1 + o(1))$ for every fixed $\epsilon \in (0, 1/2)$, preserved under $o(\sigma)$ finite-bit discretization.

Second (**non-divisible multi-block harmonic archives**), for uniform phase $T \sim \mathrm{Unif}([0,1))$ compressed to $B$ bits prior to receiving a delayed harmonic query $k \in S = \bigcup_{j=1}^K d_j \{1, \dots, H\}$ requiring explained squared complex norm $J_k = \mathbb{E}|\mathbb{E}[e^{2\pi i k T} \mid M]|^2 \ge \tau \cdot 4/\pi^2$, we prove that whenever $d_{j+1}/d_j \ge C_\tau H$—**with no divisibility hypothesis between successive starts**—the minimum archive width is $B^* = \Theta_\tau(K \log_2(H + 1))$. The converse couples per-block finite Parseval collision bounds ($P = \lceil 2\pi H/\sqrt{c}\rceil$, explicit $\gamma_\tau$) with an interval-refinement total-correlation tax $\mathrm{TC} \le \sum_j [h(\varepsilon_j) + \varepsilon_j \ln(P-1)]$ controlled by boundary-cut count $1 + P\sum_{i<j} d_i$ rather than exponential alphabet products, and extends directly to unequal block lengths $H_j$. Prime-power starts $d_j = q^{j-1}$ demonstrate an unbounded $\Omega_\tau((\log H)^2)$ vs. $O(\log H)$ separation against both $\log_2|S|$ and the longest divisibility chain $K + \lfloor\log_2 H\rfloor$.

Third (**projective common refinement and delayed-hint rewrite frontiers**), on projective incidence models $\mathrm{PG}(r, q)$ we unify: (i) the R96 zero-loss common-refinement obstruction $1 + q + \dots + q^s$ where every $r$ histories share a feasible continuation yet pairwise and $r$-wise local tests fail, alongside its $b$-bit early hint reduction to $1 + q + \dots + q^{\lceil s/2^b\rceil}$; (ii) the R97–R98 positive-risk calibrated hint rate $D_2((u-\gamma)/(1-\gamma)\,\|\,1/q)$ with weighted Bernoulli-cover existence and a deterministic small-block streaming codec; and (iii) the R99 delayed-hint rewrite frontier via Equitz–Cover successive refinement separating rewriteable prefix archives from append-only stores ($7/8$ vs. $11/16$ limiting accuracy at $q=2, \lambda=1/2, \gamma=3/4, P=1/2, B=0$), validated by the R100 exhaustive $3^4=81$ factorial audit on $\mathrm{PG}(1,2)$ and its independent-hint shuffled control.

## 中文摘要

当观测位于连续复相位/频域空间，或压缩档案必须服务于延迟到达的谐波与几何查询时，所需存储与信号暴露量受三类精确机理支配：**规范不变的相干孔径几何**、**非整除多尺度谐波块装填**，以及**射影公共细化与改写时机前沿**。本文在这三个方向上建立完整极小极大定理并给出确定性有限审计：

1. **相干孔径延迟的极小极大极限**：在整数频率孔径 $[k_{\min}, k_{\max}]$（宽度 $L$）与逐路径硬平方振幅暴露上限 $E$ 下，面对未知公共帧相位 $\phi$ 与独立复高斯噪声，分辨间距 $\delta$（$0 < |\delta| \le 1/(2L)$）的两个候选时延。利用可预测停时增量与强马尔可夫性，将任意有限自适应实验嵌入带漂移布朗运动，得到比 KL-Pinsker 转换严格更紧的有限精确极小极大下界 $\Phi(-\sqrt{E}\sin(\pi L|\delta|/2)/\sigma)$；固定暴露的相位剖面间距展开为 $4\pi^2 E\,\mathrm{Var}_w(k)\,\delta^2 + O(E L^4 \delta^4)$，严格证明时延信息来自**频率方差**而非载波高度。将 $E$ 等分于孔径两端并采用规范不变判决 $\mathrm{sgn}\,\mathrm{Re}(U^* V)$，满足显式瑞利尾圆盘切线界，并对任意固定目标误差 $\epsilon \in (0, 1/2)$ 精确达到局部极小极大常数 $E^* = (4/\pi^2)[\Phi^{-1}(1-\epsilon)]^2 \sigma^2/(L^2\delta^2)\cdot(1+o(1))$（在 $o(\sigma)$ 有限比特量化下保持不变）。
2. **非整除多块谐波档案**：将单位圆均匀相位 $T$ 预先压缩至 $B$ 比特，以响应延迟谐波菜单 $S = \bigcup_{j=1}^K d_j\{1,\dots,H\}$ 并保证每个谐波的解释平方模 $J_k \ge \tau\cdot 4/\pi^2$。只要块起始比满足 $d_{j+1}/d_j \ge C_\tau H$（**无须相邻起始点互为整除关系**），最小比特数即为 $\Theta_\tau(K\log_2(H+1))$。下界结合逐块有限 Parseval 碰撞界与区间细化总相关税 $\mathrm{TC} \le \sum_j [h(\varepsilon_j) + \varepsilon_j \ln(P-1)]$（由边界切割数 $1 + P\sum_{i<j} d_i$ 而非指数字母表乘积控制），并推广至不等块长 $H_j$；取素数幂 $d_j = q^{j-1}$ 证明，仅看菜单基数 $\log_2|S|$ 或最长整除链长度（$K + \lfloor\log_2 H\rfloor$）都会在 $K=\lceil\log_2 H\rceil$ 时以 $O(\log H)$ 对比 $\Omega_\tau((\log H)^2)$ 无界低估真实存储需求。
3. **射影公共细化与延迟提示改写前沿**：在有限射影空间 $\mathrm{PG}(r,q)$ 关联模型中统一三层时机法则：R96 零损失公共细化精确标签数 $1 + q + \dots + q^s$（每 $r$ 条历史皆存在公共可行解却无法全局合并，且 $b$ 比特早提示降至 $1+q+\dots+q^{\lceil s/2^b\rceil}$）；R97–R98 带噪校准提示下的精确正风险率 $D_2((u-\gamma)/(1-\gamma)\,\|\,1/q)$ 与加权伯努利覆盖、小块确定性流式编解码器；以及 R99 基于 Equitz–Cover 逐步细化的延迟提示改写前沿，严格分离“可改写细前缀”与“只追加接口”（在 $q=2, \lambda=1/2, \gamma=3/4, P=1/2, B=0$ 处极限精度分别为 $7/8$ 与 $11/16$），并由 R100 在 $\mathrm{PG}(1,2)$ 上对全部 $3^4=81$ 个四元组与洗牌控制展开穷举复算验证。

---

## 1. Introduction and Architectural Overview

Resource-bounded agents that compress observations before a delayed task is disclosed confront a recurring structural question: which geometric or harmonic distinctions must be preserved across an irreversible memory cut, and how do continuous gauge invariances, weakly coupled scales, and delayed side information alter those requirements? While Papers 01 and 02 of this suite analyze discrete parity/track archives, adaptive side-reads, online credit ledgers, and public control trees, the present monograph examines continuous complex-phase apertures, multi-scale circular harmonic menus, and projective incidence geometries where **phase gauge**, **multi-scale correlation decay**, and **prefix rewriteability** govern the exact information-theoretic and operational limits.

Across all four substantive parts of this paper, three unifying principles emerge:

1. **Gauge invariance and variance over carrier height (Section 2).** When an unknown coherent frame phase $\phi$ couples all samples within a complex observation bank, absolute carrier frequency carries zero delay information. Through an exact Brownian-embedding argument that dominates any adaptive sequential frequency-and-amplitude policy, delay sensitivity scales strictly with the frequency variance $\mathrm{Var}_w(k)$ across the aperture $[k_{\min}, k_{\max}]$, isolating endpoint bundling as the uniquely optimal local geometry.
2. **Boundary-linear correlation decay across non-divisible scales (Section 3).** For delayed circular harmonic prediction on multi-block menus $\bigcup_{j=1}^K d_j\{1,\dots,H\}$, exact independence or algebraic divisibility between block starts $d_j$ is unnecessary to force multiplicative memory $\Theta_\tau(K\log_2(H+1))$. Partitioning the unit circle by earlier sector quantizers creates only $1 + P\sum_{i<j} d_i$ boundary cuts—linear in past frequencies rather than exponential in past alphabet products—yielding an elementary finite Parseval and maximal-coupling proof.
3. **Simultaneous common refinement and releasable prefix escrow (Sections 4 and 5).** On finite projective spaces $\mathrm{PG}(r, q)$, Witsenhausen's zero-error side-information graph (1976) generalizes from pairwise conflicts to $r$-wise compatible tuples requiring $1 + q + \dots + q^s$ archive labels. Under positive risk with calibrated noisy hints, a small-block streaming codec matches the weighted Bernoulli-cover rate $D_2((u-\gamma)/(1-\gamma)\,\|\,1/q)$, while a delayed hint arriving after a prefix cut creates a sharp separation between rewriteable prefix escrows (implemented via Equitz–Cover successive refinement, 1991) and append-only interfaces.

| Section | Canonical Module | Core Theorem / Mechanism | Executable Audit |
|---|---|---|---|
| §2 | `fourier-exposure/` (R83+) | Brownian-embedding minimax lower bound; $\mathrm{Var}_w(k)$ geometry; Rayleigh tail & $4/\pi^2$ local constant | `audit.py`: 4 variance fixtures, 5 quadrature rows |
| §3 | `unknown-harmonic-menu/` (R82), `harmonic-block-archive/` | Single-bit $4/\pi^2$; dense vs. dyadic; non-divisible Parseval + interval-cut $\mathrm{TC}$ bound; prime-power $q^{j-1}$ separation | `audit.py`: 65,534 cyclic partitions, 3 interval fixtures, 3 chain checks |
| §4 | `r92`–`r95`, `r96`, `r97`, `r98` | Adaptation/escrow/visibility (R92–R95); $\mathrm{PG}(r,q)$ incidence converse $v_s$ & $b$-bit hint; weighted Bernoulli cover; streaming $O(\log s)$ codec | `audit.py`: Fano $7$-cover, $2{,}401$ 2-word books, $24{,}576$ streams |
| §5 | `r99_delayed_hint_frontier/`, `r100_timing_milestone/` | Equitz–Cover prefix rewrite vs. append-only ($7/8$ vs. $11/16$); exhaustive $3^4=81$ factorial audit | `audit.py`: 296 Markov checks, 1,296 root-hint-task crosses |

Throughout, we maintain strict accounting separation between mathematical resources: squared-amplitude exposure $E$, archive bit width $B$, accessible prefix state $P$, volatile working scratch, installed codebook tables, and raw input scans are metered as distinct entries and never collapsed into a single undifferentiated scalar.

---

## 2. Minimax Coherent-Aperture Delay Limits (`fourier-exposure/`)

### 2.1 Adaptive Experiment, Charged Resources, and Operational Separation

Consider distinguishing two known candidate delays $t_0, t_1 \in \mathbb{R}$ differing by $\delta = t_1 - t_0$, where $0 < |\delta| \le 1/(2L)$. Observations take place within a legal integer frequency aperture $[k_{\min}, k_{\max}] \cap \mathbb{Z}$ of width
$$L = k_{\max} - k_{\min} > 0.$$
At each step $m = 1, 2, \dots, M$ of an adaptive experiment (with a finite hard horizon $M$), a policy chooses a bank of legal frequencies $\{k_{m,j}\}$ and calibrated complex amplitudes $\{a_{m,j}\} \subset \mathbb{C}$ as a measurable function of past observations and private random coins. Each complex sample $(m, j)$ at bin $k = k_{m,j}$ with amplitude $a = a_{m,j}$ yields a complex observation
$$Y_{m,j} = a\, e^{i\phi + 2\pi i k t} + Z_{m,j}, \qquad Z_{m,j} = Z_{m,j}^{(R)} + i Z_{m,j}^{(I)},$$
where $Z_{m,j}^{(R)}, Z_{m,j}^{(I)} \stackrel{\text{iid}}{\sim} \mathcal{N}(0, \sigma^2)$ across all real and imaginary components and across distinct paid samples. Every observation inside the coherent frame shares a single unknown scalar gauge phase $\phi \in [0, 2\pi)$; there is no free clock, phase reference, or uncharged nuisance label.

**Definition 2.1 (Charged Exposure and Resource Separation).** An adaptive policy $\pi$ obeys the *hard pathwise squared-amplitude exposure cap* $E > 0$ if on every realization (including any coherent anchor or calibration samples inside the frame),
$$\sum_{m,j} |a_{m,j}|^2 \le E \qquad \text{almost surely.}$$
Here $E$ measures mathematical squared-signal exposure. Frame initialization, synchronization instrumentation, aperture span $L$, numerical quantization bit-width, and sample read count remain separate ledger entries; $E$ is neither measured physical joules nor raw hardware energy.

The statistical task is minimax binary hypothesis testing over $t \in \{t_0, t_1\}$ and $\phi \in [0, 2\pi)$:
$$\mathcal{R}^*(\pi) = \sup_{t \in \{t_0, t_1\},\; \phi \in [0, 2\pi)} \Pr_{t, \phi}\!\big(\widehat{t}(\mathcal{T}) \ne t\big),$$
where $\mathcal{T}$ denotes the realized transcript of chosen actions and observed complex outcomes. The lower bound proved below applies regardless of which subset of integer frequencies inside $[k_{\min}, k_{\max}]$ is actually available to the controller, whereas the matching upper bound assumes that the two endpoints $k_{\min}$ and $k_{\max}$ can be jointly observed within one coherent frame at equal amplitude weight.

### 2.2 Exact Brownian-Embedding Minimax Lower Bound

Before proving the exact finite testing lower bound, we note a weaker KL-to-Pinsker alternative and explain why Brownian embedding strictly improves it. Fix the aperture midpoint $k_c = (k_{\min} + k_{\max})/2$ and restrict nature to a single admissible nuisance pair $(\phi_0, \phi_1)$ satisfying
$$\phi_1 - \phi_0 = -2\pi k_c \delta.$$
This single pair is admissible regardless of how an adaptive policy distributes its amplitude budget across bins or time steps.

**Lemma 2.2 (Single-Sample Separation Under Midpoint Gauge Alignment).** *Under the aligned simple pair $(t_0, \phi_0)$ vs. $(t_1, \phi_1)$ satisfying $\phi_1 - \phi_0 = -2\pi k_c \delta$, any single observation at bin $k \in [k_{\min}, k_{\max}]$ with squared amplitude $w = |a|^2$ has squared complex mean separation*
$$|\mu_1 - \mu_0|^2 = 4w \sin^2\!\big(\pi(k - k_c)\delta\big) \le 4w \sin^2\!\left(\frac{\pi L\delta}{2}\right),$$
*and conditional Gaussian Kullback–Leibler divergence $\mathrm{KL}(P_1 \parallel P_0 \mid \text{past}) = |\mu_1 - \mu_0|^2 / (2\sigma^2)$.*

*Proof.* Because $t_1 - t_0 = \delta$ and $\phi_1 - \phi_0 = -2\pi k_c \delta$, the ratio of the two unit-amplitude mean phasors is
$$\frac{e^{i\phi_1 + 2\pi i k t_1}}{e^{i\phi_0 + 2\pi i k t_0}} = \exp\!\big(i(\phi_1 - \phi_0) + 2\pi i k\delta\big) = \exp\!\big(2\pi i (k - k_c)\delta\big).$$
Multiplying by $|a| = \sqrt{w}$ gives $|\mu_1 - \mu_0|^2 = w |e^{2\pi i(k-k_c)\delta} - 1|^2 = 4w \sin^2(\pi(k-k_c)\delta)$. For $k \in [k_{\min}, k_{\max}]$, we have $|k - k_c| \le L/2$, and by assumption $0 < |\delta| \le 1/(2L)$, so
$$0 \le |\pi(k - k_c)\delta| \le \frac{\pi L|\delta|}{2} \le \frac{\pi}{4}.$$
Since $u \mapsto \sin^2 u$ is strictly increasing on $[0, \pi/2]$, the uniform upper bound follows immediately. For $Y \in \mathbb{C} \cong \mathbb{R}^2$ distributed as $\mathcal{N}(\mu_j, \sigma^2 I_2)$, the Gaussian KL divergence is $\frac{1}{2\sigma^2}\|\mu_1 - \mu_0\|^2$. $\square$

By the conditional chain rule and the hard pathwise cap $\sum w \le E$, Lemma 2.2 immediately bounds the full-transcript KL divergence by $2E \sin^2(\pi L\delta/2)/\sigma^2$ (note that action choices and decision labels reconstructed from prior observations add zero independent evidence). Converting KL to total variation via Pinsker's or Bretagnolle–Huber's inequality, however, loses sharp Gaussian tail constants. We obtain the exact finite Gaussian minimax constant by embedding the adaptive experiment into drifted Brownian motion.

**Theorem 2.3 (Exact Brownian-Embedding Minimax Lower Bound).** *Every finite adaptive policy $\pi$ obeying the hard pathwise squared-amplitude cap $\sum_{m,j}|a_{m,j}|^2 \le E$ satisfies*
$$\inf_{\pi} \sup_{t \in \{t_0, t_1\},\; \phi \in [0, 2\pi)} \Pr_{t, \phi}\!\big(\widehat{t} \ne t\big) \ge \Phi\!\left(-\frac{\sqrt{E}}{\sigma}\sin\!\left(\frac{\pi L|\delta|}{2}\right)\right).$$

*Proof.* Restrict nature to the equal-prior mixture over the two simple hypotheses $H_0: (t_0, \phi_0)$ and $H_1: (t_1, \phi_1)$ with $\phi_1 - \phi_0 = -2\pi k_c \delta$. Worst-case error over $(t, \phi)$ is at least Bayes error on $\{H_0, H_1\}$.

Consider any step $m$ of the adaptive protocol conditioned on the past transcript and internal controller coins. The chosen bank of samples has combined mean vector $\mu_0$ under $H_0$ and $\mu_1$ under $H_1$ in $\mathbb{R}^{2d_m}$, with independent $\mathcal{N}(0, \sigma^2)$ noise on every real coordinate. Let
$$v_m = \frac{\|\mu_1 - \mu_0\|^2}{\sigma^2} = \sum_j \frac{4|a_{m,j}|^2 \sin^2(\pi(k_{m,j} - k_c)\delta)}{\sigma^2}.$$
Decompose the observation vector $Y_m$ orthogonally along the unit difference direction $u_m = (\mu_1 - \mu_0)/\|\mu_1 - \mu_0\|$ (when $v_m > 0$) and its orthogonal complement $u_m^\perp$:
- Along $u_m^\perp$, the means $\mu_0$ and $\mu_1$ have identical projections; hence the orthogonal noise coordinates follow identical centered Gaussian distributions under $H_0$ and $H_1$ and carry zero likelihood information.
- Along $u_m$, let $\bar{\mu}_m = (\mu_0 + \mu_1)/2$. The log-likelihood ratio increment of step $m$ is
  $$\Lambda_m = \frac{1}{\sigma^2}\langle \mu_1 - \mu_0,\; Y_m - \bar{\mu}_m\rangle \sim \begin{cases} \mathcal{N}(-v_m/2, v_m) & \text{under } H_0,\\ \mathcal{N}(+v_m/2, v_m) & \text{under } H_1, \end{cases}$$
  and $Y_m$ is reconstructed exactly as $\bar{\mu}_m + \frac{\sigma^2}{\|\mu_1 - \mu_0\|}\Lambda_m u_m + Y_m^\perp$ (when $v_m = 0$, $Y_m = \mu_0 + Y_m^\perp$ uses only common randomness).

By Lemma 2.2 and the hard pathwise exposure cap, the predictable duration increments $v_m$ satisfy the uniform pathwise budget bound
$$\sum_{m=1}^M v_m \le V_{\max} := \frac{4E\sin^2(\pi L\delta/2)}{\sigma^2}.$$
Now let $(B_s)_{s \ge 0}$ be a standard Brownian motion with drift $-1/2$ under $H_0$ and $+1/2$ under $H_1$, observed up to the deterministic horizon $V_{\max}$, augmented with an independent pool of auxiliary standard Gaussian variables and controller coins. We simulate the full finite adaptive transcript $\mathcal{T}$ of $\pi$ on the probability space of $(B_s)_{0 \le s \le V_{\max}}$ as follows: at step $m$, define the stopping time $S_m = \sum_{r=1}^m v_r \le V_{\max}$ (with $S_0 = 0$). Because $v_m$ is measurable with respect to the transcript up to step $m-1$ and auxiliary coins, each $S_m$ is a stopping time with respect to the filtration generated by $(B_s)$ and the independent auxiliary randomness. By independent increments and the strong Markov property of Brownian motion, the increment
$$\Delta B_m := B_{S_m} - B_{S_{m-1}}$$
has exact conditional distribution $\mathcal{N}(\mp v_m/2, v_m)$ given the past up to $S_{m-1}$ and auxiliary coins, independent of the auxiliary orthogonal coordinates. Setting $\Lambda_m = \Delta B_m$ reproduces the exact joint distribution of the adaptive transcript $\mathcal{T}$ under both $H_0$ and $H_1$.

Finally, any estimator $\widehat{t}(\mathcal{T})$ is a randomized measurable function of the full path $(B_s)_{0 \le s \le V_{\max}}$ and independent auxiliary randomness. Conditioned on the terminal value $B_{V_{\max}}$, the Brownian bridge $(B_s - \frac{s}{V_{\max}} B_{V_{\max}})_{0 \le s \le V_{\max}}$ is a drift-independent centered Gaussian process whose law is identical under $H_0$ and $H_1$. Therefore, by sufficiency of $B_{V_{\max}}$ for the trajectory $(B_s)_{0 \le s \le V_{\max}}$, no adaptive policy can achieve error strictly below the Neyman–Pearson equal-prior test on $B_{V_{\max}} \sim \mathcal{N}(\pm V_{\max}/2, V_{\max})$:
$$\Pr\big(\widehat{t}(\mathcal{T}) \ne t\big) \ge \Phi\!\left(-\frac{\sqrt{V_{\max}}}{2}\right) = \Phi\!\left(-\frac{\sqrt{E}}{\sigma}\sin\!\left(\frac{\pi L|\delta|}{2}\right)\right). \quad \square$$

*Remark (Role of the Auxiliary Brownian Path and Hard Cap).* The comparison grants the hypothetical decoder the entire uninterrupted Brownian path up to $V_{\max}$ strictly as a dominance tool for the converse; it does not grant free Brownian observations to the real policy. Moreover, the proof relies explicitly on the *hard* pathwise cap (not merely an expected-exposure cap, under which rare high-exposure realizations could exceed $V_{\max}$) and on the simple nuisance pair chosen prior to observation. It does not by itself imply that nonadaptive endpoint allocation is optimal for the composite task at every finite signal strength, though we next prove that endpoint allocation saturates the local separation budget and achieves the exact local minimax constant.

### 2.3 Frequency-Variance Geometry and Carrier-Shift Invariance

We now analyze fixed coherent exposure profiles $\{w_k\}_{k=k_{\min}}^{k_{\max}}$ with $w_k \ge 0$ and $\sum_k w_k = E$. Profiling out the relative scalar phase $\Delta\phi \in [0, 2\pi)$ defines the phase-profiled squared Euclidean separation
$$d_{\mathrm{profile}}^2(w, \delta) := \min_{\Delta\phi \in [0, 2\pi)} \sum_{k=k_{\min}}^{k_{\max}} w_k \left|e^{i\Delta\phi + 2\pi i k \delta} - 1\right|^2.$$
Let $p_k = w_k / E$ denote the normalized exposure distribution over frequencies, with weighted mean $\bar{k}_w = \sum_k p_k k$ and frequency variance $\mathrm{Var}_w(k) = \sum_k p_k (k - \bar{k}_w)^2$.

**Proposition 2.4 (Frequency-Variance Expansion, Carrier Invariance, and Endpoint Saturation).** *For any fixed exposure profile $\{w_k\}$ supported on $[k_{\min}, k_{\max}]$ with $\sum_k w_k = E$:*
1. *(Exact profiled separation and carrier-shift invariance.)*
   $$d_{\mathrm{profile}}^2(w, \delta) = 2E - 2\left|\sum_{k=k_{\min}}^{k_{\max}} w_k e^{2\pi i k\delta}\right| = 4\pi^2 E\,\mathrm{Var}_w(k)\,\delta^2 + O(E L^4 \delta^4) \qquad (L|\delta| \to 0).$$
   *Translating all bins by a common carrier shift $k \mapsto k + k_0$ leaves $d_{\mathrm{profile}}^2$ and $\mathrm{Var}_w(k)$ strictly invariant. In particular, a lone carrier bin ($w_k = E\mathbf{1}\{k = k_0\}$) has $\mathrm{Var}_w(k) = 0$ and $d_{\mathrm{profile}}^2 = 0$ for every $\delta$, regardless of carrier height $k_0$.*
2. *(Endpoint variance optimality.)* *Over all profiles on $[k_{\min}, k_{\max}]$ summing to $E$, $\mathrm{Var}_w(k) \le L^2/4$, attained uniquely by splitting $E$ equally between the two aperture endpoints: $w_{k_{\min}} = w_{k_{\max}} = E/2$. Moreover, across the entire local interval $0 < |\delta| \le 1/(2L)$, this equal-endpoint allocation attains*
   $$d_{\mathrm{profile}}^2(w_{\mathrm{end}}, \delta) = 4E\sin^2\!\left(\frac{\pi L\delta}{2}\right),$$
   *saturating the simple-pair separation budget $4E\sin^2(\pi L\delta/2)$ of Theorem 2.3 identically.*

*Proof.* Expanding the squared modulus gives
$$\sum_k w_k \left|e^{i\Delta\phi + 2\pi i k\delta} - 1\right|^2 = 2E - 2\,\mathrm{Re}\!\left(e^{i\Delta\phi}\sum_k w_k e^{2\pi i k\delta}\right),$$
whose minimum over $\Delta\phi \in [0, 2\pi)$ aligns $e^{i\Delta\phi}\sum_k w_k e^{2\pi i k\delta}$ along the positive real axis, yielding the exact identity $2E - 2|\sum_k w_k e^{2\pi i k\delta}|$. Replacing $k$ by $k + k_0$ multiplies the complex sum by $e^{2\pi i k_0 \delta}$ of unit modulus, leaving its magnitude strictly invariant.

For the asymptotic expansion, draw $K, K' \stackrel{\text{iid}}{\sim} p$ on $[k_{\min}, k_{\max}]$. Then
$$\left|\sum_k p_k e^{2\pi i k \delta}\right|^2 = \mathbb{E}\big[e^{2\pi i (K - K')\delta}\big] = \mathbb{E}\big[\cos(2\pi (K - K')\delta)\big].$$
Since $|K - K'| \le L$, Taylor expansion $\cos u = 1 - u^2/2 + O(u^4)$ yields
$$\left|\sum_k p_k e^{2\pi i k \delta}\right|^2 = 1 - 2\pi^2 \mathbb{E}[(K - K')^2]\,\delta^2 + O(L^4 \delta^4) = 1 - 4\pi^2 \mathrm{Var}_w(k)\,\delta^2 + O(L^4 \delta^4),$$
using $\mathbb{E}[(K - K')^2] = 2\mathrm{Var}_w(k)$. Taking the square root via $\sqrt{1 - u} = 1 - u/2 + O(u^2)$ with $u = 4\pi^2\mathrm{Var}_w(k)\delta^2 + O(L^4\delta^4) = O(L^2\delta^2)$ gives
$$2E\left(1 - \left|\sum_k p_k e^{2\pi i k \delta}\right|\right) = 4\pi^2 E\,\mathrm{Var}_w(k)\,\delta^2 + O(E L^4 \delta^4).$$

For endpoint optimality, every $k \in [k_{\min}, k_{\max}]$ satisfies $(k - k_{\min})(k_{\max} - k) \ge 0$, with equality iff $k \in \{k_{\min}, k_{\max}\}$. Rearranging gives $k^2 \le (k_{\min} + k_{\max})k - k_{\min}k_{\max}$. Taking expectation under $p$ and subtracting $\bar{k}_w^2$ yields
$$\mathrm{Var}_w(k) \le (k_{\min} + k_{\max})\bar{k}_w - k_{\min}k_{\max} - \bar{k}_w^2 = (\bar{k}_w - k_{\min})(k_{\max} - \bar{k}_w) \le \frac{(k_{\max} - k_{\min})^2}{4} = \frac{L^2}{4},$$
with equality if and only if $p$ is supported solely on $\{k_{\min}, k_{\max}\}$ and $\bar{k}_w = k_c$, i.e. $w_{k_{\min}} = w_{k_{\max}} = E/2$. For that allocation,
$$2E - 2\left|\frac{E}{2}e^{2\pi i k_{\min}\delta} + \frac{E}{2}e^{2\pi i k_{\max}\delta}\right| = 2E\big(1 - |\cos(\pi L\delta)|\big) = 2E\big(1 - \cos(\pi L\delta)\big) = 4E\sin^2\!\left(\frac{\pi L\delta}{2}\right)$$
because $|\pi L\delta| \le \pi/2$ ensures $\cos(\pi L\delta) \ge 0$. $\square$

### 2.4 Phase-Invariant Minimaxity, Rayleigh Tail Bound, and Local Constant

We now construct an explicit gauge-invariant detector for the equal-endpoint allocation $w_{k_{\min}} = w_{k_{\max}} = E/2$ within one coherent frame and prove both finite-SNR minimaxity (for that allocation) and attainment of the exact local minimax exposure constant.

Let $t_c = (t_0 + t_1)/2$ so that $t_1 = t_c + \delta/2$ and $t_0 = t_c - \delta/2$. Given the two complex endpoint observations $Y_-$ (at $k_{\min}$) and $Y_+$ (at $k_{\max}$), de-rotate each by the known center-delay phase $e^{-2\pi i k_{\pm} t_c}$:
$$\tilde{Y}_- = e^{-2\pi i k_{\min} t_c} Y_- = \sqrt{\frac{E}{2}}\,e^{i\phi' - i s\pi L\delta/2} + \tilde{Z}_-, \qquad \tilde{Y}_+ = e^{-2\pi i k_{\max} t_c} Y_+ = \sqrt{\frac{E}{2}}\,e^{i\phi' + i s\pi L\delta/2} + \tilde{Z}_+,$$
where $\phi' = \phi + 2\pi k_c t_c \in [0, 2\pi)$ is an unknown gauge phase and $s \in \{-1, +1\}$ encodes $t = t_0$ ($s = -1$) versus $t = t_1$ ($s = +1$). Passing to the orthonormal sum and difference modes
$$U := \frac{\tilde{Y}_+ + \tilde{Y}_-}{\sqrt{2}} = \sqrt{E}\cos\!\left(\frac{\pi L\delta}{2}\right)e^{i\phi'} + Z_U, \qquad V := \frac{\tilde{Y}_+ - \tilde{Y}_-}{i\sqrt{2}\,\mathrm{sgn}(\delta)} = s\sqrt{E}\sin\!\left(\frac{\pi L|\delta|}{2}\right)e^{i\phi'} + Z_V,$$
yields independent complex Gaussian noises $Z_U, Z_V$ whose real and imaginary parts are i.i.d. $\mathcal{N}(0, \sigma^2)$ (since $(U, V)$ arises from $(\tilde{Y}_+, \tilde{Y}_-)$ via a unitary $2 \times 2$ transformation). Equivalently, the two unit template vectors for $(t_0, t_1)$ are aligned to have real nonnegative inner product $\cos(\pi L\delta)$, and $(U, V)$ represent the coordinates along their normalized sum and difference.

Consider the phase-invariant decision statistic
$$\widehat{s}_{\mathrm{inv}} := \mathrm{sgn}\,\mathrm{Re}(U^* V).$$
Equivalently, $\widehat{s}_{\mathrm{inv}}$ selects whichever of the two aligned endpoint templates produces the larger squared projection magnitude $|c\, U \pm s\, V|^2$. Under any frame rotation $\phi' \mapsto \phi' + \theta$, both $U$ and $V$ multiply by $e^{i\theta}$, leaving $U^* V$ and $\widehat{s}_{\mathrm{inv}}$ strictly invariant.

**Theorem 2.5 (Phase-Invariant Minimaxity, Rayleigh Tail Bound, and Local Constant).** *For the equal-endpoint exposure allocation $w_{k_{\min}} = w_{k_{\max}} = E/2$ with $0 < |\delta| \le 1/(2L)$:*
1. *(Minimaxity for the fixed allocation.)* *The gauge-invariant rule $\widehat{s}_{\mathrm{inv}} = \mathrm{sgn}\,\mathrm{Re}(U^* V)$ is minimax over $(s, \phi') \in \{-1, +1\} \times [0, 2\pi)$ among all decision rules based on $(U, V)$.*
2. *(Exact conditional error and Rayleigh tail bound.)* *Its worst-case (and constant) error probability equals*
   $$\epsilon_{\mathrm{inv}}(E, \delta) = \mathbb{E}\!\left[\Phi\!\left(-\frac{\sqrt{E}\sin(\pi L|\delta|/2)}{\sigma}\cos\arg\!\big(U e^{-i\phi'}\big)\right)\right] \le \Phi\!\left(-\frac{\sqrt{3}}{2}\frac{\sqrt{E}\sin(\pi L|\delta|/2)}{\sigma}\right) + \exp\!\left(-\frac{E\cos^2(\pi L\delta/2)}{8\sigma^2}\right).$$
3. *(Local minimax exposure constant and discretization.)* *In the local regime $L|\delta| \to 0$ with $E L^2 \delta^2 / \sigma^2 \to C > 0$, $\epsilon_{\mathrm{inv}}(E, \delta) \to \Phi(-\pi\sqrt{C}/2)$, matching Theorem 2.3 identically. Consequently, for every fixed target error $\epsilon \in (0, 1/2)$, the optimal adaptive exposure satisfies*
   $$E^* = \frac{4}{\pi^2}\big[\Phi^{-1}(1-\epsilon)\big]^2 \frac{\sigma^2}{L^2\delta^2}\cdot\big(1 + o(1)\big).$$
   *Moreover, digitizing each real endpoint component with a suitably expanding clip range and quantization step $\Delta_q = o(\sigma)$ preserves this local constant.*

*Proof.*
*Part 1 (Minimaxity).* Let $c = \sqrt{E}\cos(\pi L\delta/2)$ and $d = \sqrt{E}\sin(\pi L|\delta|/2)$. Under hypothesis $s \in \{-1, +1\}$ and uniform prior $\phi' \sim \mathrm{Unif}([0, 2\pi))$, the joint density of $(U, V)$ relative to Lebesgue measure on $\mathbb{C}^2$ is proportional to
$$f_s(U, V) = \exp\!\left(-\frac{|U|^2 + |V|^2 + c^2 + d^2}{2\sigma^2}\right) \int_0^{2\pi} \exp\!\left(\frac{\mathrm{Re}\!\big(e^{-i\phi'}(c U + s\, d V)\big)}{\sigma^2}\right)\frac{d\phi'}{2\pi}.$$
Setting $W_s := c U + s\, d V$, rotating $\phi'$ so that $e^{-i\phi'} W_s = |W_s| e^{i\theta}$ gives
$$\frac{1}{2\pi}\int_0^{2\pi} \exp\!\left(\frac{|W_s|}{\sigma^2}\cos\theta\right)d\theta = I_0\!\left(\frac{|W_s|}{\sigma^2}\right) = \sum_{m=0}^\infty \frac{1}{(m!)^2}\left(\frac{|W_s|}{2\sigma^2}\right)^{2m}.$$
Because every coefficient of the even power series is strictly positive, $x \mapsto I_0(x)$ is strictly increasing on $[0, \infty)$. Thus the equal-prior Bayes rule for the uniform $\phi'$ mixture selects $s = +1$ iff $|W_{+1}| > |W_{-1}|$, i.e. iff
$$|c U + d V|^2 - |c U - d V|^2 = 4 c d\,\mathrm{Re}(U^* V) > 0,$$
which reduces to $\widehat{s}_{\mathrm{inv}} = \mathrm{sgn}\,\mathrm{Re}(U^* V)$ since $c, d > 0$ on $0 < |\delta| \le 1/(2L)$. By gauge invariance and symmetry ($V \mapsto -V$ exchanges $s=+1$ and $s=-1$ while preserving the noise law), the conditional error of $\widehat{s}_{\mathrm{inv}}$ is constant over all $(s, \phi')$. Hence its worst-case risk equals its Bayes risk under the uniform $\phi'$ mixture, proving minimaxity for the fixed equal-endpoint allocation.

*Part 2 (Rayleigh tail tangent bound).* Fix $s = +1$ and, by gauge invariance, set $\phi' = 0$ without loss of generality (writing $\alpha = \arg(U e^{-i\phi'})$ in general). Under $s = +1, \phi' = 0$, we have $U = c + Z_U$ and $V = d + Z_V$ independent. Write $U = |U| e^{i\alpha}$. Then
$$\mathrm{Re}(U^* V) = |U|\,\mathrm{Re}\!\big(e^{-i\alpha}(d + Z_V)\big) = |U|\big(d\cos\alpha + \tilde{Z}_{V,\alpha}\big),$$
where conditioned on $U$ (hence on $\alpha$), $\tilde{Z}_{V,\alpha} = \mathrm{Re}(e^{-i\alpha} Z_V) \sim \mathcal{N}(0, \sigma^2)$ because $Z_V$ is circularly symmetric complex Gaussian independent of $U$. Therefore
$$\Pr\big(\mathrm{Re}(U^* V) < 0 \mid U\big) = \Phi\!\left(-\frac{d}{\sigma}\cos\alpha\right),$$
and taking the expectation over $U$ yields the exact integral expression for $\epsilon_{\mathrm{inv}}(E, \delta)$.

To bound this expectation, define the good disk event $\mathcal{G} = \{|Z_U| \le c/2\}$ around the common-mode mean $c > 0$. By tangent geometry of the circle of radius $c/2$ centered at $(c, 0)$ in $\mathbb{R}^2$, every point $U = c + Z_U \in \mathcal{G}$ satisfies $\mathrm{Re}(U) > 0$ and $|\sin\alpha| \le (c/2)/c = 1/2$, whence $\cos\alpha = \sqrt{1 - \sin^2\alpha} \ge \sqrt{3}/2$. On $\mathcal{G}^c$, the conditional error is trivially $\le 1$. Because $|Z_U|^2 / \sigma^2 = (Z_{U,R}^2 + Z_{U,I}^2)/\sigma^2 \sim \chi^2_2 = \mathrm{Exp}(1/2)$, the exact Rayleigh tail probability is
$$\Pr(\mathcal{G}^c) = \Pr\!\left(\frac{|Z_U|^2}{\sigma^2} > \frac{c^2}{4\sigma^2}\right) = \exp\!\left(-\frac{c^2}{8\sigma^2}\right) = \exp\!\left(-\frac{E\cos^2(\pi L\delta/2)}{8\sigma^2}\right).$$
Combining $\Phi(-(\sqrt{3}/2)d/\sigma)$ on $\mathcal{G}$ with $\Pr(\mathcal{G}^c)$ yields the Rayleigh upper bound.

*Part 3 (Local constant and discretization).* Let $L|\delta| \to 0$ with $E L^2\delta^2/\sigma^2 \to C > 0$. Then
$$\frac{d}{\sigma} = \frac{\sqrt{E}\sin(\pi L|\delta|/2)}{\sigma} = \frac{\pi}{2}\frac{\sqrt{E} L |\delta|}{\sigma}\cdot\big(1 + O(L^2\delta^2)\big) \to \frac{\pi\sqrt{C}}{2},$$
whereas the common-mode SNR satisfies
$$\frac{c}{\sigma} = \frac{\sqrt{E}\cos(\pi L\delta/2)}{\sigma} = \frac{\sqrt{E}}{\sigma}\cdot(1 - o(1)) \sim \frac{\sqrt{C}}{L|\delta|} \to \infty.$$
Consequently $Z_U/c \to 0$ in probability, so $\cos\arg(Ue^{-i\phi'}) \to 1$ in probability. Since $\Phi(-d\cos\alpha/\sigma) \in [0, 1]$ is bounded, bounded convergence gives $\epsilon_{\mathrm{inv}}(E, \delta) \to \Phi(-\pi\sqrt{C}/2)$. Meanwhile, Theorem 2.3 has the exact same limit $\Phi(-\pi\sqrt{C}/2)$ because $\sqrt{E}\sin(\pi L|\delta|/2)/\sigma \to \pi\sqrt{C}/2$. Solving $\Phi(-\pi\sqrt{C}/2) = \epsilon$ gives $C = (4/\pi^2)[\Phi^{-1}(1-\epsilon)]^2$, establishing the optimal local exposure constant for every fixed $\epsilon \in (0, 1/2)$ (no simultaneous asymptotic constant is claimed if $\epsilon \to 0$ jointly).

Finally, suppose each real and imaginary component of $\tilde{Y}_\pm$ is clipped at $\pm M_n$ and uniformly quantized with step $\Delta_n$, where $M_n - \sqrt{E/2} \gg \sigma\sqrt{\ln(1/L|\delta|)}$ and $\Delta_n = o(\sigma)$ (noting that $\sqrt{E} \asymp \sigma/(L|\delta|)$ requires $M_n$ to grow with the signal scale). By Gaussian concentration, clipping occurs with probability $o(1)$ on both endpoints, and on the unclipped event the quantization perturbation to $(U, V)$ has magnitude $O(\Delta_n) = o(\sigma)$ while the common-mode mean $c \gg \sigma$ ensures $\cos\arg(U_q e^{-i\phi'}) \to 1$ in probability and $V_q/\sigma$ shifts by $o(1)$, preserving the exact limit $\Phi(-\pi\sqrt{C}/2)$ and $E^*$. $\square$

### 2.5 Phase Reset Collapse, External Anchors, and Numerical Audit

A coherent frame is essential to Theorem 2.5. We record the exact boundary conditions governing resets and auxiliary phase tags:
- **Unlogged phase resets collapse delay information to zero.** Suppose every singleton observation resets to a fresh, unlogged uniform phase $\phi_m \stackrel{\text{iid}}{\sim} \mathrm{Unif}([0, 2\pi))$. For a single complex sample $Y_m = a_m e^{i\phi_m + 2\pi i k_m t} + Z_m$, the circular symmetry of $e^{i\phi_m}$ renders the marginal law of $Y_m$ identical to $|a_m|e^{i\tilde{\phi}_m} + Z_m$ with $\tilde{\phi}_m \sim \mathrm{Unif}([0, 2\pi))$, completely independent of $t$. Even if an adaptive controller updates frequencies and amplitudes sequentially based on prior outcomes, induction over steps $m = 1, \dots, M$ shows that the entire joint transcript distribution is strictly invariant between $t_0$ and $t_1$. Coherent bundling across $\{k_{\min}, k_{\max}\}$ eliminates this reset collapse.
- **Coherent anchors vs. independent phase tags.** Any coherent anchor sample inside the frame is a paid sample of the model: its squared amplitude consumes part of the cap $E$, and if placed outside $[k_{\min}, k_{\max}]$ it widens the charged aperture $L$. An independently measured absolute phase tag is a different external resource: under the simple nuisance pair $(\phi_0, \phi_1)$, its conditional KL contributes an additional term $\mathbb{E}_1[\mathrm{KL}(Q_1(\cdot\mid \text{history}) \parallel Q_0(\cdot\mid \text{history}))]$; conversely, a genuinely known phase $\phi$ eliminates the nuisance pair and makes even a lone carrier bin informative. Post-processing of already recorded transcripts contributes zero new evidence, and an experiment with a free independent clock falls outside the charged model.
- **Independent repeats.** Unlike an adversarial latched replay, independent repeats draw fresh noise $Z_{m,j}$ and legitimately add information, but each repeat consumes exposure from the hard cap $E$.

| Gap $L|\delta|$ | Allocated $E/\sigma^2$ | Oracle $\Phi(-S)$ | Invariant $\epsilon_{\mathrm{inv}}$ (quad.) | Rayleigh upper | Excess $\epsilon_{\mathrm{inv}} - \Phi(-S)$ |
|---|---:|---:|---:|---:|---:|
| $0.5000000$ | $4.500000$ | $0.066807$ | $0.162325$ | $0.851805$ | $+0.095518$ |
| $0.2500000$ | $15.363961$ | $0.066807$ | $0.076146$ | $0.291092$ | $+0.009339$ |
| $0.1250000$ | $59.116820$ | $0.066807$ | $0.068593$ | $0.097784$ | $+0.001786$ |
| $0.0312500$ | $934.526390$ | $0.066807$ | $0.066912$ | $0.096965$ | $+0.000104$ |
| $0.0078125$ | $14941.166478$ | $0.066807$ | $0.066814$ | $0.096965$ | $+0.000007$ |

*Audit notes (`fourier-exposure/audit.json`):* fixing $S = \sqrt{E}\sin(\pi L|\delta|/2)/\sigma = 1.5$ ($\Phi(-1.5) = 0.06680720$), deterministic midpoint quadrature approaches the Brownian-embedding lower bound monotonically as $L|\delta| \to 0$. Four additional variance fixtures ($K \in \{[11,13,23], [0,2,12], [6,18], [123]\}$) verify carrier shift by $+10^5$ within $10^{-12}$, $d_{\mathrm{profile}}^2 / (4\pi^2 E \mathrm{Var}_w(k)\delta^2) \in [0.99999998, 1)$ at $\delta = 10^{-5}$, and $0$ distance for the lone carrier $[123]$.

---

## 3. Non-Divisible Multi-Block Harmonic Archives (`unknown-harmonic-menu/`, `harmonic-block-archive/`)

### 3.1 Single-Mode Benchmark and Dense vs. Dyadic Foundations (R82)

Let $T \sim \mathrm{Unif}([0,1))$ represent a circular phase measured in turns. An encoder observes $T$ once and writes a compressed archive $M \in \{0,1\}^B$ of at most $N = 2^B$ labels before learning which harmonic query $k \in S \subset \mathbb{Z}_{>0}$ will be requested (chosen independently of $T$ and not leaked prior to sealing). For target phasor $X_k = e^{2\pi i k T}$, the Bayes-optimal predictor under squared complex error is $\mathbb{E}[X_k \mid M]$, and the normalized explained squared complex norm is
$$J_k := \mathbb{E}\!\left|\mathbb{E}[e^{2\pi i k T} \mid M]\right|^2 \in [0, 1].$$
Equivalently, $J_k$ governs a binary prediction challenge: after $k$ is revealed, draw an independent challenge angle $A \sim \mathrm{Unif}([0, 2\pi))$ and sample $Y \in \{-1, +1\}$ with mean $\lambda\cos(2\pi k T - A)$ ($0 \le \lambda \le 1$); because $\mathbb{E}_A[\cos^2(2\pi k T - A)] = \frac{1}{2}|\mathbb{E}[X_k \mid M]|^2$ and cross-terms average to zero, the optimal Brier/squared-error improvement over the prior given $(M, k, A)$ is exactly $\lambda^2 J_k / 2$. If an independent shared random seed $R$ is permitted between encoder and decoder, all bounds hold conditional on $R$, charging $N = 2^B$ per seed without allowing $R$ to correlate with $T$.

**Proposition 3.1 (Single-Mode, Dense-Menu, and Dyadic-Chain Benchmarks; R82).**
1. *(Single known harmonic.)* *For any single frequency $k \in \mathbb{Z}_{>0}$ and $B = 1$ bit ($N = 2$), the maximum attainable utility is*
   $$J_{\mathrm{single}}^* = \frac{4}{\pi^2} \approx 0.405285,$$
   *attained deterministically by the semicircle bit $\mathbf{1}\{\mathrm{Re}(e^{2\pi i k T}) \ge 0\}$.*
2. *(Dense contiguous menu.)* *For any archive of at most $N_{\mathrm{act}} \le N$ active labels,*
   $$\sum_{k \ge 1} J_k \le \frac{N_{\mathrm{act}} - 1}{2} \le \frac{N - 1}{2},$$
   *with equality in the first inequality for deterministic cells. Requiring $J_k \ge \tau \cdot 4/\pi^2$ ($\tau \in (0, 1]$) on $K$ distinct frequencies forces $N \ge 1 + 8\tau K / \pi^2$. Conversely, for $S = d\{1, \dots, H\}$, $N = 2H$ equal sectors of $\{dT\}$ achieve $J_{\ell d} = \mathrm{sinc}^2(\pi\ell/(2H)) \ge 4/\pi^2$ for all $1 \le \ell \le H$ in $\lceil\log_2(2H)\rceil$ bits.*
3. *(Dyadic divisibility chain.)* *If $k_1 \mid k_2 \mid \dots \mid k_K$ with $k_{j+1}/k_j \in \mathbb{Z}_{\ge 2}$, reverse-martingale conditional Hoeffding yields*
   $$\sum_{j=1}^K J_{k_j} \le 2 I_{\mathrm{nats}}(T; M) \le 2 B \ln 2,$$
   *forcing $B \ge [2\tau/(\pi^2 \ln 2)]K$ bits to retain $J_{k_j} \ge \tau \cdot 4/\pi^2$ across all $K$ frequencies.*

*Proof.* For (1), let $M \in \{0, 1\}$ have marginal mass $p \in (0, 1)$ and $\mu = \mathbb{E}[X_k \mathbf{1}\{M=1\}]$. Since $\mathbb{E} X_k = 0$, $\mathbb{E}[X_k \mathbf{1}\{M=0\}] = -\mu$, so $J_k = |\mu|^2/p + |\mu|^2/(1-p) = |\mu|^2/[p(1-p)]$. By circular uniformity of $kT \bmod 1$, rotating along $\mu$ reduces maximizing $|\mu|$ among fractional sets of measure $p$ to selecting the upper $p$-quantile of $\cos(2\pi u)$, giving $|\mu| \le \int_{-p/2}^{p/2}\cos(2\pi u)\,du = \sin(\pi p)/\pi$. Since $\sin^2(\pi p) \le 4p(1-p)$ for $p \in [0, 1]$ (equality at $p = 1/2$), $J_k \le 4/\pi^2$.

For (2), let $f_m(t) = \Pr(M = m \mid T = t)$ and $p_m = \int_0^1 f_m(t)\,dt > 0$ for active labels $m$. By Fourier Parseval on $[0,1)$ applied to the real function $f_m$ with zeroth coefficient $p_m$ and $\int_0^1 f_m(t)^2\,dt \le \int_0^1 f_m(t)\,dt = p_m$,
$$2\sum_{k \ge 1} |\hat{f}_m(k)|^2 = \int_0^1 f_m(t)^2\,dt - p_m^2 \le p_m(1 - p_m).$$
Dividing by $p_m$ and summing over active labels gives $\sum_{k \ge 1} J_k = \sum_m \frac{1}{p_m}\sum_{k\ge 1}|\hat{f}_m(k)|^2 \le \frac{1}{2}\sum_m (1 - p_m) = (N_{\mathrm{act}} - 1)/2$. For $N = 2H$ equal sectors of $\{dT\}$ of width $1/(2H)$, the conditional expectation of $e^{2\pi i \ell dT}$ given sector $m$ has magnitude $|\frac{1}{1/(2H)}\int_{-1/(4H)}^{1/(4H)} e^{2\pi i \ell u}\,du| = \mathrm{sinc}(\pi\ell/(2H))$, whose square is $\ge \mathrm{sinc}^2(\pi/2) = 4/\pi^2$ for all $1 \le \ell \le H$.

For (3), let $U_j = \{k_j T\}$ and $q_j = k_{j+1}/k_j \in \mathbb{Z}_{\ge 2}$. Conditional on $U_{j+1}$, $U_j$ is uniform on the $q_j$ coset preimages $(U_{j+1} + r)/q_j$ ($r = 0, \dots, q_j - 1$), whose $q_j$-th roots of unity sum to zero; hence $\mathbb{E}[X_{k_j} \mid U_{j+1}, \dots, U_K] = 0$. Since $|\mathrm{Re}(c_j^* X_{k_j})| \le |c_j|$ has zero conditional mean, Hoeffding's lemma iteratively from $j = 1$ up to $j = K$ gives $\ln \mathbb{E} \exp(\mathrm{Re}\sum_{j=1}^K c_j^* X_{k_j}) \le \frac{1}{2}\sum_{j=1}^K |c_j|^2$. Applying the Donsker–Varadhan variational formula $\mathrm{KL}(P_{T\mid M=m} \parallel \mathrm{Unif}) \ge \mathbb{E}_{T\mid M=m}[\phi(T)] - \ln \mathbb{E}_{\mathrm{Unif}}[e^{\phi(T)}]$ with $\phi(T) = \mathrm{Re}\sum_{j=1}^K \mu_{m,j}^* X_{k_j}$ and $\mu_{m,j} = \mathbb{E}[X_{k_j}\mid M=m]$ gives $\mathrm{KL}(P_{T\mid M=m} \parallel \mathrm{Unif}) \ge \frac{1}{2}\sum_{j=1}^K |\mu_{m,j}|^2$. Averaging over $M$ yields the bound. $\square$

As audited in `unknown-harmonic-menu/audit.json`, all $65{,}534$ nonconstant binary partitions of a $16$-point cyclic grid confirm the discrete Parseval and dyadic entropy sum bounds ($\max = 0.5000000000000013$ and $0.5000000000000006$), and $5$ sector benchmarks ($H \in \{1, 2, 8, 32, 128\}$) verify minimum utility $4/\pi^2 = 0.40528473456935116$.

### 3.2 Separated Multi-Block Harmonic Law Without Divisibility

We now bridge the dense and sparse regimes by considering $K$ multiplicative blocks of length $H \ge 1$ with strictly increasing integer starts $1 \le d_1 < d_2 < \dots < d_K$:
$$S = \bigcup_{j=1}^K d_j \{1, 2, \dots, H\}.$$
Fixing relative fidelity $\tau \in (0, 1]$, we demand $J_k \ge c := \tau \cdot 4/\pi^2$ simultaneously for every $k \in S$.

**Theorem 3.2 (Separated Multi-Block Harmonic Archive Law).** *For every $\tau \in (0, 1]$, there exists an explicit threshold constant $C_\tau > 0$ depending solely on $\tau$ such that whenever $d_{j+1}/d_j \ge C_\tau H$ for all $j = 1, \dots, K-1$—**with no divisibility assumption between successive starts**—the minimum archive width $B^*$ satisfying $J_k \ge c = \tau \cdot 4/\pi^2$ for all $k \in S$ is*
$$B^* = \Theta_\tau\!\big(K\log_2(H + 1)\big).$$

*Proof (Upper Bound).* For each block $j \in \{1, \dots, K\}$, quantize the fractional phase $\{d_j T\} \in [0, 1)$ into $2H$ equal sectors $\lfloor 2H\{d_j T\}\rfloor \in \{0, \dots, 2H-1\}$ and concatenate the $K$ deterministic labels. This requires $K\lceil\log_2(2H)\rceil = O(K\log_2(H+1))$ bits and uses no shared random seed. By Proposition 3.1(2), conditioning on the $j$-th quantized coordinate alone achieves $\mathrm{sinc}^2(\pi\ell/(2H)) \ge 4/\pi^2 \ge c$ for every $1 \le \ell \le H$, and conditioning on the full archive $M$ can only increase or preserve $J_{\ell d_j}$ by Jensen's inequality. $\square$

#### Stage 1: Per-Block Finite Parseval Lower Bound

Fix a block index $j \in \{1, \dots, K\}$ and set
$$P := \left\lceil \frac{2\pi H}{\sqrt{c}} \right\rceil, \qquad C_j := \big\lfloor P\{d_j T\}\big\rfloor \in \{0, 1, \dots, P-1\}.$$
Because $d_j \in \mathbb{Z}_{>0}$ and $T \sim \mathrm{Unif}([0,1))$, $\{d_j T\} \sim \mathrm{Unif}([0,1))$ and $C_j$ is marginally uniform on $\{0, \dots, P-1\}$.

**Lemma 3.3 (Per-Block Sector Information via Finite Parseval).** *Any archive $M$ achieving $J_{\ell d_j} \ge c$ for all $\ell \in \{1, \dots, H\}$ satisfies (in nats)*
$$I(C_j; M) \ge \max\!\left(\frac{c}{8},\;\; \frac{c H}{4 P}\ln P - \ln 2\right) \ge \gamma_\tau \ln P,$$
*where $\gamma_\tau > 0$ is an explicit constant independent of $H$ and $K$, given by*
$$\gamma_\tau := \min\!\left(\frac{\alpha}{2},\; \frac{\alpha\beta}{2\ln 2}\right), \qquad \alpha := \frac{c}{4\big(2\pi/\sqrt{c} + 1\big)}, \qquad \beta := \frac{c}{8}.$$
*The exact same inequality holds for $I(C_j; M \mid R)$ when an independent shared seed $R$ is provided.*

*Proof.* For each $\ell \in \{1, \dots, H\}$, replace the true harmonic $X_{\ell d_j} = e^{2\pi i \ell d_j T}$ by its sector-center proxy
$$Y_{\ell, j} := \exp\!\left(\frac{2\pi i \ell (C_j + 1/2)}{P}\right).$$
Inside sector $C_j = x$, we have $d_j T \equiv \frac{x + 1/2}{P} + \Delta \pmod 1$ with $|\Delta| \le \frac{1}{2P}$. Hence the pointwise error is bounded by
$$|X_{\ell d_j} - Y_{\ell, j}| \le 2\pi \ell |\Delta| \le \frac{\pi \ell}{P} \le \frac{\pi H}{P} \le \frac{\sqrt{c}}{2}.$$
Because conditional expectation is an $L^2$ contraction,
$$\big\|\mathbb{E}[X_{\ell d_j} \mid M]\big\|_2 - \big\|\mathbb{E}[Y_{\ell, j} \mid M]\big\|_2 \le \big\|\mathbb{E}[X_{\ell d_j} - Y_{\ell, j} \mid M]\big\|_2 \le \|X_{\ell d_j} - Y_{\ell, j}\|_2 \le \frac{\sqrt{c}}{2}.$$
Since $\|\mathbb{E}[X_{\ell d_j} \mid M]\|_2 = \sqrt{J_{\ell d_j}} \ge \sqrt{c}$, it follows that $\mathbb{E}|\mathbb{E}[Y_{\ell, j} \mid M]|^2 \ge (\sqrt{c}/2)^2 = c/4$.

For each realization $M = m$, let $p_m(x) = \Pr(C_j = x \mid M = m)$ denote the posterior distribution on $\mathbb{Z}_P$, and let $\hat{p}_m(\ell) = \sum_{x=0}^{P-1} p_m(x) e^{2\pi i \ell x / P}$ denote its discrete Fourier transform. Because $Y_{\ell, j} = e^{\pi i \ell / P} e^{2\pi i \ell C_j / P}$, we have $|\mathbb{E}[Y_{\ell, j} \mid M = m]|^2 = |\hat{p}_m(\ell)|^2$. Moreover, $P = \lceil 2\pi H / \sqrt{c}\rceil > 6H > H$ (since $c \le 4/\pi^2 < 1$), so the $H$ frequencies $\ell \in \{1, \dots, H\}$ are distinct nonzero residues modulo $P$. By finite Parseval's identity on $\mathbb{Z}_P$,
$$\sum_{\ell=1}^H |\hat{p}_m(\ell)|^2 \le \sum_{\ell=0}^{P-1} |\hat{p}_m(\ell)|^2 = P \sum_{x=0}^{P-1} p_m(x)^2.$$
Averaging over $M$ gives the collision-probability lower bound
$$\mathbb{E}_m\!\left[\sum_{x=0}^{P-1} p_m(x)^2\right] \ge \frac{1}{P}\sum_{\ell=1}^H \mathbb{E}_m |\hat{p}_m(\ell)|^2 \ge \frac{c H}{4 P}.$$
To extract mutual information in nats, combine two bounds on $\mathrm{KL}(p_m \parallel \mathrm{Unif}_P)$:
1. *Large-$P$ max-atom data processing.* Let $m_{\max}(m) = \max_x p_m(x) \ge \sum_x p_m(x)^2$. Applying binary data processing to the event $\{C_j = x^*(m)\}$ gives
   $$\mathrm{KL}(p_m \parallel \mathrm{Unif}_P) \ge m_{\max}(m)\ln\!\big(m_{\max}(m) P\big) + \big(1 - m_{\max}(m)\big)\ln\!\frac{1 - m_{\max}(m)}{1 - 1/P} \ge m_{\max}(m)\ln P - h\big(m_{\max}(m)\big) \ge m_{\max}(m)\ln P - \ln 2,$$
   where $h(q) = -q\ln q - (1-q)\ln(1-q) \le \ln 2$ is binary entropy in nats and we dropped $-(1 - m_{\max}(m))\ln(1 - 1/P) \ge 0$. Averaging over $m$ yields $I(C_j; M) \ge \frac{cH}{4P}\ln P - \ln 2$.
2. *Small-$P$ Pinsker bound.* Take $\ell = 1$. Since $C_j \sim \mathrm{Unif}(\mathbb{Z}_P)$ marginally, $\mathbb{E}[Y_{1, j}] = 0$. With $|Y_{1, j}| = 1$,
   $$\big|\mathbb{E}[Y_{1, j} \mid M = m]\big| = \left|\sum_{x=0}^{P-1}\!\left(p_m(x) - \frac{1}{P}\right)Y_{1, j}(x)\right| \le \|p_m - \mathrm{Unif}_P\|_1 = 2\,\mathrm{TV}(p_m, \mathrm{Unif}_P) \le \sqrt{2\,\mathrm{KL}(p_m \parallel \mathrm{Unif}_P)}$$
   by Pinsker's inequality in nats. Squaring and averaging over $m$ gives $I(C_j; M) \ge \frac{1}{2}\mathbb{E}|\mathbb{E}[Y_{1, j} \mid M]|^2 \ge \frac{c}{8}$.

Finally, since $P < 2\pi H/\sqrt{c} + 1 \le (2\pi/\sqrt{c} + 1)H$, we have $\frac{cH}{4P} \ge \alpha$. When $\ln P \ge (2\ln 2)/\alpha$, $\alpha\ln P - \ln 2 \ge (\alpha/2)\ln P$; when $\ln P < (2\ln 2)/\alpha$ (noting $P \ge 7$ so $\ln P > 0$), $\beta = c/8 > \frac{\alpha\beta}{2\ln 2}\ln P$. Taking $\gamma_\tau = \min(\alpha/2, \alpha\beta/(2\ln 2))$ proves $I(C_j; M) \ge \gamma_\tau \ln P$. Conditioning on an independent shared seed $R$ leaves $C_j \mid R \sim \mathrm{Unif}_P$ and all steps verbatim intact. $\square$

#### Stage 2: Interval-Refinement Total-Correlation Tax and Completion of Proof

By subadditivity of conditional entropy and the data processing bound $B\ln 2 \ge H(M) \ge I(C_1, \dots, C_K; M)$,
$$\begin{aligned}
B\ln 2 &\ge I(C_1, \dots, C_K; M) = H(C_1, \dots, C_K) - H(C_1, \dots, C_K \mid M) \\
&= \sum_{j=1}^K \big[H(C_j) - H(C_j \mid M)\big] - \left(\sum_{j=1}^K H(C_j) - H(C_1, \dots, C_K)\right) + \left(\sum_{j=1}^K H(C_j \mid M) - H(C_1, \dots, C_K \mid M)\right) \\
&\ge \sum_{j=1}^K I(C_j; M) - \mathrm{TC}(C_1, \dots, C_K),
\end{aligned}$$
where $\mathrm{TC}(C_1, \dots, C_K) := \sum_{j=1}^K H(C_j) - H(C_1, \dots, C_K) = \sum_{j=1}^K [H(C_j) - H(C_j \mid C_1, \dots, C_{j-1})]$ is the total correlation of the sector vector (in nats). In the exactly nested base-$P$ case $d_{j+1} = P d_j$, the sectors are independent base-$P$ digits and $\mathrm{TC} = 0$. The essence of Theorem 3.2 is that $\mathrm{TC}$ remains small even without divisibility, governed by the number of boundary cuts on $[0, 1)$ rather than the exponential product $P^{j-1}$ of prior alphabets.

**Lemma 3.4 (Boundary-Count Refinement and Maximal-Coupling Entropy Bound).** *For arbitrary integer starts $1 \le d_1 < d_2 < \dots < d_K$ and sector counts $P_1, \dots, P_K \ge 2$ with $C_j = \lfloor P_j\{d_j T\}\rfloor$:*
1. *(Boundary-count TV bound.)* *For every $j \ge 1$, the average total variation distance between $P_{C_j \mid C_1, \dots, C_{j-1}}$ and $\mathrm{Unif}_{P_j}$ satisfies*
   $$\varepsilon_j := \mathbb{E}_{C_1,\dots,C_{j-1}}\!\big[\mathrm{TV}\big(P_{C_j \mid C_1,\dots,C_{j-1}},\; \mathrm{Unif}_{P_j}\big)\big] \le \min\!\left(1 - \frac{1}{P_j},\;\; \frac{1 + \sum_{i < j} P_i d_i}{d_j}\right), \qquad \varepsilon_1 = 0.$$
2. *(Maximal-coupling entropy inequality.)* *For any distribution $Q$ on $\{0, \dots, P_j - 1\}$ with $\mathrm{TV}(Q, \mathrm{Unif}_{P_j}) = \delta \le 1 - 1/P_j$,*
   $$H(\mathrm{Unif}_{P_j}) - H(Q) \le h(\delta) + \delta\ln(P_j - 1),$$
   *where $h(\delta) = -\delta\ln\delta - (1-\delta)\ln(1-\delta)$ is binary entropy in nats. Consequently,*
   $$\mathrm{TC}(C_1, \dots, C_K) \le \sum_{j=1}^K \big[h(\varepsilon_j) + \varepsilon_j\ln(P_j - 1)\big].$$

*Proof.* For (1), the case $j = 1$ has $\varepsilon_1 = 0$ since $C_1 \sim \mathrm{Unif}_{P_1}$. For $j \ge 2$, each map $t \mapsto \lfloor P_i\{d_i t\}\rfloor$ has discontinuities solely at integer multiples of $1/(P_i d_i)$ in $[0, 1)$. Across all $i < j$, there are at most $\sum_{i<j} P_i d_i$ interior jump points in $(0, 1)$ (plus $0$ and $1$), which partition $[0, 1)$ into $M_j \le 1 + \sum_{i<j} P_i d_i$ open intervals $I_1, \dots, I_{M_j}$ on each of which $(C_1, \dots, C_{j-1})$ is constant.

Fix any interval $I_r = (a_r, b_r)$ of length $\ell_r = b_r - a_r > 0$. Writing $d_j \ell_r = m_r + \theta_r$ with $m_r = \lfloor d_j \ell_r\rfloor \in \mathbb{Z}_{\ge 0}$ and $\theta_r \in [0, 1)$, as $t$ runs over $I_r$, $\{d_j t\}$ traverses $m_r$ complete cycles of $[0, 1)$—which contribute exact uniform mass $m_r/(d_j \ell_r)$ to each of the $P_j$ sectors—plus a single remainder arc of total conditional probability $\theta_r / (d_j \ell_r) \le 1/(d_j \ell_r)$. Placing all mass outside complete cycles on one side gives $\mathrm{TV}(P_{C_j \mid T \in I_r}, \mathrm{Unif}_{P_j}) \le \theta_r/(d_j \ell_r) \le 1/(d_j \ell_r)$. Because the $\sigma$-algebra generated by $(C_1, \dots, C_{j-1})$ is coarsened from the interval partition $\{I_r\}$, convexity of $Q \mapsto \mathrm{TV}(Q, \mathrm{Unif}_{P_j})$ implies
$$\varepsilon_j = \mathbb{E}\big[\mathrm{TV}(P_{C_j \mid C_1,\dots,C_{j-1}}, \mathrm{Unif}_{P_j})\big] \le \sum_{r=1}^{M_j} \ell_r\, \mathrm{TV}\big(P_{C_j \mid T \in I_r}, \mathrm{Unif}_{P_j}\big) \le \sum_{r=1}^{M_j} \ell_r \cdot \frac{1}{d_j \ell_r} = \frac{M_j}{d_j} \le \frac{1 + \sum_{i<j} P_i d_i}{d_j}.$$
Moreover, for any distribution $Q$ on $P_j$ points, $\mathrm{TV}(Q, \mathrm{Unif}_{P_j}) = \sum_{x: Q(x) < 1/P_j}(1/P_j - Q(x)) \le 1 - 1/P_j$.

For (2), let $(X, Y)$ be a maximal coupling of $X \sim Q$ and $Y \sim \mathrm{Unif}_{P_j}$, so that $\Pr(X \ne Y) = \mathrm{TV}(Q, \mathrm{Unif}_{P_j}) = \delta$. By the chain rule for discrete Shannon entropy,
$$H(Y) - H(X) = \big[H(X, Y) - H(X)\big] - \big[H(X, Y) - H(Y)\big] = H(Y \mid X) - H(X \mid Y) \le H(Y \mid X),$$
because $H(X \mid Y) \ge 0$. By Fano's inequality predicting $Y$ from $X$ with error $\Pr(X \ne Y) = \delta$, $H(Y \mid X) \le h(\delta) + \delta\ln(P_j - 1)$. Finally, the function $\psi(\delta) := h(\delta) + \delta\ln(P_j - 1)$ has derivative $\psi'(\delta) = \ln\frac{(1-\delta)(P_j-1)}{\delta} \ge 0$ for $\delta \le 1 - 1/P_j$ and second derivative $\psi''(\delta) = -\frac{1}{\delta(1-\delta)} < 0$, so $\psi$ is concave and nondecreasing on $[0, 1 - 1/P_j]$. Applying the bound conditionally on $(C_1, \dots, C_{j-1})$ and taking expectation via Jensen's inequality yields the $\mathrm{TC}$ bound. $\square$

*Proof (Completion of Theorem 3.2 and Unequal-$H_j$ Extension).* Set $P_j = P = \lceil 2\pi H/\sqrt{c}\rceil$ for all $j$. Suppose $d_{j+1}/d_j \ge R_0 \ge 2$ for every $j$. Then for $j \ge 2$, $\sum_{i < j} d_i \le d_{j-1}\sum_{m=0}^\infty 2^{-m} = 2 d_{j-1}$, and $1 \le d_{j-1} \le P d_{j-1}$, so Lemma 3.4 gives
$$\varepsilon_j \le \frac{1 + P\sum_{i<j} d_i}{d_j} \le \frac{3 P d_{j-1}}{d_j} \le \frac{3 P}{R_0}.$$
Choose $\varepsilon_* \in (0, 1/2]$ depending strictly on $\tau$ such that $\varepsilon_* \le \gamma_\tau/4$ and $h(\varepsilon_*) \le (\gamma_\tau/4)\ln 2$ (noting $P \ge 7$ implies $\ln P > \ln 2$ and $\ln(P-1) < \ln P$). Setting $R_0 = \max(2, \lceil 3P/\varepsilon_*\rceil)$ ensures $\varepsilon_j \le \varepsilon_* \le 1 - 1/P$, and by monotonicity of $\psi$,
$$\mathrm{TC}(C_1, \dots, C_K) \le K\big[h(\varepsilon_*) + \varepsilon_*\ln(P-1)\big] \le K\left[\frac{\gamma_\tau}{4}\ln P + \frac{\gamma_\tau}{4}\ln P\right] = \frac{\gamma_\tau}{2} K\ln P.$$
Since $P \le (2\pi/\sqrt{c}+1)H$ and $R_0 = \max(2, \lceil 3P/\varepsilon_*\rceil)$, there exists $C_\tau > 0$ depending only on $\tau$ such that $d_{j+1}/d_j \ge C_\tau H$ implies $d_{j+1}/d_j \ge R_0$. Substituting Lemma 3.3 and the $\mathrm{TC}$ bound into the decomposition gives
$$B\ln 2 \ge \gamma_\tau K\ln P - \frac{\gamma_\tau}{2} K\ln P = \frac{\gamma_\tau}{2} K\ln P = \Omega_\tau\!\big(K\log(H + 1)\big),$$
matching the deterministic $K\lceil\log_2(2H)\rceil$ upper bound up to a $\tau$-dependent factor.

*Unequal block lengths $H_j$.* When block $j$ has menu $d_j\{1, \dots, H_j\}$, the upper bound uses $\sum_{j=1}^K \lceil\log_2(2H_j)\rceil$ bits. For the converse, set $P_j = \lceil 2\pi H_j/\sqrt{c}\rceil$ per block; Lemma 3.3 applies blockwise giving $I(C_j; M) \ge \gamma_\tau \ln P_j$, while Lemma 3.4 gives $\varepsilon_j \le (1 + \sum_{i<j} P_i d_i)/d_j$ and entropy loss $h(\varepsilon_j) + \varepsilon_j\ln(P_j - 1)$. Whenever $d_j$ exceeds $C'_\tau (1 + \sum_{i<j} P_i d_i)$ for a $\tau$-dependent factor $C'_\tau$, $\mathrm{TC}$ absorbs at most half of $\sum_j \gamma_\tau \ln P_j$, yielding $B^* = \Theta_\tau(\sum_{j=1}^K \log_2(H_j + 1))$. Even without asymptotic separation, Lemma 3.4 provides an explicit finite computable lower certificate from the exact rational interval arrangement. $\square$

### 3.3 Prime-Power Counterexample and Exact Interval Audits

One might hope to predict archive memory from either the menu cardinality $\log_2|S|$ or the longest divisibility chain inside $S$ (motivated by Proposition 3.1(2)–(3)). The following corollary proves that both heuristics fail unboundedly.

**Corollary 3.5 (Prime-Power Counterexample to Cardinality and Chain-Length Heuristics).** *Fix $\tau \in (0, 1]$ and $H \ge 2$. Choose a prime $q > \max(H, C_\tau H)$ and set $d_j = q^{j-1}$ for $j = 1, \dots, K$. Then:*
1. *Every element of $S = \bigcup_{j=1}^K q^{j-1}\{1, \dots, H\}$ has a unique representation $\ell q^{j-1}$ with $1 \le \ell \le H$ and $1 \le j \le K$, so $|S| = KH$ and $\log_2 |S| = \log_2(KH)$.*
2. *Two elements $\ell q^{j-1}$ and $\ell' q^{j'-1}$ satisfy $\ell q^{j-1} \mid \ell' q^{j'-1}$ if and only if $j \le j'$ and $\ell \mid \ell'$. Hence the longest strictly increasing divisibility chain in $S$ has exact length*
   $$L_{\mathrm{chain}}(S) = K + \lfloor\log_2 H\rfloor.$$
3. *By Theorem 3.2, the true minimum archive width satisfies $B^* = \Theta_\tau(K\log_2(H+1))$. Setting $K = \lceil \log_2 H\rceil$, the heuristic $\max\{\log_2|S|, L_{\mathrm{chain}}(S)\}$ predicts $O(\log H)$ bits whereas true required memory grows as $\Omega_\tau((\log H)^2)$.*

*Proof.* Because $q > H$ is prime, $\gcd(\ell, q) = 1$ for every $\ell \in \{1, \dots, H\}$. Thus the $q$-adic valuation of $\ell q^{j-1}$ is $j - 1$, making the decomposition $(\ell, j)$ unique and $|S| = KH$. Moreover, $\ell q^{j-1} \mid \ell' q^{j'-1}$ iff $q^{j-1} \mid q^{j'-1}$ and $\ell \mid \ell'$ (again since $\gcd(\ell, q) = \gcd(\ell', q) = 1$), i.e. $j \le j'$ and $\ell \mid \ell'$.

Along any strictly increasing divisibility chain $\ell_1 q^{j_1-1} \mid \dots \mid \ell_m q^{j_m-1}$, both sequences $(j_r)$ and $(\ell_r)$ are nondecreasing, and each strict step increases at least one of $j_r$ or $\ell_r$. Since $j_r \in \{1, \dots, K\}$, $j_r$ can strictly increase at most $K - 1$ times; since each strict divisor increase satisfies $\ell_{r+1} \ge 2\ell_r$ and $\ell_m \le H$, $\ell_r$ can strictly increase at most $\lfloor\log_2 H\rfloor$ times. Therefore $m \le 1 + (K - 1) + \lfloor\log_2 H\rfloor = K + \lfloor\log_2 H\rfloor$. Equality is attained by taking $(2^0 q^0, 2^1 q^0, \dots, 2^{\lfloor\log_2 H\rfloor} q^0, 2^{\lfloor\log_2 H\rfloor} q^1, \dots, 2^{\lfloor\log_2 H\rfloor} q^{K-1})$. Since $d_{j+1}/d_j = q > C_\tau H$, Theorem 3.2 forces $B^* = \Theta_\tau(K\log_2(H+1))$. $\square$

| Starts $(d_1, d_2, d_3)$ | Sectors | Stage $j$ | Exact $\mathrm{TV}$ | Boundary bound | Cond. loss (nats) |
|---|---|---|---:|---:|---:|
| $(1, 8, 64)$ (divisible) | $(8, 8, 8)$ | $j=2$ ($512$ atoms) | $0$ | $9/8$ | $0.000000$ |
| $(1, 8, 64)$ (divisible) | $(8, 8, 8)$ | $j=3$ | $0$ | $73/64$ | $0.000000$ |
| $(1, 17, 127)$ (prime) | $(4, 5, 6)$ | $j=2$ ($120$ atoms) | $3/85$ | $5/17$ | $0.003368$ |
| $(1, 17, 127)$ (prime) | $(4, 5, 6)$ | $j=3$ ($\mathrm{TC}=0.004191$) | $1931/129540$ | $90/127$ | $0.000823$ |
| $(1, 31, 997)$ (prime) | $(8, 8, 8)$ | $j=2$ ($512$ atoms) | $7/248$ | $9/31$ | $0.003908$ |
| $(1, 31, 997)$ (prime) | $(8, 8, 8)$ | $j=3$ ($\mathrm{TC}=0.003921$) | $587/247256$ | $257/997$ | $0.000012$ |

*Audit notes (`harmonic-block-archive/audit.json`):* three additional prime-power chain enumerations $(q, K, H) \in \{(17, 5, 16), (11, 8, 10), (31, 7, 28)\}$ verify exact longest divisible chain lengths $9, 11, 11$ matching $K + \lfloor\log_2 H\rfloor$ against menu sizes $80, 80, 196$.

---

## 4. Projective Common Refinement and Calibrated Streaming Rate (`r92`–`r98`)

### 4.1 Zero-Loss Common Refinement and Witsenhausen's Graph Mechanism (R96)

We now shift from continuous circular phases to discrete finite geometric incidence models. Let $x \in \mathcal{X}$ be an early history produced from precommit data, and let $c \in \mathcal{C}$ be a later observable context whose support and conditional task law given $(x, c)$ are declared in advance. After observing $x$, an encoder stores a single irreversible midpoint label $z \in \{1, \dots, M\}$, after which raw access to $x$ is permanently forbidden. Upon receiving $c$ (and not future task realizations beyond $c$), a remapper maps $z$ to a terminal label $a = a_c(z)$ in the branch decoder catalog, incurring expected task loss $L(x, c, a)$. For each supported pair $(x, c)$, define the raw-optimal action set and excess loss
$$O_c(x) := \arg\min_{a} L(x, c, a), \qquad e(x, c, a) := L(x, c, a) - \min_{a'} L(x, c, a').$$
A *continuation type* $t = (a_c)_c$ specifies a legal terminal action for each context $c$, with *compatibility set*
$$S_t := \big\{x \in \mathcal{X} : a_c \in O_c(x) \text{ for every } c \text{ supported at } x\big\}.$$

**Proposition 4.1 (Common-Refinement Covering Equivalence and Structural Benchmarks; R96).**
1. *(Simultaneous covering equivalence.)* *A fixed portfolio of $M$ midpoint slots achieves zero excess loss on every supported pair $(x, c)$ if and only if each slot $z \in \{1, \dots, M\}$ can be assigned a legal continuation type $t_z$ such that $\bigcup_{z=1}^M S_{t_z} = \mathcal{X}$. Equivalently, for each fiber $U_z \subseteq \mathcal{X}$ and each context $c$, $\bigcap_{x \in U_z : (x,c)\text{ supp.}} O_c(x)$ must be nonempty and support a legal joint choice. Under a declared joint law $\pi(x, c)$ and fixed lawful portfolio $\{t_z\}$, the exact minimum expected excess loss is $\sum_x \min_z \sum_{c\text{ supp. at }x} \pi(x,c) e(x,c,a_c(t_z))$, which derandomizes without loss.*
2. *(Singleton-optima special cases.)* *When all contexts are universally supported and every $O_c(x)$ is a singleton, minimal zero-loss slots equal the number of distinct signature tuples $(O_c(x))_c$. When contexts have partial support and singleton optima, defining an edge $\{x, x'\}$ whenever $O_c(x) \ne O_c(x')$ on some jointly supported context $c$ reduces unconstrained covering to the chromatic number of the resulting conflict graph—Witsenhausen's classical zero-error side-information mechanism (1976), whose decision problem is $\mathrm{NP}$-hard by Karp (1972) even with binary decoders.*

### 4.2 Adaptation, Escrow, and Certification Boundaries (R92–R95)

Four surrounding finite models isolate why neither marginal calibration nor independently optimal component archives suffice for joint certification or delayed retargeting.

**Proposition 4.2 (Policy Certification and Joint Compositional Visibility; R92–R93).**
1. *(Adaptive vs. fixed bundle certification; R92.)* *Let a frozen archive policy serve $K$ tasks with baseline error $p = 1/4$, gap $\Delta \in (0, 1/8]$, independent reset-root eligibility probability $\rho \in (0, 1]$, and up to $b \in [1, K]$ distinct tasks scored per eligible root. Distinguishing the all-null ($p_i = p$) from single-fault alternatives ($p_i = p + \Delta$) with error $\le 1/10$ under hard root cap $N$ requires*
   $$N_{\mathrm{adapt}}^* = \Theta\!\left(\frac{K/b + \log(K+1)}{\rho \Delta^2}\right) \quad\text{vs.}\quad N_{\mathrm{fixed}}^* = \Theta\!\left(\frac{(K/b)\log(K+1)}{\rho \Delta^2}\right)$$
   *for any preselected or outcome-independent randomized calendar.*
2. *(Compositional Walsh parity visibility; R93.)* *On independently reset roots with signed base errors $X \in \{-1, +1\}^K$, let $G$ disjoint banks of $2d$ coordinates ($d \ge 2$) each harbor $\binom{2d}{d}$ candidate $d$-way parity alternatives $H_e$ of density $1 + \delta\chi_e(X)$ ($\chi_e(X) = \prod_{j\in e} X_j$, $\delta \in (0, 1/4]$). Any nonadaptive mask of $\le 2d$ coordinates per root reveals at most two banks of size $\ge d$, forcing $\Theta(Gd/\delta^2)$ roots even though every marginal on $< d$ same-root coordinates is strictly identical to the null.*

*Proof.* For (1), under fixed schedules with inclusion counts $n_i$ ($\sum_i n_i \le bN$) and diagonal moment factor $F = 1 + \rho\Delta^2/[p(1-p)]$, at most $K/4$ tasks satisfy $n_i > 4Nb/K$; replacing those terms in the uniform mixture by the null gives a truncated mixture within $\mathrm{TV} \le 1/4$ of the true mixture whose $\chi^2$-divergence conditional on the schedule is at most $(F^{4Nb/K} - 1)/K$, forcing $N = \Omega((K/b)\log(K+1)/(\rho\Delta^2))$ (with cross-moments equal to $1$ by independence across tasks given the eligibility flag). Conversely, adaptive sequential likelihood-ratio martingales per task (clearing at $S_i \le -\ln 20$, rejecting at $S_i \ge \ln(40K)$) have individual null completion times $T_i$ satisfying $\mathbb{E}\sum_i T_i = O(K/\Delta^2)$ and $\mathbb{E}\max_i T_i = O(\log(K+1)/\Delta^2)$; list-scheduling up to $b$ active tasks per eligible root needs $\le \sum_i T_i/b + \max_i T_i$ eligible rounds and $1/\rho$ root attempts per eligible round in expectation.

For (2), any mask $B$ of size $\le 2d$ intersects at most two banks in $\ge d$ coordinates. Simulating full vectors on those at most two banks and independent uniforms on all remaining $< d$-coordinate views exactly reproduces the transcript law of every single-interaction alternative (since integrating out any missing coordinate of $\chi_e$ yields mean zero). Summing the stopped-mixture $\chi^2$ bound $((1+\delta^2)^t - 1)/m_g$ over bank mixtures of size $m_g = \binom{2d}{d} = 2^{\Theta(d)}$ forces $\Omega(Gd/\delta^2)$ roots, matched by a $c=1$ multi-stage bank filter requiring $O(\delta^{-2}[\log(m_g+1)+s])$ roots in round $s$. $\square$

**Proposition 4.3 (Partial Escrow and Retargeted Archive Incompatibility; R94–R95).**
1. *(Two-cut partial escrow; R94.)* *Let $X_0, X_1 \sim \mathrm{Unif}(\{0, \dots, Q-1\})$ ($Q = 2^n$) be independent uniform words and $\theta \in \{0, 1\}$ an independent mode with minority prior $q \in [0, 1/2]$. Between an initial $C$-bit escrow cut and a final $B$-bit seal ($n \le B \le C \le 2n$), at most $A$ independent probes each reveal $\theta$ with probability $\eta$ (and blank otherwise), so $h = 1 - (1-\eta)^A$. Setting $g_D := 1 - 2^D/Q^2$, the exact minimax prior-average word error is*
   $$R^*(C, B, A) = q\big[(1 - h)g_B + h\, g_C\big].$$
   *With full escrow $C = 2n$ and noisy binary probes flipped with probability $1/4$ at $q = 1/5$, one probe leaves Bayes error unchanged at $1/5$, whereas two probes break the $4:1$ prior odds and drop error to $11/80$.*
2. *(Six demanded atoms on four labels; R95.)* *Let $X \in \{0,1\}^3$ be uniform, $W \subset \{1,2,3\}$ an independent uniform $2$-coordinate cue, and $(C=2, B=1)$ a two-stage archive that with probability $\alpha$ retains $C=2$ bits to answer a random coordinate of $W$ (accuracy $P_C$) and otherwise shrinks to $B=1$ bit (using only the $C$-label and $W$) to answer a uniform coordinate of $\{1,2,3\}$ (accuracy $P_B$). Then*
   $$P_B \le \min\!\left(\frac{3}{4},\;\; \frac{2}{3} + \frac{2}{3}(1 - P_C)\right),$$
   *with nondominated endpoints $(1, 2/3)$ and $(7/8, 3/4)$ intersecting at $\alpha = 2/5$.*

*Proof.* For (1), a $D$-bit deterministic decoder specifies at most $2^D$ edges $(a,b) \in \{0, \dots, Q-1\}^2$ (matching both modes) while every nonedge incurs error at least $q$, giving static risk $q g_D$, achieved by the nested translation code $\{b - a \bmod Q \in \{0, \dots, 2^D/Q - 1\}\}$ preserving the MAP endpoint on nonedges. In the two-cut game, conditional on all probes returning blank, only the $B$-bit seal remains (risk $\ge q g_B$); conditional on revelation, the first $C$-bit cut never observed $\theta$ and therefore induces $2^C$ candidate pairs (risk $\ge q g_C$), attained by trimming the $C$-edge to the revealed $\theta$-endpoint inside the nested $B$-dictionary.

For (2), fix $W$ and XOR-canonicalize the antipodal $B$-codewords to $000$ and $111$ (any non-antipodal pair differs in $\le 2$ coordinates and achieves $P_B \le 2/3$ even with raw access). Let $z \in \{0,1\}^2$ be the bits of $X$ on $W$ and $u \in \{0,1\}$ the raw majority of $X$. Across the $8$ equally likely inputs $X$, the demanded pair $(z, u)$ takes six distinct values: $(00,0)$, $(01,0)$, $(01,1)$, $(10,0)$, $(10,1)$, and $(11,1)$. Because each of the $4$ labels of $C$ supplies one $2$-bit prediction on $W$ and one remapped $B$-endpoint, at most $4$ of the $6$ demanded atoms can be represented simultaneously without error. Letting $E$ count wrong bits on $W$ and $L$ the weighted wrong majority choices across the $8$ inputs gives $E + L \ge 2$, while $P_C = 1 - E/16$ and $P_B = 3/4 - L/24$, yielding $P_B \le 2/3 + \frac{2}{3}(1 - P_C)$. Both endpoints are attained using the even-parity $4$-word code for $C$ and $\{000, 111\}$ for $B$ (modifying or preserving the first $W$-bit according to raw majority). $\square$

### 4.3 Exact $\mathrm{PG}(r,q)$ Incidence Separation and $b$-Bit Hint Reduction (R96)

When optimal action sets $O_c(x)$ are non-singleton, pairwise (and even bounded-order) local compatibility tests can pass universally while global common refinement still incurs exponential label growth.

Let $q$ be a prime power, $r \ge 1$, and $1 \le s \le r$. In the finite projective space $\mathrm{PG}(r, q)$ over $\mathbb{F}_q$, the number of points in any projective $j$-subspace is
$$v_j := 1 + q + q^2 + \dots + q^j = \frac{q^{j+1} - 1}{q - 1} \qquad (j \ge 0).$$
A history $x = (H_1, \dots, H_s)$ is an arbitrary ordered $s$-tuple of linear hyperplanes in $\mathrm{PG}(r, q)$. After sealing, a single universally supported branch $j \in \{1, \dots, s\}$ is requested, and the installed decoder must return a projective point $y \in \mathrm{PG}(r, q)$ lying in $H_j$, without observing the original hyperplane $H_j$.

**Theorem 4.4 (Projective Common-Refinement Law and $b$-Bit Early Hint; R96).** *In the $\mathrm{PG}(r, q)$ incidence task with $1 \le s \le r$ branches:*
1. *(Failure of all $r$-way local tests.)* *Every collection of at most $r$ histories $H^{(1)}, \dots, H^{(r)}$ with $H^{(m)} = (H_1^{(m)}, \dots, H_s^{(m)})$ admits a common feasible output tuple $(y_1, \dots, y_s)$ satisfying $y_j \in \bigcap_{m=1}^r H_j^{(m)}$ for every $j = 1, \dots, s$.*
2. *(Exact zero-loss label count.)* *Allowing arbitrary nonlinear encoders and per-branch decoders, the minimum midpoint archive alphabet $T_s$ achieving zero excess loss across all $(v_r)^s$ histories is exactly*
   $$T_s = v_s = 1 + q + \dots + q^s,$$
   *compared with $q + 1 = v_1$ labels when the branch $j$ is known before the cut, and $(q+1)^s$ labels from naive independent branch concatenation.*
3. *(Separately charged early branch hint.)* *If a noiseless $b$-bit hint of the true branch $j$ arrives before the cut, partitioning the $s$ branches as evenly as possible yields exact archive alphabet $v_{\lceil s/2^b\rceil}$. Conversely, any full-support hint leaves $T_s = v_s$ strictly unchanged, and any hint arriving after the cut cannot alter $v_s$.*

*Proof.*
*Part 1 ($r$-wise local feasibility).* Each hyperplane $H_j^{(m)} \subset \mathrm{PG}(r, q)$ is the kernel of one nonzero linear form in $\mathbb{F}_q^{r+1}$. For each coordinate $j \in \{1, \dots, s\}$, the system of at most $r$ homogeneous linear equations defining $H_j^{(1)} \cap \dots \cap H_j^{(r)}$ in $(r+1)$-dimensional space $\mathbb{F}_q^{r+1}$ has solution subspace of dimension at least $(r+1) - r = 1$, hence contains at least one projective point $y_j$.

*Part 2 (Achievability).* Fix one projective $s$-subspace $\Pi \cong \mathrm{PG}(s, q) \subseteq \mathrm{PG}(r, q)$, whose underlying vector subspace $W \subseteq \mathbb{F}_q^{r+1}$ has dimension $s + 1$. Given any history $(H_1, \dots, H_s)$, restricting the $s$ linear forms defining $H_1, \dots, H_s$ to $W$ yields $s$ homogeneous linear equations in $s + 1$ variables, which by rank-nullity always possess a nonzero vector $w \in W \cap \bigcap_{j=1}^s H_j$. Store the projective point $[w] \in \Pi$ using one of the $v_s$ labels of $\Pi$, and return $[w]$ for whichever branch $j$ arrives. (When $j$ is known before the cut, fixing a projective line $\mathrm{PG}(1, q)$ gives $q + 1$ labels by the same argument with $s = 1$.)

*Part 2 (Matching incidence double-counting converse).* Let $T_s$ be the least number of output tuples $(y_1, \dots, y_s) \in \mathrm{PG}(r,q)^s$ needed to hit every Cartesian product $H_1 \times \dots \times H_s$ of $s$ hyperplanes, where a tuple hits $(H_1, \dots, H_s)$ iff $y_j \in H_j$ for all $j = 1, \dots, s$. Proceed by induction on $s \ge 0$, with $T_0 = 1$.

For $s \ge 1$ and any fixed first hyperplane $H_1 \subset \mathrm{PG}(r, q)$, consider the subset $\mathcal{U}(H_1)$ of chosen tuples $(y_1, \dots, y_s)$ satisfying $y_1 \in H_1$. Projecting every tuple in $\mathcal{U}(H_1)$ onto its trailing $s - 1$ coordinates $(y_2, \dots, y_s)$ must hit every product $H_2 \times \dots \times H_s$ of the remaining $s - 1$ hyperplanes; hence $|\mathcal{U}(H_1)| \ge T_{s-1}$ for every hyperplane $H_1$. Summing over all $v_r$ hyperplanes $H_1$ in $\mathrm{PG}(r, q)$ counts incidences $(H_1, y)$ where $y = (y_1, \dots, y_s)$ is one of the $T_s$ tuples and $y_1 \in H_1$:
$$\sum_{H_1} |\mathcal{U}(H_1)| \ge v_r T_{s-1}.$$
By projective duality in $\mathrm{PG}(r, q)$, every single point $y_1$ lies on exactly $v_{r-1}$ hyperplanes (the nonzero linear forms annihilating the 1-dimensional span of $y_1$ form an $r$-dimensional subspace of $(\mathbb{F}_q^{r+1})^*$). Therefore each of the $T_s$ tuples contributes exactly $v_{r-1}$ to the sum, giving
$$T_s \ge \left\lceil \frac{v_r\, T_{s-1}}{v_{r-1}} \right\rceil.$$
Assuming $T_{s-1} \ge v_{s-1}$ by induction and substituting $v_r = q v_{r-1} + 1$ gives
$$\frac{v_r\, T_{s-1}}{v_{r-1}} \ge \frac{(q v_{r-1} + 1) v_{s-1}}{v_{r-1}} = q v_{s-1} + \frac{v_{s-1}}{v_{r-1}}.$$
Because $1 \le s \le r$, we have $0 < v_{s-1} \le v_{r-1}$, so $0 < v_{s-1}/v_{r-1} \le 1$. Taking the ceiling strictly lifts $q v_{s-1} + v_{s-1}/v_{r-1}$ to $q v_{s-1} + 1 = v_s$, completing the induction.

*Part 3 (Early branch hints).* A deterministic $b$-bit hint of the true branch partitions $\{1, \dots, s\}$ into $2^b$ subsets of sizes at most $k_{\max} = \lceil s/2^b\rceil$. On each hint cell of size $k$, all $k$-tuples of hyperplanes remain jointly supported, so the same converse forces at least $v_k$ labels; preinstalling one shared projective $k_{\max}$-subspace allows all hint cells to reuse the same $v_{k_{\max}}$-label alphabet without passing the hint to the decoder. If a hint retains full support across all $s$ branches, $k = s$ and $v_s$ labels remain necessary. $\square$

Verified in `r96_causal_common_refinement/audit.json` across $\mathrm{PG}(2,2)$ ($7$ labels, $49$ histories), $\mathrm{PG}(3,2)$ ($15$, $3{,}375$), $\mathrm{PG}(3,3)$ ($13$, $1{,}600$), $\mathrm{PG}(4,2)$ ($15$, $29{,}791$), and unrestricted Fano transversal optimum $7$ ($6$ infeasible).

### 4.4 Calibrated Full-Support Hints and Weighted Bernoulli Covers (R97)

Theorem 4.4 shows that a full-support hint cannot shrink the worst-case zero-loss archive width $v_s$. Under positive error tolerance and Bayesian branch prevalence, however, a calibrated full-support hint strictly lowers the required archive rate per branch.

Fix $\mathrm{PG}(r, q)$ with $s \le r$ branches. Raw hyperplanes $H_1, \dots, H_s$ are independent and uniform over all $v_r$ hyperplanes, and the true requested branch $\Theta \in \{1, \dots, s\}$ is chosen independently of $(H_1, \dots, H_s)$. Before sealing, a branch-only calibrated channel emits an early hint $h$ with posterior weights $p_j(h) = \Pr(\Theta = j \mid h)$ satisfying $\sum_{j=1}^s p_j(h) = 1$. The encoder sees $(H_1, \dots, H_s, h)$ and stores one index from an installed dictionary of $M$ point tuples in $\mathrm{PG}(r, q)^s$ (fixed across hints, with no per-record shared seed); the decoder observes only the archive index and the true branch $\Theta$. Let $a := v_{r-1}/v_r$ be the incidence probability between a fixed point and a uniform hyperplane, and for any target posterior accuracy $u \in [0, 1]$ define the weighted Bernoulli tail
$$T_h(u) := \Pr\!\left[\sum_{j=1}^s p_j(h)\, Z_j \ge u\right], \qquad Z_1, \dots, Z_s \stackrel{\text{iid}}{\sim} \mathrm{Bern}(a).$$

**Theorem 4.5 (Finite Weighted Bernoulli-Cover Bounds and Sharp Noisy-Hint Rate; R97).**
1. *(Finite converse and universal dictionary existence.)* *For every deterministic dictionary of $M$ tuples and any hint $h$, the probability over uniform $(H_1, \dots, H_s)$ that at least one label achieves conditional posterior accuracy $\ge u$ is at most $\min(1, M\, T_h(u))$. Conversely, drawing $M$ tuples i.i.d. uniformly from $\mathrm{PG}(r, q)^s$ achieves conditional accuracy $\ge u$ on any fixed $(H, h)$ with probability $1 - (1 - T_h(u))^M$. Consequently, whenever $T_{\min}(u) := \min_h T_h(u) > 0$ and $M\, T_{\min}(u) \ge \ln(v_r^s \cdot \#\mathrm{hints} / \zeta)$, there exists a single fixed dictionary guaranteeing conditional accuracy $\ge u$ simultaneously for every $(H, h)$ with failure probability $< \zeta$.*
2. *(Asymptotic leading rate under symmetric calibrated hints.)* *Let $q$ be fixed, $s \to \infty$ with $r \ge s$, $\Theta \sim \mathrm{Unif}(\{1, \dots, s\})$, and $h = \Theta$ with probability $\gamma \in (0, 1)$ while $h$ is uniform over the remaining $s - 1$ branches with probability $1 - \gamma$ (conditionally independent of $H$). Put $a_0 = 1/q$. The exact optimal leading archive rate $\limsup \frac{1}{s}\log_2 M$ to guarantee $\liminf \Pr(\text{hit}) \ge u$ (both averaged over i.i.d. $H$ and universally over adversarial fixed $H$ under calibrated $\Theta \mid h$) is*
   $$R^*(u) = \begin{cases} 0 & \text{if } u \le \gamma + (1-\gamma)a_0, \\ D_2\!\left(\dfrac{u - \gamma}{1 - \gamma} \,\middle\|\, a_0\right) & \text{if } \gamma + (1-\gamma)a_0 < u < 1, \\ \log_2 q & \text{if } u = 1, \end{cases}$$
   *where $D_2(p \| a_0) = p\log_2\frac{p}{a_0} + (1-p)\log_2\frac{1-p}{1-a_0}$ is binary relative entropy in bits.*

*Proof.*
*Part 1.* Fix a single dictionary label $(y_1, \dots, y_s)$ and hint $h$. When $H_1, \dots, H_s$ are i.i.d. uniform, the incidence indicators $Z_j = \mathbf{1}\{y_j \in H_j\}$ are i.i.d. $\mathrm{Bern}(a)$, so the label attains posterior score $\sum_j p_j(h) Z_j \ge u$ with probability $T_h(u)$; a union bound over the $M$ labels gives $\le \min(1, M\, T_h(u))$ without requiring independence across labels. Dually, fix $H = (H_1, \dots, H_s)$ and draw $M$ label tuples independently and uniformly from $\mathrm{PG}(r, q)^s$. By projective point-hyperplane duality, each coordinate $y_j$ hits $H_j$ independently with probability $v_{r-1}/v_r = a$, and the $M$ tuples are independent, so the probability that none reaches score $\ge u$ is $(1 - T_h(u))^M \le \exp(-M\, T_h(u))$. Taking a union bound over all $v_r^s$ hyperplane tuples and all hint values gives failure probability $\le v_r^s \cdot \#\mathrm{hints} \cdot \exp(-M\, T_{\min}(u)) \le \zeta$.

*Part 2.* In the symmetric hint channel, $p_h(h) = \gamma$ and $p_j(h) = (1-\gamma)/(s-1)$ for all $j \ne h$. Conditioning on $Z_h \in \{0, 1\}$ yields
$$T_h(u) = a\,\Pr\!\left[\frac{\mathrm{Bin}(s-1, a)}{s-1} \ge \frac{u - \gamma}{1 - \gamma}\right] + (1 - a)\,\Pr\!\left[\frac{\mathrm{Bin}(s-1, a)}{s-1} \ge \frac{u}{1 - \gamma}\right].$$
Since $(u - \gamma)/(1 - \gamma) < u/(1 - \gamma)$, the first tail probability dominates:
$$a\,\Pr\!\left[\frac{\mathrm{Bin}(s-1, a)}{s-1} \ge t\right] \le T_h(u) \le \Pr\!\left[\frac{\mathrm{Bin}(s-1, a)}{s-1} \ge t\right], \qquad t := \frac{u - \gamma}{1 - \gamma}.$$
For $t \le a_0$, $T_h(u) = \Omega(1)$ as $s \to \infty$ ($a = (q^r-1)/(q^{r+1}-1) \to 1/q = a_0$ since $r \ge s \to \infty$), so subexponential dictionary growth $M = \mathrm{poly}(s)$ already achieves universal exceedance (rate $0$), whereas at $u \le \gamma + (1-\gamma)a$ in the average case, even a deterministic projective line ($q+1$ diagonal labels) achieves $\gamma + (1-\gamma)a$ by intersecting $H_h$ with that line.

For $t \in (a_0, 1)$, let $k = \lceil (s-1)t\rceil$. Comparing the binomial mass $\binom{s-1}{j} a^j (1-a)^{s-1-j}$ to the maximal mass of $\mathrm{Bin}(s-1, j/(s-1))$ gives
$$\frac{1}{s}\, 2^{-(s-1)D_2(k/(s-1) \| a)} \le \Pr\!\left[\mathrm{Bin}(s-1, a) \ge k\right] \le s\, 2^{-(s-1)D_2(k/(s-1) \| a)},$$
so $-\frac{1}{s}\log_2 T_h(u) \to D_2(t \| a_0)$. By the converse bound $\min(1, M T_h(u'))$ applied for any $u' < u$, if $\limsup \frac{1}{s}\log_2 M < D_2(t \| a_0)$, the probability of achieving accuracy $\ge u'$ tends to $0$, forcing $\limsup$ expected accuracy $< u$. For universal achievability without blowing up $v_r^s$ when $r \gg s$, restrict all hyperplanes $H_1, \dots, H_s$ to a single fixed projective $s$-subspace $\Pi \cong \mathrm{PG}(s, q)$: if $H_j \supseteq \Pi$, conservatively replace $H_j \cap \Pi$ by any deterministic hyperplane inside $\Pi$ (any point hitting the surrogate automatically hits $H_j$). The union bound now runs over $v_s^s \cdot s$ instances, so $\ln(v_s^s \cdot s/\zeta) = O(s^2 \ln q)$ is polynomial in $s$, whereas for any archive rate strictly exceeding $D_2(t \| a_0)$ the product $M T_{\min}(u)$ grows exponentially as $2^{\Omega(s)}$ and easily exceeds $\ln(v_s^s \cdot s/\zeta)$, establishing universal dictionary existence. At $u = 1$, Theorem 4.4 forces $v_s$ labels and rate $\log_2 q$. $\square$

Verified in `r97_noisy_geometric_retargeting/audit.json`: exhaustive enumeration over $\mathrm{PG}(2,2)$ ($7$ points, $49$ hyperplane pairs, $2{,}401$ ordered two-word books) at posterior weights $(3/4, 1/4)$ confirms exact single-label score counts $\{0:16, 1/4:12, 3/4:12, 1:9\}$, exact two-label ensemble exceedance matching $1 - (1 - T_h(u))^2$ ($2145/2401$ at $u=1/4$, $33/49$ at $u=3/4$, $801/2401$ at $u=1$), best two-label mean $33/49$, and binomial exponents $0.269332, 0.238442, 0.218496, 0.206132$ for $n \in \{24, 48, 96, 192\}$.

### 4.5 Deterministic Small-Block Streaming Codec and Timing Separation (R98)

Theorem 4.5 establishes existence via random dictionaries. R98 replaces random sampling by an explicit deterministic offline compiler and a streaming encoder with logarithmic volatile workspace.

**Theorem 4.6 (Constructive Streaming Codec and Irreversible Timing Separation; R98).** *In the R97 projective setting with fixed $q$, $s$ arriving branch records in $\mathrm{PG}(r, q)$ ($r \ge s$), calibrated early hint $h$ arriving before streaming begins, and any matching fraction $t \in [1/q, 1]$:*
1. *(Polynomial offline greedy compiler.)* *Set $d = \max(1, \lceil \log_q \log_2(s+2)\rceil)$ and block size $b \asymp c\log_q(s+2)/(d+1)$ ($db = O(\log s)$). On the fixed embedded subspace $\mathrm{PG}(d, q)$ ($v_d = 1 + \dots + q^d$, $a_d = v_{d-1}/v_d$), the catalog of $b$-tuples has size $U = v_d^b = \mathrm{poly}(s)$, and greedy set cover produces an ordinary block book of size $L \le \lceil (1 + \ln U)/T\rceil$ where $T = \Pr[\mathrm{Bin}(b, a_d) \ge \lceil tb\rceil]$, satisfying*
   $$\log_2 L \le b\, D_2(t \,\|\, 1/q) + O\!\big(\log(b+1) + \log\log(s+2)\big)$$
   *in deterministic time $O(L U^2 b(d+1))$ field operations.*
2. *(Streaming encoder/decoder and separated resource ledger.)* *Writing a $\lceil\log_2 s\rceil$-bit hint-position header, storing an exact matching local point on $H_h$ for the hinted block, and indexing the greedy book on every other block achieves worst-case posterior accuracy $\ge \gamma + (1-\gamma)t - O(b/s)$ for every $(H, h)$ using total archive bits $\le s D_2(t \| 1/q) + O((s/b)\log\log(s+2) + \log s)$, volatile scratch $O(b(d+1)\log_2 q + \log s) = O(\log s)$ bits, installed catalog $O(L b(d+1)\log q)$ bits ($L = s^{o(1)}$), $s(d+1)$ informative coefficient reads (or $s(r+1)$ if sequential transport cannot skip coefficients), and $O(s L(d+1))$ online field operations.*
3. *(Irreversible timing separation.)* *If instead $h$ is delivered only **after** all raw records are erased behind an accessible state $Z$, then for i.i.d. uniform $H$ and limiting accuracy $u > 1/q$, $\liminf \frac{1}{s}H(Z) \ge D_2(u \| 1/q)$, strictly exceeding the early-hint rate $D_2((u-\gamma)/(1-\gamma) \| 1/q)$ for every $\gamma \in (0, 1)$ and $u \in (\gamma + (1-\gamma)/q, 1)$. At the baseline $u = \gamma + (1-\gamma)/q$, early hints require only sublinear archive bits and $O(\log s)$ mutable scratch, whereas delayed hints require linear accessible state.*

*Proof.* For (1), projecting each normal onto its first $d+1$ coordinates (substituting a deterministic nonzero normal if all $d+1$ coordinates vanish, which is conservative since a zero projection contains all points of $\mathrm{PG}(d, q)$) gives normalized local hyperplanes in $\mathrm{PG}(d, q)$. Each $b$-tuple history is covered by exactly the fraction $T = \Pr[\mathrm{Bin}(b, a_d) \ge \lceil tb\rceil]$ of candidate $b$-tuples in the catalog of size $U = v_d^b$. By averaging over remaining uncovered histories, at every step at least one entry covers a $T$-fraction of remaining histories, so $(1 - T)^L U < 1$ after $L \le \lceil (1 + \ln U)/T\rceil$ steps. Because $a_d - 1/q = O(q^{-d}) = O(1/\log s)$ and $b = O(\log s)$, changing $a_d$ to $1/q$ changes $b D_2(\lceil tb\rceil/b \| a_d)$ by $O(1)$, yielding the book-size bound.

For (2), streaming one block of $b$ records at a time retains only $b(d+1)\log_2 q$ coordinate bits plus $O(\log s)$ counters/header buffers before flushing the chosen index to the write-only final archive. In the block containing $h$ (including an incomplete tail if $h$ falls there), linear elimination finds one local point on $H_h$ (guaranteed accuracy $1$ on $\Theta = h$); every full non-hinted block guarantees $\ge \lceil tb\rceil$ hits out of $b$ (losing at most $O(b)$ positions on an unhinted incomplete tail). Strict unit accuracy ($u = 1$) is not claimed by this block codec because other coordinates in the hinted block are not guaranteed.

For (3), if $h$ arrives only after $Z$ is sealed from $H$ alone, then $(H, Z)$ is independent of $(\Theta, h)$, so conditional on $\Theta = j$, $h$ adds zero information about $H_j$ beyond $Z$. Replacing the readout for branch $j$ by a Bayes-optimal point $U_j(Z)$ yields a static no-hint dictionary indexed by $Z$, to which the uniform-task R97 converse applies directly, forcing $\liminf \frac{1}{s}H(Z) \ge D_2(u \| 1/q)$. $\square$

Verified in `r98_streaming_geometric_codec/audit.json`: the deterministic greedy compiler produces a size-$6$ book over the $27$-element catalog for $(d,q,b,k)=(1,2,3,2)$ (hit incidence $7$) and a size-$16$ book over the $16$-element catalog for $(1,3,2,2)$ (hit incidence $1$), and exhaustively passes all $24{,}576$ streamed histories and hint locations ($4^6 \times 6$) with peak block buffer $3$.

---

## 5. Delayed-Hint Rewrite Frontiers and Exhaustive $\mathrm{PG}(1,2)$ Audit (`r99`, `r100`)

### 5.1 Delayed Mode Knowledge with a Releasable Prefix Archive (R99)

Theorem 4.6(3) proves that if *all* raw data expire before the hint arrives, early-hint savings vanish. What if the hint $J$ arrives *mid-stream*, after fraction $\lambda \in (0, 1)$ of the input records has expired behind a releasable prefix archive of rate $P$, while the remaining fraction $1 - \lambda$ is still to arrive and the final archive is capped at rate $B$?

Formally, fix a prime power $q$ and let $s \to \infty$ with $r \ge s$, i.i.d. uniform raw hyperplanes $H_1, \dots, H_s \subset \mathrm{PG}(r, q)$, and independent uniform true branch $\Theta$. The calibrated hint $J$ satisfies $\Pr(J = \Theta \mid \Theta) = \gamma \in (0, 1)$ and $\Pr(J = j \mid \Theta) = (1 - \gamma)/(s - 1)$ for $j \ne \Theta$, conditionally independent of $H$. The stream is cut after $n = \lfloor \lambda s\rfloor$ records:
- *Prefix stage (before $J$):* Reading $H_1, \dots, H_n$, the encoder retains an accessible prefix state $Z$ of at most $sP + o(s)$ bits; no raw rewind or delayed prefix recovery is allowed.
- *Suffix stage and rewrite (after $J$):* Observing $J$ and the remaining suffix $H_{n+1}, \dots, H_s$, the encoder may perform arbitrary joint transcoding of $(Z, H_{n+1}, \dots, H_s)$—including **rewriting or freeing** provisional prefix bits—to emit a final archive $M$ of at most $sB + o(s)$ bits.
- *Final decoding:* Receiving $M$ and $\Theta$ (but not a free copy of $J$), the decoder outputs a point $Y_\Theta \in \mathrm{PG}(r, q)$ and succeeds iff $Y_\Theta \in H_\Theta$.

Put $a := 1/q$ and $I(t) := D_2(\mathrm{Bern}(t) \parallel \mathrm{Bern}(a))$ for $t \in [a, 1]$. Let $v$ denote priority accuracy on the hinted branch when $J$ falls in the prefix, and $x, y$ denote ordinary accuracy on the prefix and suffix respectively.

**Theorem 5.1 (Delayed-Hint Prefix/Rewrite Frontier; R99).** *Under arbitrary joint transcoding without raw rewind, the sharp limiting expected accuracy in the delayed-hint model is*
$$A_{\mathrm{rewrite}}^*(P, B, \lambda, \gamma, q) = \max_{\substack{a \le x \le v \le 1,\;\; a \le y \le 1 \\ \lambda I(v) \le P,\;\; \lambda I(x) + (1-\lambda)I(y) \le B}} \Big[\gamma(\lambda v + 1 - \lambda) + (1 - \gamma)\big(\lambda x + (1 - \lambda)y\big)\Big].$$
*Evaluated explicitly in one dimension: set $v = \min(1,\, I^{-1}(P/\lambda))$; if the unconstrained balanced final solution $x_0 = y_0 = \min(1, I^{-1}(B))$ satisfies $x_0 \le v$, then $(x, y) = (x_0, y_0)$ is optimal; otherwise cap $x = v$ and allocate the remaining final budget to $y = \min(1, I^{-1}((B - \lambda I(v))/(1 - \lambda)))$.*

### 5.2 Complete Converse Under Arbitrary Joint Transcoding

*Proof of Theorem 5.1 (Converse).* For any uniform hyperplane $H_j \subset \mathrm{PG}(r, q)$, any independent point hits with probability $a_r = v_{r-1}/v_r$. For any random output point $Y_j$ coupled to $H_j$, data processing applied to the binary indicator $\mathbf{1}\{Y_j \in H_j\}$ between the actual joint distribution and the product of its marginals (whose hit probability is $a_r$ regardless of the marginal law of $Y_j$) yields
$$I(H_j; Y_j) \ge D_2\big(\Pr(Y_j \in H_j) \parallel a_r\big).$$
Because $J$ is independent of $(H_1, \dots, H_s)$, the same inequality holds conditional on $J = h$.

*Prefix constraint $\lambda I(v) \le P$.* For each prefix index $j \in \{1, \dots, n\}$, let $U_j(Z)$ be a Bayes-optimal point maximizing $\Pr(y \in H_j \mid Z)$. Neither $J$, the suffix $(H_{n+1}, \dots, H_s)$, nor private fresh randomness supplies additional information about $H_j$ beyond $Z$ (since $H_1, \dots, H_s, J$ are mutually independent). Therefore, for any realized hint $J = h$ and any $j \le n$, the final decoder's success probability satisfies $\Pr(Y_j \in H_j \mid J = h) \le \Pr(U_j(Z) \in H_j) =: v_j$. Defining the truncated divergence $\tilde{I}_r(t) = D_2(\max(t, a_r) \parallel a_r)$ (convex and nondecreasing) and $v_s := \max(a_r, \frac{1}{n}\sum_{j=1}^n v_j)$, independence of $H_1, \dots, H_n$, data processing through $Z$, and Jensen's inequality yield
$$sP + o(s) \ge H(Z) \ge I(H_1, \dots, H_n; Z) \ge \sum_{j=1}^n I(H_j; U_j(Z)) \ge \sum_{j=1}^n \tilde{I}_r(v_j) \ge n \tilde{I}_r(v_s).$$
Dividing by $s$ and taking $s \to \infty$ (with $a_r \to a$) forces $\lambda I(v) \le P$ for the limiting hinted-prefix fidelity $v = \lim v_s$. Moreover, since $J$ is uniform on $\{1, \dots, s\}$ independently of $H$, the ordinary prefix average (over $j \le n, j \ne J$) omits each $j \le n$ equally often and hence is likewise bounded by $v_s$, enforcing $x \le v$ in the limit.

*Final archive constraint $\lambda I(x) + (1-\lambda)I(y) \le B$.* For the converse, grant the decoder free access to $J = h$. Conditional on $J = h$, the final archive $M$ has entropy at most $sB + o(s)$, and the remaining $s - 1$ hyperplanes $\{H_j : j \ne h\}$ remain mutually independent and uniform. Summing the single-coordinate divergence bound over $j \ne h$ and applying Jensen separately on the prefix ($j \le n, j \ne h$) and suffix ($j > n, j \ne h$), then averaging over uniform $h \in \{1, \dots, s\}$ (which weights the prefix and suffix sums by $n(1 - 1/s)/s \to \lambda$ and $(s - n)(1 - 1/s)/s \to 1 - \lambda$), gives
$$B + o(1) \ge \lambda(1 - 1/s)\tilde{I}_r(x_s) + (1 - \lambda)(1 - 1/s)\tilde{I}_r(y_s),$$
where $x_s, y_s$ are the expected ordinary accuracies on prefix and suffix (replacing below-baseline averages with $a_r$ is free on an i.i.d. source). Finally, when $J > n$ (probability $1 - \lambda$), priority suffix accuracy is trivially at most $1$, bounding the objective by $\gamma(\lambda v + 1 - \lambda) + (1 - \gamma)(\lambda x + (1 - \lambda)y)$. (If independent shared coins are permitted, conditioning on them and applying Jensen yields the same bounds.) $\square$

### 5.3 Equitz–Cover Successive-Refinement Achievability

Two independently optimal rate-distortion quantizers need not nest cleanly. To achieve $A_{\mathrm{rewrite}}^*$, we exploit the exact incidence symmetry of $\mathrm{PG}(d, q)$ to construct an explicit optimal Markov refinement chain and invoke Equitz–Cover successive refinement (1991).

**Lemma 5.2 (Markov Incidence Test Channel on $\mathrm{PG}(d, q)$).** *Fix a projective subspace $\mathrm{PG}(d, q)$ ($d \ge 1$) with $a_d = v_{d-1}/v_d$. For $t \in [a_d, 1]$, define the symmetric incidence test channel $K_t(\cdot \mid H)$ over points $y \in \mathrm{PG}(d, q)$ by*
$$K_t(y \mid H) := \begin{cases} \dfrac{t}{v_{d-1}} & \text{if } y \in H,\\[4pt] \dfrac{1 - t}{v_d - v_{d-1}} & \text{if } y \notin H. \end{cases}$$
*Then:*
1. *For uniform $H$, $Y \sim K_t(\cdot \mid H)$ has uniform marginal $\mathrm{Unif}(\mathrm{PG}(d, q))$, hits $H$ with probability $t$, and achieves exact mutual information $I(H; Y) = D_2(t \,\|\, a_d)$.*
2. *For any two targets $a_d \le x \le v \le 1$ ($v > a_d$), drawing $Y_{\mathrm{high}} \sim K_v(\cdot \mid H)$ and passing $Y_{\mathrm{high}}$ through the $q$-ary symmetric erasure-mixing channel*
   $$\Pr(Y_{\mathrm{low}} = y \mid Y_{\mathrm{high}} = z) = \beta\,\mathbf{1}\{y = z\} + \frac{1 - \beta}{v_d}, \qquad \beta := \frac{x - a_d}{v - a_d} \in [0, 1],$$
   *produces exact conditional law $Y_{\mathrm{low}} \mid H \sim K_x(\cdot \mid H)$. Thus $H \to Y_{\mathrm{high}} \to Y_{\mathrm{low}}$ is a genuine Markov refinement pair achieving the rate-distortion optimum at both levels simultaneously.*

*Proof.* For (1), summing $K_t(y \mid H)$ over all $v_d$ hyperplanes $H$ uses the fact that every point $y$ lies on $v_{d-1}$ hyperplanes and off $v_d - v_{d-1}$ hyperplanes:
$$\frac{1}{v_d}\sum_H K_t(y \mid H) = \frac{1}{v_d}\left(v_{d-1}\frac{t}{v_{d-1}} + (v_d - v_{d-1})\frac{1-t}{v_d - v_{d-1}}\right) = \frac{1}{v_d}.$$
The conditional hit probability is $v_{d-1}\cdot (t/v_{d-1}) = t$, and computing $I(H; Y) = \sum_{H, y} \frac{1}{v_d} K_t(y \mid H)\log_2(v_d K_t(y \mid H)) = t\log_2(t/a_d) + (1-t)\log_2((1-t)/(1-a_d)) = D_2(t \| a_d)$.

For (2), rowwise composition of $K_v$ with $\beta I + (1-\beta)\frac{1}{v_d}\mathbf{1}\mathbf{1}^T$ gives, for $y \in H$,
$$\beta K_v(y \mid H) + \frac{1-\beta}{v_d} = \frac{\beta v + (1-\beta) a_d}{v_{d-1}} = \frac{\frac{x - a_d}{v - a_d}v + \frac{v - x}{v - a_d}a_d}{v_{d-1}} = \frac{x}{v_{d-1}} = K_x(y \mid H),$$
and similarly $(1-x)/(v_d - v_{d-1})$ for $y \notin H$. $\square$

*Proof of Theorem 5.1 (Achievability).* Fix local dimension $d \ge 1$ and project all raw hyperplanes in $\mathrm{PG}(r, q)$ onto a fixed $\mathrm{PG}(d, q)$ (replacing any zero projection by a privately generated independent uniform local hyperplane in $\mathrm{PG}(d, q)$, which is conservative). By Lemma 5.2, the incidence distortion problem is successively refinable in the sense of Equitz–Cover (1991). Consequently, for any strict rate slack $\eta > 0$ and sufficiently large block length $b$, there exists a fixed two-stage nested block code over $\mathrm{PG}(d, q)^b$ with coarse index rate $\le D_2(x \| a_d) + \eta$ bits/record and refinement index rate $\le D_2(v \| a_d) - D_2(x \| a_d) + \eta$ bits/record, whose joint fine+coarse reproduction hits at rate $\ge v - \eta$ and coarse reproduction alone hits at rate $\ge x - \eta$.

Streaming the prefix ($n = \lfloor \lambda s\rfloor$ records) in blocks of length $b$ writes the coarse and refinement indices into the provisional prefix escrow, consuming total prefix rate $\lambda D_2(v \| a_d) + O(\eta) \le P$. When the delayed hint $J$ arrives at record $n$:
- *Case 1 ($J \le n$, hint in prefix):* Use the coarse and refinement indices of $J$'s block to decode the single high-fidelity point $y_J^*$ ($O(d\log q)$ bits) along with the explicit index $J$ ($\lceil\log_2 s\rceil$ bits), **erase** all refinement indices across the prefix, and retain only the coarse prefix indices (rate $\lambda D_2(x \| a_d) + O(\eta)$).
- *Case 2 ($J > n$, hint in suffix):* Erase all prefix refinement indices immediately (retaining coarse prefix indices), and as the suffix streams in, compute and store an exact matching local point $y_J^* \in H_J$ when record $J$ arrives (rate $1$ on $J$), while coding all other suffix positions at target fidelity $y$ using rate $(1 - \lambda)D_2(y \| a_d) + O(\eta)$.

In-place deletion compacts the coarse prefix before appending the suffix, keeping peak persistent payload at most $\max(sP, sB) + o(s)$. Because $J$ is uniform and independent of $H$, the decoded point $y_J^*$ hits with the average block fidelity $\ge v - \eta$ when $J \le n$ and $1$ when $J > n$, while all non-hinted coordinates attain $\ge x - \eta$ on the prefix and $\ge y - \eta$ on the suffix. Taking a slow diagonal sequence $d \to \infty$ (so $a_d \to a = 1/q$), $b \to \infty$, and $\eta \to 0$ achieves $A_{\mathrm{rewrite}}^*$. The one-dimensional optimum follows immediately by convexity and nonnegativity of $I'(t)$: increasing $v$ strictly helps $\gamma\lambda v$ and loosens $x \le v$, while for fixed $v$, $\lambda x + (1-\lambda)y$ under $\lambda I(x) + (1-\lambda)I(y) \le B$ equalizes slopes $I'(x) = I'(y)$ (i.e. $x = y$) until hitting the cap $x \le v$. $\square$

### 5.4 Strict Contrast with Append-Only and Exact $7/8$ vs. $11/16$ Derivation

Suppose instead that the storage interface is *append-only*: every bit preserved across the prefix cut at $\lambda s$ must remain permanently inside the final $sB$-bit archive, with no erasure or rewriting of provisional prefix state. Then ordinary prefix fidelity may take $x = v$ (since the high-rate prefix representation remains stored), but the final budget must pay the entire prefix rate $\lambda I(v)$ permanently:
$$A_{\mathrm{append}}^*(P, B, \lambda, \gamma, q) = \max_{\substack{a \le v \le 1,\;\; a \le y \le 1 \\ \lambda I(v) \le P,\;\; \lambda I(v) + (1-\lambda)I(y) \le B}} \Big[\gamma(\lambda v + 1 - \lambda) + (1 - \gamma)\big(\lambda v + (1 - \lambda)y\big)\Big].$$
Necessity follows because the retained prefix state consumes $\lambda I(v)$ of $B$, leaving at most $B - \lambda I(v)$ for the suffix conditional on the prefix state and $J$; sufficiency retains the high-fidelity prefix directly and appends a suffix code.

**Corollary 5.3 (Sharp Leading Separation at $q=2, \lambda=1/2, \gamma=3/4, P=1/2, B=0$).** *Set $q = 2$ ($a = 1/2$), $\lambda = 1/2$, $\gamma = 3/4$, $P = 1/2$, and final leading rate $B = 0$ (permitting $o(s)$ header/point bits). Then:*
1. *With prefix rewrite (Theorem 5.1):* $I(v) = 1 - h_2(v)$ allows $v = 1$ since $\lambda I(1) = \frac{1}{2}\cdot 1 = P$, while $B = 0$ forces $I(x) = I(y) = 0 \implies x = y = 1/2$. Hence
   $$A_{\mathrm{rewrite}}^* = \frac{3}{4}\left(\frac{1}{2}\cdot 1 + \frac{1}{2}\right) + \frac{1}{4}\left(\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2}\right) = \frac{3}{4} + \frac{1}{8} = \frac{7}{8} = 0.875.$$
2. *Append-only interface:* $B = 0$ forces $\lambda I(v) + (1-\lambda)I(y) = 0 \implies v = y = 1/2$. Hence
   $$A_{\mathrm{append}}^* = \frac{3}{4}\left(\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\right) + \frac{1}{4}\left(\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2}\right) = \frac{3}{4}\cdot\frac{3}{4} + \frac{1}{8} = \frac{9}{16} + \frac{2}{16} = \frac{11}{16} = 0.6875.$$

In `r99_delayed_hint_frontier/audit.json`, exact rational arithmetic verifies all $296$ entries of the Markov composition identity $K_x = K_v \circ (\beta I + (1-\beta)\mathrm{Unif})$ across $(q, d) \in \{(2,1), (2,2), (3,1)\}$ and $(v, x)$ pairs, confirms the finite $\mathrm{PG}(1,2)$ two-coordinate rewrite accuracy $\gamma + (1-\gamma)/3 = 5/6$, and validates $(7/8, 11/16)$.

### 5.5 Exhaustive $3^4 = 81$ $\mathrm{PG}(1,2)$ Factorial Audit and Empirical Firewall (R100)

To test all five timing regimes on an exact finite model with separated hardware/logical registers, R100 executes an exhaustive deterministic audit (`r100_timing_milestone/audit.py`) over all $3^4 = 81$ four-record tuples on the projective line $\mathrm{PG}(1,2)$ ($3$ points: $(0,1), (1,0), (1,1)$). Each truth point maps to its orthogonal binary normal via an evaluation-side map; the recorder observes only the four two-bit normals ($8$ raw coefficient bits per run) and recovers candidate points via an installed $6$-bit point table and explicit $\mathbb{F}_2$ dot products. The late cut sits after record $2$ ($\lambda = 1/2$), the symmetric calibrated hint $h \in \{0, 1, 2, 3\}$ has conditional weight $\gamma = 3/4$ on $\Theta = h$ and $1/12$ on each $j \ne h$, and the shuffled control crosses all $4$ hint positions independently within each raw root and query ($81 \times 4 \times 4 = 1{,}296$ root–hint–task crosses).

Five fixed protocols are evaluated with no training or post-hoc threshold selection:
1. **Early direct capture (`early`):** receives $h$ at $t = 0$, captures only record $h$ via dot-product search, and writes the $4$-bit packet $(h, \mathrm{pt}_h)$ directly (final $4$ bits; calibrated accuracy $5/6$, shuffled $1/2$).
2. **Late hint, no escrow (`late_no_escrow`):** retains $0$ cut bits; if $h < 2$ was already discarded, emits fallback $(h, 0)$; if $h \ge 2$, searches record $h$ and writes $(h, \mathrm{pt}_h)$ (final $4$ bits; calibrated $7/12$, shuffled $5/12$).
3. **Late hint, fine prefix + rewrite (`late_rewrite`):** stores both prefix points ($4$ provisional cut bits), receives $h$ at record $2$, extracts $\mathrm{pt}_h$ via a $2$-bit volatile handoff if $h < 2$, *clears the escrow*, and commits the $4$-bit final packet $(h, \mathrm{pt}_h)$—matching early direct capture at $5/6$ calibrated ($1/2$ shuffled) while maintaining $4$-bit peak persistent payload.
4. **Append-only at equal final cap (`append_cap`):** retains both prefix points permanently in the $4$-bit final archive with no space for $(h, \mathrm{pt}_h)$ in the $4$-bit framing, scoring $2/3$ calibrated and $2/3$ shuffled.
5. **Append-only reference at larger cap (`append_large`):** retains both $4$-bit prefix points plus the $4$-bit $(h, \mathrm{pt}_h)$ packet ($8$ final bits, $8$ peak persistent bits), achieving $11/12$ calibrated and $3/4$ shuffled.

| Frozen protocol (R100) | Calibrated | Shuffled | Cut | Final | Peak | Scratch | Avg dots | Avg writes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `early` (early direct) | $5/6$ | $1/2$ | $0$ | $4$ | $4$ | $12$ | $2$ | $4$ |
| `late_no_escrow` | $7/12$ | $5/12$ | $0$ | $4$ | $4$ | $12$ | $1$ | $4$ |
| `late_rewrite` | $5/6$ | $1/2$ | $4$ | $4$ | $4$ | $12$ | $5$ | $8$ |
| `append_cap` (equal cap) | $2/3$ | $2/3$ | $4$ | $4$ | $4$ | $12$ | $4$ | $4$ |
| `append_large` (8-bit ref.) | $11/12$ | $3/4$ | $4$ | $8$ | $8$ | $12$ | $5$ | $8$ |

All five protocols consume $8$ raw coefficient bits per run and use a $6$-bit installed candidate-point table plus a $12$-bit conservative logical volatile scratch bound (record normal $2$, point index $2$, chosen point $2$, dot accumulator $1$, coordinate counter $1$, hint $2$, two control flags $2$). Note `early` has average cut payload $2$ bits (peak $4$ bits across runs where $h < 2$ already wrote the final archive before $i = 2$).

---

## 6. Verification Inventory, Literature Attribution, and Scope Firewall

| Module | Replay Script | Verified Exact Checks |
|---|---|---|
| Coherent aperture | [`fourier-exposure/audit.py`](../../research/lv5-open-dec17/fourier-exposure/audit.py) | $4$ variance fixtures, $+10^5$ carrier invariance, endpoint saturation, $5$ $L\delta$ midpoint-quadrature integrals approaching $\Phi(-1.5)$ |
| Single/dense/dyadic menu | [`unknown-harmonic-menu/audit.py`](../../research/lv5-open-dec17/unknown-harmonic-menu/audit.py) | $5$ sector benchmarks ($4/\pi^2$), $18$ exact preimage cosets, all $65{,}534$ nonconstant binary partitions on $16$-point grid |
| Separated multi-block menu | [`harmonic-block-archive/audit.py`](../../research/lv5-open-dec17/harmonic-block-archive/audit.py) | Exact rational interval arrangements for $(1,8,64)$, $(1,17,127)$, $(1,31,997)$; longest divisible chains $9, 11, 11$ |
| R92–R95 context audits | [`r92..r95/audit.py`](../../research/lv5-open-dec17/r92_policy_certification/audit.py) | $2{,}500$ R92 schedules; $1{,}956$ R93 marginal checks; $30$ R94 two-cut cases ($11/80$, $11/90$); $35{,}640$ R95 policies |
| R96 common refinement | [`r96_causal_common_refinement/audit.py`](../../research/lv5-open-dec17/r96_causal_common_refinement/audit.py) | $\mathrm{PG}(2,2), \mathrm{PG}(3,2), \mathrm{PG}(3,3), \mathrm{PG}(4,2)$ diagonal hits; exact Fano $7$-cover optimum; R94 ($16$) and R95 ($6$) signatures |
| R97 noisy retargeting | [`r97_noisy_geometric_retargeting/audit.py`](../../research/lv5-open-dec17/r97_noisy_geometric_retargeting/audit.py) | $2{,}401$ 2-word books on $\mathrm{PG}(2,2)$ matching $1-(1-T_h(u))^2$; best mean $33/49$; binomial exponents |
| R98 streaming codec | [`r98_streaming_geometric_codec/audit.py`](../../research/lv5-open-dec17/r98_streaming_geometric_codec/audit.py) | Greedy compilers ($6$ words on $\mathrm{PG}(1,2)$, $16$ on $\mathrm{PG}(1,3)$); $24{,}576$ exhaustive streams |
| R99 delayed hint | [`r99_delayed_hint_frontier/audit.py`](../../research/lv5-open-dec17/r99_delayed_hint_frontier/audit.py) | $296$ exact rational Markov channel entries; finite $5/6$ mean; limiting $7/8$ vs. $11/16$ |
| R100 timing milestone | [`r100_timing_milestone/audit.py`](../../research/lv5-open-dec17/r100_timing_milestone/audit.py) | Exhaustive $3^4 = 81$ roots ($1{,}296$ crosses) across all $5$ protocols + shuffled controls + 12-bit scratch ledger |

**Classical attribution.** Zero-error side-information graph coding traces to Witsenhausen (1976) and Karp (1972); successive refinement of information to Equitz and Cover (1991) (with side-information extensions by Heegard–Berger, 1985, and Slepian–Wolf, 1973); and minimax testing/asymptotic rate-distortion foundations to Neyman–Pearson (1933), Wald (1945), and Shannon (1959). The separated multi-block harmonic converse uses elementary finite Parseval, interval lengths, and Fano/maximal coupling rather than imported lacunary series theorems.

**Non-claims and empirical firewall.** (1) All theorems hold strictly for the declared finite and asymptotic mathematical models. (2) Squared-amplitude exposure $E$ and logical volatile register bounds ($12$ bits in R100) are formal mathematical resource contracts—not physical joules, Python RSS, or hardware energy measurements. (3) No physical RF/I/Q waveform dataset is qualified or tested, and no native Qwen/LLM empirical evaluation is claimed. Any prospective empirical transfer requires predeclared independent roots, frozen schedules, full hint$\times$truth confusion matrices, and shuffled-hint controls.

## References

1. H. S. Witsenhausen, *The zero-error side information problem and chromatic numbers*, IEEE Trans. Inf. Theory 22(5):592–593, 1976.
2. R. M. Karp, *Reducibility among combinatorial problems*, in *Complexity of Computer Computations*, Plenum Press, pp. 85–103, 1972.
3. W. H. R. Equitz and T. M. Cover, *Successive refinement of information*, IEEE Trans. Inf. Theory 37(2):269–275, 1991.
4. C. E. Shannon, *Coding theorems for a discrete source with a fidelity criterion*, IRE Nat. Conv. Rec. 7(4):142–163, 1959.
5. D. Slepian and J. K. Wolf, *Noiseless coding of correlated information sources*, IEEE Trans. Inf. Theory 19(4):471–480, 1973.
6. C. Heegard and T. Berger, *Rate distortion when side information may be absent*, IEEE Trans. Inf. Theory 31(6):727–734, 1985.
7. J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical hypotheses*, Phil. Trans. R. Soc. Lond. A 231:289–337, 1933.
8. A. Wald, *Sequential tests of statistical hypotheses*, Ann. Math. Statist. 16(2):117–186, 1945.
