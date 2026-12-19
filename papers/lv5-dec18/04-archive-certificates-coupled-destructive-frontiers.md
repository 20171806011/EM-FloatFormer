# Operational Archive Certificates, Paid Continuation Covers, Coupled Destructive Frontiers, and Irreversible Rollback

**《可操作归档证书、付费延续覆盖、耦合破坏性前沿与不可逆回滚》**

*EM-FloatFormer LV5 Research Suite · Paper 04 of 05 · December 2026*  
*Canonical source tree (base `882c3a5f`):* [`r140_positive_noise_robustness_milestone/`](../../research/lv5-open-dec17/r140_positive_noise_robustness_milestone/ROBUSTNESS_MILESTONE.md), [`r141_trusted_timing_manuscript/`](../../research/lv5-open-dec17/r141_trusted_timing_manuscript/MANUSCRIPT.md), [`r150_causal_resource_clip/`](../../research/lv5-open-dec17/r150_causal_resource_clip/CLIP.md), [`r191_resource_certificate_manuscript/`](../../research/lv5-open-dec17/r191_resource_certificate_manuscript/RESOURCE_CERTIFICATE_MANUSCRIPT.md), [`r195_primary_literature_stress_test/`](../../research/lv5-open-dec17/r195_primary_literature_stress_test/PRIMARY_LITERATURE_STRESS_TEST.md), [`r200_law_address_milestone/`](../../research/lv5-open-dec17/r200_law_address_milestone/LAW_ADDRESS_MILESTONE.md), [`r301_read_error_exponents/`](../../research/lv5-open-dec17/r301_read_error_exponents/READ_ERROR_EXPONENTS.md), [`r302_destructive_archive_frontier/`](../../research/lv5-open-dec17/r302_destructive_archive_frontier/DESTRUCTIVE_ARCHIVE_FRONTIER.md), [`r303_coupled_destructive_frontier/`](../../research/lv5-open-dec17/r303_coupled_destructive_frontier/COUPLED_DESTRUCTIVE_FRONTIER.md) · [Cloud Lean 4 CI](../../.github/workflows/lv5-dec18-lean-and-audit.yml)

---

## Abstract

In sequential decision systems under irreversible memory cuts, destructive sensing, and hard deadlines, a stored archive exists not merely to reconstruct raw symbols, but to **certify, address, and route executable future experiments**. Synthesizing Rounds R140–R150, R184–R200, and R279–R303—including the R195 primary-literature audit and the R303 coupled destructive frontiers—we establish five interlocked results under explicit provenance, cold-read, and persistence accounting.

First (**crossed-reference overwrites and positive-noise timing; R140–R141, R150**), with late affine mask drift $W_c$ and $K$ adaptive exact audits, the exact zero-error common archive width against arbitrary nonlinear encoders is $m + \max_c[e_c + (r_c - K)_+]$; under adversarial half-overwrites, no $b$-word pre-certificate beats $m + (m - \lfloor b/2\rfloor - K)_+$, refuting diminishing returns at $t=1, K=0$. We pair Gaussian persistence ($\pm(2/\pi)\arcsin\rho$) and grouped tags ($(1-\alpha)2^{-K+\lceil K/L\rceil}$) with the exact one-shot timing law ($\mathbb{E}_h\min(\delta_h,1/4)$ vs. $\min(\mathbb{E}_h\delta_h,1/4)$), $4$-block ($3/16$) and $64$-block ($9/64+1/1000 < 5/32$) refutations, and R140's paired fault twins.

Second (**continuation covers, cold reads, and rollback; R184–R197**), zero-excess continuation on lane-local tasks reduces to Cartesian covering, instantiating McEliece–Posner (1971) and Ahlswede (1971/2006)—distinct from Witsenhausen's normal square ($C_5$: $5$ vs. $\ge 7$ OR-box colors)—and is realized causally on $6$ lanes in $5$ cold bits ($3{,}969$ table, $23$ register bits). Under $\le 2$ fixed cold probes, affine descent forces $B \ge n$ (R187); a matched nullable ticket reduces risk from $1/9$ to $1/18$ vs. $2/9$ for a blind equal-marginal decoy (R188); and adaptive noisy rollback stopping achieves unsafe release **$1/16$** vs. **$\ge 7/80$** for all fixed counts (R189–R190).

Third (**global law, address archive, and routed reply; R198–R200**), in $b \oplus w\cdot t$, universal safe archiving needs $k+1$ bits, whereas one routed reply achieves $(1 - a\min(K,2L)/2^{k+1})/2$—replacing a $k$-bit law **only** when the archive preserves the routing address before commitment.

Fourth (**subspace exponents and coupled destructive frontiers; R279–R303**), we synthesize R279–R300, prove R301's adaptive-vs-open-loop subspace gap ($1$ vs. $m/(m+1)$), and replace R302's certified $\min(x,\eta)$—which collapses under unauthenticated polarity ($0$ predicted vs. $1/2$ minimax)—with a three-rule profile hull (A1) and exact pilot/certification curves (A2). We prove R301's exponent gap transfers end-to-end into two-bank destructive storage against **every** nonlinear $B$-bit archive (B1–B2) and price persistence-cut mixing at $\lceil\log_2 m\rceil$ bits and $(1-\lfloor 2^s/m\rfloor/2^s)/2$ (C). All $25$ Lean 4.37.0 files across R279–R303 verify with zero `sorry`, and all stdlib Python audits match byte-for-byte. No physical RF/I/Q, hardware energy, or native Qwen/LLM empirical evaluation is claimed.

## 中文摘要

在序贯决策系统中，归档存储的目的并非仅仅是为了原样复原历史数据，而是为了在不可逆擦除、破坏性探测与回滚截止期限关闭恢复通路之前，**认证、寻址并路由可执行的未来实验**。本文整合 R140–R150、R184–R200 与 R279–R303（涵盖 R195 一手文献压力测试与 R303 耦合破坏性前沿），在严格溯源、冷读限制、持久态截断与预算核算下建立了五组紧耦合结论：

1. **交叉参考覆盖与可信证据时机（R140–R141, R150）**：在带晚到仿射掩码漂移 $W_c$ 与 $K$ 次自适应精确审计的有限域双流交叉参考模型中，任意非线性编码器的精确零误差归档宽度为 $B^* = m + \max_c[e_c + (r_c - K)_+]$；当对手可在封存后覆盖参考的任意一半时，即使采用非线性前置证书，最坏情况也无法突破二换一精确下界 $m + (m - \lfloor b/2\rfloor - K)_+$（在 $t=1, K=0$ 处呈现边际收益递增反例）。配合高斯持久性校准（$\pm(2/\pi)\arcsin\rho$）、分组极性选择性标签（$(1-\alpha)2^{-K+\lceil K/L\rceil}$）、正噪声单发时机定理（$\mathbb{E}_h\min(\delta_h,1/4)$ 对比 $\min(\mathbb{E}_h\delta_h,1/4)$）、四块（$3/16$）与 $64$ 块（$9/64+1/1000 < 5/32$）反例、条件熵分块下界以及 R140 成对故障孪生体，系统分离了时机、证明与归档位宽。
2. **内生延续覆盖、硬冷读寻址与不可逆回滚（R184–R197）**：证明了可执行延续目录的精确超额遗憾分解与三值反例（$1/8$ 对比 $7/24$）；将局域兼容乘积盒覆盖归约为 McEliece–Posner（1971）与 Ahlswede（1971/2006）笛卡尔覆盖定理，并严格区分于 Witsenhausen 强图积（$C_5$ 强图平方色数为 $5$，OR 乘积盒平方至少需 $7$）；构造了单遍分块编译器（$6$ 通道 $27$ 标签仅占 $5$ 比特，显式核算 $3{,}969$ 表比特与 $23$ 寄存器比特）；用仿射降维证明 $\le 2$ 次固定冷探测强制 $B \ge n$（R187）；刻画了同根可空票据收益（$1/18$ 对比 $1/9, 1/12, 2/9$；R188）、单侧删除守卫下界 $\gamma r(1-\lambda)^{(D-\tau_*+1)_+}$（R189）以及带噪回滚自适应停时对固定采样的严格优势（**$1/16$** 对比 **$\ge 7/80$**；R190）；并分离了期望代价弦归约与硬位宽上限（R194–R197）。
3. **全局规律、地址存档与单比特路由答复（R198–R200）**：在带符号线性任务 $b \oplus w\cdot t$ 中，通用安全归档需 $k+1$ 比特，单次路由答复的精确极小极大误差为 $(1 - a\min(K,2L)/2^{k+1})/2$——表明单次定点答复仅在归档事先留存路由地址时才能替代学习整条 $k$ 比特规律，并将带噪跨记录持久摊销问题交接给第 5 篇论文。
4. **子空间读出误差指数与认证/未认证破坏性前沿（R279–R303）**：梳理并证明 R279–R300 核心机制，证明 R301 奇 $m \ge 3$ 线性子空间上的自适应误差指数优势（$1$ 对比 $m/(m+1)$）及 R302 纤维熵多世界风险凸包；针对质量与极性未认证导致 R302 标量融合 $\min(x,\eta)$ 彻底失效（在静默翻转下误判风险为 $0$，而真实极小极大风险为 $1/2$），给出三规则剖面凸包（R303-A1）与导频/破坏性认证精确曲线（R303-A2）；证明 R301 的自适应指数优势**端到端迁移**至双库破坏性存储并对抗**任意**非线性 $B$ 比特归档（R303-B1, B2）；并在真实持久态截断处给出状态容量 $\lceil\log_2 m\rceil$ 与有限公平种子量化误差 $(1-\lfloor 2^s/m\rfloor/2^s)/2$（R303-C）。
5. **机检与实证边界**：R279–R303 全部 $25$ 个 Lean 4.37.0 文件均零 `sorry`、零公理通过验证，全部 Python 精确有理数审计与 JSON 基准逐字节一致；未宣称任何物理射频波形、硬件能耗或原生 Qwen/LLM 实测结论。

---

## 1. Introduction and Unified Operational Resource Ledger

Classical source coding and rate-distortion theory evaluate a compressed archive $M$ by its ability to reconstruct raw past symbols $X$ given fixed decoder side information. In sequential decision systems operating under irreversible memory truncation, destructive diagnostic probing, and hard rollback deadlines, raw symbol reconstruction is neither necessary nor sufficient. An operational archive exists to preserve three distinct, non-interchangeable capabilities:

1. **Action-compatibility certification:** retaining enough structural evidence from early history $H$ to select an executable future experiment or continuation policy before raw inputs vanish (R184–R186);
2. **Address and routing preservation:** retaining the local pointer, residual direction $w$, or physical slot coordinate required to aim a paid post-seal probe before query commitment (R187, R199–R200, R281–R285, R303-B);
3. **Provenance and polarity anchoring:** retaining enough reference identity or matched calibration bits to distinguish genuine same-root signals from equal-marginal decoys, stale latches, and silent global polarity inversions (R140, R188–R190, R286–R288, R295–R297, R303-A).

### 1.1 The Ten-Component Operational Ledger

Following R141, R150, R191, R200, and R303, every model in this monograph accounts separately for storage, probing, live working state, installation overhead, and temporal deadlines rather than collapsing them into a single unpriced bit count or energy proxy:

$$(B,\; W,\; K_{\mathrm{inst}},\; C_{\mathrm{enc}},\; C_{\mathrm{dec}},\; q_{\mathrm{cold}},\; q_{\mathrm{side}},\; q_{\mathrm{ans}},\; D_{\mathrm{late}},\; \mathcal{L}),$$

augmented by a lease's held payload-time product (bit-ticks) whenever rollback deletion latency is explicitly charged (R189–R190). Each component has a strict operational meaning:

- $B$: hard committed per-record archive bits (fixed width; shorter outputs are zero-padded so label lengths never act as unpriced prefix codes).
- $W$: maximum live data-bearing working bits crossing a causal streaming cut or literal persistence barrier (R186, R303-C).
- $K_{\mathrm{inst}}$: offline-installed codebook, parity-check matrix, or action-table bits (separate from per-record $B$, preventing hidden table overhead from masquerading as small runtime memory).
- $C_{\mathrm{enc}}, C_{\mathrm{dec}}$: declared field operations, table lookups, and register updates at sealing and decoding.
- $q_{\mathrm{cold}}$: binary probes into the frozen archive $M$.
- $q_{\mathrm{side}}$: paid pre-action calibration, pilot, or diagnostic queries (including physical coordinate reads $t$ in R301/R303-B2 and matched pairs in R189–R190).
- $q_{\mathrm{ans}}$: downstream target-answering or production-reference query.
- $D_{\mathrm{late}}$: hard deadline tick after which unrecovered payload cannot be rescued.
- $\mathcal{L}$: declared task excess loss, minimax error probability, or unsafe-release probability.

Across all rounds, independent roots, payload-dependent routing headers, reset authorizations, and resynchronization flags are never treated as uncharged side channels. Logical bit counts and bit-tick leases are mathematical units, not measured device joules.

---

## 2. Crossed-Reference Overwrite Frontiers and Trusted Evidence Timing (R140, R141, R150)

### 2.1 Crossed-Reference Model and Archive–Audit Law (R141 §2)

Let $A, B \in \mathbb{F}_Q^m$ be two payload streams over a finite field $\mathbb{F}_Q$. Before seeing $(A,B)$ or the late operating mode $c$, an encoder may receive a payload-independent early certificate $h$ (e.g., partial certified information about an old phase mask). Using $h$, the encoder compresses $(A,B)$ into a single common archive $M$ of $B^*$ field words and then loses all direct access to $(A,B)$.

After sealing, a late case $c$ compatible with $h$ is revealed to the decoder. The case $c$ specifies: (i) which stream ($A$ or $B$) is requested; (ii) a subset of visible coordinate positions $V_c \subseteq [m]$ with $e_c := m - |V_c|$ erased coordinates; and (iii) an affine legal phase-mask space $z_c + W_c \subseteq \mathbb{F}_Q^m$, with projected dimension $r_c := \dim(\mathrm{proj}_{V_c} W_c)$. If stream $A$ is requested, the receiver observes the opposite-stream masked ticket $U_A = B_{V_c} + z_{V_c}$ ($z \in z_c + W_c$), and symmetrically if $B$ is requested the receiver observes $U_B = A_{V_c} + z_{V_c}$. In addition, the receiver may purchase up to $K$ **adaptive** exact coordinate audits of the phase vector $z$: each audit queries one coordinate $i \in [m]$ (chosen adaptively as a deterministic or randomized function of $M, h, c$, the visible ticket $U$, and prior audit replies) and receives $z_i$. Every legal $(h,c)$ pair must support all $(A,B) \in \mathbb{F}_Q^m \times \mathbb{F}_Q^m$ with zero error, and case metadata $c$ cannot smuggle payload bits.

**Theorem 2.1 (Crossed-Reference Archive–Audit Law; R141 Theorem 1).** *Against arbitrary nonlinear archive encoders and arbitrary adaptive $K$-audit strategies, the exact zero-error common archive width is*

$$B^* = m + \max_c \big[ e_c + (r_c - K)_+ \big] \quad \text{field words},$$

*attained over sufficiently large $\mathbb{F}_Q$ ($Q - 1 > \#\text{cases}$) by a single linear seal $M = (A + B,\, H B)$ where $H$ is injective on all residual uncertainty subspaces.*

*Proof.* **Converse.** Fix a legal pair $(h,c)$ and place an independent uniform prior over payloads $(A,B) \in \mathbb{F}_Q^m \times \mathbb{F}_Q^m$ and phase masks $z \in z_c + W_c$. Without loss of generality, suppose case $c$ requests stream $A$, so the receiver sees $U_A = B_{V_c} + z_{V_c}$ (the $B$-request case is symmetric). Since $z$ is uniform on $z_c + W_c$ and $B$ is uniform on $\mathbb{F}_Q^m$ independently of $A$, conditioned on a single realized visible ticket $U_A = u$, the visible projection $z_{V_c}$ can take $Q^{r_c}$ equally likely values (fixing $B_{V_c} = u - z_{V_c}$ uniquely once $z_{V_c}$ is fixed), while the $e_c$ erased coordinates $B_{V_c^c}$ remain completely free and uniform over $\mathbb{F}_Q^{e_c}$, and $A \in \mathbb{F}_Q^m$ remains completely free. Hence the conditional joint uncertainty of $(A,B)$ given $U_A = u$ is exactly $m + e_c + r_c$ field words.

Now suppose an arbitrary encoder/decoder pair (possibly randomized with shared independent coins, which we condition on and fix for a zero-error finite family) achieves zero error on $(h,c)$ using an archive $M$ of $B^*$ words and an adaptive audit transcript of $K$ field words. Given $(A, M)$ and the visible ticket $U_A$, a mathematical verifier can **simulate one legal counterpart audit transcript** by setting the opposite payload to the already-recovered $A$, selecting any phase mask $\tilde{z} \in z_c + W_c$ compatible with $U_A$ and the already-observed audit answers, and feeding the resulting deterministic coordinate replies to the decoder's adaptive query rule. These simulated audit answers are purely deterministic functions of $(A, M, h, c, U_A)$ and the fixed coins; this does not grant access to a second physical ticket. By zero-error correctness on $(A, \tilde{z})$, the simulated execution must recover $B$ uniquely. Consequently, the archive $M$ plus the padded $K$-word audit-answer transcript determines $(A, B)$ given $U_A$ (adaptive query addresses generated sequentially from already-known quantities cannot inject additional entropy). Thus $B^* + K \ge m + e_c + r_c$, i.e., $B^* \ge m + e_c + r_c - K$. Even if all phase uncertainty were granted for free ($r_c \to 0$), the $e_c$ erased coordinates of $B$ and $m$ coordinates of $A$ still leave joint uncertainty $m + e_c$ given $U_A$, so $B^* \ge m + e_c$. Combining both bounds yields $B^* \ge m + e_c + (r_c - K)_+$ for every case $c$. (For any non-affine legal phase family $\mathcal{Z}_c$, the identical uniform-prior argument replaces $r_c$ by $\log_Q |\mathrm{proj}_{V_c} \mathcal{Z}_c|$.)

**Achievability.** Let $k := \max_c [e_c + (r_c - K)_+]$. For each case $c$, choose a basis of $\mathrm{proj}_{V_c} W_c$ and select $\min(K, r_c)$ coordinate pivots in $V_c$ whose audit values uniquely determine a maximal linearly independent subset of visible phase directions. Auditing those $\min(K, r_c)$ coordinates leaves an affine residual uncertainty subspace $U_c^{\mathrm{res}} \subseteq \mathbb{F}_Q^m$ for the opposite payload (comprising the $e_c$ erased coordinates plus the $(r_c - K)_+$ residual visible phase directions) of dimension $d_c := e_c + (r_c - K)_+ \le k$. Draw $H \in \mathbb{F}_Q^{k \times m}$ uniformly at random. Fix a case $c$ and any nonzero vector $v \in U_c^{\mathrm{res}} \setminus \{0\}$; since $\mathbb{P}(Hv = 0) = Q^{-k}$ and scalar multiples share the same null event, union-bounding over the $(Q^{d_c} - 1)/(Q - 1)$ one-dimensional subspaces of $U_c^{\mathrm{res}}$ gives failure probability at most

$$\frac{Q^{d_c} - 1}{Q - 1} \cdot Q^{-k} \le \frac{Q^k - 1}{(Q-1) Q^k} < \frac{1}{Q - 1}.$$

Union-bounding over all cases $c$, if $Q - 1 > \#\text{cases}$ then at least one matrix $H$ satisfies $\ker(H) \cap U_c^{\mathrm{res}} = \{0\}$ for all $c$. Sealing $M := (A + B,\, H B) \in \mathbb{F}_Q^m \times \mathbb{F}_Q^k$ (independent of $c$) lets receiver $A$ recover $B$ from its ticket coset $b_0 + U_c^{\mathrm{res}}$ and $HB$, then output $A = (A+B)-B$; symmetrically receiver $B$ computes $HA = H(A+B) - HB$, recovers $A$ from its coset and $HA$, and outputs $B = (A+B)-A$. $\blacksquare$

### 2.2 Exact Overwrite Corollary and Failure of Diminishing Returns (R141 §2)

**Corollary 2.2 (Exact Overwrite Corollary; R141).** *Partition $m = 2t$ into two $t$-word halves (left and right), and allow **any** (possibly nonlinear) payload-independent early certificate $h$ of at most $b \le m$ field words about the old phase $z_{\mathrm{old}} \in \mathbb{F}_Q^m$, available to both encoder and receiver. After sealing, an adversary may overwrite either half of $z_{\mathrm{old}}$ with an arbitrary fresh $t$-word mask, disclosing in $c$ which half was overwritten, while the full masked ticket ($V_c = [m]$, $e_c = 0$) is visible.*
1. *Over **every** finite field $\mathbb{F}_Q$, the exact worst-case zero-error archive width is* $B^*_{\mathrm{late\text{-}ov}}(m, b, K) = m + (m - \lfloor b/2 \rfloor - K)_+$.
2. *If the half-to-be-overwritten is disclosed **before** issuing the same $b$-word certificate $h$, the exact optimum drops to* $B^*_{\mathrm{early\text{-}ov}}(m, b, K) = m + (\max(t, m - b) - K)_+$.
3. *At $t = 1, K = 0$ ($m = 2$), a $1$-word early certificate yields **zero** worst-case savings ($2 + 2 = 4$ words), whereas a $2$-word certificate saves $1$ full word ($2 + 1 = 3$ words)—an exact finite refutation of diminishing returns.*

*Proof.* **Converse (late overwrite).** Since $h$ maps $\mathbb{F}_Q^m$ into at most $Q^b$ values, by pigeonhole some fiber $S \subseteq \mathbb{F}_Q^m$ has $|S| \ge Q^{m-b}$. Its left and right half-projections $S_L, S_R \subseteq \mathbb{F}_Q^t$ satisfy $|S_L| \cdot |S_R| \ge |S| \ge Q^{m-b}$, so $\max(|S_L|, |S_R|) \ge Q^{(m-b)/2}$. Overwriting the smaller half (multiplying by $Q^t$) creates a legal mask family $\mathcal{Z}_c$ of cardinality at least $Q^{t + (m-b)/2}$, forcing $B^* \ge m + \lceil t + (m-b)/2 \rceil - K = m + m - \lfloor b/2 \rfloor - K$ whenever positive.

**Converse (early overwrite).** When the overwritten half is disclosed before issuing $h$ (say the left half), the right-half projection $S_R$ of the largest fiber $S$ satisfies $|S_R| \ge \max(1, |S|/Q^t) \ge Q^{\max(0, t-b)}$. Overwriting the left half multiplies by $Q^t$, giving family size $\ge Q^{\max(t, m-b)}$ and forcing $m + (\max(t, m-b) - K)_+$.

**Achievability over every field $\mathbb{F}_Q$.** Report $\lfloor b/2\rfloor$ words from each half in the late case, or $\min(b,t)$ words from the surviving half in the early case. After the overwrite and $K$ audits on uncertified surviving slots, only two coordinate-subspace uncertainty sets $U_L, U_R \subseteq \mathbb{F}_Q^m$ of equal dimension $d$ can occur. Two coordinate subspaces of equal dimension $d$ always admit a common injective $d \times m$ matrix $H$ over **every** field $\mathbb{F}_Q$: assign one identity row to each coordinate in $U_L \cap U_R$, and pair each exclusive coordinate of $U_L \setminus U_R$ with a distinct exclusive coordinate of $U_R \setminus U_L$ on the remaining $d - |U_L \cap U_R|$ rows. Evaluating at $t=1, K=0$ yields $4, 4, 3$ for $b=0,1,2$ in the late case vs. $4, 3, 3$ in the early case (`r141/expected.json`: `t1_late_overwrite_widths` $= [[4,3,2],[4,3,2],[3,2,2]]$). $\blacksquare$

### 2.3 Certificate Provenance: Gaussian Persistence and Grouped Polarity Tags (R141 §3)

**Proposition 2.3 (Persistence Identification via Gaussian Sign Products; R141 §3).** *Suppose each fresh root yields a standardized pair $(Y, U)$ jointly normal with correlation $\theta\rho$ ($0 < \rho \le 1/2$), where $U \sim \mathcal{N}(0,1)$ is nuisance-only, and $\theta \in \{\pm 1\}$ is either one fixed unknown persistent sign across all roots (world $H_{\mathrm{pers}}$) or an independently redrawn fair Rademacher sign on each root (world $H_{\mathrm{reset}}$).*
1. *Under a fair prior on $\theta$, every single-root marginal distribution $(Y, U)$ in $H_{\mathrm{pers}}$ is identical to $H_{\mathrm{reset}}$; unmatched single-channel roots are uninformative in both worlds.*
2. *Across $n$ independently matched pairs $(Y_i, U_i)$, the sign-product statistic $S_i := \mathrm{sgn}(Y_i)\,\mathrm{sgn}(U_i) \in \{\pm 1\}$ satisfies $\mathbb{E}[S_i] = \pm \frac{2}{\pi}\arcsin\rho$ in $H_{\mathrm{pers}}$ versus $0$ in $H_{\mathrm{reset}}$. Hoeffding certifies persistence to error $\delta$ using $n = O(\rho^{-2}\log(1/\delta))$ matched roots.*
3. *Conversely, $D(P_+ \,\|\, \frac{1}{2}(P_+ + P_-)) \le \rho^2 / (1-\rho^2)$ yields a matching $\Omega(\rho^{-2}\log(1/\delta))$ sample lower bound.*

*Proof.* For (1), the single-root law under both $H_{\mathrm{reset}}$ and fair-prior $H_{\mathrm{pers}}$ is $\frac{1}{2}P_+ + \frac{1}{2}P_-$, while each marginal is $\mathcal{N}(0,1)$. For (2), Sheppard's quadrant theorem gives $\mathbb{P}(\mathrm{sgn}(Y_i) = \mathrm{sgn}(U_i) \mid \theta) = \frac{1}{2} + \frac{1}{\pi}\arcsin(\theta\rho)$, so $\mathbb{E}[S_i \mid \theta] = \frac{2}{\pi}\theta\arcsin\rho$ vs. $0$ under $H_{\mathrm{reset}}$; Hoeffding bounds the empirical mean deviation $|\frac{1}{n}\sum S_i|$ at $n = O(\rho^{-2}\log(1/\delta))$. For (3), let $M = \frac{1}{2}(P_+ + P_-)$ and $L := \ln(P_+/P_-)$. Direct Gaussian quadratic-form integration gives $\mathbb{E}_{P_+}[L] = D(P_+ \| P_-) = \frac{2\rho^2}{1-\rho^2}$, while AM--GM gives $M \ge \sqrt{P_+ P_-}$ and hence $\ln(P_+/M) \le \frac{1}{2}L$ pointwise; taking expectation under $P_+$ yields $D(P_+ \| M) \le \frac{1}{2}D(P_+ \| P_-) = \frac{\rho^2}{1-\rho^2}$, and data processing forces $n = \Omega(\rho^{-2}\log(1/\delta))$. $\blacksquare$

**Proposition 2.4 (Selective Historical Polarity Tags; R141 §3).** *In a grouped-polarity model, an independent fair hidden sign $S_g \in \{\pm 1\}$ flips all opposite-stream tickets in group $g$, while ticket vector $U_g$ is independent of $S_g$.*
1. *Purchasing $K$ exact historical tags $S_g$ after observing $U$ yields conditional group mutual information $I_g(U) = I(S_g ; \text{opposite signs in } g \mid U_g) \le 1$ bit; conditioned on $U$ and revealed tags, unaudited groups remain independent, so selecting the $K$ groups with largest $I_g(U)$ minimizes remaining conditional entropy.*
2. *A common bin decodes under either contract at rate $1 + \max_m H_m$, whereas a wrong per-record-reset approximation can demand $2$ bits/root despite identical individual marginals (while unknown coherent polarity costs only $1$ extra bit per group).*
3. *For $K$ distinct qualification tags placed across independent groups of max length $L$ with grouped false-withholding cap $\alpha$, any adaptive past-dependent placement spans $\ge \lceil K/L \rceil$ groups and achieves optimal reset false-certification probability $(1-\alpha)2^{-K + \lceil K/L\rceil}$.*

*Proof.* Group independence ensures revealing $S_g$ reduces entropy of group $g$ alone by $I_g(U) \le 1$ without altering other groups' rankings. For (3), within any group $g$ visited $k_g \le L$ times at distinct positions, the first query fixes $S_g$ under persistence and matches reset with probability $1$, whereas each of the $k_g - 1$ confirming repetitions doubles the persistent-vs-reset likelihood ratio. Across $r \ge \lceil K/L \rceil$ visited groups with $\sum k_g = K$, there are $K - r \le K - \lceil K/L \rceil$ confirming repetitions, giving reset likelihood $\ge 2^{-K + \lceil K/L \rceil}$ relative to acceptance mass $1-\alpha$, attained by packing size-$L$ groups. $\blacksquare$

### 2.4 One-Shot Positive-Noise Timing Law, Block Refutations, R140 Fault Twins, and R150 Clip

Let $A, B$ be independent fair bits, late $U = \text{opposite} \oplus P$ where $P$ is independent of $(A,B)$ given context $H=h$ with $p_h := \mathbb{P}(P=1\mid H=h) \le 1/2$, optional noisy flag $W = P \oplus \mathrm{Bern}(\varepsilon)$ ($\varepsilon \in [0,1/2]$), and post-seal MAP phase error $\delta_h$ ($\min(p_h,\varepsilon)$ with a $\mathrm{BSC}(\varepsilon)$ tag, or $p_h$ without). Context $H$ arrives either before sealing a **single one-shot** bit $M \in \{0,1\}$ (early-$H$) or after sealing (late-$H$).

**Theorem 2.5 (One-Shot Positive-Noise Archive Timing Law; R141 Theorem 2 / R140).** *Under $B=1$ archive bit and worst-mode $0$--$1$ expected risk over the two modes $\{A\text{-req}, B\text{-req}\}$:*

$$R^*_{\mathrm{early}\text{-}H} = \mathbb{E}_h\big[\min(\delta_h,\, 1/4)\big], \qquad R^*_{\mathrm{late}\text{-}H} = \min\!\big(\mathbb{E}_h[\delta_h],\, 1/4\big).$$

*Archiving two bits ($B=2$) reduces risk to $0$ without any phase audit.*

*Proof.* Every deterministic Boolean map $f : \{0,1\}^2 \to \{0,1\}$ belongs to one of four symmetry classes: (i) constant ($1/2, 1/2$); (ii) single-bit copy ($(0, 1/2)$ or $(1/2, 0)$); (iii) parity $A \oplus B$ ($(\delta_h, \delta_h)$ via $M \oplus U = \text{target} \oplus P$); or (iv) singleton $\mathbf{1}\{A=B=1\}$ (when $M=1$, error is $0$; when $M=0$, the three remaining equiprobable pairs $(0,0),(0,1),(1,0)$ leave target $0$ at least as likely as $1$ regardless of $(U, h, W)$, giving exact error $(1/4, 1/4)$ independent of $\delta_h$). Since worst-mode risk is at least average-mode risk, constant and copy both incur $\ge 1/4$. Conditioning on any independent shared random coins reduces randomized schemes to mixtures of these maps: early-$H$ chooses parity when $\delta_h < 1/4$ and singleton otherwise, attaining $\mathbb{E}_h\min(\delta_h,1/4)$; late-$H$ chooses one map independently of $H$, incurring $\ge \min(\mathbb{E}_h[\delta_h], 1/4)$, attained by choosing parity globally iff $\mathbb{E}_h[\delta_h] \le 1/4$. $\blacksquare$

| Phase-audit / context regime (equiprobable $p_C \in \{1/16, 3/8\}$) | Early-$H$ minimax | Late-$H$ minimax | Optimal early vs. late map |
|---|---:|---:|---|
| No phase tag ($W$ absent) | **$5/32$** | **$7/32$** | Early: parity / singleton; Late: parity |
| Weak phase tag ($\varepsilon = 3/10$) | **$5/32$** | **$29/160$** | Early: parity / singleton; Late: parity |
| Strong phase tag ($\varepsilon = 1/8$) | **$3/32$** | **$3/32$** | Both: parity everywhere |
| Trusted perfect paid tag ($\varepsilon = 0$) | **$0$** | **$0$** | Both: parity everywhere |
| No phase tag, noisy $H$ (flip $1/4$) | **$25/128$** | **$7/32$** | Posterior risks $9/64, 19/64$ |
| Two-bit raw archive ($B=2$, no tag) | **$0$** | **$0$** | Store $(A,B)$ directly |

**Proposition 2.6 (Block Counterexamples and Scoped Block Lower Bound; R141 §4).**
1. *Four-root deterministic block ($m=4, R=1$):* Group $4$ independent pairs $(A_1..A_4), (B_1..B_4)$ and seal $2$ bits per stream: $(\mathrm{maj}(A_1,A_2,A_3), A_4)$ and $(\mathrm{maj}(B_1,B_2,B_3), B_4)$ ($4$ bits total, no $H$ or $W$). Decoding outputs three copies of the majority plus the fourth bit. A fair triple incurs $1$ mistake with probability $3/4$, giving mean per-bit risk $\frac{1}{4}\cdot\frac{3}{4} = \mathbf{3/16} < 7/32$.
2. *64-root Hamming covering existence ($m=64, R=1$):* Separate $32$-bit indices into a random binary covering code of radius $9$ have ball volume $V = \sum_{i=0}^{9}\binom{64}{i} = 32{,}671{,}244{,}073 > 7 \cdot 2^{32}$. Miss probability across $2^{32}$ codewords is $\le \exp(-V/2^{32}) < e^{-7} < 1/1000$, proving existence of a fixed codebook with per-bit risk $< 9/64 + 1/1000 < \mathbf{5/32}$ (asymptotically $h_2^{-1}(1/2) \approx 0.11003$).
3. *Scoped block lower bound:* For i.i.d. roots with $Q_B = (U_B, H, W_B)$, $Q_A = (U_A, H, W_A)$, and $h_{\mathrm{eff}} := H(P \mid H, W)$, independence gives $H(A^m, B^m \mid Q_B^m) = m(1 + h_{\mathrm{eff}})$. Any archive $M$ of $mR$ bits with average bit errors $D_A, D_B \le 1/2$ satisfies $H(A^m \mid M, Q_B^m) \le m h_2(D_A)$ and, conditioning on true $(A^m, H^m)$ where $Q_B^m$ carries no extra information about $B^m$, $H(B^m \mid M, A^m, Q_B^m) \le H(B^m \mid M, A^m, H^m) \le H(B^m \mid M, Q_A^m) \le m h_2(D_B)$. Thus $R \ge 1 + h_{\mathrm{eff}} - h_2(D_A) - h_2(D_B)$ ($0.05886705$ at $p_C\in\{1/16,3/8\}, R=1$, no audit). $\blacksquare$

**R140 Paired Fault Twins & R150 Clip:** On $M = A \oplus B$, (i) wrong-root selection ($U = B'\oplus P$) gives `SOURCE_MISMATCH` $= 1$ and phase residual $U \oplus B_{\mathrm{selected}} \oplus P = 0$, whereas (ii) correct-root abstraction failure ($U = B\oplus P\oplus F$, $F = B\oplus B'$) gives `SOURCE_MISMATCH` $= 0$ and phase residual $1/2$ (`VALID_ON_ROOT` $= 1/2$), while both produce identical transcripts and pooled error $1/2$ across all $128$ atoms; missing independent truth logs mandate `NO_COVERAGE`. R150 (`replay.py`) bundles three frozen finite contracts matching R144 ($D=7/40$: early $0.454224\dots$ vs. late $\ge 0.456435\dots$), R147 ($h=K=32, D=1/8$: static $\ge 29{,}052$ vs. adaptive $\le 24$ bits), and R148–R149 ($q^n$ all-jam, shared upstream floor $\alpha/2 = 0.03125$).

---

## 3. Continuation Covers, Cold Addressing, and Irreversible Rollback (R184–R197)

### 3.1 Endogenous Continuation Sufficiency and Ternary Witness (R184)

Given early history $H$, late task $x$, and executable continuation catalog $\mathcal{T}(z,x) \subseteq \bigcap_{h:\mathbb{P}(h\mid z,x)>0}\mathcal{T}(h,x)$, let $L(h,x,t)$ be expected task loss plus declared query prices of tree $t$ and $\ell_*(h,x) := \min_{t\in\mathcal{T}(h,x)} L(h,x,t)$.

**Proposition 3.1 (Two-Stage Excess-Regret Decomposition; R184).** *With $\mathrm{reg}_{h,x}(t) := L(h,x,t) - \ell_*(h,x)$, any sealed archive $Z$ incurs exact Bayes cost excess*

$$\Delta(Z) = \mathbb{E}_{Z,x}\min_{t\in\mathcal{T}(Z,x)} \mathbb{E}\!\left[\mathrm{reg}_{H,x}(t) \,\middle|\, Z, x\right],$$

*and $\Delta(Z)=0$ iff every positive-probability $(z,x)$ admits a single lawful tree $t^* \in \mathcal{T}(z,x)$ simultaneously optimal for every $h$ with $\mathbb{P}(h\mid z,x)>0$.*

*Proof.* Conditioning on $(Z,x)$, mixture linearity guarantees a deterministic minimizer in $\mathcal{T}(Z,x)$; subtracting $\mathbb{E}[\ell_*(H,x)\mid Z,x]$ inside the minimum and applying total expectation yields $\Delta(Z)$. Nonnegativity of $\mathrm{reg}_{h,x}(t)$ implies $\Delta(Z)=0$ iff every positive-mass cell admits a universally zero-regret tree. $\blacksquare$

**Example 3.2 (Ternary Witness; R184).** Let $H \in \{0,1,2\}$ be uniform, $W \in \{0,1\}$ fair, and let three experiments $e_0,e_1,e_2$ each cost $c=1/8$: in history $H=j$, $e_j$ returns an independent fair coin while $e_a$ ($a \ne j$) reports $W$ cleanly. Every pair of histories shares an optimal experiment and all marginals are fair, yet no single experiment works for all three. Storing $1$ bit attains $1/8$, whereas erasing $H$ ($B=0$) leaves error $1/6$ on any bought experiment, raising cost to $1/8 + 1/6 = \mathbf{7/24}$.

### 3.2 Cartesian Covering Reduction, $C_5$ Graph-Product Separation, and Literature Attribution (R185, R195)

Consider $n$ i.i.d. histories $H^n \in \mathcal{H}^n$ sealed into $Z$, followed by an exogenous lane index $I \in [n]$ and local task $x$. Let $\mathcal{C} \subseteq 2^{\mathcal{H}}$ be the family of compatible single-lane sets.

**Proposition 3.3 (Cartesian Product-Box Reduction and R195 Attribution; R185, R195).**
1. *Exact zero-excess archive label count $M_n$ equals the integral cover number of $\mathcal{H}^n$ by compatible product boxes $C_1 \times \cdots \times C_n$ ($C_i \in \mathcal{C}$), with asymptotic rate $\lim_{n\to\infty} \frac{\log_2 M_n}{n} = \log_2 \tau^*$ ($\log_2(3/2) \approx 0.5849625$ bits/lane on the ternary witness).*
2. *For uniform i.i.d. ternary histories and uniform lane selection at average excess $D \in [0, 1/6]$ above $c$, the exact asymptotic rate is $R(D) = \log_2 3 - h_2(2D) - (1 - 2D)$ ($0 \le D \le 1/6$, $0$ for $D \ge 1/6$).*
3. *(R195 exact attribution.) This rate directly instantiates McEliece–Posner (1971, Theorem 1: $\log_2(1/v)$, $\tau^* = 1/v$) and Ahlswede (1971/2006, Theorem 1 and §2B), with Ahlswede–Cai Example 3 giving $\{0,1\}^2,\{0,2\}^2,\{1,2\}^2$ (and positive average-error rate matching Shannon 1959).*
4. *(OR product-box vs. Witsenhausen normal square.) On $C_5$, $\chi(C_5 \boxtimes C_5) = \mathbf{5}$, whereas the OR product-box square requires at least $\mathbf{7}$ labels.*

*Proof.* (1) Every zero-excess fiber $F_z \subseteq \mathcal{H}^n$ has $\mathrm{proj}_i(F_z) \in \mathcal{C}$ by exogenous lane-locality, so $F_z$ lies inside a product box; conversely, labeling each word by its first covering box attains zero excess. (2-lower) Tensoring an optimal dual LP vector $v^*$ ($\sum_{h\in C} v^*_h \le 1$, $\sum_h v^*_h = \tau^*$) gives box weight $\le 1$ and total weight $(\tau^*)^n$, forcing $M_n \ge (\tau^*)^n$. (2-upper) Sampling $M = \lceil (\tau^*)^n(n\ln|\mathcal{H}|+1)\rceil$ independent product boxes from $\mu^{\otimes n}$ ($\mu(C) = u^*_C/\tau^*$) leaves $< 1$ uncovered word in expectation. (3) Conditional on $A_i$, matching $H_i = A_i$ leaves $1$ choice and mismatching leaves $2$, giving $H(H_i \mid A_i) \le h_2(p_i) + (1-p_i)$ and Jensen converse $\ge R(D)$; random covering with binomial type $\mathbb{P}(\mathrm{Bin}(n,1/3) \le \lfloor 2Dn\rfloor) = 2^{-n[D_2(2D\|1/3)+o(1)]}$ matches $R(D) = D_2(2D\|1/3)$ for every word. (4) For $v(\mu) = \min_h \sum_{C\ni h} \mu(C)$, normalizing shows $\tau^* = 1/v$. (5) On $C_5$, $c(w_0,w_1) = (w_0 + 2w_1)\bmod 5$ yields a $5$-coloring of $C_5 \boxtimes C_5$, whereas $\alpha(C_5) = 2$ bounds every OR product box $C_1 \times C_2$ to size $\le 4$, requiring $\ge \lceil 25/4\rceil = \mathbf{7}$ boxes (`r195/audit.py`). $\blacksquare$

### 3.3 One-Pass Causal Continuation Codec and Streaming Converse (R186)

**Proposition 3.4 (One-Pass Chunk Compiler and Zero-Carry Barrier; R186).**
1. *A greedy set-cover compiler over $3^m$ action words covers $\ge (2/3)^m$ of uncovered words per step, terminating in $M_m \le \lceil m(3/2)^m\ln 3\rceil + 1$ labels with $b_m \le m\log_2(3/2) + O(\log(m+1))$ bits ($O(m\cdot 9^m)$ offline time, $3^m b_m + 2M_m m$ installed bits). Taking $m = \max(1,\lfloor\log_3\log_2 N\rfloor)$ attains $N\log_2(3/2) + O(N\frac{\log(m+1)}{m} + m)$ in one pass with $O(\log\log N)$ local rank bits ($z \leftarrow 3z+h$).*
2. *On $m=6$ lanes (`r186/audit.json`), $27$ product-of-pairs labels pack into $5$ bits/chunk with $3{,}969$ installed table bits, $23$ conservative local register bits, $729$ lookups, $3{,}645$ writes, $21{,}870$ cold reads, and $4{,}374$ late accesses.*
3. *With zero payload carry and fixed per-tick output widths, $w_i \ge 1$; over an $m$-arrival burst emitting $t$ bits and holding $W$ live bits, $t + W \ge m\log_2(3/2)$ (indeed $\ge \log_2 M_m$).*

| Chunk $m$ | Labels | $b_m$ | Installed bits | Rank bits | Lookups | Writes | Cold reads | Action reads |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $m=2$ (greedy) | $3$ | $2$ | $30$ | $4$ | $9$ | $18$ | $36$ | $36$ |
| $m=3$ (greedy) | $6$ | $3$ | $117$ | $5$ | $27$ | $81$ | $243$ | $162$ |
| $m=4$ (greedy) | $9$ | $4$ | $396$ | $7$ | $81$ | $324$ | $1{,}296$ | $648$ |
| $m=6$ (pair-prod.) | $27$ | $5$ | $3{,}969$ | $10$ | $729$ | $3{,}645$ | $21{,}870$ | $8{,}748$ |

### 3.4 Hard Cold Addressing Collapse (R187)

**Theorem 3.5 (Nonlinear Affine-Descent Cold-Read Converse; R187).** *On the $n$-lane zero-excess ternary witness with an arbitrary nonlinear $B$-bit archive:*
1. *Every decoder limited to $\le 2$ nonadaptive fixed-position cold probes per lane (or depth-$2$ tree probing $\le 2$ fixed coordinates across both branches) forces $B \ge n$.*
2. *If $s$ lanes use $3$ addressed cells across adaptive branches while $n-s$ lanes use $\le 2$ fixed probes, $B \ge n - s + \lceil \log_2 C_s \rceil$ ($C_1,C_2,C_3 = 2,3,5 \implies B \ge n$ for $s \le 3$).*
3. *For $B=3, n=4$, exhaustive exact search over all $72$ non-constant depth-$2$ partitions leaves $5{,}816$ three-lane prefixes and $0$ four-lane prefixes ($84{,}635$ pruned), proving adaptive $2$-read probing still forces $B \ge n$ for $n \le 4$. At $q=4$ reads, combining $2$-lane and $3$-lane covers yields a $15$-label ($B=4$) archive for $n=5$ ($1{,}215$ queries verified).*

*Proof.* Starting with the full affine cube $F_0 = \mathbb{F}_2^B$, at lane $i$, probing $\le 2$ fixed coordinates induces an affine projection $\pi_i(F_{i-1}) \subseteq \mathbb{F}_2^{|S_i|}$ of size $1, 2,$ or $4$. Setting $h_i$ to a most frequent decoder output action on $\pi_i(F_{i-1})$ forbids $\ge 1$ point (if size $2$) or $\ge 2$ points (if size $4$ by ternary pigeonhole), leaving an affine subset of image size $1$ or $2$—hence strictly reducing the affine dimension of $F_i := \pi_i^{-1}(\text{allowed}) \cap F_{i-1}$ by at least $1$. After $B$ lanes, $\dim(F_B) \le 0$ and lane $B+1$ empties $F_B$. Note that the $3$-bit adaptive tree ($x_1$ if $x_0=0$, $2x_2$ if $x_0=1$) leaves non-affine set $\{2,5,6,7\}$ when forbidding $0$ ($2\oplus 5\oplus 6 = 1$ excluded). $\blacksquare$

### 3.5 Paid Matched Nullable Auxiliary Tickets (R188)

On $n$ uniform ternary lanes with $q$ cold probes and an optional paid same-root nullable ticket returning $\mathrm{NULL}$ with probability $a_0 \in (0,1]$ and $\mathbf{1}\{h_i=0\}$ otherwise:

**Theorem 3.6 (Zero-Loss Invariance and Pooled Lazy-Walk Optimum; R188).**
1. *(Zero-loss invariance.)* *For any $a_0 \in (0,1]$, the nullable ticket leaves the exact zero-loss $(B,q)$ feasibility frontier unchanged.*
2. *(Exact pooled frontier at $q=1$.)* *Without the ticket, for $1 \le B \le n$ and balanced group sizes $m_1+\dots+m_B=n$, the exact minimax/pooled bad-action probability over all nonlinear encoders with $q=1$ fixed read is $D_{B,1} = \frac{1}{3} - \frac{1}{2n}\sum_{j=1}^B \mathbb{E}|S_{m_j}|$, where $S_m = \sum_{r=1}^m \xi_r$ is an $m$-step lazy symmetric walk ($\xi_r \in \{-1,0,+1\}$ uniform). Buying the matched ticket everywhere yields $a_0 D_{B,1}$ ($a_0/3$ at $q=0$).*
3. *(Exact $n=4, B=2, a_0=1/2$ separation.)* *At $q=1$: matched ticket gives **$1/18$**; no ticket or ignored wrong-root decoy gives **$1/9$**; $q=0$ with ticket gives **$1/6$**; $B=3, q=1$ without ticket gives **$1/18$**; $B=2, q=2$ without ticket attains only **$1/12$** (optimal codebook $[0000,0011,1101,2222]$ over $82{,}160$ triples); and blindly trusting an equal-marginal decoy worsens risk to **$2/9$**.*

*Proof.* (1) Simulating $\mathrm{NULL}$ on every ticket call preserves positive-probability correctness using $\le q$ cold probes. (2) Within group $G_j$ of $m_j$ lanes reading archive bit $j$, choosing opposing actions $a_i^{(0)} \ne a_i^{(1)}$ yields per-lane mismatch difference $\xi_i \in \{-1,0,+1\}$ uniform, and encoding bit $j$ to minimize group mismatches gives $\frac{1}{2}(C_0+C_1 - |C_0-C_1|)$ with expectation $\frac{m_j}{3} - \frac{1}{2}\mathbb{E}|S_{m_j}|$; unimodality gives $\mathbb{E}|S_{m+1}| - \mathbb{E}|S_m| = \mathbb{P}(S_m=0)/3$ nonincreasing, making balanced $m_j$ optimal. (3) At $n=4, B=2$, $\mathbb{E}|S_2| = 8/9 \implies D_{2,1} = 1/9$ and $a_0 D_{2,1} = 1/18$, whereas $B=2, q=2$ exhaustive search yields $27/324 = 1/12$ and blind wrong-root trust gives $\frac{1}{2}\cdot\frac{1}{9} + \frac{1}{2}\cdot\frac{1}{3} = 2/9$. $\blacksquare$

### 3.6 Irreversible Deletion Guard and Adaptive Noisy Rollback Stopping (R189–R190)

**Theorem 3.7 (One-Sided Deletion Guard and Noisy Adaptive Rollback; R189–R190).**
1. *(One-sided matched witness; R189.)* *Holding an $n$-bit word against irreversible $b$-bit truncation ($\gamma = 1 - 2^{b-n}$) up to deadline $D$ with latest shift $\tau_*$ and post-shift flag $J \sim \mathrm{Bern}(\lambda)$, any policy with stable release $\ge 1-\alpha$ suffers worst-shift old-word failure $\beta \ge \gamma(1-\alpha)(1-\lambda)^{(D-\tau_*+1)_+}$. Under hold cost $h$ and pair cost $c$, the optimal fixed-$r$ stable lottery solves a $2$-constraint LP and can mix non-adjacent deletion times ($n=4, b=1, \tau_*=4, D=5, \lambda=1/2, r=1, \beta=7/16$: $(1/3, 0, 2/3)$ uses $10/3$ hold ticks vs. $(0,1,0)$'s $4$ ticks, switching at $c=2h$).*
2. *(Noisy rollback checks; R190.)* *With $J \sim \mathrm{Bern}(p_0)$ (stable) vs. $\mathrm{Bern}(p_1)$ (unsafe, $0 < p_0 < p_1 < 1$), fixed-$t$ minimax unsafe release $U_t(r)$ follows finite Neyman–Pearson on $\mathrm{Bin}(t,p_0)$ vs. $\mathrm{Bin}(t,p_1)$.*
3. *(Strict adaptive superiority; R190.)* *At $p_0=1/4, p_1=3/4, J_{\max}=2, r \ge 9/16$, expected stable checks $\le 7/4$, adaptive stopping on first `1` achieves unsafe release **$1/16$** (attaining the full-tape likelihood-ratio bound $r/9 \ge 1/16$), whereas **every** pre-randomized fixed count $t \in \{0,1,2\}$ incurs **$\ge 7/80$** (by $u_t \ge \frac{7}{15}r_t - \frac{t}{10}$, tight at weights $(1/20, 3/20, 4/5)$). Even granting $2h$ stable hold savings, adaptive stopping strictly wins for $c > 8h$.*

*Proof.* (1) Coupling the stable all-zero tape with $\tau = \tau_*$ gives relative likelihood $(1-\lambda)^N \ge (1-\lambda)^{J_{\max}}$ on deleted trajectories using $N \le J_{\max}$ post-$\tau_*$ checks. (2) Increasing likelihood ratio $b_1(k)/b_0(k)$ puts release on smallest $k$. (3) On $\{0,1\}^2$, minimum likelihood ratio $P_1/P_0$ is $(1/4)^2/(3/4)^2 = \mathbf{1/9}$ at $(0,0)$, forcing $u \ge r/9 \ge 1/16$ for all adaptive policies; checking ROC vertices $(0,0),(1,1)$ ($t=0$), $(0,0),(3/4,1/4),(1,1)$ ($t=1$), and $(0,0),(9/16,1/16),(15/16,7/16),(1,1)$ ($t=2$) verifies $u_t \ge \frac{7}{15}r_t - \frac{t}{10}$, yielding $\mathbb{E}[u_t] \ge \frac{7}{15}\cdot\frac{9}{16} - \frac{1}{10}\cdot\frac{7}{4} = \mathbf{7/80}$. $\blacksquare$

### 3.7 Expected-Cost Chord Reduction vs. Hard-Width Separation (R194–R197)

Under expected per-bit cost $cB + n(1 - 2^{B-n})$ ($0 < c < \gamma := 1 - 2^{-n}$) with delayed mode reveal $Z_{t-d}$ ($S$ switches, $M = \min(T, d(S+1))$), concavity gives $1 - 2^{B-n} \ge (1 - B/n)(1 - 2^{-n})$, reducing randomized width to KEEP/DROP against delayed switching comparators (Weinberger–Ordentlich 2002; Herbster–Warmuth 1998; Joulani et al. 2013; Wan et al. 2024) with minimax cumulative regret $\Theta(nM)$ (R194). Yet under **hard** per-item width caps $B < n$:
- R195 ($n=2, c=1/4, B=1$): hard active cost **$5/4$** vs. lottery **$1$**.
- R196 ($N$-word root, hard $K = \min(2^B, N)$, $\{0,j\}$ ticket prob. $a$, budget $c$): exact minimax error $1-\frac{1}{N}-ac\frac{N-2}{N}$ ($K=1$) and $1-\frac{K}{N}-a(1-\frac{1}{m})\min(c,\frac{m}{N})$ ($2\le K\le N, m=N-K+1$), giving **$1/8$** at $N=4, a=3/4, B=1$ via $\mathbf{1}\{X=0\}$ vs. lottery **$3/16$**, affine **$5/16$**, wrong-root **$1/2$**.
- R197 ($n=d+4$ bits, $T_j = (-1)^{A+BC+Z+j\cdot Y}$, $B=1$): $F = (-1)^{A+BC}$ achieves $(1-a)/2$ (**$1/8$** at $d=2, a=3/4$) vs. all $128$ affine codes (**$5/16$**), full/drop lottery (**$5/12$**), retuned wrong-root (**$1/4$**), and frozen wrong-root (**$1/2$**).

---

## 4. Global Law, Address Archive, and Routed One-Bit Reply (R198–R200)

In the signed linear production task, a fixed unknown global law $\theta \in \mathbb{F}_2^d$ persists across trials. After $r$ clean global rows leave a $k = d - r$ dimensional residual law $t \in \mathbb{F}_2^k$, each production root carries uniform signature $(b, w) \in \mathbb{F}_2 \times \mathbb{F}_2^k$ and target $Y = b \oplus w\cdot t \oplus Z$ with same-root late reference delivery probability $a$. After sealing $B$ bits, one paid post-seal law call returns $t\cdot \alpha$ for $\alpha \in \mathcal{M} \subseteq \mathbb{F}_2^k \setminus \{0\}$ ($L := 1 + |\mathcal{M}|$).

**Theorem 4.1 (Law–Address–Reply Separation; R198–R200).**
1. *(Universal safe archive; R198.)* *Zero error conditional on reference delivery under full late law completion requires and is attained by $B = k + 1$ bits against all nonlinear encoders (or $1 + \dim\mathrm{span}(\Theta-\theta_0)$ for non-affine $\Theta$).*
2. *(One routed reply; R199–R200.)* *Let $N = 2^k$ ($k\ge 1$), $K = \min(2^B, 2N)$, and $L = 1 + |\mathcal{M}|$. For $K \ge 2$, exact minimax (and pooled) error with one post-seal law reply is*
   $$R^*(B, \mathcal{M}, a) = \frac{1}{2}\!\left(1 - \frac{a \min(K, 2L)}{2N}\right),$$
   *and $1/2$ for $K=1$. Thus one **routed** reply with $B = k+1$ attains $(1-a)/2$, whereas one **fixed** pre-committed row ($L=2$) cannot when $k \ge 2$.*
3. *(Backup without late law vs. 1-bit bent completion; R198.)* *Without late law calls, even full raw backup achieves Bayes error $(1 - a\cdot 2^{-k})/2$; with full late law revelation and $B=1$, Bessel bounds pre-NULL bias by $2^{-k/2}$ (attained at even $k$ by bent signs $b \oplus \sum_{i=1}^{k/2} w_{2i-1}w_{2i}$).*

*Proof.* (1) Distinct $(b,w)$ disagree on some $t$, so colliding seals make law-only transcripts identical on that $t$; storing $(b,w)$ attains $B=k+1$. (2) Given delivered $Z$, each of $\le K$ archive labels chooses $\alpha \in \mathcal{M}$ and implements one affine predictor $c \oplus u \cdot t$ ($u \in \{0,\alpha\}$), giving at most $\min(K,2L)$ predictors matching $(b,w)$ with uniform-$t$ error $< 1/2$; attaining both signs on $q = \min(K/2, L)$ directions $\{0, u_1, \dots, u_{q-1}\}$ with private fair coin on uncovered $w$ achieves the exact bound for every fixed $t$. (3) Without late calls, only $w=0$ ($2^{-k}$ fraction) is determined under uniform $t$. With full late law revelation, $G_t(b,w) = (-1)^{b\oplus w\cdot t}$ are orthonormal, so Bessel gives $\sum_t |\mathbb{E}[S G_t]|^2 \le 1 \implies \min_t |\mathbb{E}[S G_t]| \le 2^{-k/2}$, attained at even $k$ by $2$-bit bent products. $\blacksquare$

| Global calls (early/late) | $B$ | Per-root call / header | Reference & law provenance | Exact error |
|---|---:|---|---|---:|
| $3/0$ | $1$ | none | known law, matched ref | $1/8$ |
| $1/0$ | $1$ | none | no late call; compatible-contrast code | $13/32$ mean ($1/2$ worst) |
| $1/2$ | $1$ | none | trusted completion; bent residual code | $5/16$ |
| $1/2$ | $3$ | none | trusted completion; full residual backup | $1/8$ |
| $0/0$ | $3$ | $1$ **routed** / 3-bit addr | address chosen after reading archive | $5/16$ |
| $0/0$ | $3$ | $1$ **fixed** / 3-bit addr | address committed before reading archive | $13/32$ |
| $0/0$ | $3$ | $1$ wrong-root law | ignored by safe fallback | $29/64$ |
| $0/0$ | $4$ | $1$ **routed** / 3-bit addr | full direction retained | $1/8$ |
| $0/0$ | $4$ | $1$ routed | wrong-root **production reference** | $1/2$ |

*(Supplemental `r200/audit.py` controls: R194 $4$ blind $3$-tick blocks Bayes regret $4$, worst $9$ over $464$ paths, relaxed escrow peak $6$ bits; R196 hard nonlinear $1/8$, mean-width $3/16$, wrong-root $1/2$; R197 nonlinear $1/8$, best affine $5/16$, wrong $1/4$. The R200 Priority Open Question—extending this interface to $\mathrm{BSC}(p)$ law returns under hard total budget $Q$, per-root cap $q$, and $W$ persistent learning bits—is resolved completely in Paper 05.)*

---

## 5. Subspace Read Exponents and Coupled Destructive Frontiers (R279–R303)

### 5.1 Synthesis and Analytical Pillars of Rounds R279–R300

| Round | Model & regime | Exact proved theorem / rate | Key finite witness / boundary |
|---|---|---|---|
| R279 | Cold-read parity on $k$-cube, $B$-bit archive, ref. $\kappa=a(1-2\eta)$ | Parseval + degree-$q$ Walsh bound: $\mathrm{Adv} \le \frac{\kappa}{2}\sqrt{\sum_{j=1}^{\min(q,B)}\binom{B}{j}/(2^k-1)}$; 1-read achieves $\Theta(\kappa\sqrt{B/2^k})$ | $k=3, B=2$: $1/4$ grid forces $\le 1/2$; $f_s=(-1)^{s\cdot P}g(T)$ attains $1/2$ |
| R280 | $q$ cold reads, $1\le q\le B\le k$, $k\ge 2q$ | Nonadaptive $q$-block partitioning attains adaptive order $\Theta_q(\kappa\sqrt{B^q/2^k})$ | $k=3, B=2$: $2$-read grid $\sqrt{3/7}$ gives zero gain over $1$-read ($1/2$) |
| R281 | Frozen permuted cells $(A,X,Y)$ vs. $(A,Y,X)$, $\le 2$ reads | Adaptive reading attains $1$; every nonadaptive pair scores $3/4$ | Redesigning to identity $(A,X,Y)$ makes $1$ read exact |
| R282 | Layout permutation $\pi$, $|C_i|$ candidates | Exact named-bit impossible for $|C_i|\ge 2$; exact unanimity costs $|C_i|$ reads | $d=4, q=2$: $3$ binary tickets suffice, $2$ impossible ($4 < 24$ leaves) |
| R283 | Balanced layout qualification $|C_i|\le q$ | Br\'egman permanent bound gives $K \ge \lceil\log_2(d!) - \frac{d}{q}\log_2(q!)\rceil$ | Tight at $d=4,6,8$ ($3,5,7$ tickets); $d=10$ in $8$–$9$ |
| R284 | Known layout posterior $p_j$, unit-cost fair cells | Top-$q$ fixed subset is Bayes optimal over all adaptive trees | Wrong-root calibration drops score to $1/2 + 1/(2d)$ |
| R285 | Unequal hard cell costs, budget $6$ | Unequal costs break R284: adaptive beats fixed | Weights $(2,2,4,3,3)$, costs $(1,1,4,2,2)$: $37/56$ vs. $9/14$ |
| R286 | Split address vs. reader repair, $32$ atoms | Two binary interventions separate layout, reader, and erased worlds | Layout $(32,16,32,16,16)$, reader $(32,16,16,32,16)$, erased $(32,16,\dots)$ |
| R287 | Crossed repairs ($00,10,01,11$), same-root reads | Proper subset reads on parity vs. uniform have identical likelihoods | Mixed $(16,16,16,32)$; reading all bits distinguishes distributed ($32$ vs. $16$) |
| R288 | Six-arm frozen-archive preregistration | Attribution logic for RAW, $00, 10, 01, 11$, WRONG arms | $[32,16,16,16,32,16]$ exact scoreboard; invariance alone is no certificate |
| R289 | Screened parity roots, open flag $\mathrm{Bern}(\pi)$, budget $B$ | Greedy completion maximizes $M \sim \mathrm{Bin}(\min(N,B-km),\pi)$; $\mathbb{E} M = \Theta(\Delta^{-2}\log(1/\alpha))$ | $16$-tape histogram $[1,7,8]$ verified in Python and Lean |
| R290 | Heterogeneous weak vs. strong screen | Optimal switch from completing weak to skipping for strong at $z=3/5$ | $z=1/2$: $7/10 > 13/20$; $z=25/34$: $261/340 > 25/34$ |
| R291 | Fault groups $Y_g = H \oplus C_g$, $C_g \sim \mathrm{Bern}(p)$ | Repeating same group caps error at $p$; $m$ distinct groups give majority tail | $p=1/4$: $5$ same-group $1/4$, $5$ groups $53/512$, $1$ grp $+3$ $\eta=1/8$ anchors $11/256$ |
| R292 | Preselected group configs $(Y,T)$, cost $c$ | Affinity $\beta = \mathbb{E}_T[2\sqrt{r(1-r)}]$, $I=-\log\beta$; optimal exponent $\max I/c$ | $p=1/8, \eta=1/4$: $1$ anchor stays $1/8$, $2$ flags drop to $7/64$ |
| R293 | Adaptive choice of complete symmetric groups | Midpoint martingale $Q_a \propto \sqrt{P_0 P_1}$ proves adaptive cannot beat $\max I_a/c_a$ | Partial-group $Y=0$ contingent anchor breaks zero-mean LLR |
| R294 | $3$ hypotheses, $4$ $\mathrm{BSC}(1/4)$ assays, budget $t$ | Backward induction shows exact adaptive gain at $t=4$ ($t \le 3$ ties) | $t=4$: adaptive mass $558$ ($93/128$) vs. best fixed $540$ ($45/64$) |
| R295 | Blind anchor routing $Y_i = X_i \oplus C_g$ | Blind joined logs have identical law; $m$ controlled sessions give $2^{-m}$ unresolved | Uncontrolled dual-anchor guessing scores $3/4$ |
| R296 | Single-session no-revisit $(P,C_0,C_1)$, budget $B$ | Exact Bayes & minimax error $2^{-\lfloor B/2\rfloor - 1}$ by residual min induction | Match trace on $(P,C_0)$ does not certify $g=0$ |
| R297 | Interleaved session revisits $(P,C_0,C_1)$ | Proof-only common law $Q$ ($P=C_0=C_1=D$) extends $2^{-\lfloor B/2\rfloor - 1}$ to interleaving | Suboptimal interleaved fixture gives $3/16$ vs. $1/8$ at $B=4$ |
| R298 | Global subspace intersection $I = S_0 \cap S_1$ | $Q$ uniform on $I$ yields Bayes error $\ge 2^{-D_B - 1}$ | Non-nested $n$-parity vs. $(n-1)$-parity makes $I$-bound vacuous |
| R299 | Budget-local common law $C_A = V_0(A)\cap V_1(A)$ | Trap-free telescoping gives $P_h/Q = 2^{-\sum(\dim V_h - \dim C)}$ | Trap witness $S_0=\{00,11\}, S_1=\{00,10\}$: prefix $1$ forces disagreement |
| R300 | Minimal adaptive linear separation, $t \le 2$ | $H_0=(A,A,0), H_1=(B,0,C)$: adaptive $1/8$ vs. fixed $1/4$ in one session | Disappears once independent sessions can open freely (R301) |

### 5.2 Strict Physical-Read Error-Exponent Gap (R301)

**Theorem 5.1 (Adaptive vs. Open-Loop Subspace Exponent Gap; R301).** *For odd $m \ge 3$, let $S_0 = \{0^{m+1}, 1^{m+1}\}$ and $S_1 = \{x \in \mathbb{F}_2^{m+1} : x_1 \oplus \dots \oplus x_m = 0\}$ ($x_0$ free). With projection deficit $d_h(A) := \dim(\mathrm{proj}_A S_h) - \dim(\mathrm{proj}_A S_0 \cap \mathrm{proj}_A S_1)$:*
1. *Every open-loop coordinate schedule of budget $t$ has exact Bayes error $2^{-(t - \lceil t/(m+1)\rceil) - 1}$, i.e., leading base-2 exponent **$m/(m+1)$** per read.*
2. *Every adaptive strategy has exponent at most $1$ (common all-zero stopped trace has probability $\ge 2^{-t}$ under both worlds), and an explicit depth-$m$ tree repeated across sessions attains exact leading exponent **$1$**. (At $m=3, t=3,6$: fixed $1/8, 1/32$ vs. adaptive $1/16, 1/128$.)*

*Proof.* For any nonempty subset $A \subseteq \{0,\dots,m\}$ of size $s$: if $s < m+1$ and $A$ omits a constrained slot $\{1,\dots,m\}$, $\mathrm{proj}_A S_1 = \mathbb{F}_2^s$ and $\mathrm{proj}_A S_0 \subseteq \mathrm{proj}_A S_1$ has $\dim 1$, giving $d_1(A) = s-1$; if $A=\{1,\dots,m\}$ or $A=\{0,\dots,m\}$, odd $m$ excludes $1^m \in \mathrm{proj}_A S_1$, leaving intersection $\{0\}$ and $\max_h d_h(A) = s-1$. Minimizing session count $r \ge \lceil t/(m+1)\rceil$ gives total deficit $t - \lceil t/(m+1)\rceil$ and open-loop error $2^{-(t-\lceil t/(m+1)\rceil)-1}$. For any adaptive tree, the common all-zero stopped trace ($0^{m+1} \in S_0 \cap S_1$) has probability $\ge 2^{-\sum |A_j|} \ge 2^{-t}$ in both worlds, bounding exponent by $1$. The depth-$m$ tree reads $x_1$: if $1$, reads remaining $m-1$ constrained slots ($0$ error since $1^m \notin \mathrm{proj}_{\{1..m\}} S_1$); if $0$, reads $x_0$ and $m-2$ remaining constrained slots, leaving unique common leaf $0$ with mass $1/2$ under $S_0$ and $2^{-m}$ under $S_1$ (`r301/Finite.lean: adaptiveCommonLeaf`). Repeating achieves exponent $1$. $\blacksquare$

### 5.3 Certified vs. Uncertified Destructive Frontiers (R302 & R303-A)

**Theorem 5.2 (Certified Multi-World Destructive Frontier; R302).** *When terminal $\mathrm{BSC}(\eta)$ quality $\eta$ is **authenticated**, the asymptotic achievable risk hull over hard-budget trees $g$ and crossover distributions $\nu_j$ is characterized by $\sum_j \int (1-h_2(x))\,d\nu_j \le R$ and $\mathrm{error}_w = \sum_j \int \mathbb{E}_{w,g}[\mathbf{1}\{J=j\}\min(x,\eta)]\,d\nu_j$.*

*Proof.* Typical messages ($\mathbb{P}(M=m) \ge 2^{-B-n\varepsilon}$, failing on mass $\le 2^{-n\varepsilon}$) satisfy $H(X\mid M=m) \ge dn - B - n\varepsilon$; subadditivity gives $\sum_{j,i}(1-h_2(x_{j,i}(m))) \le B+n\varepsilon$, conditioning on $m$ before $g_m$ is chosen; certified Bayes fusion yields $\min(x,\eta)$ (`r302/Finite.lean: numericalFusion`). Discretized Hamming rate-distortion subblocks attain the hull. (`r302/audit.py` demos: destruction $[1/2, 1/4, 0]$; noise tangent at $p=0.2, R=0.25$ gives **$0.147189267$** vs. $0.15$ literal vs. $0.20$ uniform.) $\blacksquare$

**Theorem 5.3 (Uncertified Polarity Breakdown, Vector Hull, and Matched-Pilot Regimes; R303-A1 & A2).**
1. *(Breakdown & Vector Hull; A1.)* *When $\eta_w \in [0,1]$ and polarity are **unauthenticated**, under a silent global flip ($w\in\{0,1\}$) R302's scalar $\min(x,\eta)$ falsely predicts $0$ at $B=0$, whereas every decoder incurs minimax risk **$1/2$** (sum of risks $= 1$; `CoupledDestructiveCore.lean: fusion_obstruction`). Replacing $\min(x,\eta)$ by the three undominated deterministic profiles—ignore ticket ($x$), follow ticket ($\eta_w$), reverse ticket ($1-\eta_w$)—yields the exact multi-world risk hull.*
2. *(Blind vs. Paired Pilot vs. Destructive Certification; A2.)* *For one $n$-bit bank $X$ under unknown polarity $W$, intact ticket $X_i \oplus W \oplus \mathrm{Bern}(\eta)$, and $m$ writer-known pilot bits with $\mathrm{BSC}(\zeta)$ tickets: blind/wrong-root gives $d(R) = h_2^{-1}((1-R)_+)$; paired matched pilots ($B \ge m, B/n \to R$) give the lower convex envelope of $\mathbb{E}_T\min(d(r), \eta + (1-2\eta)\rho(T))$; destructive certification burning fraction $\delta$ gives $\min_{\delta r_0 + (1-\delta)r_1 \le R}[\delta d(r_0) + (1-\delta)\mathrm{conv}(\min(d(r_1),\eta))]$. ($n=2, B=1, \eta=0$ $256$-archive enumeration: blind $1/4$, wrong-root $1/4$, clean paired **$0$**, noisy paired ($\zeta=1/8$) $1/8$, $B=0$ clean paired $1/2$.)*

*Proof.* (1) The same profile map governs all worlds compatible with a public prefix; applying R302's fiberwise bound per message yields the converse and subblock Hamming coding attains it. (2) Blind/wrong-root leaves target ticket independent of $(X,M)$; paired pilots grant $P^m$ in the converse so calibrated votes $T$ reduce to certified crossover $\eta + (1-2\eta)\rho(T)$, while sealing $P^m$ in $m$ archive bits attains the convex envelope; destructive certification splits rate across burned ($r_0$) and surviving ($r_1$) subblocks. $\blacksquare$

### 5.4 End-to-End Transfer of R301 Exponents and Persistence Cuts (R303-B & C)

**Theorem 5.4 (Coupled Destructive Cross-Bank Storage and End-to-End R301 Transfer; R303-B1 & B2).**
1. *(Three-call routing; B1.)* *When unlock burns uniform $D \in \{0,1\}$, reveals fair switch $U$, and diagnostic $j$ returns $W$ iff $j=U$, adaptive routing achieves exact asymptotic error $d(R)$ ($0$ at $R=1$ via $X_0 \oplus X_1$) against every nonlinear $B$-bit archive, vs. $\ge \frac{1}{4}d(R/2)$ for fixed diagnostic (hit $3/4$), $d(R/2)$ for target-only, and $(1-B/(2n))/2$ for literal subsets (survives $\eta \le 1/64$ helper noise). ($n=1, B=1$ $16$-archive enumeration: $0$ adaptive, $1/8$ fixed, $1/4$ target-only.)*
2. *(End-to-end exponent transfer; B2.)* *Replacing the diagnostic by $t$ coordinate reads across independent R301 sessions (odd $m \ge 3$) at $B=n$ and perfect helpers, **every** nonlinear $B$-bit archive $M$ satisfies*
   $$e_{\mathrm{route}}^*(t)\, d(1/2) \le e_{\mathrm{end\text{-}to\text{-}end}}^*(t) \le \frac{1}{2}\, e_{\mathrm{route}}^*(t),$$
   *attained by $X_0 \oplus X_1$. Hence R301's exponent separation (**$1$** vs. **$m/(m+1)$** vs. **$0$**) transfers identically end-to-end.*

*Proof.* (1) Granting surviving $X_{1-D}$ and $W$ gives $H(X_D\mid M, X_{1-D}, D) \ge n-B$, forcing $d(R)$, attained by $X_0\oplus X_1$ (`shielding`, `routed_read`). Fixed diagnostics miss with probability $1/4$ where $H(X_0,X_1\mid M)\ge 2n-B$ forces $d(R/2)$. (2) Conditional on $(M,D,i)$, $W$ is fair and independent of $(M,D,i)$, so any $t$-read routing rule has miss probability $\ge e_{\mathrm{route}}^*(t)$, and on misses the diagnostic transcript is independent of $(X_0,X_1)$, leaving archive error $\ge d(1/2)$; storing $X_0\oplus X_1$ achieves $0$ on hit and $1/2$ on miss, matching $\frac{1}{2}e_{\mathrm{route}}^*(t)$. $\blacksquare$

**Theorem 5.5 (Persistence-Cut State and Fair-Seed Bound; R303-C).** *Across a literal persistence cut carrying at most $2^W$ live deterministic states across $m \ge 2$ worlds ($B=0$) and at most $s$ pre-barrier fair seed bits, attaining the free convex hull requires $W = \lceil\log_2 m\rceil$ bits, and exact minimax risk is*

$$R^*(m, W, s) = \begin{cases} \dfrac{1}{2}\!\left(1 - \dfrac{\lfloor 2^s/m \rfloor}{2^s}\right), & 2^W \ge m, \\ \dfrac{1}{2}, & 2^W < m \end{cases}$$

*(e.g. $m=3$: $3/8$ at $s=2,3$; $11/32$ at $s=4,5$; $43/128$ at $s=6$, never attaining $1/3$ at finite $s$).*

*Proof.* With $< m$ reachable deterministic states at execution, at least one world has $\lambda_w = 0$ and risk $1/2$ (`fewer_seeds_than_worlds`); with $s$ fair seed bits, partitioning $2^s$ equiprobable atoms into $m$ classes caps the smallest class at $\lfloor 2^s/m\rfloor$ (`three_worlds_four_fair_seeds`), forcing $\min_w \lambda_w \le \lfloor 2^s/m\rfloor / 2^s$. $\blacksquare$

---

## 6. Lean 4.37.0 Verification Inventory, Exact Audits, and Fail-Closed Boundaries

All $25$ Lean 4.37.0 files across R279–R303 pass cloud CI (`lv5-dec18-lean-and-audit.yml`) with zero `sorry` and zero custom axioms:

| Lean module | Verified theorem names | Kernel-checked finite statement |
|---|---|---|
| `r279_cold_read_parity/Finite.lean` | `oneWitness`, `oneReadGrid` | $7$-query correlation magnitudes $[4,4,4,4,4,4,4]$; $7n^2 \le 128 \implies n \le 4$ |
| `r280_block_cold_parity/Finite.lean` | `oneWitness`, `oneReadGrid`, `twoWitness`, `twoReadGrid` | $2$-read Bayes numerators $[4,4,4,8,4,4,4]$; $7n^2 \le 192 \implies n \le 4$ |
| `r281_frozen_address/Finite.lean` | `pairScores`, `adaptiveScores` | Fixed pairs score $6/8$; adaptive routed scores $8/8$ on both targets |
| `r282_layout_qualification/Finite.lean` | `notIdentified`, `oppositeIsAmbiguous`, `agreementIsIdentified` | Non-identifiability across layouts; exact unanimity/abstention witness |
| `r283_permanent_qualification/Finite.lean` | `d4`, `d6`, `d8`, `d10` | Br\'egman bounds $2^k (q!)^2$ bracketing $d!$ for $d=4,6,8,10$ |
| `r284_layout_bayes/Finite.lean` | `exchange` | $\|z+b\| + \|z-b\| = 2\max(\|z\|, b)$ for integer weights ($b \ge 0$) |
| `r285_unequal_cold/Finite.lean` | `fixedBest`, `adaptiveBest` | Hard budget $6$: fixed $128$ vs. adaptive $144$ ($9/14$ vs. $37/56$) |
| `r286_attribution_panel/Finite.lean` | `panelCorrect` | $3$-world $\times$ $5$-path scoreboard ($32$ atoms) |
| `r287_crossed_attribution/Finite.lean` | `crossed`, `jointCoverage` | $4$-arm crossed repair $[16,16,16,32]$ and full-parity $[16, 32]$ |
| `r288_qualification_protocol/Finite.lean` | `exactCounts` | $6$-arm preregistered scoreboard $[32,16,16,16,32,16]$ |
| `r289_screened_completion/Finite.lean` | `counts` | $16$-tape completion histogram $[1,7,8]$ at budget $7, k=2$ |
| `r290_heterogeneous_screen/Finite.lean` | `reversal` | Switch between finish ($238, 250$) and pass ($221, 261$) |
| `r291_common_offset/Finite.lean` | `counts` | Majority error numerators ($106$ for $5$ groups, $22$ for $3$ anchors) |
| `r292_anchor_exponent/Finite.lean` | `counterexample` | Anchor error counts $1, 4, 14$ for $a=0,1,2$ at $7:1$ odds |
| `r293_adaptive_group_exponent/Finite.lean` | `midpointFirst`, `midpointContinue`, `asymmetric` | Midpoint identities ($9=3^2$, $36=6^2$) and asymmetric $9 < 12$ |
| `r294_three_hypotheses/Finite.lean` | `adaptiveCounts`, `fixedFour` | Adaptive masses $[6,30,126,558]$ vs. $t=4$ fixed $[432,540,504,540]$ |
| `r295_blind_anchor_routing/Finite.lean` | `exactlyTwo`, `differingDirectZero` | Exact $2$-out-of-$4$ certification truth table and mismatch filter |
| `r296_single_session_read/Finite.lean` | `twoReadBudget`, `threeReadBudget`, `smallDenominators` | $\lfloor(b-2)/2\rfloor + 1 = \lfloor b/2\rfloor$ and powers $2^{\lfloor b/2\rfloor + 1}$ |
| `r297_interleaved_lineage/Finite.lean` | `localAll` | Local subset multiplicity $\ge 2$ ($\|A\|=1$) or $\ge 1$ ($\|A\|\ge 2$) |
| `r298_linear_overlap/Finite.lean` | `threeReadProjected` | $4$-coordinate parity projections $[[8,8],[8,8],[8,8],[8,4]]$ |
| `r299_projected_overlap/Finite.lean` | `firstBoth`, `sharedProjection` | $S_0=\{0,3\}, S_1=\{0,1\}$ prefix $[0,1]$ vs. intersection $[0]$ |
| `r300_linear_adaptivity/Finite.lean` | `fixedMass`, `adaptiveMass` | Fixed $[2,2,2]$ vs. adaptive $[1,2,2]$ error mass |
| `r301_read_error_exponents/Finite.lean` | `adaptiveCommonLeaf`, `largerSupport` | $m=3$ common leaf $[0]$ out of $8$-element $S_1$ support |
| `r302_destructive_archive_frontier/Finite.lean` | `numericalFusion` | $\min((16-x)(16-e),xe) + \min((16-x)e,x(16-e)) = 16\min(x,e)$ |
| `r303/CoupledDestructiveCore.lean` | `fusion_obstruction`, `certified_fusion`, `shielding`, `routed_read`, `fewer_seeds_than_worlds`, `three_worlds_four_fair_seeds` | Blind flip sum $=2$; known-polarity XOR inversion; $X_0\oplus X_1$ shielding; gated routing; pigeonhole $n_0+n_1+n_2 \le 2, 4$ |

Exact stdlib Python audits for `r140/harness.py`, `r141/reproduce.py`, `r150/replay.py`, `r185`–`r191/audit.py`, `r195/audit.py`, `r200/audit.py`, `r301/audit.py`, `r302/audit.py`, and `r303/audit.py` reproduce their pinned JSON digests byte-for-byte.

**Literature attribution and empirical firewall.** Per R195 and R303, classical pillars explicitly credited without priority claims include Blackwell (1951, 1953), Shannon (1959), McEliece–Posner (1971), Ahlswede (1971/2006), Ahlswede–Cai (2006), Smallwood–Sondik (1973), Slepian–Wolf (1973), Witsenhausen (1976), Lov\'asz (1979), Heegard–Berger (1985), Radhakrishnan (1997), Orlitsky–Roche (2001), Koulgi–Tuncel–Regunathan–Rose (2003), Kuzuoka–Kimura–Uyematsu (2008), Permuter–Weissman (2011), Nitinawarat–Atia–Veeravalli (2013), Tamo–Barg (2014), and delayed online learning (Weinberger–Ordentlich 2002, Herbster–Warmuth 1998, Joulani et al. 2013, Wan et al. 2024). Physical RF/I/Q evaluation and native Qwen/LLM empirical evaluation remain unexecuted behind the fail-closed structural manifest and blinded root-level qualification gates of R191–R193; no physical waveform experiment, hardware energy measurement, or native Qwen/LLM empirical run is claimed.
