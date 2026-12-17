# EM-FloatFormer — From Physics-Native Electromagnetic Receivers to Resource-Bounded Causal Memory & Formal Lean 4 Verification

> **全仓库已于 `main` 完成统一整合**：原本分散在 **697 条独立研究分支** 上的全部论文、Lean 4 形式化证明、连续复数 I/Q 物理实验、真实 SDR 实采与大模型宿主诊断，现已 **100% 无损合入 `main`**（`0` 条遗留未合入分支，共 **16,400+ 文件 · 697 个 `research/` 专题 · 5 大论文集 / 16 份 PDF · 3,211 个 `.lean` 形式化文件 · 17 份 CI 工作流**）。打开 `main`，即可一键直达每一项成果。

> **Research Boundary & Scientific Integrity Statement**
> 本仓库是面向科研的开源理论与实证项目，涵盖**纯合成与公开民用 QPSK/OFDM/SDR 只接收基带基准、预训练大模型物理接口诊断、信息论极限证明与 Lean 4 内核形式化**。仓库**不包含**任何雷达、电子战、干扰发射、硬件发射控制或真实通信隐私流量数据。我们**同等公开所有阴性结果、止损门禁与反例**——事实上，本项目每一次真正的架构突破，都是由前一步诚实止损的阴性边界直接逼出来的。

---

## 快速导航 · Quick Navigation

| 你想看什么 | 直接点击（均在 `main` 内） |
|---|---|
| **整条研究路线全景图（下文）** | [全景依赖图](#一全景成果图研究路线如何一步步生长与互锁) · [成果互连机制](#二不同成果是如何互相连接互相支持的) · [七大纪元拆解](#三七大纪元核心成果全景按因果演化排序) |
| **全部论文与 PDF（5 大论文集 · 16 份 PDF）** | [论文总表](#四全部论文与-pdf-总览点击直读) · [`papers/lv5-dec13/`](papers/lv5-dec13/README.md) · [`papers/reversible-clock/`](papers/reversible-clock/retention-recomputation.pdf) · [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md) · [`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md) · [`papers/payload_reconstruction_phase_consistent_assimilation/`](papers/payload_reconstruction_phase_consistent_assimilation/README.md) |
| **最新主线突破（Stage 18 $\to$ Stage 19）** | [Stage 18 `B-Struct + 8L LoRA` 16/16 突破](research/stage18_operator_host/README.md) · [Stage 19 LV5 92-定理 Lean 4 桥接与 19/19 连续 I/Q 门禁](research/stage19_lv5_bridge/README.md) · [1-to-1 文字$\leftrightarrow$Lean 溯源矩阵](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md) |
| **LV5 未知世界安全遗忘开放课题（13+ 轮）** | [`research/lv5-open-dec17/README.md`](research/lv5-open-dec17/README.md) · [Hermite 根二阶边际律 `MARGINALS.md`](research/lv5-open-dec17/intervention/MARGINALS.md) · [高阶矩不可辨识与校准墙 `MOMENTS.md`](research/lv5-open-dec17/information/MOMENTS.md) · [共同出错参考仪 `FALLIBLE_REFERENCE.md`](research/lv5-open-dec17/adaptation/FALLIBLE_REFERENCE.md) |
| **全库 697 专题总索引 & 进展日志** | [全部 697 个研究目录总览](docs/COMPLETE_RESEARCH_CATALOG.md) · [机器可读合并清单](docs/BRANCH_INTEGRATION_MANIFEST.json) · [阶段研究进展](docs/RESEARCH_PROGRESS.md) · [长期路线图](docs/LONG_TERM_RESEARCH_PLAN.md) · [报告与取证总索引](docs/reports/INDEX.md) |

---

## 一、全景成果图：研究路线如何一步步生长与互锁

EM-FloatFormer 不是一堆彼此孤立的论文或“公共题库抽卡”，而是一条**“物理工程撞墙 $\rightarrow$ 提炼原生数学问题 $\rightarrow$ Lean 4 核验锁死边界 $\rightarrow$ 反哺下一代架构与止损门禁”**持续滚动的双向闭环主线。

下面这张全景图展示了全部 **七大研究纪元（Epoch I $\to$ VII）** 之间的真实因果演化与双向支撑关系：

```mermaid
flowchart TD
    E1["Epoch I: 物理原生接收机地基<br/>P1-P12 · Pluto/CTTC/SDR 实采<br/>Payload Reconstruction 论文"]
    E2["Epoch II: 延迟查询与反馈加权<br/>Stage 1-7 · LateQueryCache<br/>TriangularGaussian / UniversalToolkit"]
    E3["Epoch III: M1-M9 纯数与信息论前沿<br/>Stage 8 (117条 Lean4) · Dec02-Dec08<br/>2篇基础论文: 有限7/8 vs 连续1跃变"]
    E4["Epoch IV: 大模型几何障碍剖析<br/>Stage 9-12 · C1-C5 (139条 Lean4)<br/>RMSNorm饱和 · 单纯形鞍点 · U1相位盲性"]
    E5["Epoch V: LV5 因果记忆理论大系<br/>Zenodo可逆时钟 · LV5五篇论文01-05<br/>300+ Dec06-Dec15 专题分支"]
    E6["Epoch VI: 开放信号宿主实证长征<br/>Stage 13-18 · V2-A..J · V37-V50<br/>Stage 18 Test X: B-Struct + 8L LoRA 16/16"]
    E7A["Epoch VII-A: LV5 未知世界安全遗忘<br/>research/lv5-open-dec17 (13+轮)<br/>Hermite根二阶律 · 校准墙 · 共同出错参考仪"]
    E7B["Epoch VII-B: Stage 19 LV5 工程与形式化闭环<br/>research/stage19_lv5_bridge (92条 Lean4.36)<br/>19/19连续I/Q B0门禁 · 云端CI 5/5绿灯"]

    E1 -->|"多窗口压缩逼出: 问前该记住什么?"| E2
    E2 -->|"Stage 7 暴露功效盲区与 M1-M9 障碍"| E3
    E3 -->|"物理极限锁死 -> 尝试直连预训练 LLM"| E4
    E3 -->|"延迟查询与状态成本演化为因果记忆普遍律"| E5
    E4 -->|"C3指导S_absorb逃鞍点; C5定义POWER_68与B0"| E6
    E5 -->|"Stage 15/16 四进程OS隔离基准实证 LV5"| E6
    E5 -->|"追问: 未知世界+副作用干预下如何安全遗忘?"| E7A
    E6 -->|"B0+B-Struct单窗打通 -> 迈向多帧流式与审计"| E7B
    E7A -->|"补齐92条核心Lean4 + 翻译至连续I/Q与B0"| E7B
    E7B -.->|"反哺 Stage 19: 漂移翻转判据 / 三重审计闸门 / k=3全纯槽位税"| E6
```

---

## 二、不同成果是如何互相连接、互相支持的？

如果只看目录列表，外人可能会疑惑：**为什么一个做无线电/电磁基带神经网络（EM-FloatFormer）的仓库，里面既装了真实 SDR 信号和 `Qwen3.5-4B` 微调，又长出了一整套“因果记忆、安全遗忘、Hermite 多项式根与 3,211 个 Lean 4 文件”？**

答案只有四条，全都在本仓库里有可复现的代码与证明链条直接咬合：

### 1. 工程痛点 $\longrightarrow$ 逼出原生数学（为什么物理接收机会长出 LV5 因果记忆理论？）
- 在 **Epoch I（P1–P12）** 做复数 OFDM/QPSK 接收机时，我们发现真实无线电不是一次性离线批处理：接收机必须在**未来要解调哪一帧、会遭遇什么相位参考漂移或突发丢失尚未揭晓之前**，先将昂贵的连续 I/Q 波形压缩封存。
- 这直接逼出了 **Epoch II–III（Stage 1–8 `M1–M9`）** 的核心理论问题：*“在知道问题之前，接收机最少要记多少比特？”* 由此诞生了 [`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md) 与 [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md)（证出无丢番图假设下固定有限查询斜率 **`7/8`** 对连续查询斜率 **`1`** 的锐利相变跃变）。
- 进一步把单次封存推向**跨时刻更新、破坏性重扫、不可逆修正与未知环境规律 $\theta$**，就自然生长出了 **Epoch V & VII（LV5 因果记忆五篇论文 + Zenodo 可逆时钟论文 + `lv5-open-dec17` 开放课题）**。

### 2. 纯数定理 $\longrightarrow$ 变成工程手术刀与算力剪枝器（理论如何反哺 EM-FloatFormer？）
本仓库几乎每一组核心定理，证完后都立刻翻译成了架构改动、防捷径铁门或零浪费 GPU 止损规则：
- **`Stage 8 M1–M9` $\to$ 消灭盲目烧卡**：导出精确非渐近统计功效样本量（`N* = 131,072 / 262,144`）与 3-tier GLS 协方差正交外科修正（$C_{\mathrm{new}}\Sigma_0 q=0$），把 `4B -> 9B -> 27B` 单卡预算压死在 `3.36 CU` 以内。
- **`Stage 12 C1`（RMSNorm 饱和）与 `C3`（单纯形鞍点） $\to$ `S_absorb` 零改动破局**：`C3` 证明了球面-平方单纯形的顶点梯度死亡机制，直接催生了 Phase 2 V2-I 的 `S_absorb` 重参数化——零架构改动、零增参，在 `{v2i_s3, C25} × {AMP, C5} × 5 种子` 共 **20/20** 次拟合中 100% 脱离旧式崩溃。
- **`Stage 12 C5`（$U(1)^d$ 相位盲性） $\to$ `POWER_68` 铁门与 `B0` 物理相干算子**：`C5` 证明任何只依赖对角/逐点功率的接口天生看不见相对相位，这直接定义了 Stage 15–18 全线的逐字节等功率负控 **`POWER_68`**，也直接催生了无问题 $U(1)$ 物理相干算子 **`B0`**（`extract_prompt_blind_operator_state`）。
- **`Stage 16–17` 阴性解耦 $\to$ `Stage 18` `B-Struct + 8L LoRA` 16/16 破壁**：Stage 16 证伪了冻结宿主逐词元桥接（`0/64`），Stage 17 证伪了原始 I/Q 直喂 3.15M LoRA（`13/64`，正反翻转 `13:11` 学不出双线性复内积 $\operatorname{Im}(u^\dagger v)$）及无思考冻结读出；四象限排除到最后一个象限后，Stage 18 Test X 用 **`B0` 结构化物理表 `B-Struct` + 8 层 3.15M 全注意力 LoRA** 一次性跑出未见开发集 **`16/16` 严格满分（`96/96`、`POWER_68 = 0/16`、`loss = 0.0001`、0.15s/query）**。
- **`LV5 Round 1/6/7/8` $\to$ `Stage 19` 三重生产反哺**：
  1. 共享本振漂移下同 SNR/同采样预算的**早/晚校准翻转相变**（解析 `0.6784 rad` vs `B0` 实测 `0.7042 rad`）与**私有随机时机破界**（最坏误差从 `23.23%/15.37%` 压至 `12.30%`）；
  2. 面向 Stage 19 评估线的**三重防自欺审计闸门**（`B-Struct` 零元数据泄漏校验 + 共同出错参考仪 `0%` vs `20%` 日志全同盲点拦截 + 计费序贯盲审保守包络）；
  3. Round 8 **Hermite 根二阶律**（$r_1=0 \to r_2=1$）精准映射到 `B0` 槽位压缩：**$k=2$ 两体相干无 $\sqrt{n}$ 税，跨入 $k=3$ Bargmann 规范不变三角全纯瞬间触发 $+\sqrt{n V_{\max}}$ 存储税**。

### 3. Lean 4 形式化 + 预注册盲测 $\longrightarrow$ 双重防自欺闭环
- 复杂的多层信息论与几何推导极易在边界条件上出错；本仓库累计落盘 **3,211 个 `.lean` 文件**（其中 Stage 7/8/12/14/19 核心套组均在 **Lean 4.36.0 + Mathlib4 `fc4f59e5`** 下经 `-DwarningAsError=true`、零 `sorry`/`admit`/`native_decide`、仅标准三公理 `{propext, Classical.choice, Quot.sound}` 核验并接入 GitHub Actions 云端 CI）。
- 与此同时，所有关键实验均执行**先冻结预测 JSON 与 SHA-256、再跑独立新种子留出测试、绝不拿旧表回放充当新测**的强证伪契约。

---

## 三、七大纪元核心成果全景（按因果演化排序）

### Epoch I · 物理原生电磁接收机地基与真实 SDR 实采（`2026-11-14 → 11-26`）
> **核心问题**：神经网络直接处理复数基带 I/Q 时，如何把物理对称性与信道结构编码进模型，并在真实硬件实采上对抗经典信号处理基线？

- **P1–P3 合成 OFDM/QPSK 基准与机理审计**：[`P1B_REPORT.md`](P1B_REPORT.md) · [`P1E_REPORT.md`](P1E_REPORT.md) · [`P2_FINAL_AUDIT.md`](P2_FINAL_AUDIT.md)（P2 2,060 参相位等变 FIR 以 `6.347% / 7.374%` BER 严格胜过 38k 参 P1 CNN `6.574% / 8.323%`，同时诚实披露仍弱于特权 DFT-8）· [`P3_A_MECHANISM_REPORT.md`](P3_A_MECHANISM_REPORT.md) · [`P3B_REPORT.md`](P3B_REPORT.md) · [`P3C_REPORT.md`](P3C_REPORT.md)
- **P4–P12 动态多径载荷重构与相位一致码字同化**：[`p4/`](p4) – [`p12/`](p12) · 20 页完整论文 **[`papers/payload_reconstruction_phase_consistent_assimilation/`](papers/payload_reconstruction_phase_consistent_assimilation/README.md)**（[PDF](papers/payload_reconstruction_phase_consistent_assimilation/EM_FloatFormer_Manuscript.pdf)）
- **真实 SDR 硬件与公开射频实采**：[`research/realdata_pluto_qpsk/`](research/realdata_pluto_qpsk) · [`research/realdata_cttc_qpsk/`](research/realdata_cttc_qpsk) · [`research/realdata_sdr_ofdm/`](research/realdata_sdr_ofdm) · [`research/realdata_ofdm_stress_and_theory/`](research/realdata_ofdm_stress_and_theory)（Pluto / USRP X310 实采、8-bit 旋转约束编码器首符号 `69.30%` vs 手工 `68.95%`）

---

### Epoch II · 延迟查询缓存、反馈加权与早期 Lean 4 形式化（`2026-11-23 → 11-30`）
> **核心问题**：当接收机必须先封存观测、后面对延迟揭示的查询和顺序反馈时，最小记忆与反馈增益的精确理论边界在哪里？

- **Stage 1–4 相位缓存与数学先导**：[`stage3-third-window-ministral/`](stage3-third-window-ministral) · [`research/stage3b_math/`](research/stage3b_math) · [`research/stage3c/`](research/stage3c) · [`research/stage4_math_and_design/`](research/stage4_math_and_design) · [`research/fourphase_memory_pilot/`](research/fourphase_memory_pilot)
- **延迟查询缓存前沿**：[`research/late_query_cache/`](research/late_query_cache)（波场倏逝模态 $L^3/3$ 逆注水、计算受限读出维数膨胀、观测 vs `do`-干预因果缓存溢价、顺序再压缩 $|\lambda|=1$ Jordan 块 $\Omega(t^{k-1})$ 遗忘相变）
- **Stage 7 反馈加权测度论 Lean 4**：[`research/stage7_feedback_weighting/`](research/stage7_feedback_weighting)（无 Borel 策略可微假设的三角高斯自适应后验平方风险分解、秩截断注水谱理论、四分之一圈泄漏见证）
- **通用数学工具箱**：[`research/universal_math_toolkit/`](research/universal_math_toolkit)（非交换时变线性状态空间精确轨迹归因望远镜恒等式、商调和筛、最大测度剔除与曲线关联逆）

---

### Epoch III · Stage 8 `M1–M9` 纯数与信息论前沿大收官（`2026-12-01 → 12-08`）
> **核心问题**：把制约延迟查询缓存与电磁混淆辨识的 9 个核心开放数学难题（`M1–M9`）彻底证死并形式化，直接导出零浪费最优实验协议。

- **Stage 8 数学闭环总报告与 Lean 4.36.0 套件**：[`research/stage8_math_optimal/REPORT.md`](research/stage8_math_optimal/REPORT.md)（5 个 Lean 4.36.0 模块共 `6,848` 行、**117 条根定理**零 `sorry` 标准三公理核验 + 4 套零反例数值证伪器）：
  - **`M1–M4`**：无丢番图假设下证明任意固定有限实查询集斜率恒为 **`7/8`**，连续查询集 $Q=[0,1]$ 斜率恒为 **`1`**（两条独立无傅里叶证明 + $\sigma=\kappa r$ 边界常数陷阱），且精确锁死次阶项 $\frac{1}{2}\log_2\log_2(1/\varepsilon)$ 不可消去；
  - **`M5–M7`**：去对数统一读出界 $N r^2 \sqrt{S+1}\ge c$、零根号紧 BSS 重放池 $r(\sqrt{K}+1)^2$（精确主常数 `1.000`）、严格均匀乘积先验 + 联合 $C^\infty$ 传感器的 Carleman $\kappa>1$ 超多对数自适应分离；
  - **`M8–M9`**：4 级二元 Wyner–Ziv 层次、隐藏溯源的 BPSK 四阶混合累积量破缺（$-2\rho\sigma_s^4$）、7 参数电磁混淆全阶非线性 QPSK $K=4$ 歧义曲线与**协方差正交外科修正**（$C_{\mathrm{new}}\Sigma_0 q=0$）。
- **同期两篇完整独立论文** + `Dec02/Dec03/Dec08` 深度闭环分支群：
  - **[`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md)**（《在知道问题之前，接收机该记住什么？》，中英文双语 PDF）
  - **[`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md)**（*How Much Memory Does a Continuum of Queries Require?*，PDF + LaTeX）
  - [`research/m2_m3_exact_frontier/`](research/m2_m3_exact_frontier) · [`research/u1_shared_evidence/`](research/u1_shared_evidence) · [`research/one_bit_evidence_routing/`](research/one_bit_evidence_routing) · [`research/prefix_routing_dynamics/`](research/prefix_routing_dynamics)

---

### Epoch IV · 大模型几何解剖与 Stage 12 `C1–C5` 五大障碍定理（`2026-12-01 → 12-06`）
> **核心问题**：把原生电磁观测接入预训练大语言模型（`Qwen3.5-4B` 等）时，为什么朴素线性注入屡屡失效？障碍究竟长在哪些精确几何与代数定理上？

- **Stage 9–11 宿主解剖与观测到算子架构**：[`research/stage9a/`](research/stage9a) · [`research/stage9b_4b_dissection/`](research/stage9b_4b_dissection) · [`research/stage9b_sdr_soft_routing/`](research/stage9b_sdr_soft_routing) · [`research/observation_to_operator/`](research/observation_to_operator) · [`research/stage10/`](research/stage10) · [`research/stage11_pilot/`](research/stage11_pilot)（Tier 2 P3 杠杆未达标诚实止损 `STOP_P3_LEVERAGE_FAILED`）
- **Stage 12 `C1–C5` 五大理论瓶颈 Lean 4.36.0 机检证明**（[`research/stage12_math/`](research/stage12_math)，总计 `12,359` 行、**139 条定理** + 云端 CI 证书 [`docs/ci_certs/stage12_math/`](docs/ci_certs/stage12_math)）：
  - [`C1_RMSNormSaturation.lean`](research/stage12_math/formal/C1_RMSNormSaturation.lean)（RMSNorm 射线饱和两点乘积律与配对正交基等距压缩）
  - [`C2_NumeralManifold.lean`](research/stage12_math/formal/C2_NumeralManifold.lean)（数字符号流形重构障碍与重心插值）
  - [`C3_SimplexSaddleSoftmax.lean`](research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean)（球面-平方单纯形鞍点与顶点梯度死亡 vs Softmax 凸性）
  - [`C4_WriteCollisionWindow.lean`](research/stage12_math/formal/C4_WriteCollisionWindow.lean)（跨原语写碰撞与窗塌缩）
  - [`C5_PhaseBlindCoherentLift.lean`](research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean)（对角算子 $U(1)^d$ 相位盲性四路等价刻画与 $3d-2$ 图表探测极小性）

---

### Epoch V · LV5 因果记忆理论大系与 Zenodo 预印本群（`2026-12-06 → 12-15`）
> **核心问题**：超越单次静态编码，有限资源智能体在跨时刻递归更新、破坏性读取、预算交换、因果截断与零伤害在线修正中，遵循哪些精确极限？

- **Zenodo 已发布预印本（2026-12-16）**：**[`papers/reversible-clock/retention-recomputation.pdf`](papers/reversible-clock/retention-recomputation.pdf)**（可逆时钟保留与重算边界，源码与演进见 [`research/reversible-clock/`](research/reversible-clock)）
- **LV5 五篇完整论文草案**（[`papers/lv5-dec13/README.md`](papers/lv5-dec13/README.md)，均含 Markdown / 独立 HTML / SHA-256）：
  1. [`01-online-memory.md`](papers/lv5-dec13/01-online-memory.md) — *Online Memory Beyond Predictive Rank*（实预测秩同为 2，Markov 需 2 态 vs 两硬币混合精确需 $\lfloor T/2\rfloor+2$ 态；均值误差与等后验约束下呈现 $3$ vs $\Theta(\sqrt{T})$ vs $T/4+O(\sqrt{T})$ 三级分离）
  2. [`02-active-evidence.md`](papers/lv5-dec13/02-active-evidence.md) — *What survives a destructive read?*（破坏性读取下将匹配障碍压至 $p+1$ 前缀；31 位 8 个 1 朴素下界 14 vs 精确最优 **125**，未重扫 $m$ 位由 2 标签跃升至 $\binom{m}{\lfloor m/2\rfloor}$）
  3. [`03-freshness-budgets.md`](papers/lv5-dec13/03-freshness-budgets.md) — *When does seeing the next symbol count twice?*（四元三值符号上两类预算同为最坏成功率 $29/54$，却在两个同质量固定事件上呈现全正强度逆序）
  4. [`04-causal-composition.md`](papers/lv5-dec13/04-causal-composition.md) — *What Must Survive a Memory Cut?*（有限因果系统最小记忆替换精确充要条件 + 有序代价下全上下文精确最多翻倍定理）
  5. [`05-safe-revision.md`](papers/lv5-dec13/05-safe-revision.md) — *The Price of Never Writing a Wrong Bit*（无中间伤害零时间惩罚等价于任意三目标字逐坐标多数闭合；一般转换峰值写速率 $T/\log_A T$）
- **300+ 细粒度理论与证书分支合集**：涵盖 `Dec05–Dec10` 观测耦合/溯源审计/校准/记忆专题群、`causal-*` 因果记忆核验集，以及 `Dec14–Dec15` 22 条深化扩展（如 [`research/lv5-resource-realization-dec14/`](research/lv5-resource-realization-dec14)、[`research/lv5-pair-reset-robust-switch-dec14/`](research/lv5-pair-reset-robust-switch-dec14)、[`research/lv5-memory-measurement-exchange-dec14/`](research/lv5-memory-measurement-exchange-dec14) 等，全清单见 [`docs/COMPLETE_RESEARCH_CATALOG.md`](docs/COMPLETE_RESEARCH_CATALOG.md)）。

---

### Epoch VI · 开放电磁信号宿主实证长征与 Stage 18 `B-Struct` 突破（`2026-12-06 → 12-17`）
> **核心问题**：在不作弊、不泄密、死守 `POWER_68` 等功率负控与未见间距/别名泛化的铁律下，真实大语言模型（`Qwen2.5-0.5B / 3B / Qwen3.5-4B`）到底怎样才能真正读懂原生电磁相干关系？

- **Stage 13–14 & `V2-A..V2-J` 开放信号前端与容差自动机**：[`research/stage14_open_signal/`](research/stage14_open_signal)
  - `V2-I` 通过 `S_absorb` 重参数化达成 `20/20` 逃离鞍点崩溃；
  - `v2j_c` 补齐四套纯 `Init` Lean 4.36.0 容差自动机紧界（[`ForkRank.lean`](research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean) 任意阶 $\binom{N-m+1}{2}$、[`RingPeriod.lean`](research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean) 2 色 vs $2^{v_2(N)}$ 无界分离、[`CacheColors.lean`](research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean) 3 固定商 vs 2 在线、[`ProductWord.lean`](research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean) 非互素双机 $pq$ 紧界）。
- **Native I/Q `V37–V50` 与 Stage 15–16 三轨协同实证**：[`research/emf-v42-v43-codex-dec15/`](research/emf-v42-v43-codex-dec15) · [`research/emf-v44-v50-dec16/`](research/emf-v44-v50-dec16) · [`research/stage15_track_ca/README.md`](research/stage15_track_ca/README.md) · [`research/stage16_three_tracks/README.md`](research/stage16_three_tracks/README.md)
  - A100/L4 BF16 证实前端信息无损直达末层（解析逆 `100%`），但冻结宿主零样本与逐词元线性桥接在 `0.5B / 3B / 4B` 上全数停在 `ln 2` 底线（`0/64`）；
  - Track 3 落地 **LV5 四进程 OS 隔离基准**（`N=4,000`/工况、6/6 故障注入 fail-closed、$q=0.02/0.10/0.25$ 精确复现 `2b+1` vs `3b` 理论交叉与 TOST 等效区）。
- **Stage 17 $2\times 2$ 瓶颈彻底解耦（L4 BF16，`8.50 CU`）**：[`research/stage17_route_ab/README.md`](research/stage17_route_ab/README.md)
  - 解锁 8 层 3.15M 全注意力 LoRA 直读原始 I/Q 仅得 `13/64`（精确分解双对 `13` vs 双反 `11` vs 未翻转 `40`，$p=0.8388$），证实标准梯度难以从原始 I/Q 自发学会跨突发双线性复内积 $\operatorname{Im}(u^\dagger v)$；而无问题物理算子 `B0` 接冻结无思考宿主亦卡在单步读出。
- **Stage 18 预注册止损 + `B-Struct + 8L LoRA` 历史性突破（L4 BF16，`5.00 CU`）**：[`research/stage18_operator_host/README.md`](research/stage18_operator_host/README.md) · [`stage18_summary.json`](research/stage18_operator_host/results/colab_bf16/stage18_summary.json)
  - 预注册早停门禁诚实截停 `B-Cont` 连续槽与 `128`-token 思维链截断；
  - 探索性 **Test X** 首次打通 **`B0` 无问题结构化物理表 `B-Struct` + 8 层 3.15M 全注意力前缀门控 LoRA**（`nothink`，单查询 `0.15s`）：拟合 `16/16`、**未见开发集 `16/16`（`96/96` 逐题全满）**、**`POWER_68 = 0/16`**、`loss = 0.0001`，正式晋升 Stage 19 生产主候选！

---

### Epoch VII · LV5 未知世界安全遗忘与 Stage 19 形式化/工程闭环（`2026-12-17`）
> **核心问题**：单窗 `B0 + B-Struct LoRA` 跑通之后，当智能体进入**未知漂移规律、延迟揭示任务、主动校准带副作用**的真实开放电磁世界，它必须知道多少关于世界的事，才能安全遗忘过去？

- **LV5 开放研究课题 13+ 轮深度理论推进**：[`research/lv5-open-dec17/README.md`](research/lv5-open-dec17/README.md)
  - 围绕 `information/`、`intervention/`、`adaptation/` 三大支柱接连证出：同香农信息下的遗忘分离、私有随机校准时机破界、反演平面 3 阶与增长阶 $\Theta(q/\log q)$ 统计全同下的 $2^{q+o(q)}$ 全样本校准墙（[`MOMENTS.md`](research/lv5-open-dec17/information/MOMENTS.md)）、跨阶段“更精准反而不可行”组合定理（[`COMPOSITION.md`](research/lv5-open-dec17/adaptation/COMPOSITION.md)）、外部元数据隐藏税（[`METADATA.md`](research/lv5-open-dec17/information/METADATA.md)）、共同出错参考仪 `0%` vs `20%` 日志全同盲点（[`FALLIBLE_REFERENCE.md`](research/lv5-open-dec17/adaptation/FALLIBLE_REFERENCE.md)）、以及**精确有限边际合成的 Hermite 根二阶律**（[`MARGINALS.md`](research/lv5-open-dec17/intervention/MARGINALS.md)：$B_n = nC + r_{\lceil k/2\rceil}\sqrt{nV_{\max}} + o(\sqrt{n})$，$r_1=0, r_2=1, r_3=\sqrt{3}, r_4=\sqrt{3+\sqrt{6}}$）。
- **Stage 19 LV5 工程桥接与 92 条 Lean 4.36.0 机检形式化闭环**：[`research/stage19_lv5_bridge/README.md`](research/stage19_lv5_bridge/README.md) · **[1-to-1 文字$\leftrightarrow$Lean 溯源矩阵 `THEOREM_TRACEABILITY.md`](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md)**
  - **92 条公开定理 Lean 4.36.0 + Mathlib4 (`fc4f59e5`) 完整核验**（云端 GitHub Actions [Run `50056477520`](https://github.com/20171806011/EM-FloatFormer/actions/runs/50056477520) 5/5 绿灯、`-DwarningAsError=true` 零告警、零 `sorry`、严格三公理）：
    - [`LV5_01_ChannelFactorization.lean`](research/stage19_lv5_bridge/formal/LV5_01_ChannelFactorization.lean)（14 条：多通道自适应分解 $R_n(B,r)=\rho_r D_n(B)$ + `B0` $U(1)$ 规范不变与 Bargmann 全纯）
    - [`LV5_02_HermiteMarginalLaw.lean`](research/stage19_lv5_bridge/formal/LV5_02_HermiteMarginalLaw.lean)（39 条：全阶 Hermite 正交性、精确最大根、高斯求积半空间正性、下界见证与 $k\le 2$ KL 抵消）
    - [`LV5_03_MomentsAndCalibrationWall.lean`](research/stage19_lv5_bridge/formal/LV5_03_MomentsAndCalibrationWall.lean)（20 条：常对角投影、微删分布修复与 TV 界、自适应 $m$-轮耦合校准墙、离散凸包络 Jensen 界、元数据与组合反例）
    - [`LV5_04_FallibleReferenceAndTimingFlip.lean`](research/stage19_lv5_bridge/formal/LV5_04_FallibleReferenceAndTimingFlip.lean)（19 条：`0%..40%` 共同出错家族、锁上下文行空间逆与紧 TV 放大、漂移翻转与双对偶私有随机最优、$\mathcal{F}_{t-1}$ 自适应 Horvitz–Thompson 计费盲审）
  - **19/19 预注册连续复数 `complex64` `B0` 工程门禁全过**（[`stage19_lv5_bridge_report.json`](research/stage19_lv5_bridge/results/stage19_lv5_bridge_report.json)）：
    - E1：同 SNR/同采样预算下 `B0` 漂移翻转实测 `0.7042 rad`（理论 `0.6784 rad`）、双世界私有随机时机将最坏误差由 `23.23%/15.37%` 压至 `12.30%`、多查询非均匀复用再降 `-2.03 pp`；
    - E2：Stage 19 `B-Struct` 零元数据泄漏校验 + `0%` vs `20%` 共同出错双生日志 TV 仅 `0.0086` 下锁上下文精准切分（健康上界 `2.92%` vs 故障下界 `16.65%`）+ 计费序贯盲审保守包络；
    - E3：`B0` 局部 $U(1)^3$ Bargmann 全纯误差 `1.25e-8`、$k=2$ 模长全同 / $k=3$ 手性差精确 `2.000` 双生（`POWER_68` 差 `0.0`），给出 Stage 19 流式多帧 $k=2 \to k=3$ 存储税设计表。

---

## 四、全部论文与 PDF 总览（点击直读）

| 论文集 / 独立论文 | 核心主题 | 入口与 PDF |
|---|---|---|
| **Payload-Aided Channel Reconstruction** | 未知载荷协方差重构与相位一致码字同化（20 页完整稿） | [README](papers/payload_reconstruction_phase_consistent_assimilation/README.md) · [PDF](papers/payload_reconstruction_phase_consistent_assimilation/EM_FloatFormer_Manuscript.pdf) |
| **在知道问题之前，接收机该记住什么？** | 决策损失、共享相位参考与回卷观测次序（中英双语） | [README](papers/decision_relevant_memory/README.md) · [中文 PDF](papers/decision_relevant_memory/paper_zh.pdf) · [English PDF](papers/decision_relevant_memory/paper.pdf) |
| **How Much Memory Does a Continuum of Queries Require?** | 仿射/弯曲目标从两断点过渡到等距题库与连续区间的精确存储率 | [README](papers/finite_continuum_memory/README.md) · [PDF](papers/finite_continuum_memory/paper.pdf) |
| **Retention vs. Recomputation (Reversible Clock)** | 可逆时钟保留与重算边界（2026-12-16 已发布 Zenodo 预印本） | [PDF](papers/reversible-clock/retention-recomputation.pdf) · [源码目录](research/reversible-clock) |
| **LV5 五篇因果记忆论文集 (`01–05`)** | 超越预测秩、破坏性读取、新鲜度预算逆序、因果截断、安全修正代价 | [总导读](papers/lv5-dec13/README.md) · [01](papers/lv5-dec13/01-online-memory.md) · [02](papers/lv5-dec13/02-active-evidence.md) · [03](papers/lv5-dec13/03-freshness-budgets.md) · [04](papers/lv5-dec13/04-causal-composition.md) · [05](papers/lv5-dec13/05-safe-revision.md) |
| **专题 PDF 报告** | 标量内容寻址 & 后验融合报告 | [`EM_FloatFormer_Content_Addressing.pdf`](research/content_addressing_scalar/EM_FloatFormer_Content_Addressing.pdf) · [`posterior_fusion/REPORT.pdf`](research/posterior_fusion/REPORT.pdf) |

---

## 五、Lean 4 形式化与云端 CI 总览（全库共 `3,211` 个 `.lean` 文件）

核心代表性 Lean 4.36.0（`mathlib4 @ fc4f59e5`）机检套组（零 `sorry`、零 `admit`、零 `native_decide`、严格三公理 `{propext, Classical.choice, Quot.sound}`）：

| 形式化套组 | 位置（均在 `main`） | 规模 / 定理数 | CI 工作流 |
|---|---|---:|---|
| **Stage 19 LV5 Bridge (`LV5_01..04`)** | [`research/stage19_lv5_bridge/formal/`](research/stage19_lv5_bridge/formal) | 4 模块 · **92 条公开定理** | [`.github/workflows/stage19-lv5-bridge-lean.yml`](.github/workflows/stage19-lv5-bridge-lean.yml) |
| **Stage 12 大模型障碍 (`C1–C5`)** | [`research/stage12_math/formal/`](research/stage12_math/formal) | 5 模块 · `12,359` 行 · **139 条定理** | [`.github/workflows/stage12-math-lean.yml`](.github/workflows/stage12-math-lean.yml) |
| **Stage 8 纯数前沿 (`M1–M9`)** | [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math) | 5 模块 · `6,848` 行 · **117 条根定理** | `dec03-m2..m9-lean-ci.yml` |
| **Stage 14 `v2j_c` 容差自动机紧界群** | [`research/stage14_open_signal/`](research/stage14_open_signal)（`v2j_c_*`） | 6 模块 · 纯 `Init` 零 Mathlib | 独立 `verify.sh --fresh` |
| **Stage 7 反馈加权与通用数学工具箱** | [`research/stage7_feedback_weighting/`](research/stage7_feedback_weighting) · [`research/universal_math_toolkit/`](research/universal_math_toolkit) | 测度论三角高斯 / 秩截断注水 / 非交换二次通量 | [`lean-and-audit.yml`](.github/workflows/lean-and-audit.yml) |
| **Stage 10 观测到算子与路由套件** | [`research/stage10/formal/`](research/stage10/formal) · [`research/observation_to_operator/formal/`](research/observation_to_operator/formal) | `Stage10TheoremSuite.lean` 等 | [`stage10-lean-and-audit.yml`](.github/workflows/stage10-lean-and-audit.yml) |

---

## 六、按读者身份快速切入

- **如果你关心无线电 / 物理层神经网络 / 大模型接连续信号**：从 [Stage 18 `B-Struct + 8L LoRA` 突破](research/stage18_operator_host/README.md) 与 [Stage 19 连续 I/Q 桥接](research/stage19_lv5_bridge/README.md) 倒着往回看（Stage 17 解耦 $\leftarrow$ Stage 12 `C1–C5` 几何障碍 $\leftarrow$ P1–P12 与 Pluto/CTTC 实采）。
- **如果你关心信息论、有限记忆学习与理论计算机**：从 [`papers/lv5-dec13/`](papers/lv5-dec13/README.md)、[`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md)、[`research/lv5-open-dec17/`](research/lv5-open-dec17/README.md)（尤其是 `MARGINALS.md` 与 `MOMENTS.md`）以及 [`research/stage8_math_optimal/REPORT.md`](research/stage8_math_optimal/REPORT.md) 切入。
- **如果你关心 Lean 4 形式化验证**：直接查看 [`research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md`](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md)（文字$\leftrightarrow$Lean 1-to-1 溯源矩阵）、[`research/stage12_math/formal/`](research/stage12_math/formal) 与 [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math)。
- **如果你想检索全部 697 个研究目录与原始历史分支**：查阅自动生成的全量档案 **[`docs/COMPLETE_RESEARCH_CATALOG.md`](docs/COMPLETE_RESEARCH_CATALOG.md)** 与 **[`docs/BRANCH_INTEGRATION_MANIFEST.json`](docs/BRANCH_INTEGRATION_MANIFEST.json)**。

---

## 七、快速复现命令速查（CPU 可直接跑通）

```bash
# 1. Stage 19 LV5-to-EM-FloatFormer 连续 complex64 I/Q + B0 桥接与 19/19 门禁
PYTHONPATH=. python -B -m pytest research/stage19_lv5_bridge/tests/test_stage19_lv5_bridge.py -v
PYTHONPATH=. python -B research/stage19_lv5_bridge/run_stage19_lv5_bridge.py

# 2. Stage 19 92 条 Lean 4.36.0 定理静态与内核公理审计
python -B scripts/ci/stage19_lv5_lean_audit.py --static-only

# 3. 早期 P1–P3 基础接收机完整性与冒烟验证
python -m unittest test_p2_integrity test_p1d_invariants test_p1e_integrity -v
python p2_run.py --mode smoke
```

> 历史早期 P1–P3 完整报告与原始协议清单均原封不动保留于仓库根目录（`P1B_REPORT.md` – `P3C_REPORT.md`、`P2_FINAL_AUDIT.md`、`P3_A_MECHANISM_REPORT.md` 等）。
