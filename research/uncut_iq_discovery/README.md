# 未切帧原始 I/Q 异步发现：分段相干定时-频偏极小极大律与两阶段搜索复杂度

本目录回应 `docs/OPEN_QUESTIONS.md` 中的**问题 1（连续原始 I/Q 中的发现与同步）**、**问题 5（短瞬态定位与长时跨窗相干外推）**及 Table 1 中 Barker 同步的端到端缺口——此前报道的 $7.70\times$ 加速仅为基于预计算帧内相关分数的候选位置查询比，而从未切帧（uncut）连续复基带 I/Q 采样流直接出发的端到端延迟、复数乘加（MAC）代价与漏检/虚警概率界尚属开放。

核心结论可概括为三条可证边界：
1. **单通零频偏匹配滤波的必然坍塌（Theorem 1a）。** 对长度 $L$ 的恒模同步前导，未知频偏 $\omega$ 导致精确 Dirichlet 幅度衰减 $|D_L(\omega)| = \frac{|\sin(\omega L/2)|}{L|\sin(\omega/2)|}$，在所有非零频谱零点 $\omega_k = 2\pi k/L$（$1 \le |k| < L$）处精确归零。只要频偏不确定范围满足 $\Omega_{\max} \ge 2\pi/L$，无论信噪比多高，单通零频偏检测器的最坏情况漏检概率均满足 $P_{\mathrm{MD}} \ge 1 - \alpha_{\mathrm{FA}}$（长流下进一步收紧至 $(1 - \alpha_{\mathrm{FA}})^{1/\lfloor T_{\mathrm{raw}}/L\rfloor}$）。
2. **分段非相干包络的精确 $\chi^2_{2B}$ 律与最优块长（Theorem 1b）。** 将前导无网格搜索地均分为 $B$ 段（每段长 $L_{\mathrm{seg}} = L/B$），统计量 $2 S_B(\tau_0)$ 精确服从非中心卡方分布 $\chi^2_{2B}(2\lambda_B(\omega))$，非中心参数 $\lambda_B(\omega) = \gamma L |D_{L_{\mathrm{seg}}}(\omega)|^2$ 完全消除段间相移。满足无零点条件 $\Omega_{\max} L_{\mathrm{seg}} \le \pi$（即 $B \ge \lceil \Omega_{\max} L/\pi\rceil$）时，最坏信号保持度满足 $|D_{L_{\mathrm{seg}}}(\omega)|^2 \ge \max\!\big\{(1 - (\Omega_{\max} L_{\mathrm{seg}})^2/24)^2,\; 4/\pi^2,\; \cos^2(\Omega_{\max} L_{\mathrm{seg}}/2)\big\}$；全流虚警与最坏漏检均由显式 Chernoff / Laurent–Massart / Hellinger 指数界控制（无需假设重叠窗口独立）。在弱信号临界检测前沿，最优分段块长收敛至 $L_{\mathrm{seg}}^* = \Theta(\Omega_{\max}^{-1})$，与频偏相干时间匹配。
3. **极小极大门限缺口与两阶段粗精联合搜索（Theorem 2a & 2b）。** 通过精确正交时频混合似然比的 $\chi^2$ 二阶矩，证明全相干联合发现需总能量 $\gamma L = \Omega(\ln(K_{\mathrm{time}} K_{\mathrm{freq}}))$，而仅靠 $B$ 段非相干包络需 $\gamma L = \Omega(\sqrt{B \ln K_{\mathrm{time}}} + \ln K_{\mathrm{time}})$。采用“**Stage I 宽松阈值分段粗扫（$\alpha_1 \gg \alpha_{\mathrm{FA}}/N_{\mathrm{pos}}$）+ Stage II 仅对幸存槽位执行全长相干 FFT 与连续 Newton 频偏精化**”的两阶段架构，既以 $P_{\mathrm{MD}}^{\mathrm{2stage}} \le P_{\mathrm{MD}}^{\mathrm{Stage\,I}} + P_{\mathrm{MD}}^{\mathrm{Stage\,II}\mid \mathrm{hit}}$ 和 $P_{\mathrm{FA}}^{\mathrm{2stage}} \le N_{\mathrm{pos}} M_{\mathrm{freq}} e^{-\eta_2}$ 严格闭合误差界，又几乎完全消除单阶段分段检测的非相干合并惩罚；在端到端原始 I/Q 复数 MAC 上实现 **$15\times\text{–}40\times$** 实测削减，同时将 CFO 估计方差压缩至全长相干 CRLB $\frac{6}{\gamma L(L^2 - 1)}$（严格优于 $B$ 段解耦估计超过 $B^2$ 倍），从而把跨远窗相位外推地平线延长超过 $B$ 倍。

---

## 文件索引

| 文件 | 角色与内容 |
|---|---|
| [THEORY.md](THEORY.md) | Theorem 1(a)(b) 与 Theorem 2(a)(b) 的完整严格数学证明与 Lean 映射表 |
| [UncutDiscovery.lean](UncutDiscovery.lean) | Lean 4.36.0 + Mathlib4 形式化验证的 14 项核心定理（零 `sorry`、零警告） |
| [LEAN_CHECK.txt](LEAN_CHECK.txt) | `-DwarningAsError=true` 零错误编译记录与 14 项定理的标准公理审计输出 |
| [verify.py](verify.py) | 面向未切帧连续原始复 I/Q 流的确定性 CPU 验证脚本（支持 `--check`） |
| [results.json](results.json) | 固定种子 `20261201` 生成的全套数值实验、MAC 统计与 CRLB 审计数据 |

---

## 未切帧原始 I/Q 端到端基准结果

实验在连续未切帧复基带流 $T_{\mathrm{raw}} = 16{,}384$、未知大频偏 $\Omega_{\max} L = 4\pi$（覆盖 $\pm 2$ 个完整 DFT 频率单元，包含 4 个相干零点）、总前导能量 $\gamma L = 44$（单样点信噪比低至 **$-4.64\,\mathrm{dB}$** 与 **$-3.74\,\mathrm{dB}$**）、目标流级虚警率 $\alpha_{\mathrm{FA}} = 5\times 10^{-3}$ 下运行；Stage I 取最优分段 $B = 8$、宽松单槽通过率 $\alpha_1 = 2\times 10^{-3}$，Stage II 采用 $N_{\mathrm{fft}} = 512$ 精细相干 FFT 加 4 步精确 Newton 连续频偏精化。Overlap-Save 分块 FFT 与直接滑动相关两种 Stage I 实现输出差异 $< 1.1\times 10^{-14}$。

| 前导体制（$T_{\mathrm{raw}}=16384$） | 实测 $H_0$ 流级 FA¹ | Naive $B=1$ 最坏 / 均匀 MD | 两阶段最坏 / 均匀 MD | 精确整样点定时锁定率 | CFO RMSE / CRLB | CFO 方差比（分段 / 相干）² | 跨窗外推相位 MAE（$\Delta T=128$）³ | 端到端 MAC 加速（直接 / OS-FFT）⁴ | CPU 实测墙钟加速⁵ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **QPSK-PRN** ($L=128$, $B=8$, $M_{\mathrm{freq}}=17$) | `0.0050` | `1.0000` / `0.7120` | **`0.0000` / `0.0020`** | **`99.8%`** (`100%` 最坏) | **`1.018`** (`0.991` 最坏) | **`77.5x`** (理论 `64.25x`) | **`0.169`** vs `1.136 rad` | **`15.43x` / `35.86x`** (`40.08x` vs 2D-FFT) | **`46.8x`** (`10.1` vs `470.5 ms`) |
| **扩频 Barker-13** ($L=104$, $B=8$, $M_{\mathrm{freq}}=21$) | `0.0040` | `1.0000` / `0.7100` | **`0.0000` / `0.0000`** | **`100.0%`** (`100%` 最坏) | **`0.990`** (`0.927` 最坏) | **`83.7x`** (理论 `64.38x`) | **`0.225`** vs `1.507 rad` | **`18.65x` / `35.99x`** (`39.68x` vs 2D-FFT) | **`73.9x`** (`6.7` vs `494.9 ms`) |

¹ $2{,}000$ 条独立完整未切帧纯噪声流（合计 $3.28\times 10^7$ 采样点），全部满足实测 $\mathrm{FA} \le \alpha_{\mathrm{FA}} = 0.005$。
² 理论精确下界为 $(B^2 L_{\mathrm{seg}}^2 - 1)/(L_{\mathrm{seg}}^2 - 1) > B^2 = 64$（Theorem 2b）。
³ 均匀随机 CFO 下的跨窗相位外推平均绝对误差（弧度）；相干 Stage II 精化在 $\Delta T = 128$ 处将误差降低逾 $6.7\times$，而分段解耦估计已接近失锁极限 $\pi/2 \approx 1.57\,\mathrm{rad}$。
⁴ 分子为全穷举 2D 匹配滤波（$N_{\mathrm{pos}} M_{\mathrm{freq}} L \approx 3.54\times 10^7$ MACs）或逐槽 512 点 2D-FFT（$\approx 3.95\times 10^7$ MACs）；分母为实测两阶段总 MACs（含 Stage I 全流扫描 + Stage II 全部幸存候选 FFT + Newton 精化）。
⁵ 20 条独立完整流上实测单线程 CPU 平均耗时对比（Overlap-Save 两阶段 vs 逐槽 512 点全穷举 2D-FFT）。

### 关键理论验证摘要（Exp 1、Exp 2、Exp 5）

- **Exp 1（Zadoff–Chu $L=128$ 相干坍塌验证）：** 无噪声归一化增益与理论 $|D_L(\omega)|^2$ 最大误差仅 $4.44\times 10^{-16}$；在第一频谱零点 $\omega = 2\pi/L$ 处，Naive $B=1$ 的真槽与整流锁定漏检率均为 **`1.0000`**（理论下界 $1 - \alpha_{\mathrm{FA}} = 0.999$，长流精确下界 $0.999992$），均匀频偏下漏检率达 **`0.7750`**。
- **Exp 2（最优分段数扫描 $B \in \{1, 2, 4, 8, 16, 32\}$）：** $B=1, 2$ 落入零点导致最坏 $\lambda_{\min}=0$、漏检率 $> 0.998$；$B \ge 4$ 全面满足 $|D_{L_{\mathrm{seg}}}(\Omega_{\max})|^2 \ge \mathrm{sinc}_{\mathrm{rad}}^2 \ge \max\{\text{Taylor},\, 4/\pi^2,\, \cos^2\}$；在 $B^* = 8$（$L_{\mathrm{seg}} = 16$）处精确 Chernoff 漏检指数达到全局极大 $\Psi_{\mathrm{MD}} = 6.005$（实测 Stage I 漏检 `0.00035`，Chernoff 界 `0.00247` 严格包络）。
- **Exp 5（弱信号 SNR 前沿，最坏 CFO $\omega = \Omega_{\max}$）：** 在 $\gamma L = 32$（单样点 **$-6.02\,\mathrm{dB}$**）处，独立单阶段分段检测漏检率高达 `0.456`，而两阶段架构漏检率骤降至 **`0.020`**，与全穷举 2D 相干真槽 oracle（`0.020`）完全重合；在 $\gamma L = 40$（**$-5.05\,\mathrm{dB}$**）处两阶段与 2D oracle 均达 **`0.000`**，独立分段检测仍有 `0.196` 漏检。

---

## Lean 4.36.0 机检内核一览

`UncutDiscovery.lean` 在严格并发安全协议（仅 4 个允许 Mathlib 模块、`-DwarningAsError=true`）下一次通过全部 14 项定理检验，依赖公理严格限于 `[propext, Classical.choice, Quot.sound]`：

| 对应定理 | Lean 4 定理名（`UncutDiscovery.*`） | 机检命题核心 |
|---|---|---|
| Theorem 1(a) | `geom_sum_phasor_identity`, `coherent_null_cancellation`, `two_tap_destructive_cancellation` | 几何相量和恒等式、非零零点精确相消、偶窗 Nyquist 拍消 |
| Theorem 1(a)&(b) | `dirichlet_kernel_exact_norm_sq` | 复数 Dirichlet 核模平方精确公式 $\big(\frac{\sin(\omega L/2)}{L\sin(\omega/2)}\big)^2$ |
| Theorem 1(b) | `coherent_le_segmented_energy`, `segmented_noncentrality_exact` | 复 Cauchy–Schwarz 能量界与段间单位模相移不变性 |
| Theorem 1(b) | `chi2_chernoff_exponent_pos`, `laurent_massart_rate_dominance`, `md_hellinger_chernoff_exponent` | $\chi^2$ Chernoff 率正性与 Hellinger/有理下界、Laurent–Massart 支配、非中心 $\chi^2$ Hellinger 下尾指数 |
| Theorem 2(a) | `minimax_second_moment_lower_bounds` | Le Cam–$\chi^2$ 二阶矩导出的相干与 $B$ 段非相干极小极大能量下界 |
| Theorem 2(b) | `two_stage_error_decomposition`, `two_stage_expected_macs_identity`, `two_stage_strict_speedup_iff` | 两阶段漏检精确分解、FA 单调支配、期望 MAC 恒等式及加速比充要门限 $\alpha_1 < \alpha_*(R)$ |
| Theorem 2(b) | `coherent_crlb_dominates_segmented` | 居中二阶矩恒等式与全长相干 CRLB 相对 $B$ 段估计的严格 $> B^2$ 方差支配 |

---

## Stage 10 工程集成建议

将本模块接入 EM-FloatFormer Stage 10 连续实录前端（未预切帧的 Pluto / CTTC / 435 MHz 原始 I/Q 流）时，建议按以下冻结协议部署：

1. **前导选型规避 chirp 模糊脊：** 连续流异步捕获优先采用恒模图钉模糊函数前导（如 QPSK PRN 或扩频 Barker-13），避免 Zadoff–Chu 线性调频在非零时延-频偏对角线上产生带内鬼峰（实验观察到 $L=128$ 下 ZC 根 $q=17$ 因 $17\times 15 \equiv -1 \pmod{128}$ 存在 $\Delta = \pm 15$ 强鬼峰，改用 QPSK/扩频 Barker 后精确整样点锁定率立即从 $97.0\%$ 升至 $99.8\%\text{–}100.0\%$）。
2. **分段数 $B$ 的在线自校准：** 依据前端晶振最大标称频偏 $\Omega_{\max}$ 与前导长 $L$，先设硬下界 $B \ge \lceil \Omega_{\max} L / \pi \rceil$，再在目标工作 SNR 与 $\alpha_1 \in [10^{-3}, 5\times 10^{-3}]$ 下最大化精确指数 $\Psi_{\mathrm{MD}}(B, \lambda_{\min}(B), \eta_1(B))$ 选取 $B^*$；默认使用 Overlap-Save 分块 FFT 实现 Stage I（与直接滑动相关数值恒等，但算术量再降 $2.5\times\text{–}3\times$）。
3. **两阶段解耦阈值与下游缓存交接：** 由 $\alpha_1$ 控制 Stage I 候选算力预算（满足 Theorem 2b 门限 $\alpha_1 < \alpha_*(R)$），由 $\eta_2 = \ln(N_{\mathrm{pos}} M_{\mathrm{freq}} / \alpha_{\mathrm{FA}})$ 独立锁定全流虚警率；Stage II 输出的 $(\hat{\tau}_0, \hat{\omega}, \hat{\phi}_0)$ 连同理论 CRLB 方差 $\widehat{\sigma}_\omega^2 = \frac{6}{\hat{\gamma} L(L^2 - 1)}$ 一并写入下游跨窗缓存与神经连接器，直接为问题 5 的长时相干相位外推提供带置信区间的物理锚点。

---

## 可复现核验命令

本目录内运行只读确定性核验（Python 3.12.7、NumPy 1.26.4、SciPy 1.13.1，种子 `20261201`）：

```sh
python verify.py --check
```
