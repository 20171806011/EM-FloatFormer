# Track U4：多源生灭跨窗置换可辨识性与最小空域/极化自由度（闭合开放问题 17）

本目录为 `docs/OPEN_QUESTIONS.md` **问题 17（多源场景与空间关系）** 提供完整的数学定理证明、**Lean 4.36.0 + Mathlib4 内核机检证明（18 条核心定理，零 `sorry`，零告警，仅依赖标准公理）**以及确定性 CPU 数值验证闭环：

> *“17. **多源场景与空间关系。** 多个民用信号重叠、消失或重现时，能否分离事件、维持跨窗成分关联并表达不确定性？涉及方向、路径和极化时，最低限度需要哪些空间观测与校准？”*

---

## 目录文件总览

| 文件 | 内容说明 |
|---|---|
| [`THEORY.md`](THEORY.md) | 完整严谨的数学推导与证明：定理 1（1a 间歇生灭 $S_r$ 对称群不可区分性与校准熵下界；1b 剖面极大似然二分匹配、两源交换率与 $L^{-3}$ vs $L^{-1}$ 窗长标度律）及定理 2（2a 最小空域/极化阵元自由度与同向正交极化分辨；2b 相干多径秩-1 坍缩与前向/前向-后向空间平滑最小阵元律；2c 未知对角增益-相位校准零空间与最小锚点定理） |
| [`MultisourcePolarimetry.lean`](MultisourcePolarimetry.lean) | Lean 4.36.0 形式化证明模块，严格限定仅导入 `{Mathlib.Analysis.InnerProductSpace.Basic, Mathlib.Data.Matrix.Mul, Mathlib.Data.Fintype.Pi, Mathlib.Tactic}`，覆盖全部 **18 条**核心定理 |
| [`LEAN_CHECK.txt`](LEAN_CHECK.txt) | `lake env lean -DwarningAsError=true` 零告警通过记录及全部 18 条定理的 `#print axioms` 审计输出（严格仅含 `[propext, Classical.choice, Quot.sound]`） |
| [`verify.py`](verify.py) | 纯 CPU 确定性仿真与数值证伪脚本（`python -B verify.py --check`），覆盖全部 4 组核心物理场景及严格定量断言 |
| [`results.json`](results.json) | `verify.py --check` 输出的完整确定性实验指标与通过证书（`verification_status: "PASS"`） |

---

## 核心结论摘要

### 定理 1：间歇多源生灭跨窗关联与校准不确定性下界

1. **定理 1a（$S_r$ 对称群不可区分性与校准后验熵）**
   - 当 $r \ge 2$ 个在两分离时间窗 $W_1 = [0, L)$、$W_2 = [\Delta T, \Delta T + L)$（$\Delta T \gg L$ 且跨间隙相位相干性丧失）均重现的信号源在统计模型内共享完全相同的可观特征元组 $\xi_k = (\omega_k, R_{\mathrm{sym}, k}, \mathbf{a}_k)$ 时（例如单天线同频等波特 QPSK 突发），联合似然严格满足 $S_r$ 置换群不变性：$p(\mathbf{Y} \mid \Pi = \pi) = p(\mathbf{Y} \mid \mathrm{id})$。
   - 精确贝叶斯后验必为均匀分布 $P(\Pi = \pi \mid \mathbf{Y}) = 1/r!$，任意槽位对的边际关联概率必为 $P(\Pi(i)=j \mid \mathbf{Y}) = 1/r$。
   - **任何**（确定性或随机化）跨窗关联规则的整置换错误率 $\ge 1 - 1/r!$，逐对关联（Hamming）错误率 $\ge 1 - 1/r$。
   - 置换交叉熵下界严格为 $\ln(r!)$（边际交叉熵下界为 $\ln r$），当且仅当输出严格均匀概率 $1/r!$（边际 $1/r$）时取等。在二次评分（Brier Risk）下，均匀校准输出取得唯一最优风险 $1 - 1/r$，而过度自信的硬匹配风险为 $2(1 - 1/r)$（风险严格**翻倍**，且对数损失发散至 $+\infty$）。

2. **定理 1b（跨窗重识别的极小极大特征分离律与窗长标度）**
   - 在含噪特征观测 $\hat{\xi}_k^{(w)} = \xi_k + \Sigma_w^{1/2} Z_k^{(w)}$ 下，将未知真实特征 $\{\xi_k\}$ 剖面化（profile out）后，精确极大似然跨窗关联严格等价于**最大权二分匹配（Linear Sum Assignment / 匈牙利算法）**，有效差值精度矩阵为 $(\Sigma_1 + \Sigma_2)^{-1}$；引入生灭阈值 $\tau$ 后自然推广至 $(m_1+m_2)\times(m_1+m_2)$ 增广矩阵。
   - 单链路位移检验（$d_{uu} \sim \mathcal{N}(0, 2\Sigma)$ vs $d_{uv} \sim \mathcal{N}(\xi_v - \xi_u, 2\Sigma)$）的精确贝叶斯混淆概率为 $\Phi\!\left(-\frac{\|\xi_u - \xi_v\|_{\Sigma^{-1}}}{2\sqrt{2}}\right)$；两源联合线性指派发生互换当且仅当 $\langle \hat{\xi}_u^{(1)} - \hat{\xi}_v^{(1)},\, \hat{\xi}_u^{(2)} - \hat{\xi}_v^{(2)} \rangle_{\Sigma^{-1}} < 0$（一维精确闭式为 $2\Phi(-\delta/\sqrt{2})(1 - \Phi(-\delta/\sqrt{2}))$）。
   - 结合独立相邻对置换 Assouad 下界、正则单形 Fano 下界与球覆盖一致上界，得到精确匹配的分离度门限 $\delta_{\min}^2 \asymp \ln K$，代入精确 CRLB 揭示显著的窗长标度分化：
     - **空域/功率特征分离**（方差 $\propto L^{-1}$）：$L_{\min}^{(\mathrm{sp})} \asymp \dfrac{\sigma^2 \ln K}{P_s \Delta_{\mathrm{sp},\min}^2}$；
     - **载频偏置（CFO）分离**（精确 Rife–Boorstyn 方差 $\frac{6\sigma^2}{P_s L(L^2-1)} \propto L^{-3}$）：$L_{\min}^{(\omega)} \asymp \left(\dfrac{\sigma^2 \ln K}{P_s \Delta\omega_{\min}^2}\right)^{1/3}$。

### 定理 2：最小空域-极化自由度、相干多径平滑与增益-相位校准零空间

1. **定理 2a（非相干子空间、Kruskal 秩与双极化分辨阈值）**
   - $M$ 元各向同性标量均匀线阵（$d \le \lambda/2$）的子空间/协方差可辨识上限为 $K \le M - 1$，即 $M_{\min} = K + 1$。
   - 单个共址双极化偶极子对（$M_{\mathrm{pos}} = 1$，2 通道）对单源可唯一辨识 Jones 极化态 $(\gamma, \eta) \in \mathbb{CP}^1$，但因 $\mathbf{v}(\theta) \equiv 1$ 具有**严格为零的波达方向（DoA）孔径**（$\mathcal{I}_{\theta\theta} \equiv 0$）。
   - $M_{\mathrm{pos}} \ge 2$ 非混叠双极化阵列（$2 M_{\mathrm{pos}}$ 通道）可令多达 $K \le 2 M_{\mathrm{pos}} - 1$ 个非共线极化源达到满列秩与非空噪声子空间（而在盲极化 MUSIC 或均匀块 Toeplitz ULA 仅靠协方差辨识时，由于 $d_\perp = 1$ 必然存在逐方向伪零点且 $\det(\mathbf{R}_{\mathrm{sig}}) = 0$ 扣去 1 个实自由度，严格要求 $K \le 2 M_{\mathrm{pos}} - 2$；打破均匀间距的非 ULA 阵列则在 $K = 2 M_{\mathrm{pos}} - 1$ 即可满秩辨识）。
   - 对于**同方向（$\theta_1 = \theta_2$）且 $90^\circ$ 正交极化（$\langle \mathbf{p}_1, \mathbf{p}_2 \rangle = 0$）**的两路信号，任意规模 $M \to \infty$ 的单极化标量阵列均发生不可逆的秩-1 坍缩（$\operatorname{rank}[c_1\mathbf{v}, c_2\mathbf{v}] \le 1$），而仅 $M_{\mathrm{pos}} = 2$ 双极化阵列即通过 Kronecker 正交性 $\langle \mathbf{v}\otimes\mathbf{p}_1, \mathbf{v}\otimes\mathbf{p}_2 \rangle = \|\mathbf{v}\|^2\langle\mathbf{p}_1,\mathbf{p}_2\rangle = 0$ 实现满秩 2 分离与零强迫波形解耦。

2. **定理 2b（相干多径秩-1 坍缩与空间平滑最小阵元律）**
   - 当 $P$ 条多径射线完全相干（$S_p(t) = \alpha_p s_0(t)$）时，原始信号协方差 $\mathbf{R}_{\mathrm{sig}} = P_0 (\mathbf{A}\boldsymbol{\alpha})(\mathbf{A}\boldsymbol{\alpha})^H$ 无论 $P, M$ 多大均严格坍缩至**秩 1**。
   - **前向空间平滑**：平滑协方差严格分解为 Hankel 矩阵乘积 $\frac{P_0}{K_{\mathrm{sub}}}(\mathbf{A}_1\mathbf{B}_f)(\mathbf{A}_1\mathbf{B}_f)^H$，结合噪声子空间条件 $L_{\mathrm{sub}} \ge P + 1$ 与满秩恢复条件 $K_{\mathrm{sub}} = M - L_{\mathrm{sub}} + 1 \ge P$，给出精确最小阵元数 **$M_{\min}^f = 2P$**（$P=3$ 时需 $M = 6$）。
   - **前向-后向空间平滑**：共轭倒序构造倍增子阵有效列数为 $2 K_{\mathrm{sub}}$，要求 $K_{\mathrm{sub}} \ge \lceil P/2 \rceil$，给出精确最小阵元数 **$M_{\min}^{fb} = \lceil 3P/2 \rceil$**（$P=3$ 时仅需 $M = 5$）；并精确刻画了 $P=3, M=5$ 满秩恢复的充要条件 $\neg(\gamma_1 = \gamma_2 = \gamma_3)$（其中 $\gamma_p = e^{-i((M-1)\omega_p + 2\arg\alpha_p)}$）。

3. **定理 2c（未知对角增益-相位校准零空间与最小锚点定理）**
   - 在未知复对角阵元增益-相位 $\mathbf{G} = \operatorname{diag}(g_m e^{i\psi_m})$ 下，ULA 存在精确连续线性相位斜率规范对称性：$\psi_m \mapsto \psi_m + \phi_0 + m\delta\omega,\ \omega_k \mapsto \omega_k - \delta\omega,\ \mathbf{S} \mapsto \rho^{-1}e^{-i\phi_0}\mathbf{S}$，使整个无噪波形及似然在 $\mathrm{SNR}=\infty, T=\infty$ 下完全不变——任何纯盲算法均无法确定绝对 DoA。
   - 消除该连续零空间最低限度需要以下二者之一：**（i）1 个已知方向校准信标 $\omega_0$**（同时一次性标定全部相对增益与相位），或 **（ii）2 个相邻相位基准阵元**（$|m_2 - m_1| = 1$；若间距为 $q \ge 2$，则残留精确 $q$ 重离散相位斜率模糊 $\delta\omega \in \frac{2\pi}{q}\mathbb{Z}$）。
   - **极化校准推论**：双极化通道间未知 H/V 增益-相位失配诱发 Poincaré 球 2 参数射影畸变，需 **1 个非轴向已知极化信标**（$\gamma_0 \in (0, \pi/2)$，以 $45^\circ$ 线极化最优；纯 H 或纯 V 信标完全无法标定通道比）。

---

## 确定性数值验证结果（`python -B verify.py --check`）

| 实验项 | 核心指标 | 实测值（`results.json`） | 理论预期 / 判定 |
|---|---|---|---|
| **(a1) 4 源生灭退化 $S_2$ 簇** | 校准边际关联矩阵 / 硬匹配错误率 / Brier 比值 | `[[0.5, 0.5], [0.5, 0.5]]` / `0.483` / `1.932×` | 精确 `0.50/0.50`，错误率 `0.50`，Brier 翻倍 `2×`（**PASS**） |
| **(a2) 4 源生灭异频匈牙利匹配** | 跨窗关联错误率 / 全场景生灭检测错误率 | `0.0%` / `0.0%`（400 次波形仿真） | `< 0.5%`（**PASS**） |
| **(a3) 窗长 CRLB 标度对比** | CFO 方差对数斜率 vs 幅度方差对数斜率 | `-3.0182` vs `-0.9529` | 理论 `-3.0` vs `-1.0`（**PASS**） |
| **(b) 同向正交极化分辨（$\theta_1=\theta_2=25^\circ$）** | 16 阵元标量 ULA vs 2 对双极化 ULA 分离率 | `0.0%`（秩 1）vs `100.0%`（秩 2，DoA RMSE `0.094°`，ZF SINR `16.96 dB`） | 标量 `0%` 坍缩 vs 双极化 `100%`（**PASS**） |
| **(b 补充) 双极化阵容量 Jacobian 审计** | ULA $(M=2, K=3)$ vs ULA $(M=3, K=4)$ vs 非 ULA $(M=3, K=5)$ | `11/12` vs `16/16` vs `20/20` | 精确验证 $\det(\mathbf{R}_{\mathrm{sig}})=0$ 缺 1 自由度（**PASS**） |
| **(c) 3 径相干多径平滑** | 原始 $M=6$ / 前向 $M=5$ / 前向 $M=6$ / 前后向 $M=5$ | 秩 `1 (0%)` / 秩 `2 (0%)` / 秩 `3 (100%, 0.020°)` / 秩 `3 (100%, 0.037°)` | 精确验证 $M_{\min}^f=6,\ M_{\min}^{fb}=5$ 及共振边界降秩至 `2`（**PASS**） |
| **(d) ULA 增益-相位规范与锚点校准** | 盲规范波形误差 / 1 信标无噪频偏误差 / 20 dB RMSE | `3.07e-14` / `4.44e-16` rad / `0.00171` rad | 精确不变性 + 1 信标全局闭合（**PASS**） |

---

## 快速复现命令

```bash
# 运行确定性 CPU 验证套件（不生成 __pycache__）
python -B verify.py --check
```

Lean 4.36.0 内核验证（18 条定理，`-DwarningAsError=true`，零 `sorry`，零告警）完整日志与公理审计记录见 [`LEAN_CHECK.txt`](LEAN_CHECK.txt)。
