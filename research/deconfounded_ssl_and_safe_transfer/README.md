# Track U5：去混淆物理自监督目标、三元适应分解与非参数设备失真下的安全反馈迁移

本目录针对 `docs/OPEN_QUESTIONS.md` 中的 **问题 14**（可规模化的去混淆物理自监督目标）、**问题 18**（区分记住当前包、校准当前设备与学到可迁移物理运算）以及 **M9 开放核心**（在未知非参数设备失真与不完备候选模型下，有限反馈可安全泛化的未来任务锥），提供完整的数学证明、Lean 4.36.0 机器内核验证与可复现 CPU 数值验证（包含 `CTTC_X310` $\leftrightarrow$ `PLUTO_850` 双向失真迁移评测）。

## 目录结构与交付清单

| 文件 | 说明 |
|---|---|
| [`THEORY.md`](THEORY.md) | 完整数学推导与定理证明：定理 1（1a 朴素跨窗 SSL 捷径捕获与同文件置换失明悖论；1b 规范投影 + 同采集内时间置换负样本 + 动作差分预测三元去混淆可辨识性）、定理 2（$2\times 2$ 析因风险下降 ANOVA + 规范变换探针 $(g\cdot X', D')$ 三元适应精确分解）、定理 3（3a 朴素 GLS/伪逆 $\sigma_{\min}^{-1} B_{\mathrm{mis}}$ 灾难放大；3b-I 绝对风险极小极大安全迁移锥与 1D 岭曲线精确化简；3b-II 先验均值-对抗失真一致占优收缩算子；3c 逐点球不可能定理；3d 可观测残差门 $\|P_\perp y_{\mathrm{cal}}\|_2^2$ 与 span 内盲区边界） |
| [`DeconfoundedSafeTransfer.lean`](DeconfoundedSafeTransfer.lean) | Lean 4.36.0 + Mathlib4 形式化证明（**18 条核心定理**，零 `sorry`、零 warning、仅依赖标准内核公理 `[propext, Classical.choice, Quot.sound]`，仅使用白名单导入） |
| [`LEAN_CHECK.txt`](LEAN_CHECK.txt) | `lake env lean -DwarningAsError=true` 严格内核验证记录与全部 18 条定理的 `#print axioms` 审计日志 |
| [`verify.py`](verify.py) | 确定性纯 CPU 验证与证伪脚本（`python -B verify.py --check`），覆盖定理 1–3 全套断言及 `CTTC_X310` $\leftrightarrow$ `PLUTO_850` 双向非线性/IQ 失真迁移 |
| [`results.json`](results.json) | `verify.py --check` 输出的结构化数值验证报告（`overall_status: "PASS"`） |

## 核心定理与实证摘要

### 1. 定理 1（问题 14）：朴素跨窗 SSL 的捷径崩塌与三元去混淆目标

- **捷径捕获定理（定理 1a）**：当采集级持续混淆因子（静态 AGC 功率、DC/LO 泄漏、热噪声谱色、帧号漂移、语言模板）的有效持续信噪比满足 $\gamma_{\mathrm{spur},1} > \gamma_{\mathrm{phys},r}$（或多样动作平均 $\mathbb{E}_A[M_A] = 0$）时，秩-$r$ 线性预测瓶颈与渐近无条件 InfoNCE 必然优先占据混淆子空间。当 $d_s \ge r$ 且 $\gamma_{\mathrm{spur},r} > \gamma_{\mathrm{phys},1}$ 时，表征完全丢弃物理状态 $Z_{\mathrm{phys}}$，在随机跨文件负样本上可达 **`100%`** 准确率，但在共享同一采集背景的**同文件物理错配** $(W_1, W_2^\pi)$ 上灵敏度严格为 **`0%`**（随机猜测 `50.0%`）。
- **三元去混淆目标（定理 1b）**：联合（1）逐窗规范投影 $\Pi_{\mathrm{gauge}}$（精确剥离静态 DC、AGC 增益与公共 LO 相位）、（2）**同采集内时间置换反事实负样本** $(W_1, W_2^\pi)$（精确消去混淆协方差 $U_s\Sigma_s U_s^\top$，并在 $\sigma_\xi > 0$ 时通过条件噪声膨胀严格惩罚任意 $G_s \ne 0$）、（3）动作多样性条件 $\bigcap_A \ker(M_A - I) = \{0\}$ 下的动作差分预测 $\mathcal{L}_{\mathrm{op}}$（即使 $\sigma_\xi = 0$ 亦强制 $G_s = 0$），在可逆线性/规范同构意义下唯一恢复最小充分物理状态 $Z_{\mathrm{phys}}$ 并满足 $I(\hat{Z}; C_{\mathrm{spur}}) = 0$。
- **数值验证（`verify.py` Suite A）**：
  - 规范投影不变性最大误差：`2.22e-15`；
  - **朴素跨窗 SSL**：跨文件错配准确率 **`100.00%`**，同文件物理置换准确率 **`49.79%`**，捷径解释方差 $R^2 = 0.9463$（AGC/DC 探针 $R^2 = 0.9872$），物理状态探针 $R^2 = -0.0008$；
  - **三元去混淆 SSL**：跨文件准确率 **`100.00%`**，同文件物理置换准确率 **`100.00%`**，捷径子空间方差占比 $R^2 = 1.70 \times 10^{-6} < 10^{-3}$（测试集探针 $R^2 < 0$），物理状态恢复 $R^2 = 0.9963$，未见复合动作算子误差 `0.63%`。

### 2. 定理 2（问题 18）：包记忆 / 设备校准 / 物理算子学习的三元精确分解

- 在 **(已见载荷 $X$ / 未见载荷 $X'$) $\times$ (已校准设备 $D$ / 未见设备 $D'$)** 的 $2\times 2$ 析因矩阵上叠加物理规范变换探针 $(g\cdot X', D')$，证明 5 个可观测对比量精确消去全部二次方差惩罚项 $v_b = \|\Delta\theta_b\|_b^2$：
  - 交互记忆 $\widehat{\Delta}_{\mathrm{int}} = (G_{XD} - G_{X'D}) - (G_{XD'} - G_{X'D'})$、载荷记忆 $\widehat{\Delta}_{\mathrm{pkt}} = G_{XD'} - G_{X'D'}$、设备校准 $\widehat{\Delta}_{\mathrm{dev}} = G_{X'D} - G_{X'D'}$、非等变先验偏置 $\widehat{\Delta}_{\mathrm{bias}} = G_{X'D'} - \bar{G}_{\mathrm{gauge}}$，并满足精确 Walsh–Hadamard 正交 Parseval 能量恒等式。
  - **充要判别准则**：纯包记忆仅在已见载荷获益而在 $(X', D), (X', D')$ 严格负迁移；纯设备校准在 $(X, D), (X', D)$ 获益而在 $(X', D')$ 严格负迁移；非等变数据集偏置虽可在 $(X', D')$ 产生伪增益但被规范探针 $\bar{G}_{\mathrm{gauge}} < 0$ 当场捕获；$\bar{G}_{\mathrm{gauge}} > 0$ 是真正等变物理算子学习的充分证书（当无等变算子更新时 $\bar{G}_{\mathrm{gauge}} \le 0$ 恒成立）。
- **数值验证（`verify.py` Suite B）**：全部 5 种机制（纯包记忆、纯设备校准、非等变先验偏置、纯等变算子、五分量混合）对比量恢复最大误差 `8.88e-16`，Walsh–Hadamard Parseval 误差 `2.84e-14`。

### 3. 定理 3（M9 开放核心）：非参数未建模设备失真下的安全反馈迁移锥

- 考虑半参数失配观测 $y_{\mathrm{cal}} = \mathcal{O}_{\mathrm{cal}}\theta_* + \delta_{\mathrm{unmod}} + \varepsilon_{\mathrm{cal}}$（$\|\delta_{\mathrm{unmod}}\|_2 \le B_{\mathrm{mis}}$）与目标任务 $T_{\mathrm{new}} = v_{\mathrm{new}}^\top \theta_* + b_{\mathrm{new}}(\delta_{\mathrm{unmod}})$（$|b_{\mathrm{new}}(\delta)| \le L_{\mathrm{new}}\|\delta\|_2$）：
  - **朴素 GLS 灾难（定理 3a）**：伪逆估计 $w_{\mathrm{LS}} = (\mathcal{O}_{\mathrm{cal}}^\dagger)^\top v_{\mathrm{new}}$ 按 $\|w_{\mathrm{LS}}\|_2 = \sigma_{\min}^{-1}$ 放大未建模失真，在弱奇异模式上引发无界负迁移。
  - **绝对风险极小极大安全迁移锥（定理 3b-I）**：存在线性反馈严格优于 `0-feedback` 当且仅当任务落入**失配安全迁移锥**
    $$\|\mathcal{O}_{\mathrm{cal}} v_{\mathrm{new}}\|_2 > \frac{B_{\mathrm{mis}}}{R}\|v_{\mathrm{new}}\|_2.$$
    锥外强制回退 $w_* = 0$（最坏超额风险严格为 $0$，零负迁移）；全局非光滑 SOCP 最优解精确化简至一维岭曲线 $w(\lambda) = (\mathcal{O}\mathcal{O}^\top + \lambda I_m)^{-1}\mathcal{O} v_{\mathrm{new}}$。
  - **先验均值-对抗失真一致占优（定理 3b-II）**：在 $\mathbb{E}[\theta_*\theta_*^\top] = P_0$ 与对抗失真下，严格一致占优当且仅当 $\|\mathcal{O} P_0 v_{\mathrm{new}}\|_2 > L_{\mathrm{new}} B_{\mathrm{mis}}^2$，唯一最优算子为移位岭/$\ell_2$ 收缩 $w_*^{\mathrm{BA}} = (M_{\mathrm{BA}} + \tau_* I_m)^{-1}\mathcal{O} P_0 v_{\mathrm{new}}$，且认证最坏超额风险满足精确抵消恒等式 $\mathcal{E}_{P_0}(w_*^{\mathrm{BA}}) = -(w_*^{\mathrm{BA}})^\top M_{\mathrm{BA}} w_*^{\mathrm{BA}} < 0$。
  - **可观测残差门与盲区边界（定理 3d）**：正交投影残差 $\|P_\perp y_{\mathrm{cal}}\|_2^2$ 对 $\theta_*$ 严格不变，Laurent–Massart 阈值可在线检测超出 $B_{\mathrm{mis}}$ 的 span 外失真；同时明确界定纯 span 内失真 $\delta = \mathcal{O}\tilde{\theta}$ 的不可观测盲区，证明先验预算 $B_{\mathrm{mis}}$ 与残差门缺一不可。
- **数值验证（`verify.py` Suite C）**：
  - 200 组随机 SOCP 对比验证：1D 岭曲线精确解与多维凸优化器偏差 `0.0`，锥外 `93/93` 零负迁移、锥内 `107/107` 严格正收益；先验-对抗 KKT 认证误差 `7.11e-14`。
  - **`CTTC_X310` $\to$ `PLUTO_850`（含 PA 三次压缩 + `f708_snr10` 相干杂散 + 频变 IQ 偏斜）**：锥外 44 个任务上朴素 GLS **44/44 全部负迁移**（最坏风险暴涨 `+73.0x`），安全锥收缩实现 **0/44 负迁移**，同时锥内 56 个任务 **56/56 全部获得认证正收益**（平均经验 MSE 降低 **`80.9%`**）。
  - **`PLUTO_850` $\to$ `CTTC_X310`（含 AD9363 DC 跳变 + 强 IQ 非线性）**：锥外 47 个任务上朴素 GLS **47/47 全部负迁移**（最坏风险暴涨 `+40.2x`），安全锥收缩实现 **0/47 负迁移**，同时锥内 53 个任务 **53/53 全部获得认证正收益**（平均经验 MSE 降低 **`82.5%`**）。
  - **残差门审计（$d_\perp = 9, \alpha = 0.05$）**：$\theta_*$-不变性误差 `2.67e-15`，标称边界误报率 `0.005 <= 0.05`，3 倍 span 外失真检出率 **`100.0%`**，纯 span 内盲区触发率 `0.0%`。

## 快速复现

```bash
# 1. 运行纯 CPU 确定性验证与全部断言（不生成 __pycache__）
python -B research/deconfounded_ssl_and_safe_transfer/verify.py --check
```

Lean 4 形式化证明的严格验证日志与全部 18 条定理的公理审计见 [`LEAN_CHECK.txt`](LEAN_CHECK.txt)。
