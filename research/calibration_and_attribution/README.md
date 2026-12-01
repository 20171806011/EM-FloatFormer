# 准确率–NLL 校准反转律、严格恰当波形替换归因与跨会话迁移样本量下界

本专题面向 `docs/OPEN_QUESTIONS.md` 中的**问题 6、10、11、12、20**，完整闭合 EM-FloatFormer 在 **Stage 8B-1 $\to$ Stage 9B-2 / Stage 10** 盲测评估中面临的三类核心统计与归因边界问题，提供完整数学证明（[`THEORY.md`](THEORY.md)）、**22 条 Lean 4.36.0 机器核验定理**（[`CalibrationAttribution.lean`](CalibrationAttribution.lean)、[`LEAN_CHECK.txt`](LEAN_CHECK.txt)）以及零外部依赖的确定性 CPU 数值验证套件（[`verify.py`](verify.py)、[`results.json`](results.json)）。

---

## 一、核心理论结果总览

### 1. 定理 1：准确率–NLL 反转机制与零精度损失极小极大校准

针对 Stage 8B-1 1,280 包两区间基准（$D = \frac{1}{2}D_{\mathrm{in}} + \frac{1}{2}D_{\mathrm{ood}}$）中出现的“冻结 4B 宿主在全量准确率与未见组合准确率上均高于固定规则 $A_3$（`69.14%` vs. `~67%`，未见区 `70.16%` vs. `49.06%`），但全量 NLL 反而更差（`0.5762 nat` > `0.5163 nat`）”悖论：

- **精确边际损失分解（定理 1a）**：对任意 $z \in \mathbb{R}$ 与 $y \in \{-1, +1\}$，二元逻辑 NLL 满足精确恒等式
  $$\ell(z, y) = \ln(1 + e^{-y z}) = \ln(1 + e^{-|z|}) + |z|\cdot \mathbf{1}\{y z < 0\}。$$
  取期望得 $\mathbb{E}[\ell(Z, Y)] = \mathbb{E}[\ln(1+e^{-|Z|})] + \varepsilon\,\mathbb{E}[|Z|\mid YZ<0]$。正标度放大 $Z \mapsto \gamma Z$ 严格保持准确率不变，却使错判尾部惩罚随 $\gamma$ 线性发散至 $+\infty$。同时，在单调可靠度 $q(|Z|) \in [1/2, 1]$ 且固定错误率 $\varepsilon$ 下，最优校准 NLL 落在严格包络 $[2\varepsilon\ln 2,\, H_2(\varepsilon)]$ 内（当 $\mathrm{Acc}=69.14\%$ 时为 $[0.4278,\, 0.6180]\text{ nat}$，而 $A_3$ 的 `0.5163 nat` 恰位于其内部）。
- **分布无关极小极大上限（定理 1b-1）**：在全部**严格保号映射** $\mathcal{G}_{\mathrm{sp}}$（$z\,g(z) > 0\;\forall z\ne 0$，保证在任意数据集上 **100.000% 准确率不变**）上，已知总错误率 $\varepsilon \in (0, 1/2)$ 时的唯一极小极大最优映射为常幅对数几率 $g_*(z) = \operatorname{sign}(z)\ln\frac{1-\varepsilon}{\varepsilon}$，对所有分布一致达到精确熵界 $H_2(\varepsilon)$；而任何无界温度缩放 $\tau z$ 在重尾或对抗错判分布下的极小极大风险均为 $+\infty$。
- **双参数混合下界校准（定理 1b-2）**：定义 $\tilde{p}_{\tau,\eta}(z) = (1-\eta)\sigma(\tau z) + \eta/2$（$\tau > 0, \eta \in (0, 1)$）：
  1. **严格保号与零精度损失**：$\tilde{p}_{\tau,\eta}(z) - \frac{1}{2} = (1-\eta)(\sigma(\tau z) - \frac{1}{2})$，故 $\tilde{p}_{\tau,\eta}(z) > \frac{1}{2} \iff z > 0$，逐点决策完全不变（`0` 翻转）。
  2. **一致单样本损失封顶**：$\tilde{p}_{\tau,\eta}(z) \in (\eta/2, 1-\eta/2)$，单样本 NLL 一致满足 $\tilde{\ell}_{\tau,\eta}(z, y) < \ln(2/\eta)$，由此获得分布无关的 Hoeffding 有限样本泛化界，并以 $\eta \downarrow 0$（纯温度缩放）和 $\tau \to \infty, \eta = 2\varepsilon$（极小极大常幅映射 $g_*$）为两端极限。
  3. **固定 $\tau$ 下的严格凸性与闭式过自信判据**：验证集目标 $L_\tau(\eta)$ 对 $\eta \in [0, 1]$ 凸（存在 $z_i \ne 0$ 时严格凸、具唯一全局极小值），且端点导数精确为
     $$L'_\tau(0) = \frac{1}{2}\!\left(1 - \frac{1}{n_{\mathrm{dev}}}\sum_{i=1}^{n_{\mathrm{dev}}} e^{-y_i \tau z_i}\right), \qquad L'_\tau(1) = \frac{1}{n_{\mathrm{dev}}}\sum_{i=1}^{n_{\mathrm{dev}}} \tanh\!\left(\frac{y_i \tau z_i}{2}\right)。$$
     当且仅当经验指数边际损失大于 $1$ 时，非零阻尼 $\eta^*(\tau) > 0$ 严格优于纯温度缩放。

### 2. 定理 2：反事实波形替换归因与严格恰当分离律

在含 $m$ 个候选波形窗 $W=(W_1,\dots,W_m)$、真实因果窗 $j^*$、强相关旁观窗 $j_{\mathrm{corr}}$（$\operatorname{Corr}(W_{j^*}, W_{j_{\mathrm{corr}}}) = \rho_{\mathrm{sp}}$）以及仅依赖文本 $Q$ 的语言模板解释 $j_{\mathrm{tpl}}$ 的结构因果模型下：

- **观测不可辨识性（定理 2a）**：当 $\rho_{\mathrm{sp}} = 1$（存在可逆耦合 $W_{j_{\mathrm{corr}}} = \psi(W_{j^*})$）时，真因果路由模型与旁观捷径模型诱导出完全相同的联合观测分布（$\mathrm{TV} = 0$），任何纯观测事后归因方法（相关性、互信息、观测条件 SHAP 或自由文本自述）区分两者的平均准确率均无法超过随机猜测 $1/2$；当 $|\rho_{\mathrm{sp}}| < 1$ 时，纯观测区分样本复杂度按 $\Omega((1-\rho_{\mathrm{sp}}^2)^{-1})$ 爆炸。
- **单窗独立替换干预与严格恰当二次/Brier 评分（定理 2b）**：对单窗施加独立边缘重采样/置换干预 $W^{(-j)} = (W_1,\dots,W'_j,\dots,W_m)$，定义因果敏感度 $\Delta_j(Q, W) = \mathbb{E}_{W'_j}[d(p(\cdot\mid Q,W),\, p(\cdot\mid Q, W^{(-j)}))]$（支持平方概率位移、TV、JS 散度）：
  1. 任何纯模板模型恒有 $\Delta_j \equiv 0$、总接地质量 $G = \sum_j \Delta_j \equiv 0$；
  2. 任何真因果路由模型即使在 $\rho_{\mathrm{sp}} = 1$ 下亦恒有 $\Delta_{j_{\mathrm{corr}}} \equiv 0$、$a^*_{j^*} = 1$（平方位移下满足精确方差恒等式 $\mathbb{E}[\Delta_{j^*}\mid Q] = 2\operatorname{Var}(g(Q, W_{j^*})\mid Q)$），而捷径模型则立即暴露为 $a^*_{j_{\mathrm{corr}}} = 1$；
  3. 针对单次或多次蒙特卡洛替换估计 $\widehat{\Delta}$ 的二次归因损失满足精确毕达哥拉斯正交分解 $\mathbb{E}[\|q - \widehat{\Delta}\|_2^2] = \mathbb{E}[\|\Delta - \widehat{\Delta}\|_2^2] + \|q - \Delta\|_2^2$，**即使每窗仅 $R=1$ 次独立替换**，其唯一全局极小点仍精确等于真实因果敏感度 $\Delta$（零有限抽样极小点偏差）。

### 3. 定理 3：分层会话–数据包方差律、第一类错误爆炸与最优预算分配

在 $S$ 个独立会话、每会话 $n$ 个数据包的双层随机效应模型 $\Delta_{s,i} = \mu + \alpha_s + \varepsilon_{s,i}$（$\operatorname{Var}(\alpha_s) = \sigma_{\mathrm{sess}}^2$，$\operatorname{Var}(\varepsilon_{s,i}) = \sigma_{\mathrm{pkt}}^2$，组内相关系数 $\rho_{\mathrm{ICC}} = \sigma_{\mathrm{sess}}^2/(\sigma_{\mathrm{sess}}^2+\sigma_{\mathrm{pkt}}^2)$）下：

- **设计效应与朴素池化检验失效（定理 3a）**：总均值精确方差为 $\operatorname{Var}(\bar{\Delta}) = \frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{Sn} = \frac{\sigma_{\mathrm{tot}}^2}{Sn}\mathrm{DEFF}$，其中设计效应 $\mathrm{DEFF} = 1 + (n-1)\rho_{\mathrm{ICC}}$。朴素包级池化样本方差的期望不超过 $\sigma_{\mathrm{tot}}^2$，至少低估真实方差 $\mathrm{DEFF}$ 倍；在零假设 $\mu = 0 < \sigma_{\mathrm{sess}}$ 下固定 $S \ge 2$ 而令 $n \to \infty$ 时，双侧池化检验第一类错误概率收敛至 **$1$**，而会话级 $t_{S-1}$ 检验在所有 $n$ 与 $\rho_{\mathrm{ICC}}$ 下均保持精确名义显著性水平 $\alpha$。
- **不可约独立会话数下界（定理 3b）**：即便 $n \to \infty$，在检验水平 $\alpha$、检验效能 $1-\beta$、真实迁移增益 $\mu > 0$ 下，高斯已知方差下界严格要求 $S > S_{\min}^{\mathrm{Gauss}} = \frac{(z_{1-\alpha}+z_{1-\beta})^2\sigma_{\mathrm{sess}}^2}{\mu^2}$；未知会话方差的精确学生 $t_{S-1}$ 检验进一步引入自由度惩罚（$S_{\min}^{(t)} \approx S_{\min}^{\mathrm{Gauss}} + \frac{1}{2}z_{1-\alpha}^2 + 1$）。
- **Cauchy–Schwarz 最优成本分配（定理 3c）**：在总预算 $C_{\mathrm{tot}} = S(c_{\mathrm{setup}} + n c_{\mathrm{pkt}})$ 约束下，预算–方差乘积满足与 $S$ 无关的精确配方恒等式，唯一最优单会话包数与会话数为
  $$n^* = \sqrt{\frac{c_{\mathrm{setup}}\,\sigma_{\mathrm{pkt}}^2}{c_{\mathrm{pkt}}\,\sigma_{\mathrm{sess}}^2}} = \sqrt{\frac{c_{\mathrm{setup}}}{c_{\mathrm{pkt}}}\cdot\frac{1-\rho_{\mathrm{ICC}}}{\rho_{\mathrm{ICC}}}}, \qquad S^* = \frac{C_{\mathrm{tot}}}{c_{\mathrm{setup}} + n^* c_{\mathrm{pkt}}}。$$

---

## 二、Lean 4.36.0 机器核验摘要

[`CalibrationAttribution.lean`](CalibrationAttribution.lean) 仅导入 `{Mathlib.Analysis.InnerProductSpace.Basic, Mathlib.Tactic}`，在 `leanprover/lean4:v4.36.0` + `mathlib4 v4.36.0` 下以 `-DwarningAsError=true` 零警告通过编译（耗时 `19.42s`），共计 **22 条核心定理**，零 `sorry`/`admit`/`native_decide`，`#print axioms` 审计结果严格限定于标准公理 `[propext, Classical.choice, Quot.sound]`（完整记录见 [`LEAN_CHECK.txt`](LEAN_CHECK.txt)）：

- **定理 1 形式化核（11 条）**：`logisticNLL_decomp`、`logisticNLL_scale_blowup`、`mixFloor_strict_sign_pres`、`mixFloor_decision_invariant`、`mixFloor_bounds`、`mixFloor_nll_cap`、`minimax_const_mag_lower`、`minimax_const_mag_attained`、`minimax_nonconst_adversary_strict`、`mixFloor_objective_second_deriv_nonneg`、`reversal_and_damped_recovery_witness`（显式 4 样本有理数见证，同时严格证明 Brier 与精确对数 NLL 的双反转及混合阻尼双恢复）。
- **定理 2 形式化核（5 条）**：`observational_nonidentifiable_of_deterministic_coupling`、`swap_sensitivity_template_zero`、`swap_sensitivity_bystander_zero`、`quadratic_attribution_pythagorean`、`quadratic_attribution_strictly_proper`。
- **定理 3 形式化核（6 条）**：`hier_var_eq_deff_form`、`hier_var_session_floor`、`pooled_variance_expectation_le_total`、`session_count_irreducible_floor`、`cost_variance_square_completion`、`cost_variance_optimal_attained`。

---

## 三、确定性数值验证结果（`verify.py` & `results.json`）

复算与一致性校验命令（仅依赖 Python 3.10+ 与 NumPy）：

```bash
python verify.py --check
```

核心验证指标摘录自 [`results.json`](results.json)（与 `verify.py --check` 逐字节一致）：

| 验证项目 | 关键设定 | 核心数值结果 |
| :--- | :--- | :--- |
| **T1 · Stage 8B-1 两区间反转与恢复** | `512` 验证包拟合，`1,280` 测试包评估（`640` 覆盖内 + `640` 覆盖外） | 宿主原始 `Acc = 69.53%`（OOD `71.72%`）> $A_3$ `68.13%`（OOD `50.94%`），但原始 `NLL = 0.5773 > A3 = 0.5157`；纯温度缩放 `0.5211` **仍输给 $A_3$**；混合下界校准（$\hat{\tau}=0.9197, \hat{\eta}=0.0652$）实现 **`0/1280` 决策翻转**，全量 NLL 降至 **`0.4748 nat < 0.485 < 0.5157`**，单样本最大损失 `3.4225 < 理论上限 3.4228`。 |
| **T1 · 高分布内两区间与重尾鲁棒性** | 覆盖内 `~86.1%` / OOD `~70.5%`；2% 极端错判脉冲 `\|Z\|=25` | 两区间原始 `NLL = 0.6705` $\to$ 校准 `0.4114`（`0` 翻转）；2% 重尾脉冲下原始 `1.0677`、纯温度缩放 `0.7560`，混合下界稳控在 **`0.5274`**；极小极大映射在 $\varepsilon=0.30$ 对抗分布下精确达成 $H_2(0.30)=0.6109$（对比温度缩放 `3.4032`）。 |
| **T2 · 反事实波形替换归因** | $m=8$ 窗，$N=2{,}000$ 包，$\rho_{\mathrm{sp}}=0.98$（实测 `0.9795`） | 纯观测 $R^2$ 份额在 $(j^*, j_{\mathrm{corr}})$ 间近乎平分（`51.05%` vs. `48.89%`）；单窗替换归因对真因果模型给出 **`100.00%` / `0.00%`**（2% 泄露模型仍达 **`99.97%` / `0.03%`**），对捷径模型给出 `0.00%` / `100.00%`，对模板模型给出精确总接地质量 **`0.0000`**；毕达哥拉斯恒等式最大误差 `2.78e-17`。 |
| **T3 · 池化假阳性爆炸与最优预算** | $\sigma_{\mathrm{sess}}=0.05, \sigma_{\mathrm{pkt}}=0.15$（$\rho_{\mathrm{ICC}}=0.10$），$S=4, n=500$ | $\mathrm{DEFF}=50.90$，朴素池化检验双侧第一类错误率飙升至 **`78.84%`**（$n=2000$ 达 **`89.54%`**），而会话级 $t_3$ 检验稳定在 **`5.16%`**；$\mu=0.04, \alpha=0.05, 1-\beta=0.80$ 时 $S_{\min}^{\mathrm{Gauss}}=9.66$，精确未知方差 $t_{S-1}$ 需 **$S_{\min}^{(t)}=12$**；在 $C_{\mathrm{tot}}=2500, c_{\mathrm{setup}}=100, c_{\mathrm{pkt}}=0.25$ 下最优分配为 **$n^*=60, S^*\approx 21.74$**，相比 $S=4, n=2100$ 同预算方案方差降低 **`4.75×`**。 |

---

## 四、面向 Stage 9B-2 与 Stage 10 的盲测升级规范

1. **盲测 NLL 评分前置严格保号混合下界校准（升级 Stage 9B-2）**：所有神经宿主与规则基线在盲测对比前，统一在独立验证折上拟合 $(\hat{\tau}, \hat{\eta})$，强制审计三项硬指标——`decision_flips == 0`、经验过自信统计量 $\frac{1}{n_{\mathrm{dev}}}\sum_i e^{-y_i\hat{\tau}z_i}$ 以及单样本封顶 $\ln(2/\hat{\eta})$；存在显式 schema 匹配标记时同步报告分区间 $(\hat{\tau}_r, \hat{\eta}_r)$，彻底消除过自信导致的 Accuracy–NLL 假性反转。
2. **以单窗反事实替换双门限替代观测相关性与自述文本（升级 Stage 9B-2 / T12）**：盲测归因评分由两项耦合组成——(a) 波形接地门限 $G = \sum_j \Delta_j > G_{\min}$（直接否决模板解释），以及 (b) 相对独立单窗置换敏感度 $\widehat{\Delta}$ 的严格恰当二次损失（$R \ge 1$ 无偏）或 $R \ge 8$ 归一 Brier 评分，彻底分离真因果窗与高相关旁观窗。
3. **跨会话/跨设备迁移强制采用会话级检验与成本最优采样（升级 Stage 10 / T20）**：禁止将多会话数据包池化作包级独立检验；迁移结论必须通过会话级 $t_{S-1}$ 检验并辅以精确 $2^S$ 簇符号翻转置换检验（双侧 $\alpha=0.05$ 至少 $S \ge 6$）；立项前按 $S_{\min}^{(t)}$ 与 $n^* = \sqrt{\frac{c_{\mathrm{setup}}}{c_{\mathrm{pkt}}}\frac{1-\rho_{\mathrm{ICC}}}{\rho_{\mathrm{ICC}}}}$ 预注册独立会话数与单会话包数，避免把预算浪费在少量会话的过度采包上。
