# M4 pass 12（Frontier 3 / T3.2b）：`KCO` 与 `KLO` 独立冷启动红队审计报告（终审复核 PASS）

**审查范围：** `stages/F3p_clock_opt.md`（`KCO`）、`repro/check_f3p_clock_opt.py`、`repro/check_a12f_clock_opt.py`、`stages/F3p_lower_opt.md`（`KLO`）、`repro/check_f3p_lower_opt.py`、`repro/check_a12f_lower_opt.py`，并对照 `KC`、`KI`、`KD`、`FK`、`FQ`、`FL1`、`M4_pass10_finite.md`、`ORIGINAL_REQUEST.md` 及 `SPEC.md` 完成初审与修补后终审复核。

**最终结论（Final Verdict）：PASS（全部初审缺陷已修补并经独立 Challenger 交叉证书闭环验证，无回归）**

在初审阶段捕获并报告的 `check_f3p_clock_opt.py` 复高斯交叉余弦 $C_{hh}$ 过早取实部缺陷、`F3p_clock_opt.md` 两处符号笔误与 headline 上界、以及 `F3p_lower_opt.md`/`check_f3p_lower_opt.py` 梯形误差数字不符、形式自举序及同步宽度问题，现已**全部完成修补**，且两份完全独立的 Pass-12 交叉验证脚本 `repro/check_a12f_clock_opt.py`（$10^{50}$ 复区间 + 3D/2D 数值求积）与 `repro/check_a12f_lower_opt.py`（$10^{36}$ 分段多项式扫描线 + Bernstein 矩积分 + 2D 网格探测）均已补齐并通过实跑检验。

---

## 一、终审文件指纹与 4 脚本实跑复核

在工作目录 `<workspace>/R304_L2_Closure\closure_work` 下，以 `python -B -S -X utf8`（开启断言 `assert __debug__`，无 `-O`）实跑全部 4 份脚本，均退出 `0` 且无标准错误：

| 文件 / 脚本 | 字节 SHA-256 | 运行退出码 | 标准输出（CRLF→LF）SHA-256 |
|---|---|---|---|
| `stages/F3p_clock_opt.md` | `04d64046136f1d4cee6acaddbf14360c8bd77798ad6bc22f610e4076ade05fc3` | — | — |
| `repro/check_f3p_clock_opt.py` | `c5f708b356596fe97128c02ed794f6a106255f990b1f5f9d439b0e9b9cee4823` | `0` | `1cdb37e0aa14a57c0ae1db394693f85f73d2b825f0422261ad4b277f9ac25d16` |
| `repro/check_a12f_clock_opt.py` | `70245e1f52947c6432ce2b95b073ba996f0dd569f013be9bcea7e7fb08d162ca` | `0` | `29b3b45c0a64d6405bfb7203a202c320b67c3a92dbd71203475ac3c1dd6b5cf7` |
| `stages/F3p_lower_opt.md` | `c2b445cf3bd1b648cc51639a167f260bfc8e105ac181f751df78327f382b9d04` | — | — |
| `repro/check_f3p_lower_opt.py` | `350d6343167e16f51b54c43e8ed24e6a92e4474a8c13f76dbc4df7567d0c7522` | `0` | `d175f7b7fa6b854f828367e13546152a977f3cb82ff16bf45b2a4043abdee52d` |
| `repro/check_a12f_lower_opt.py` | `d2aa8c745b9eb4520c239a5c30025991dd27badb8bb11e488eca6115386c1cba` | `0` | `f7c0a66c68f143ce20db660db04bee408724f8bd31f73e4ca17e24d4ea8169ce` |

---

## 二、逐项终审判定与修补确认

### A. `F3p_clock_opt.md` (`KCO`)、`check_f3p_clock_opt.py` & `check_a12f_clock_opt.py`

| 编号 / 主题 | 初审 | 终审 | 修补确认与交叉验证证据 |
|---|---|---|---|
| **KCO1–KCO3**（有界对称微相位时钟、`M_h` 追踪、极限次序、`KCO3a`） | PASS（微瑕） | **PASS** | `F3p_clock_opt.md:56` 隐式求导分子已修正为 `1 + z b_{d,i}(T) + z\omega h_d(x_i)\sin(\dots)`；第 57 行上界 $<2$、$\chi$-缩放与 `< 3\cdot 10^{-14}` 实施误差均由主脚本与 `check_a12f_clock_opt.py` 独立复核（`impl_err <= 1.1537e-14`）。 |
| **KCO4**（谐波展开、`m=2` 非零频、Hölder/CS 四阶矩尾界） | PASS | **PASS** | `(KCO4)`, `(KCO4a)`, `(KCO4b)` 全部公式严密，$B_{m+1}/B_m < 2(1+\omega/2)e < 12$（$12 z M_h < 1$）与四阶矩界通过。 |
| **KCO5 & `(KCO)`**（复高斯闭式、$C_{hh}$、净收益、上界声明） | REVISE | **PASS** | 1. `check_f3p_clock_opt.py:206–212, 237` 已改为 `E_h1h2_cos_c` 返回完整复数、在 `sum(ci * cj * ...)` 后取 `.r`，不再过早截实部。<br>2. `F3p_clock_opt.md:122`（原 120）已修正为 $\cos(\alpha D X^2 - \psi)$ 与 $(w_0, s_c)$ 一致。<br>3. `check_f3p_clock_opt.py` 认证 $C_{hh} \in (-1.52825\cdot 10^{-6}, -1.52824\cdot 10^{-6})$、$\mathcal C_0 - \mathcal C_z > 1.2956519\cdot 10^{-8}$、`U_new < -1.49631384364121 <= -1.4963138436 < -1.4963138425`。<br>4. 独立 `check_a12f_clock_opt.py`（$10^{50}$ 精度 + 3D/2D 确定性中点求积）全部数值吻合至 $10^{-10}\text{–}10^{-13}$ 级：$|J| = 5.73676117\cdot 10^{-5}$（3D `5.73676089e-5`）、$V_h = 4.10635463\cdot 10^{-5}$（3D `4.10635451e-5`）、$C_{hh} = -1.52824915\cdot 10^{-6}$（3D `-1.52824966e-6`）、$Q_h = 1.80584775\cdot 10^{-8}$（2D `1.80584709e-8`）、$\mathcal C_0 - \mathcal C_z = 1.29565195\cdot 10^{-8}$、$U_{\rm new} = -1.49631384364124 \le -1.4963138436$。 |
| **KCO6**（连续微相位解耦与 `T3.2b` 收敛/振荡边界） | PASS | **PASS** | 第 174–179 行已同步为 $(-2.1477265, -1.4963138436]$，明确保持 `T3.2b` 收敛或振荡未决的诚实边界。 |

---

### B. `F3p_lower_opt.md` (`KLO`)、`check_f3p_lower_opt.py` & `check_a12f_lower_opt.py`

| 编号 / 主题 | 初审 | 终审 | 修补确认与交叉验证证据 |
|---|---|---|---|
| **KLO1**（紧逼 `KI2` 判别式边界：$0.101021, 0.084076, 0.086496$） | PASS | **PASS** | `F3p_lower_opt.md:19–20` 已顺手修去 `a_0^2` 与 `p_1` 重名笔误（改写 $L_*(1-x)^2$ 与 $q_0, q_1, q_2$）；`check_a12f_lower_opt.py` 独立复验 $m_* = 0.97785 < 0.979$、$P'(m) \le -0.269284 < 0$、二次判别余量 $2.922837\cdot 10^{-6} > 2.92\cdot 10^{-6}$。 |
| **KLO2**（`KI4` 参数 $\ell=0.586, N=54200$、分摊区间 $I,J$ 与格算误差） | REVISE | **PASS** | 1. `F3p_lower_opt.md:42` 已将 $34000\delta_x^2/(8B)$ 上界修正为 `< 3.93\cdot 10^{-6}`，并显式声明未缩放 $H_j, D_j$ 导数 Lipschitz $< 3000$。<br>2. `check_f3p_lower_opt.py:252–254, 306–313, 339` 已补齐 `H_der_bound < 3000 and D_der_bound < 3000`、`trap_tv < 3.93e-6`，并先用非循环的 `max_G_I < 2`、`max_G_J < 2` 解除自举顺序。<br>3. 独立 `check_a12f_lower_opt.py` 以零梯形误差精确分段扫描线 + Bernstein 矩积分验证：`S = 1.274845 > 1.27025`, `U = 1.264295 < 1.26763`, `|H_0'| <= 4.5160 < 20`, `|D_0'| <= 1.0876 < 12`, `max|H_j'| = 583.08 < 3000`, `max|D_j'| = 6.41 < 3000`, 精确 `4*sum(TV) = 11082.83 < 34000`, `P_full_ub = 4.247846324 < 4.24785`, `P_hard_ub = 4.171627769 < 4.17164`（并与 `KD4` 闭式 `4.171626769` 吻合）。 |
| **KLO3**（`KD` 对数导数界、`f_+` 凹性与分段覆盖） | PASS | **PASS** | `check_a12f_lower_opt.py` 独立复验 `KD4` 斜率 `0.645907847 > 0.645907` 与 `1.335385973 < 1/0.748847`、$v(f, 2f_+-f)$ 凹性、$[0.24, 2\theta]$ 单调性、分段覆盖及 2D 网格探测（`min_margin = 4.241255e-7 > 0`），证得 `(KLO3)`（$\omega = 0.000598, c_1=0.28, c_2=0.20$）。 |
| **KLO4–KLO5 & `(KLO)`**（`KI+KD` 联合、纯分数核验、宽度同步） | PASS（待同步） | **PASS** | `F3p_lower_opt.md:8, 88–89, 91` 与 `check_f3p_lower_opt.py:496–498` 已全部同步至 `U_new = -1.4963138436` 与新宽度 `0.6514126564 < 0.6519189055`。主脚本与 `check_a12f_lower_opt.py` 均确认 `P_mix = 4.24781689 < 4.247820`、`C_opt = -2.14772540 > -2.1477265 > -2.148232748`。 |

---

## 三、Milestone C 放行结论

所有 Frontier 3 (`T3.2b`) 交付件（`F3p_clock_opt.md`、`F3p_lower_opt.md` 及对应 4 份确定性验证脚本 `check_f3p_clock_opt.py`、`check_a12f_clock_opt.py`、`check_f3p_lower_opt.py`、`check_a12f_lower_opt.py`）均已达到 **Pass-12 PASS** 标准，可正式进入 Milestone D 终稿汇总、矩阵与状态同步及全套件冻结门禁验证阶段：
- 无条件紧缩后的双库最优余项渐近聚点区间：
  $$-2.1477265 < \liminf_{n\to\infty} R_n \le \limsup_{n\to\infty} R_n \le -1.4963138436,\qquad \text{宽度} = 0.6514126564 < 0.6519189055.$$
- `T3.2b` 关于 $\lim_{n\to\infty} R_n$ 是否存在或振荡仍严格标记为**未决（OPEN）**，无任何超范围断言。
