# KLO：KI 逆存活与 KD 互易方差的联合精细优化

本节联合锐化 [KI](stages/F3p_inverse.md) 的三色行倾斜—逆存活参数与格算分摊，以及 [KD](stages/F3p_variance.md) 的密支对数斜率极限与分段凹性包络，在原双库模型中证明
$$
 \boxed{\displaystyle
 \liminf_{n\to\infty} R_n > -2.1477265 > -2.148232748,} \tag{KLO}
$$
其中 $R_n = n\Lambda \inf_M g_n - \ln n$。本证仍沿用 [KZ](stages/F3p_cell.md) 的逐单元框架与 [M4 pass 10](stages/M4_pass10_finite.md) 第 5 节的顺序计费，不使用任何单库条件矩假设。合用 [KCO](stages/F3p_clock_opt.md) 的上界，无条件渐近区间缩窄至 $(-2.1477265,\ -1.4963138436]$，宽度降至 $0.6514126564 < 0.6519189055$。

## KLO1. 紧逼 KI2 判别式边界的三色行倾斜常数

沿用 [KI](stages/F3p_inverse.md) §2 的记号：$\Delta = L - L_*$，$x = (1 - L_*)/\Delta$，$y = (L_* - L_1)/\Delta$，$u = 1 - p_1 = x + y p_1$，$r = x + y z\ (z\in[0, p_1])$，以及 $P(m) = r m^2 - (1 + L r^2 - \alpha^2)m + L r \le 0$。原 KI2 选取保守值 $(0.10099, 0.084, 0.08648)$，其中二次判别余量超过 $3\cdot 10^{-4}$。现将三项倾斜下界同步紧推至接近解析边界的精确有理值：
$$
 \kappa_h = 0.101021,\qquad \kappa_d = 0.084076,\qquad \kappa_\times = 0.086496 . \tag{KLO1}
$$
取 $m_* = L_* + \kappa_d L \Delta$。由 `repro/check_f3p_lower_opt.py` 的向外有理区间核验：

1. $(1 - p_1)/L_0 > \kappa_h$，$x/L_0 > \kappa_\times$，且 $\kappa_h > \kappa_\times > \kappa_d$；
2. $m_* < 0.979$，$P'(m) \le 2\cdot 0.317 m_* - 1 + L_*(1 - x)^2 < 0$（对一切 $m \le m_*$ 及 $z\in[0, p_1]$ 一致成立）；
3. 代入 $r = x + y z$ 写成 $P(m_*) = q_0 + q_1 z + q_2 z^2$，有 $q_2 > 0$ 且精确判别余量 $q_0 - q_1^2/(4 q_2) > 2.92\cdot 10^{-6} > 0$。

故必有 $m > m_*$ 及 $R_{00} > \kappa_{b,b'} \max(t_{i0}, t_{i'0})$，三种情形余量均严格为正。由紧性与 KI1–KI3 完整延续至有限长度的 $\xi_b = L\kappa_b$ 及 $q_d = (\kappa_\times/\kappa_d)^g$。

## KLO2. 精细化 KI4 阶距、零档分摊区间与高分辨率格算

在 [FQ](stages/finite_audit_joint.md) §2–4 与 KI4 的三档框架下保持 $d = 2.92770$，将阶距由 $\ell = 0.59$ 优化为
$$
 \ell = 0.586,\qquad e_j = j\ell\ (j = 0,1,2,3),
$$
并将离散格点分辨率加倍为 $N = 54200$（$\delta_x = B/N < 5.1\cdot 10^{-5}$，固定点单位 $C = 10^{17}$）。同时，在 $542$-分格上联合优化零档 $D_0 \mapsto H_0$ 的双向分摊区间：
$$
 I = [14B/542,\, 256B/542],\qquad J = [268B/542,\, 444B/542].
$$
对上述配置，全部前置条件与误差由 `repro/check_f3p_lower_opt.py` 逐项向外区间认证：

1. **尾部截断与一阶导界**：$3\ell < B,\ 20A + 3\ell < 17B,\ 2B + 3\ell < 8$ 仍成立，$k\ge 21$ 及 $r\le -17$ 尾部均严格小于 $\varepsilon/4\ (\varepsilon = 10^{-8})$。未缩放函数导数满足 $H_0' < 20,\ D_0' < 12$，故 $|G'| = |H_0' - D_0'| < 32$。
2. **符号不变性与供给路由**：区间网格内 $\min_{I\cup J}(e^x |G|)/e^{444B/542} > 32\delta_x/2$，故两区间上 $G$ 符号不变且 $|G|\le 2$；$(e^x G)'$ 的段内 Lipschitz 界 $< 320$。梯形上下包络给出 $S = \int_I e^x g\,dx > 1.27025$，$U = \int_J e^x r\,dx < 1.26763 < S$。供给中点区间 $[(14+268)B/1084,\, (256+444)B/1084]$ 跨越唯一内部折点 $2\ell$（满足 $\ell < (14+268)B/1084 < 2\ell < (256+444)B/1084 < 3\ell$），在两端点与 $2\ell$ 处均满足供给下界 $K_{\min} > 0.947$，且 $\sup_I(e^{x/2}g)\sup_J(e^{x/2}r) < K_{\min} S$。
3. **精细变差与位移误差**：由 [KI4](stages/F3p_inverse.md) 与 [FQ4](stages/finite_audit_joint.md) 显式计算 4 个 $H_j$ 与 4 个 $D_j$ 导数的总变差之和（每个线性规划系数绝对值不超过 $1$），得
$$
 4\sum_{j=0}^3\big(\mathrm{TV}(H_j') + \mathrm{TV}(D_j')\big) < 34000
$$
   （代替原先粗放的 $10^5$），配合 $N = 54200$ 使梯形插值总误差降至 $34000\delta_x^2/(8B) < 3.93\cdot 10^{-6}$；显式计算 `FJ4` 变差及 [FL1](stages/finite_audit_shifted.md) 位移总误差严格小于 $10^{-6}$。同时核验全部未缩放 $H_j, D_j$ 导数均满足 Lipschitz 上界 $< 3000$。

逐相位分段线性规划（11 个断点对应的有理顶点表）及纯硬支凸组合均值严格满足：
$$
 P_{\rm full} < 4.24785\ (< 4.250),\qquad
 P_{\rm hard} < 4.17164\ (< 4.172). \tag{KLO2}
$$
两项压力常数均较 KI（$4.250, 4.172$）获得严格改善。

## KLO3. 密支对数斜率极限与凹性端点精确化 KD2

沿用 [KD](stages/F3p_variance.md) 的定义，令 $q = e^{-B}$，$d_{\rm step} = 1/(2L_*') \le 10^{-30}$，$V_{\min} = e^{-B} B^2 q / [2(1-q)^3]$。由 KD4，理想连续核 $F/V_2$ 的精确值域为 $\big[\frac{2(1-q)}{B(1+q)},\, \frac{1-q}{B\sqrt q}\big]$。选取接近两解析边界的有理系数：
$$
 a_0 = 0.748847,\qquad b_0 = 0.645907,\qquad \beta = a_0 b_0 .
$$
直接核验 $\frac{2(1-q)}{B(1+q)} / \big(1 + d_{\rm step}\frac{1-q}{B\sqrt q}\big) > b_0$ 且 $\frac{1-q}{B\sqrt q} + \frac{d_{\rm step}}{(1-q)V_{\min}} < \frac{1}{a_0}$，因而 KD4 的双侧对数导数界 $b_0 \le J_d'(x)/J_d(x) \le 1/a_0$ 与 KD5、KD6 全程成立。

为在 $f\in[0, 2\theta]$、$f_+\in[0, f]$、$r = 2f_+ - f$ 上最大化 $\omega$ 同时保持 $\mathcal E(f,r) = a_0\Gamma(f) + \frac{a_0}{2}\ln(1 + \beta v(f,r))$ 的严格正坡度增量 $c_1, c_2 > 0$，无需在 $f_+$ 上使用粗放的线性弦放缩。由 (KD7) 第一式将 $r = 2f_+ - f$ 代入：
$$
 v(f, 2f_+ - f) = v(f, -f) + \frac{4 A^2 c f(U^2 + A^2 c)}{S(f)^2} f_+ - \frac{4 A^4 c^2}{S(f)^2} f_+^2 .
$$
对任意固定 $f\in[0, 2\theta]$，二次项系数 $-4 A^4 c^2 / S(f)^2 < 0$，故 $f_+ \mapsto v(f, 2f_+ - f)$ 为严格凹函数；又因 $x\mapsto \frac{a_0}{2}\ln(1+\beta x)$ 在 $[0,\infty)$ 上严格递增且凹，而 $-c_1 f_+$ 为仿射函数，所以复合函数
$$
 f_+ \longmapsto \mathcal E(f, 2f_+ - f) - c_1 f_+ - c_2(2\theta - f)
$$
在闭区间 $[0, f]$ 上**严格凹**，其全局最小值必在两端点 $f_+ = 0$（$r = -f$）或 $f_+ = f$（$r = +f$）之一达到。

进一步在区间 $[0.24, 2\theta]$ 上核验 $S'(f) < 0$、$M'(f) < 0$、$M(2\theta) > 0$ 且 $((M(0.24) + f M'(f)) S(f) - 2 f M(0.24) S'(f)) < 0$，从而 $v(f, -f) = A^2 f M(f)/S(f)^2$ 与 $\Gamma(f)$ 在 $[0.24, 2\theta]$ 上同时严格单调递减，即 $f\mapsto \mathcal E(f, -f)$ 严格递减。利用上述性质做分段有理覆盖：

* $f_+ = 0$ 情形：在 $[0, 0.24]$ 用 $24$ 段精确二次极值包络，在 $[0.24, 2\theta]$ 用基于严格单调性的分级加密网格（在 $2\theta$ 端作 $14$ 步二分加密至宽度 $< 10^{-8}$）；
* $f_+ = f$ 情形：在 $[0, 2\theta]$ 用 $64$ 段精确二次极值包络。

证书全程无依赖放大损失，严格证明
$$
 \mathcal E(f, r) \ge 0.000598 + 0.28 f_+ + 0.20 (2\theta - f)\qquad (\omega = 0.000598 > 0.00055). \tag{KLO3}
$$

## KLO4. 联合下界、宽带对比与未决边界

按 [KD3–KD4](stages/F3p_variance.md) 及 [M4 pass 10](stages/M4_pass10_finite.md) 第 5 节的顺序计费（先于条件 Jensen、分摊和槽转移完成折扣，使正部压力系数化为全支与硬支的仿射组合，且保持 KZ1–KZ2 缺口项与 KD1 附加项不变），令 $\lambda_\omega = e^{-b_0 \omega}$ 与 $Z_* = [1 + (A/B)^2 v/w]^{-1/2}$，代入 KLO2 与 KLO3 得
$$
 P_{\rm mix} = P_{\rm full}\lambda_\omega + P_{\rm hard}(1 - \lambda_\omega) < 4.247820,\qquad
 C_\omega^{\rm opt} = -1 - \ln(Z_* P_{\rm mix}) > -2.1477265. \tag{KLO4}
$$
由 (KLO3) 附加项非负（$f=0$ 时取零），舍去非负附加项即得 (KLO)。联合 [KCO](stages/F3p_clock_opt.md) 所得上极限，原双库模型最优余项 $R_n = n\Lambda \inf_M g_n - \ln n$ 的无条件渐近聚点区间收紧为
$$
 -2.1477265 < \liminf_{n\to\infty} R_n \le \limsup_{n\to\infty} R_n \le -1.4963138436,\qquad
 \text{区间宽度} = 0.6514126564 < 0.6519189055 . \tag{KLO5}
$$
对照 [KCO6](stages/F3p_clock_opt.md) 所证结构边界：KLO 联合优化把任意档案的全局下界提高了逾 $5.06\cdot 10^{-4}$，KCO 把连续微相位时钟族的上界进一步压低至 $-1.4963138436$，但两者之间仍存在约 $0.6514$ 的间隔；由于一般编码器—译码器尚未约化为 [FK2](stages/finite_audit_kernel.md)/[KCO3](stages/F3p_clock_opt.md) 核族，且单库极限场 ([KE](stages/F3p_energy.md), [KQ](stages/F3p_touch.md), [KA](stages/F3p_rooted.md)) 与单库振荡 ([单库严格振荡](stages/finite_audit_single.md)) 不能跨库移植，故 `T3.2b` 关于 $\lim_{n\to\infty} R_n$ 是否存在或振荡仍严格未决。

**复核。** `repro/check_f3p_lower_opt.py` 以纯有理区间与独立纯分数 `loexp`/对数级数双重核验 KLO1–KLO5 全部参数与不等式，并验证合用 KCO 后的新宽度 $0.6514126564$（单遍运行约 $11.4$ 秒）。
