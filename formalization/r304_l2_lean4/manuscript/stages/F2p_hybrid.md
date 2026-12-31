# HY · 鲁棒投影的锐常数、RB–PX 混合变分与双库中带障碍

**范围与诚实边界。** 本节系统锐化 [RB](stages/F2p_robust.md) 并给出它与 [PX](stages/F2p_progressive.md)、[HJ](stages/F2p_hjb.md) 的联合扩展及其精确限度：
1. **无条件锐化（HY1–HY2）：** 将 (RB1)–(RB2) 的粗糙常数 $8$ 压至全局精确锐常数 $K_* = \frac{2\ln 2}{2\ln 2 - 1} \in (3.588699, 3.588700)$，给出任意耦合倍率 $\gamma > 1$ 下的精确锐常数族 $(K_I(\gamma), K_{\rm miss}(\gamma))$ 与特性线精确对数积分及其切线斜率上界 $(1-u)^{-1}$，并证明当 $p/\tau \to 0$ 时 (RB5) 的向后转移指数可推进至 $\delta \to 1/3$。
2. **受限范围新扩展（HY3–HY4）：** 将单向条件 (PX1) 推广至广义连续/Orlicz 负载尾部（含一阶期望发散但具对数尾部的情形），并在宏观活跃度尺度门槛 $\beta_*\ln 2 = o(v\mu B)$（即 $\mu B \gg e^{-4h}$）下将静态开机 (RB6) 与 PX4–PX6 几何掩码退火势融合，证明**无需正向小背景流、无需标记钟启动、无需红蓝 $\mathcal L_m$ 控制**的联合静态-渐进下界，保留显式非负 Bregman 散度余项，并在末端建立与 [KT](stages/M2_stationary.md) 同形的未钉位两端配对恒等式。
3. **定量障碍与未决边界（HY5）：** 证明合并 RB、PX、HJ 与 [ET](stages/F2p_endpoint.md) 仍**不能**闭合无预定配对且无 $C_0 k$ 列次数上限的临界中带（T2.1b / T2.2c），给出精确的三元定量阻断：$T/v$ 尺度守恒律（$\beta$-阻尼吸收强制 $M_{t_f}/t_f \gtrsim (T/v)B \gg B$）、无列上限的零幅度拥塞与共用标签偏差，以及仅依条件积表的 [EO](stages/F2p_pulse.md) 多周期脉冲缺口。

## HY1　RB1 的精确锐常数与一般耦合优化

**定理 1（精确投影锐常数）。** 固定任意耦合倍率 $\gamma > 1$，取 $0 < p \le 1/\gamma$ 及 $r \in [0, 1]$。令 $D_2$ 为 Bernoulli KL，定义
\[
 K_I(\gamma) = \frac{\gamma\ln\gamma}{\gamma\ln\gamma - \gamma + 1},\qquad
 K_{\rm miss}(\gamma) = \frac{1}{\ln x_m(\gamma)},
 \tag{HY1}
\]
其中 $x_m(\gamma) > \gamma$ 是凸方程 $\gamma\ln x = x - 1$ 在 $(\gamma, \infty)$ 上的唯一实根。则对一切 $p \in (0, 1/\gamma]$ 与 $r \in [0, 1]$ 一致成立
\[
 \begin{aligned}
 \gamma p\, D_2\!\left(\min\!\left(1,\frac{r}{\gamma p}\right)\Big\Vert\frac{1}{\gamma}\right)
  &\le K_I(\gamma)\, D_2(r\Vert p),\\
 (r - \gamma p)_+
  &\le K_{\rm miss}(\gamma)\, D_2(r\Vert p) .
 \end{aligned}
 \tag{HY2}
\]
两个常数对每个 $\gamma > 1$ 均为**全局精确锐常数**（当 $p \downarrow 0$ 时分别沿 $r = \gamma p$ 与 $r = x_m(\gamma)p$ 达到极限等号）。特别在标准倍率 $\gamma = 2$ 时，
\[
 K_* = K_I(2) = \frac{2\ln 2}{2\ln 2 - 1} \in (3.588699, 3.588700) < \frac{18}{5},\qquad
 K_{\rm miss}(2) \in (0.795905, 0.795906) < \frac{4}{5} .
\]

**证明。** 对一切 $u, v > 0$ 有基本散度不等式 $u\ln(u/v) - u + v \ge 0$（由对数凸性，端点 $u \to 0$ 按连续延拓）。取 $r = px$（$0 \le x \le 1/p$）及 $u = 1 - px,\ v = 1 - p$，因 $u - v = p(1 - x)$，得通用线性化下界
\[
 \frac{D_2(px\Vert p)}{p}
  = x\ln x + \frac{1 - px}{p}\ln\frac{1 - px}{1 - p}
  = (x\ln x - x + 1) + \frac{u\ln(u/v) - u + v}{p}
  \ge \phi_1(x) := x\ln x - x + 1 .
 \tag{HY3}
\]

先证 $r \ge \gamma p$ 支。此区 (HY2) 第一式左端恒为 $\gamma p\ln\gamma$，右端 $D_2(r\Vert p)$ 关于 $r \in [\gamma p, 1]$ 严格递增，故于 $r = \gamma p$ 取最小值；代入 (HY3) 得 $D_2(\gamma p\Vert p) \ge p(\gamma\ln\gamma - \gamma + 1)$，即证第一式。对第二式，令 $x = r/p > \gamma$，(HY3) 给出
\[
 \frac{r - \gamma p}{D_2(r\Vert p)}
  \le \frac{x - \gamma}{x\ln x - x + 1} =: g(x) .
\]
求导，$g'(x)$ 分子为 $(x\ln x - x + 1) - (x - \gamma)\ln x = \gamma\ln x - x + 1$。函数 $\psi_\gamma(x) = x - 1 - \gamma\ln x$ 在 $(\gamma, \infty)$ 严格凸，且 $\psi_\gamma(\gamma) = \gamma - 1 - \gamma\ln\gamma < 0$（因 $\ln\gamma > 1 - 1/\gamma$）、$\lim_{x\to\infty}\psi_\gamma(x) = +\infty$，故 $\psi_\gamma$ 在 $(\gamma, \infty)$ 上存在唯一零点 $x_m(\gamma) > \gamma$，$g$ 于该点达唯一极大值。代入 $x_m\ln x_m - x_m + 1 = (x_m - \gamma)\ln x_m$ 得 $g(x_m) = 1/\ln x_m(\gamma)$，证毕第二式。

再证 $r = \gamma p x \le \gamma p$（$0 \le x \le 1$）支。由 (HY3) 化为检验单变量函数
\[
 F_\gamma(x)
  = K_I(\gamma)\big[\gamma x\ln(\gamma x) - \gamma x + 1\big]
    - \gamma D_2(x\Vert 1/\gamma)
  \ge 0 \qquad (x \in [0, 1]) .
\]
在 $(0, 1)$ 内计算一、二阶导数：
\[
 F_\gamma'(x)
  = \gamma(K_I(\gamma) - 1)\ln(\gamma x)
    + \gamma\ln\frac{\gamma(1 - x)}{\gamma - 1},\qquad
 F_\gamma''(x)
  = \frac{\gamma\big[(K_I(\gamma) - 1) - K_I(\gamma)x\big]}{x(1 - x)} .
\]
明显 $F_\gamma(1/\gamma) = F_\gamma'(1/\gamma) = 0$ 且 $F_\gamma(1) = K_I(\gamma)(\gamma\ln\gamma - \gamma + 1) - \gamma\ln\gamma = 0$。二阶导数在 $x_*(\gamma) = 1 - 1/K_I(\gamma) = \frac{\gamma - 1}{\gamma\ln\gamma}$ 处唯一由正变负。因为 $\ln\gamma < \gamma - 1$ 对一切 $\gamma > 1$ 严格成立，故恒有
\[
 \frac{1}{\gamma} < x_*(\gamma) < 1 .
\]
在 $[0, x_*(\gamma)]$ 上 $F_\gamma$ 严格凸且驻点在 $1/\gamma$，故 $F_\gamma \ge 0$（且 $F_\gamma(x_*) > 0$）；在 $[x_*(\gamma), 1]$ 上 $F_\gamma$ 严格凹且两端点 $F_\gamma(x_*) > 0$、$F_\gamma(1) = 0$，故 $F_\gamma \ge 0$ 亦成立。证毕。

**推论（推广 RB1）。** 在 [RB1](stages/F2p_robust.md) 设定下对任意 $\gamma > 1$ 及 $0 < p \le 1/\gamma$，取独立 $T \sim \nu_{\gamma p}$ 耦合（$T_i = 1_{\{U_i \le \gamma p\}},\ S' = S \cap T$），并在参考分布中于 $T_i = 1$ 时置概率 $1/\gamma$、$T_i = 0$ 时置 $0$。因 $S'_{<i}$ 由 $(T, S_{<i})$ 决定且未来 $T_{>i}$ 独立，与 RB1 完全相同的链规则与条件 KL 凸性给出
\[
 I(S'; A\mid T) \le K_I(\gamma)\, J_s,\qquad
 E|S\setminus T| \le K_{\rm miss}(\gamma)\, J_s,
\]
从而 (RB1) 以显式优化常数成立：
\[
 E D_{\rm KL}(P_{A_S\mid S}\Vert\theta_S)
  \le E_T D_{\rm KL}(P_{A_T}\Vert\theta_T) + C_\nu(\gamma)\, J_s,\qquad
 C_\nu(\gamma) = 1 + K_I(\gamma) + K_{\rm miss}(\gamma)\ln(1/\nu) .
 \tag{HY4}
\]
当 $\gamma = 2$ 时，将 (RB1) 原隐含系数 $1 + 8 + (\ln 2 - 1/2)^{-1}\ln(1/\nu)$ 中的常数底数由 $9$ 降至 $1 + K_* \approx 4.5887$（缩减约 $49.0\%$），并将 $\ln(1/\nu)$ 惩罚系数由 $(\ln 2 - 1/2)^{-1} \approx 5.1774$ 降至 $K_{\rm miss}(2) \approx 0.7959$（缩减约 $84.6\%$，使整体常数 $C_\nu(2)$ 对小 $\nu$ 缩减四分之三以上）。

## HY2　特性线精确积分与向后转移极限 $\delta \to 1/3$

沿用 [RB2–RB3](stages/F2p_robust.md) 的稀有反排记号：$\tau = 1 - e^{-t} \in (0, 1 - e^{-1}]$，理想后验 $\eta_i^t(Z_i) \in [\nu_\eta, 1 - \nu_\eta]$，其中可显式取 $\nu_\eta = \nu^2/(1-\nu)$，且 PDE 斜率常数 $C_1 = C_1(\nu) \ge 1$。改取稀薄抽样率 $\gamma p$（$\gamma > 1$），要求 $u := \gamma C_1 p/\tau < 1$（例如取 $u \le 1 - \sigma,\ \sigma \in (0, 1)$）。

沿特性线 $x(y) = (\gamma p - y) C_1 / \tau$ 从 $(\gamma C_1 p/\tau, 0)$ 积分到 $(0, \gamma p)$，因 $1 - x(y) - y = 1 - u + (C_1/\tau - 1)y$ 在 $y \in [0, \gamma p]$ 上线性递增，不必如原稿以全程最小值 $1/2$ 粗放放缩，而是直接精确积分；再由严格凸函数 $h(t) = -\ln(1 - t)$ 在 $[\gamma p, u]$ 上的割线斜率严格小于右端切线斜率 $h'(u) = (1 - u)^{-1}$（注意 $\frac{C_1}{C_1 - \tau} = \frac{u}{u - \gamma p}$），得
\[
 \Phi(0, \gamma p)
  \le u K_m'
      + \frac{C_1 K_c'}{C_1 - \tau}
        \ln\!\left(\frac{1 - \gamma p}{1 - u}\right)
  \le u\left[K_m' + \frac{1}{1 - u} K_c'\right] .
 \tag{HY5}
\]
其中当 $u \le 1/2$ 时 $(1-u)^{-1} \le 2$，且 $u \downarrow 0$ 时 $(1-u)^{-1} \to 1$（亦可直接保留精确积分因子 $\kappa_{\rm ex}(s, u) := \frac{1}{u(1-s)}\ln\frac{1-su}{1-u} < (1-u)^{-1}$，其中 $s = \tau/C_1 \in (0, 1)$）。代入 (HY4) 得 (RB4) 中 $J_*$ 的精确显式系数，并使 [RB3](stages/F2p_robust.md) 式 (RB5) 的向后转移阈值达到
\[
 \delta(\gamma, p/\tau)
  = \min\!\left\{1,\;\left(2 + K_I(\gamma) + K_{\rm miss}(\gamma)\ln(1/\nu_\eta)
      + 2u\left[1 + \frac{1}{1 - u}\right]
    \right)^{-1}\right\} .
 \tag{HY6}
\]
**推论（渐近解耦极限）。** 在任何固定内点常数 $\nu > 0$ 的稀薄渐近区 $p/\tau \to 0$（如 [PX4](stages/F2p_progressive.md) 中 $p/\tau \asymp e^{-3h} \to 0$），取缓增耦合倍率 $\gamma = \min\{\sqrt{\tau/(C_1 p)},\; \tau/(4 C_1 p)\} \to \infty$，同时满足 $u = \gamma C_1 p/\tau \to 0$、$K_I(\gamma) \to 1$ 与 $K_{\rm miss}(\gamma) = 1/\ln x_m(\gamma) \to 0$。于是内点对数惩罚 $\ln(1/\nu_\eta)$ 被彻底消解，由 $(1-u)^{-1} \to 1$ 严格给出极限向后转移指数
\[
 \liminf_{p/\tau\to 0}\ \delta(\gamma, p/\tau) \ge \frac{1}{3} .
\]

## HY3　广义尾部扩展与 RB4–PX 无小背景流联合变分下界

**命题 2（广义连续尾部下的 PX2）。** 保持 [PX1](stages/F2p_progressive.md) 的单向设定（不设 $E\max_x A(x) \le C_0 B$ 上包络），定义本位拥塞尾函数
\[
 \varepsilon(m) = \frac{1}{B} E\sum_{i\in I} a_i(X)\, 1_{\{N_i(X) > m\}}
 \qquad (m \ge 1) .
\]
若存在截断尺度 $m \ge 1$ 及 $\theta \in (0, 1)$ 使 $\varepsilon(m) \le (1 - \theta)\alpha$，则以有效边界常数 $\alpha_{\rm eff} = \theta\alpha$、$\beta = m/k$ 替代 (PX1) 的参数，结论 (PX2) 仍以依赖 $(\nu, \alpha_{\rm eff})$ 的常数原样成立。特别地：
* **广义 Orlicz 负载矩：** 若存在递增非负函数 $\psi : [0, \infty) \to [0, \infty)$ 使 $E\sum_i a_i(X)\psi(N_i(X)/k) \le C_0 B$，则取 $\beta = \inf\{t \ge 1/k : \psi(t) \ge 4C_0/\alpha\}$（当 $\psi(t) = \ln^\kappa(e + t),\ \kappa > 0$ 时即使一阶期望 $E\sum_i a_i N_i$ 发散，仍有 $\beta = O(1)$ 与完整 $1 + u^{2/3}$ 阶）；
* **慢增截断带：** 只要沿序列存在一致远离零的 $\theta \in (0, 1)$ 及 $\beta = \beta(u) \ge 1/k$ 满足 $\beta\ln^2(e + \beta) = o(u^2)$ 与 $\varepsilon(\beta k) \le (1 - \theta)\alpha$，(PX2) 依然给出无界超常数下界 $1 + \min\!\left\{(u^2/\beta)^{1/3},\, \frac{u^2}{\beta\ln^2(e+\beta)}\right\} \to \infty$。

**证明。** 将 PX3 预读后的总振幅与净收益损失 $(\alpha/4 + 2\lambda m)B$ 改计为 $(\varepsilon(m) + 2\lambda m)B$。取 PX3 中的缩放参数 $\gamma_{\rm px} = \alpha_{\rm eff}/2^{14}$、$v = \gamma_{\rm px}\min(1, 1/(\beta T))$，得 $2\lambda m = 32 v \beta T \le 32\gamma_{\rm px} \le \alpha_{\rm eff}/512$，从而剩余实验净收益仍至少为 $\alpha_{\rm eff} B/2$。后续 PX4–PX8 完全不变，依赖 $(\nu, \alpha_{\rm eff})$ 的常数给出 (PX2)。证毕。

下述定理将 [RB4](stages/F2p_robust.md) 的静态开机 (RB6) 与 PX4–PX6 的几何掩码退火势结合，完全绕过 PX7 的正向小背景流、标记钟启动与红蓝 $\mathcal L_m$ 控制。

**定理 3（RB4–PX 无小背景流联合变分下界与 Bregman 剩余）。** 在 (PX1)（取 $\alpha_{\rm eff} = \alpha$）或命题 2（取一致 $\alpha_{\rm eff} = \theta\alpha$）下反设 (PX2) 失败，沿 PX3 剩余实验与参数 $p = e^h/k,\ t_0 = e^{2h}/k,\ t_f = t_* = e^{4h}/k$，取 PX4 的势函数 $F_t(W, S, J_S, x) = \ln E_{\nu_0} e^{\mu s_t G_M} + v_t\mu A_S$ 与边对称速率 $w_e = e^{-v_t D_e} E_\xi e^{-H_e}$。设 $C_{\rm PX9}$ 为 (PX9) 中使 $\sum_e \mathfrak d(w_e, 1) \le C_{\rm PX9} k\mu A_S$ 成立的固定常数。在 [RB4](stages/F2p_robust.md) 式 (RB6) 中取 $\zeta = 1$ 及
\[
 \beta_* = \frac{\delta v}{2 C_{\rm PX9} k t_f} = \frac{\delta v}{2 C_{\rm PX9} e^{4h}},
\]
并**额外假设活跃尺度满足宏观下界**
\[
 \beta_* \ln 2 = o(v\mu B)
 \qquad\text{（即 }\mu B \gg e^{-4h}\text{，等价于 } B \gg \frac{k}{T e^{4h}}\text{）} .
\]
记 $\rho_t(x \mid W, Y, S) \propto Q^t(x) e^{F_t(x) + U_t(x)}$ 为 RB4 的 $\zeta=1$ 软化逆核辅助律，$\rho_*$ 为 (RB6) 末端最优律，$m_t = \mu E_{\rho_t} A_S$，$m_*^{\rm opt} := \mu E_{\rho_*} A_S$，$m_0^\circ, m_1^\circ$ 为 $m_t$ 的早晚段均值，$C_* = \mu B + m_0^\circ + m_1^\circ$，及 Bregman 剩余函数 $\phi_w(z) = w(e^z - 1) + \frac{\beta_*}{\delta}(e^{-\delta z/\beta_*} - 1) + \frac{\beta_*}{\delta}\mathfrak d(w, 1) \ge w(e^z - 1 - z) \ge 0$。则有
\[
 \begin{aligned}
 \mu\operatorname{av} E_{\rho_t} E_\xi G_M
  &\ge \frac{\alpha_{\rm eff}}{8}\mu B + \frac{v}{2}(m_0^\circ + m_1^\circ)
      + v m_*^{\rm opt} + \beta_* M_{t_f}(\rho_*)
      + \int_0^{t_f} E_{\rho_t}\sum_e \pi_e(1 - x_e)\phi_{w_e}(z_e)\,dt
      - o(v C_*),\\
 m_0^\circ + m_1^\circ &\ge \frac{\alpha_{\rm eff}}{8} B,\qquad
 v m_*^{\rm opt} + \beta_* M_{t_f}(\rho_*) \le C C_* .
 \end{aligned}
 \tag{HY7}
\]

**证明。** 先核查 RB4 前提：$p/(1 - e^{-t_f}) \asymp e^{-3h} \to 0$ 满足 $p \le c(1 - e^{-t_f})$，且 $w_e e^{F_t}$ 沿翻转 $e$ 不变。取 $\zeta = 1$ 使 $U_t \le 0$，于是 RB4 给出 $K_t(\rho_t) \le E_{\rho_t} F_t - H_t$，同时由宏观活跃尺度假设 $\beta_*\ln 2 = o(v\mu B)$ 得
\[
 H_0 \ge E F_0 - (1 + C\beta_*)K - \beta_*\ln 2
      \ge \frac{\alpha_{\rm eff}}{4}\mu B - (1 + C\beta_*)K - o(v\mu B) .
\]
对 $t \in [0, t_f]$，RB4 导数恒等式保留非负 Bregman 差额，得
\[
 H'_t = E_{\rho_t}\left[
        \partial_t F_t + \sum_e (1 - w_e)c_e
        - \frac{\beta_*}{\delta}\sum_e\pi_e(1 - x_e)\mathfrak d(w_e, 1)
        + \sum_e\pi_e(1 - x_e)\phi_{w_e}(z_e)\right] .
\]
记 $D_* = \int_0^{t_f} |E_{\rho_t}\sum_e (w_e - 1)c_e|\,dt$。由 (PX9)，各时刻的 $\beta_*$-阻尼项满足
\[
 \frac{\beta_*}{\delta}\sum_e \pi_e(1 - x_e)\mathfrak d(w_e, 1)
  \le \frac{\beta_* C_{\rm PX9} k}{\delta}\mu A_S
  = \frac{v}{2 t_f}\mu A_S .
\]
因其积分至多 $\frac{v}{2}(m_0^\circ + m_1^\circ)$、$|\partial_t F_t|$ 积分至多 $C C_*$，且已保证 $\beta_*\ln 2 = o(v\mu B) = o(v C_*)$ 不引入超额偏移，代入 $K_t(\rho_t) \le 2m_t - H_t$ 得 $K_t(\rho_t) \le 2m_t + C C_* + D_*$。由于 PX5–PX6 的负二项-Chebyshev 名单重放仅条件于大背景 $(W, Y, S)$ 与当前字 $x$ 而不依赖分布 $\rho_t$ 的演化来源，(PX14) 原样成立，解得 $D_* = o(v C_*)$。

将 $H'_t$ 在 $[0, t_f]$ 积分到 $H_{t_f} \le \mathcal H_*$，上端以 (PX15) 换表（$F_{t_f} = 3v\mu A_S$）：
\[
 \mathcal H_* \le \max_\rho\{E_\rho(4v\mu A_S) - K_{t_f}(\rho)\} - v m_*^{\rm opt} - \beta_* M_{t_f}(\rho_*)
              \le K + 32v\mu B + o(v\mu B) - v m_*^{\rm opt} - \beta_* M_{t_f}(\rho_*) .
\]
因 $32v \le \alpha_{\rm eff}/16$（按 PX3 参数 $\gamma_{\rm px} = \alpha_{\rm eff}/2^{14}$）且 $K = o(\mu B)$，整理即得 (HY7) 第一式。再由 $|\mu\operatorname{av} E_{\rho_t} E_\xi G_M| \le m_1^\circ$ 立即推出 $m_0^\circ + m_1^\circ \ge \alpha_{\rm eff} B/8$ 与 $v m_*^{\rm opt} + \beta_* M_{t_f}(\rho_*) \le C C_*$。证毕。

**静态末端配对对齐（KT 接口）。** 在 (HY7) 末端最优律 $\rho_*$ 上，势 $F_{t_f} = 3v\mu A_S$ 仅依赖小背景 $\mathcal H = (W, S, J_S)$ 与 $x$。对任意未钉位 $e \notin S$，$\eta_S^{t_f}(x)$ 不随 $x_e$ 改变，从而 $m_x = \ln[\rho_*(S, x, J_S\mid W)/\mathcal R_{t_f}(S, x, J_S\mid W)]$ 在边 $\{x, x^{(e)}\}$ 上的差恰等于 $\ln[\rho_*(x^{(e)}\mid\mathcal H)/\pi_e(x_e^{(e)})] - \ln[\rho_*(x\mid\mathcal H)/\pi_e(x_e)]$。于是取对称因子 $W_e = \exp(-3v\mu p^{-1}\sum_{i\in I\cap S:e\in T_i}a_i)$，与 [KT1–KT2](stages/M2_stationary.md) 式 (KT4)–(KT6) 完全相同的代数恒等式对全部未钉位 $e \notin S$ 精确成立（$\xi = (1+\beta_*)^{-1}$）：
\[
 E_{\rho_*}\sum_{e\notin S} W_e^\xi c_e
  \ge c_\nu \frac{\beta_*}{1 + \beta_*} E_{\rho_*}\sum_{e\notin S} W_e^\xi \big(E_{\rho_*}[c_e\mid\mathcal H, x]\big)^2 .
\]
然而该单时刻最优不等式本身不足以无额外平均地界定末端校准平方和，且受下节障碍制约。

## HY4　定量障碍定理：为何 RB + PX + HJ + ET 仍未闭合 T2.1b / T2.2c

**定理 4（T2.1b / T2.2c 的三元定量障碍）。** 取消预定配对与逐字 $C_0 k$ 列次数上限后，现有 RB、PX、HJ 与 ET 框架受以下三条独立而精确的屏障所阻断：

**1. 障碍一（RB6 的 $T/v$ 尺度守恒律）。** 在任何对几何掩码或热核势满足 $\sum_e \mathfrak d(w_e, 1) \asymp k\mu A_S$ 并用幅度保护 $v\mu A_S$ 吸收 (RB6) 漂移阻尼的方案中，必须有
\[
 \beta \le \frac{\delta v}{C_{\rm damp} k t_f} .
\]
结合 $C_* \ge \mu B = (T/k) B$，由 (RB6) 得到的末端小背景 KL 保证上界 $U_{\rm RB6} := C C_*/(\beta t_f)$ 必满足
\[
 \frac{M_{t_f}(\rho_*)}{t_f} \le U_{\rm RB6},\qquad
 U_{\rm RB6}
  = \frac{C C_*}{\beta t_f}
  \ge \frac{C C_{\rm damp} k}{\delta v}\cdot\frac{T}{k} B
  = \frac{C C_{\rm damp} T}{\delta v} B \gg B .
 \tag{HY8}
\]
分子与分母中的 $t_f$ 及 $k$ 精确消去。因此，只要 $T \to \infty$ 或 $v \downarrow 0$，仅凭静态开机 (RB6) 绝不可能在吸收 $\mathfrak d(w_e, 1)$ 的同时使末端小背景费满足反排校准所需的 $M_{t_f}(\rho_*) = o(t_f B)$；而 (HY7) 中的 Bregman 剩余 $\phi_{w_e}(z_e)$ 仅测度 $U_t$ 差分与 $-\ln w_e$ 的匹配，不直接控制未钉位上的隐藏中心校准误差 $\delta_i^2$。

**2. 障碍二（无列次数上限的零幅度拥塞与共用标签偏差）。** 仅有“每行至多查询 $k$ 位”与“总活跃包络 $E\max_x A(x) \le C_0 B$”不蕴含单向条件 (PX1)，且仅靠未抽中候选本位校准不蕴含抽中行加权得分消逝：
* *星形零幅度拥塞：* 对任意 $n \ge 2$ 与 $k = 2$，取第 $1$ 行读 $\{1\}$、测试 $f_1(x) = 2x_1 - 1$（$a_1 = 1$），并在标准对称二元表下使 $E g_1(X) = \alpha B$（例如 $\alpha = 1/4,\ B = 1$），其余 $n - 1$ 行均设 $a_i = 0$ 而查询 $\{1, i\}$。该族满足 $B = E\max_x A(x) = 1$（即满足 [GP0](stages/M2_envelope.md)），但唯一活跃位 $N_1(X) = n$，使 $E\sum_i a_i(X) 1_{\{N_i(X) > m\}} = B$ 对一切 $m < n$ 恒成立，100% 违背 (PX1)。
* *共用标签与删行偏置：* 如 [第十一轮复核](stages/M4_pass11_critical.md) 与 [HJ5](stages/F2p_hjb.md) 式 (HJ9) 所证，即使由 [RB1](stages/F2p_robust.md) 免除了 $|S\setminus T|\ln k$ 地址熵，并由 HJ3 无列次数限制地传递有符号删行得分，只要选列/删行导数 $r_i$ 与计分 $g_i$ 共用标签 $J_S$，存在 $K = 0$ 且全部未抽中候选位精确校准的块构造使
\[
 E\, p^{-1}\sum_{i\in I\cap S} r_i g_i(X^t) \ge \left(\frac{1}{8} - o(1)\right) B .
 \tag{HY9}
\]

**3. 障碍三（条件积表脉冲缺口与双库边际需求）。** 由 [ET1](stages/F2p_endpoint.md) 式 (ET1)，无配对双库下界可静态归约为随机隐藏双射在普通热核 $N_t$ 下的对数矩分离 $\mathfrak R_{t,\mu}(G_{r,v}) \ge c(B + A)$。但 [EO](stages/F2p_pulse.md) 式 (EO3)–(EO5) 已通过固定静态支撑的多周期模脉冲族严格证明：在窗口 $\ln\ln k \ll k\mu \ll k\ell_k \le k h_k \le k^{1/4}$ 上，对任意混时热核 $\mathcal N$ 及 $d > 0$ 一致有
\[
 \ln E_Q\!\left(\frac{e^{\mu G_{r,v}}}{\mathcal N e^{\mu G_{r,v}}}\right)^d \ge (dc - o(1))\mu n,\qquad
 D_{\rm KL}(\mathcal P\Vert Q) = O\!\left(\frac{n\ln\ln k}{k}\right) = o(\mu n) ,
 \tag{HY10}
\]
其同时破坏边际约束 $D_{\rm KL}(\mathcal P\Vert\mathrm{Ber}(P)^{\otimes n}) \gtrsim n$。因此，任何仅在单向条件积表 $Q$ 上运行 RB / PX / HJ 或静动态端点的方案均无法越过该缺口；闭合无限制 T2.1b / T2.2c 必须实质性地同时耦合双库边际 KL 与两臂对称性（如经由 [BR2](stages/F2p_bridge.md) 控制两臂输出的条件方差差额 $\Delta(t)_+$，或建立针对动态隐配对的全新全局结构控制）。

有限有理证书：`python -B -S -X utf8 closure_work/repro/check_f2p_hybrid.py`。全部超越常数（$\ln 2$、$x_m(\gamma)$、指数及相对熵）均使用 `fractions.Fraction` 截断级数配显式几何余项的外向有理区间包围，无任何浮点近似：在 $\gamma = 2$ 上核对 $1485$ 个整数指数点（$K = 18/5 < 8$）、$10^{-6}$ 精度常数夹逼与锐度下界见证，在多组 $\gamma > 1$ 上核对 $304$ 个密集格点、$15$ 组特性线精确割线-切线斜率上界与 $\delta(\gamma)$ 提升、广义对数尾部的有效阈值、$\beta_*\ln 2$ 活跃尺度前提、$45$ 组 Bregman 剩余与 $243$ 组 KT–RB6 未钉位配对恒等式，以及三元障碍的有限有理见证。一般渐近极限由正文证明承担。
