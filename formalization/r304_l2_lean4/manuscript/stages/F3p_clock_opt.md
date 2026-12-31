# KCO：一般有界微相位时钟优化与收敛振荡边界

本节在原双库模型中把 [KC](stages/F3p_clock.md) 的单一指数重排推广为一般有界实对称微相位时钟重排，并以相匹配复高斯核与四阶矩精确余项把上极限严格压低至
$$
 \boxed{\displaystyle
 \limsup_{n\to\infty} R_n \le -1.4963138436 < -1.4963138425 .} \tag{KCO}
$$
其中 $R_n = n\Lambda \inf_M g_n - \ln n$，净收益 $\mathcal C_0 - \mathcal C_z > 1.2956\cdot 10^{-8}$（较 KC 的 $1.19\cdot 10^{-8}$ 提升约 $8.9\%$）。与 [FK](stages/finite_audit_kernel.md)、[KL](stages/F3p_lattice.md) 及 [KC](stages/F3p_clock.md) 一样，本证不依赖 $A/B$ 是否有理；第 KCO6 节进一步给出连续微相位重排如何从上界抹去格点周期性、以及现有双库与单库理论尚未判定 $\lim_{n\to\infty} R_n$ 存在性或振荡性的精确边界。

## KCO1. 一般有界实对称微相位时钟重排

沿用 [KL](stages/F3p_lattice.md) 的成对主字表（无副字，$m=n$）及 [FK](stages/finite_audit_kernel.md) §2 的有限对称高斯混合：记 $g_d(x)>0$ 为第 $d$ 组静态份额平方根（$\sum_d g_d(x)^2=1$ 且 $g_{-d}(-x)=g_d(x)$），仍用 FK 的参数 $p,q,\Delta,\mu_i,K,Y_d,\zeta_d,G,L,N,D$，$H = D - Y/2 - G$，$x_1 = x, x_2 = y$，$\omega = 2\pi_{\rm circ}/B$。

任取连续有界偶函数 $k:\mathbb R\to\mathbb R$（$k(-X)=k(X)$），令 $a_k = \inf k,\ b_k = \sup k$。对有限组集合 $\mathcal D$ 定义条件中心化重排方向：
$$
 h_d(x) = k(x-d) - \sum_{d'\in\mathcal D} g_{d'}(x)^2 k(x-d'),\qquad
 M_h := \sup_{x,d}|h_d(x)| \le b_k - a_k < \infty .
$$
若将 $k$ 规范化使 $b_k - a_k \le 1$（例如取 $k(X)\in[0,1]$ 或 $k(X)\in[-1/2,1/2]$），则自动有 $M_h \le 1$；以下所有估计对任意 $M_h > 0$ 显式保留 $M_h$。显然 $\sum_{d} g_d(x)^2 h_d(x) = 0$，且由 $k$ 与 $g_d$ 的对称性得 $h_{-d}(-x) = h_d(x)$。

设组 $d$ 非激活基数为 $l_d$，并定义组偏移与本侧字重微相位：
$$
 \eta_d = (n+l_d)q + \zeta_d\sqrt n,\qquad
 \alpha_i = -A(j_i - np) + B n q \pmod B .
$$
由 KL1 的两子表奇偶消去，每一合法标签恒满足 $\alpha_i \equiv \mu_i + B\eta_d \pmod B$，这是仅由本侧字重与公开编码参数决定的实微相位。令 $L_i = C e^{-Y_d(x_i)/2}/g_d(x_i)^2$，$r' = \beta + r$，固定看源前的全局实相位 $\varphi\in\mathbb R$ 与步长 $z>0$，写
$$
 b_{d,i}(T) = h_d(x_i)\cos\!\big(\omega(\alpha_i - \tfrac12\ln T) + \varphi\big) .
$$
将 FK1 的原时钟 $r'L_i e^{\mu_i}$ 替换为满足下式的唯一正门槛 $T>0$：
$$
 T\big(1 + z b_{d,i}(T)\big) = r' L_i e^{\mu_i},\qquad z M_h (1 + \omega/2) < 1 . \tag{KCO1}
$$
对 $T>0$ 求导，左端导数为 $1 + z b_{d,i}(T) + \frac{1}{2}z\omega h_d(x_i)\sin(\omega(\alpha_i-\frac{1}{2}\ln T)+\varphi) \ge 1 - z M_h(1+\omega/2) > 0$，且左右端在 $T\downarrow0$ 与 $T\to\infty$ 分别趋于 $0$ 与 $+\infty$，故唯一解存在。对每个固定字重 $x_i$ 与紧窗内的有限门槛 $T$，由组优先级拼合，全部竞争者期望数仍为
$$
 e^{2G\Delta x_i} T \sum_{d\in\mathcal D} g_d(x_i)^2[1 + z b_{d,i}(T)] + o(1) = e^{2G\Delta x_i} T + o(1).
$$
全读与零读预测表及外索引结构均保持不变。

## KCO2. 消去格相位的连续强度与单侧界

固定 $x,y,d$，置 $\mathcal R = L_1/L_2$，$h_1 = h_d(x), h_2 = h_d(y)$。记 $T(u,\alpha,h)$ 为 $T[1 + z h\cos(\omega(\alpha-\frac{1}{2}\ln T)+\varphi)] = u$ 的唯一正解。由 $|h|\le M_h$ 立即有
$$
 \frac{u}{1+zM_h} \le T(u,\alpha,h) \le \frac{u}{1-zM_h} .
$$
置 $\Phi_B(a) = e^{-(a\bmod B)}/(1 - e^{-B})$（模取 $[0,B)$），$\alpha_\pm = \tau - s \pm \frac{1}{2}\ln(u/(v\mathcal R))$，定义连续单候选强度核：
$$
 J_z(s) = \frac{1}{\pi_{\rm circ}}\int_0^\infty\!\!\int_0^\infty\!\!\int_0^B \Phi_B(\tau)
 \exp\!\big[-T(u,\alpha_+,h_1) - T(v,\alpha_-,h_2)\big]\,d\tau\,\frac{du\,dv}{\sqrt{uv}} . \tag{KCO2}
$$
因 $J_0(s)=1$，直接夹逼两指数得 $1 - z M_h \le J_z(s) \le 1 + z M_h$。如 KC2，在任意箱 $\mathcal B\subseteq[-R,R]^2$ 中，$\mathcal H_{\mathcal B}(s) = e^s \sum_d \int_{\mathcal B} g_d(x)g_d(y)\Psi_d(x,y) J_z(s)\,dxdy$ 对 $s$ 单调非减且在箱反射 $\mathcal B\mapsto -\mathcal B$ 下不变。

为获得真实离散码的渐近下界，沿用 [FL1](stages/finite_audit_shifted.md) 的 $2726311482516887$-步格点耦合，使 $e_0 = 10^{-15}$，两方向均同时沿直线 $\alpha_i \equiv \mu_i + B\eta_d \pmod B$ 同步移动 $\mu_i$（变动至多 $e_0$）。由 KCO1 隐式求导，在固定慢参数及优先级下：
$$
 \left|\frac{\partial\ln T}{\partial \mu_i}\right|
 = \left|\frac{1 + z b_{d,i}(T) + z\omega h_d(x_i)\sin(\dots)}{1 + z b_{d,i}(T) + \frac{1}{2}z\omega h_d(x_i)\sin(\dots)}\right|
 \le \frac{1 + z M_h \omega / (1 - z M_h)}{1 - z M_h \omega / (2(1 - z M_h))} .
$$
当 $z M_h \omega / (1 - z M_h) < 2/5$ 时，上式严格小于 $2$。因此令 $\chi = \exp(2G|\Delta|R + 2e_0)$，将两钟同时乘 $\chi\ge 1$ 造成的积分损失至多为
$$
 (\chi - 1)\frac{(1 + z M_h)^2}{1 - z M_h} \le 3(\chi - 1)
$$
（当 $(1 + z M_h)^2 / (1 - z M_h) \le 3(1 - z M_h)$ 时以 $3(\chi-1)$ 上界之）。于是对正负 $\Delta$ 两支，单候选一致命中、入箱、真价至多 $s$ 的实现强度按 $n\to\infty$ 下极限满足 [KC2a](stages/F3p_clock.md) 同型下界：
$$
 \liminf_{n\to\infty} 2^n P_{\rm hit} \ge a_{\Delta,R}\,\mathcal H_{\mathcal B}(s - e_0),\qquad
 a_{\Delta,R} = e^{-G\Delta^2}[1 - 3(\chi - 1)].
$$

## KCO3. 高斯极限与实施误差界

按 [FC](stages/finite_audit_complement.md) §4 与 KC3 的严格极限次序（先对固定有限组 $\mathcal D$、固定箱 $R$、虚价网格与 $2^{-48}$ 份额的 [FU](stages/finite_audit_upper.md) 保底取 $n\to\infty$，再加密虚价网格并放开截断上下端，随后 $\zeta\uparrow1,\Delta\to 0$，$R\to\infty$，最后有限离散高斯混合 $\mu_j$ 弱收敛至零均值方差 $1/(2G)-1/(2D)$ 的高斯分布 $\mu$），以 [KL2](stages/F3p_lattice.md) 联合密度 $\mathcal K(X,Y')\phi(X)\phi(Y')/M$ 抽 $(X,Y')$ 并独立抽 $d\sim\mu$，令 $x = X+d, y = Y'+d$，则极限中的核心随机变量为
$$
 h_1 = k(X) - E[k(X)\mid x],\qquad
 h_2 = k(Y') - E[k(Y')\mid y],\qquad
 \mathcal R = e^{H(X^2 - Y'^2)} . \tag{KCO3}
$$
令 $\mathcal H(s) = M e^s E J_z(s)$，记 $\mathcal C_z$ 为生存函数 $P(S>s) = \exp[-M e^s E J_z(s)]$ 的均价。计入阈值平移 $e_0$ 与乘法稀释因子 $a_* = (1 - 2^{-48})[1 - 3(e^{2e_0}-1)]$，由 $|e^{-a_* u} - e^{-u}| \le (1 - a_*) u e^{-a_* u}$ 积分得
$$
 \limsup_{n\to\infty} R_n \le \mathcal C_z + e_0 + \frac{1 - a_*}{a_*}\frac{1 + z M_h}{1 - z M_h} \le \mathcal C_z + 3\cdot 10^{-14}. \tag{KCO3a}
$$

## KCO4. 任意有界方向的谐波展开与四阶矩尾界

对固定的 $h_1, h_2, \mathcal R$，记 $\lambda = \frac{1}{2} + i(k-l)\omega/2$，$G_k = \Gamma(3/2 - i k\omega/2)/\sqrt{\pi_{\rm circ}}$，以及 $c_k(\lambda, a) = \frac{1}{2\pi_{\rm circ}}\int_0^{2\pi_{\rm circ}} (1 + a\cos\theta)^\lambda e^{-ik\theta}\,d\theta$。如 KC4，在 KCO1 导数严格正的保证下按角变量作二次分部积分得绝对收敛级数：
$$
 J_z(s) = \sum_{k,l\in\mathbb Z}
 \frac{e^{i(k+l)(\varphi - \omega s)}\, G_k G_l}{(1 - i(k+l)\omega)\,|\lambda|^2}\,
 \mathcal R^{-i(k-l)\omega/2} c_k(\lambda, z h_1) c_l(\bar\lambda, z h_2). \tag{KCO4}
$$
记 $V_h = E[h_1^2] = E[h_2^2]$，$Q_h = E[h_1^4] = E[h_2^4]$。由二项展开，$c_k(\lambda, a)$ 中 $a^j$ 的系数为 $\binom{\lambda}{j}$ 乘 $\cos^j\theta$ 的第 $k$ Fourier 系数（非负、和为一、支撑于 $|k|\le j,\ k\equiv j\pmod 2$）。对于一般有界振幅 $M_h$，结合 Cauchy-Schwarz 与 Hölder 不等式代替粗放的 $|h_i|^{m-2} \le 1$：

* $m=3$ 时，对全部 $0\le j\le 3$ 均有 $E[|h_1|^j |h_2|^{3-j}] \le \sqrt{V_h Q_h}$（对 $j=0,3$ 取 $E[|h|^3] \le \sqrt{E[h^2]E[h^4]}$；对 $j=1,2$ 取 $E[|h_1| h_2^2] \le \sqrt{E[h_1^2]E[h_2^4]}$）。
* $m\ge 4$ 时，对全部 $0\le j\le m$ 均有 $E[|h_1|^j |h_2|^{m-j}] \le M_h^{m-4} Q_h$（当 $2\le j\le m-2$ 时用 $E[h_1^2 h_2^2] \le Q_h$；当 $j\in\{1,m-1\}$ 时用 Hölder 指数 $(1/4, 3/4)$ 得 $E[|h_1||h_2|^3] \le Q_h$）。

令 $E J_z(s) = 1 + \sum_{m\ge 1} z^m J_m^*(s)$ 与 $B_m = \frac{2^m [(1+\omega/2)m]^{m-2}}{4 m!}\ (m\ge 2)$。由与 KC4a 相同的 $|\lambda|^2$ 消去结构及上述矩界，若 $12 z M_h < 1$，则
$$
 \|J_3^*\|_\infty \le \sqrt{V_h Q_h}\,B_3,\qquad
 \|J_m^*\|_\infty \le M_h^{m-4} Q_h B_m\ (m\ge 4),\qquad
 \sum_{m\ge 4} z^m \|J_m^*\|_\infty \le \frac{z^4 Q_h B_4}{1 - 12 z M_h}, \tag{KCO4a}
$$
其中 $\frac{B_{m+1}}{B_m} = 2(1+\omega/2)(1 + 1/m)^{m-2} < 2(1+\omega/2)e < 12$ 对一切 $m\ge 2$ 一致成立。

定义均价算子 $\langle f\rangle = \int_0^\infty e^{-u} f(\ln(u/M))\,du$，对单频原子有 $\langle e^{-ij\omega s}\rangle = M^{ij\omega}\Gamma(1 - ij\omega)$。由 KCO4 与对称性：

1. 一阶项来自 $(k,l) \in \{(\pm 1, 0), (0, \pm 1)\}$，故 $\|J_1^*\|_\infty \le \frac{2|G_1|}{1+\omega^2}|J|$ 且取全局相位 $\varphi$ 使
$$
 \langle J_1^*\rangle = \frac{2|G_1|}{1+\omega^2} |\Gamma(1+i\omega)|\,|J|,\qquad J = E[h_1 \mathcal R^{-i\omega/2}].
$$
2. 二阶项由常频原子 $(0,0), (1,-1), (-1,1)$ 及 $\pm 2\omega$ 振荡原子 $(k+l = \pm 2)$ 组成。由于在 $m=2$ 上 $|\langle J_2^*(s)\rangle - \text{const}| \le \frac{|\Gamma(1+2i\omega)|}{\sqrt{1+4\omega^2}} \cdot \|J_2^*_{\rm osc}\|_\infty$，且由 KC4a 整个 $m=2$ 谐波系数模和至多 $B_2 V_h = V_h/2$（仅取非零频部分不超过 $V_h/2$），于是无需任何余弦粗放缩放即得精确二阶上界：
$$
 -\langle J_2^*\rangle \le \left(\frac{1}{8} + \frac{|\Gamma(1+2i\omega)|}{2\sqrt{1+4\omega^2}}\right)V_h - \frac{|G_1|^2}{2}\,C_{hh},\qquad
 C_{hh} := E\big[h_1 h_2 \cos(\omega\ln\mathcal R)\big]. \tag{KCO4b}
$$
3. 三阶项不存在常频（$k+l$ 为奇数，至少 $|\pm 1|$），而 $|\Gamma(1 - i k\omega)| / \sqrt{1 + k^2\omega^2}$ 随 $|k|\ge 1$ 严格递减，故 $|\langle J_3^*\rangle| \le \frac{|\Gamma(1+i\omega)|}{\sqrt{1+\omega^2}}\sqrt{V_h Q_h}\,B_3$。

## KCO5. 相匹配复高斯闭式计算与优化常数

在 KCO3 的联合高斯律下，记标准化 $(X,Y')$ 相关系数 $\rho = -(\sqrt L - \sqrt N)/(\sqrt L + \sqrt N)$，条件均值缩并因子 $r_0 = G/D$，复核频率系数 $A_0 = i\omega H / (2D)$，$U = 1 - A_0(1-\rho^2)$，$Z = -A_0(1 - \rho^2/U)$。首先给 $X$ 对 $Y'$ 积分得 $E[\mathcal R^{-i\omega/2}\mid X] = U^{-1/2} e^{Z D X^2}$。因此由 Hilbert 空间 Riesz 表示，与 $\mathcal R^{-i\omega/2}$ 正交投影匹配的最佳实或复偶核方向由 $(I-\mathcal P) e^{\overline{Z} D X^2}$ 控制；具体计算得 $\operatorname{Re}(-Z) \approx 5.68\cdot 10^{-4} > 0$ 且 $\operatorname{Im}(-Z) \approx 1.926\cdot 10^{-2}$。

据此选取有理参数的**相匹配阻尼振荡高斯**：
$$
 k(X) = \frac{1}{2} e^{-\sigma D X^2}\cos(\alpha D X^2 - \psi) = \frac{1}{4}\big(w_0 e^{-s_c D X^2} + \overline{w_0} e^{-\overline{s_c} D X^2}\big),
$$
其中
$$
 \sigma = \frac{3}{200},\qquad \alpha = -\frac{3}{100},\qquad
 w_0 = \frac{15}{17} + i\frac{8}{17}\ (|w_0|=1),\qquad
 s_c = \sigma + i\alpha,\qquad z = \frac{49}{1000} .
$$
因 $|k(X)| \le 1/2$ 处处成立，故 $M_h \le 1$ 严格无余量地成立。置 $(c_+, c_-) = (\frac{1}{4}w_0, \frac{1}{4}\overline{w_0})$ 与 $(s_+, s_-) = (s_c, \overline{s_c})$，全部核心高斯期望均由复平方根初等闭式精确给出：

1. **一阶梯度**：对 $\operatorname{Re}(s)>0$ 定义 $T_a(s) = (1+s)(1-Z) + s a^2 Z$ 及 $J(s) = U^{-1/2}\big(T_1(s)^{-1/2} - T_{r_0}(s)^{-1/2}\big)$，由线性性 $J = \sum_{\epsilon\in\{\pm\}} c_\epsilon J(s_\epsilon)$。
2. **二阶方差**：对相关性 $a\in\{1,r_0\}$ 置 $F(s_1, s_2; a) = [(1+s_1)(1+s_2) - a^2 s_1 s_2]^{-1/2}$，则
$$
 V_h = \sum_{\epsilon,\eta\in\{\pm\}} c_\epsilon c_\eta \big[F(s_\epsilon, s_\eta; 1) - F(s_\epsilon, s_\eta; r_0)\big].
$$
3. **二阶交叉余弦积分**：记 $(u_1, \tilde u_1, u_2, \tilde u_2)$ 为标准化 $\sqrt{2D}(X, \widetilde X, Y', \widetilde Y')$，其中 $\widetilde X, \widetilde Y'$ 分别为给定 $x,y$ 后的独立条件副本。其 $4\times 4$ 协方差矩阵为 $\Sigma_4$（对角为 $1$，$(1,2),(3,4)$ 为 $r_0$，$(1,3)$ 为 $\rho$，$(1,4),(2,3)$ 为 $r_0\rho$，$(2,4)$ 为 $r_0^2\rho + r_0(1-r_0)$）。令 $E_4(d_0,d_1,d_2,d_3) = \det(I + \Sigma_4 \operatorname{diag}(d))^{-1/2}$，$\beta_0 = 2 A_0 = i\omega H/D$，则
$$
 C_{hh} = \operatorname{Re}\sum_{\epsilon,\eta\in\{\pm\}} c_\epsilon c_\eta
 \big[E_4(s_\epsilon-\beta_0, 0, s_\eta+\beta_0, 0) - E_4(-\beta_0, s_\epsilon, s_\eta+\beta_0, 0) - E_4(s_\epsilon-\beta_0, 0, \beta_0, s_\eta) + E_4(-\beta_0, s_\epsilon, \beta_0, s_\eta)\big].
$$
4. **四阶矩闭式公式**：对给定 $x$ 的条件同分布副本，两两相关系数均为 $r_0$，即协方差矩阵 $\Sigma_{\rm eq} = (1-r_0)I + r_0 \mathbf 1\mathbf 1^\top$。由矩阵行列式引理，对任意向量 $\mathbf a = (a_i)$ 有
$$
 E_{\rm eq}(\mathbf a) := \det(I + \Sigma_{\rm eq}\operatorname{diag}(\mathbf a))^{-1/2} = \left[\prod_i (1+(1-r_0)a_i)\cdot\Big(1 + r_0\sum_i \frac{a_i}{1+(1-r_0)a_i}\Big)\right]^{-1/2}.
$$
   将 $E[(k(X_0) - E[k\mid x])^4]$ 展开并利用 $E[k(X_0) k(X_1) k(X_2) k(X_3)] = E[(E[k\mid x])^4]$ 得 $-4+1=-3$，故
$$
 Q_h = \sum_{\epsilon_1,\epsilon_2,\epsilon_3,\epsilon_4\in\{\pm\}} c_{\epsilon_1}c_{\epsilon_2}c_{\epsilon_3}c_{\epsilon_4}\Big[E_{\rm eq}(s_{\epsilon_1}+s_{\epsilon_2}+s_{\epsilon_3}+s_{\epsilon_4}) - 4 E_{\rm eq}(s_{\epsilon_1}+s_{\epsilon_2}+s_{\epsilon_3}, s_{\epsilon_4}) + 6 E_{\rm eq}(s_{\epsilon_1}+s_{\epsilon_2}, s_{\epsilon_3}, s_{\epsilon_4}) - 3 E_{\rm eq}(s_{\epsilon_1}, s_{\epsilon_2}, s_{\epsilon_3}, s_{\epsilon_4})\Big]. \tag{KCO5}
$$

由 `repro/check_f3p_clock_opt.py` 的向外舍入复有理区间 `CI` 认证：
$$
 \begin{gathered}
 |J|\in(5.73676\cdot 10^{-5},\, 5.73677\cdot 10^{-5}),\qquad
 V_h\in(4.10635\cdot 10^{-5},\, 4.10636\cdot 10^{-5}),\\
 C_{hh}\in(-1.52825\cdot 10^{-6},\, -1.52824\cdot 10^{-6}),\qquad
 Q_h\in(1.80584\cdot 10^{-8},\, 1.80585\cdot 10^{-8}),
 \end{gathered}
$$
且 $D_z(s) = E J_z(s) - 1$ 满足 $\|D_z\|_\infty < 3.05\cdot 10^{-7}$。代入生存函数均价差上界
$$
 \mathcal C_z - \mathcal C_0 = \int_0^\infty e^{-u}\big\{\exp[-u D_z(\ln(u/M))] - 1\big\}\frac{du}{u} \le -\langle D_z\rangle + \frac{\|D_z\|_\infty^2}{2(1-\|D_z\|_\infty)^2},
$$
证得严格净改进 $\mathcal C_z - \mathcal C_0 < -1.2956\cdot 10^{-8}$。连同 [KX](stages/F3p_kernel.md) 对 $\mathcal C_0 = -\ln M - \gamma_{\rm E} < -1.496313830684718$ 的 44 位根包围与 KCO3a 的 $3\cdot 10^{-14}$ 实施误差，即证 (KCO)。

## KCO6. 连续微相位解耦与双库收敛/振荡结构边界

本节在 KCO 与下文 [KLO](stages/F3p_lower_opt.md) 合用的语境下，明确刻画与 `T3.2b`（$\lim_{n\to\infty} R_n$ 存在抑或振荡）相关的两重结构边界：

1. **连续微相位时钟如何抹去上界中的格点周期性（不依 $A/B$ 有理性）。** 在 [KL](stages/F3p_lattice.md) 的奇偶成对指定族中，组份额 $g_{i,d}(x)$ 只依赖宏观标准化字重，不随标签对数门槛 $\ln T$ 与本侧微相位 $\alpha_i \equiv -A(j_i - np) + B n q \pmod B$ 连续转动。若 $A/B = P/Q$ 为有理数，该离散格点与 $K$ 的整数格共同产生步距 $h = B/(2Q)$ 的价格分层；KL2–KL4 证明其最小指定价在 $\xi_n = (n(Aa+Bb)+\ln n)\bmod 2h$ 处收敛到非常值连续 $2h$-周期函数 $F(\xi)$，在 $\xi_n$ 沿全部相位聚点稠密时导致该**指定窄族**的渐近均价随子列振荡。相反，在 KC 与 KCO 中，外标签时钟方程 (KCO1) 利用本侧可见的 $\alpha_i$ 与 $\frac{1}{2}\ln T$ 连续调制组权重：对每个固定字长 $n$、任意模一偏移 $\eta_d\bmod 1$ 及任意有理或无理 $A/B$，令 $u = r' L_1 e^{\mu_1},\ v = r' L_2 e^{\mu_2}$，对共享优先级 $r'\in[\beta, 1+\beta]$ 积分将 $\mu$ 格离散和精确转化为连续实轴积分 $\int_0^B \Phi_B(\tau)\dots d\tau$（见 KCO2 及 KC2），从而**在任意 $A/B$ 下彻底消除了 $\eta_d$ 初相及 $2h$ 周期格轮廓对连续强度 $\mathcal H(s)$ 的影响**。由此，连续微相位时钟家族不仅获得比 FK 更优的常值上界，也从上界一侧说明格点周期轮廓并非原双库问题不可消除的瓶颈。
2. **与一般双库最优余项收敛/振荡未决缺口的精确分界。** 上述现象与已知下界合在一起，仍**不足以**判定无限制双库下确界 $\lim_{n\to\infty} R_n$ 是否存在或振荡，原因有三条不可跨越的结构性缺口：
   * **上界族到一般档案的约化缺口**：[FK](stages/finite_audit_kernel.md)、[KX](stages/F3p_kernel.md)、KC 与 KCO 仅在带有补位主字、公共优先级、一致命中筛选及本侧时钟重排的指定构造族上给出上界。尚无定理能将一般编码器-译码器（允许任意非配对全读映射、不一致命中时的跨标签信息、或非均匀条件分箱）约化为 FK2 或 KCO 型连续核泛函。
   * **单库振荡与窄带振荡不能移植**：单库极限点场（[KE](stages/F3p_energy.md)、[KQ](stages/F3p_touch.md)、[KA](stages/F3p_rooted.md)）及单库等半径最优问题（[单库严格振荡](stages/finite_audit_single.md)）在 $b$ 有理/无理下虽已证明 $T_n$ 的真格点振荡，而 [N8](stages/M3_suffix.md) 在固定窄带参数族内也给出了无普通极限的子列，但如 [单库振荡](stages/finite_audit_single.md) 末段所证，双库残差在删去一侧若干位后，对侧全读预测可引入依赖余字的任意非线性价格偏移（并非每个中心单一整数半径），且双库价格同时耦合 $A, B$ 两个对数斜率。
   * **下界间隔与双子列分离缺口**：由 KCO 与 [KLO](stages/F3p_lower_opt.md) 合用仅将聚点压缩至 $(-2.1477265, -1.4963138436]$（宽度约 $0.6514$）。要证明收敛，需将上下界闭合至同一点（或建立单调稳定性）；要证明振荡，则需在两条互异的字长子列上分别给出通用下界严格高于另一子列可行上界的分离见证。两者目前均未建立，即在现有结构下
$$
 -2.1477265 < \liminf_{n\to\infty} R_n \le \limsup_{n\to\infty} R_n \le -1.4963138436\quad(\text{收敛或振荡未决}). \tag{KCO6}
$$

**复核。** `repro/check_f3p_clock_opt.py` 以纯有理区间与向外舍入复有理区间 `CI` 独立核验 KCO1–KCO6 的导数与稳定性边界、高阶矩 Hölder/Cauchy-Schwarz 尾界、四维与五维复高斯行列式闭式公式（$J, V_h, C_{hh}, Q_h$）、$\mathcal C_0$ 44 位根包围以及最终上界 $\limsup_{n\to\infty} R_n \le -1.4963138436$。
