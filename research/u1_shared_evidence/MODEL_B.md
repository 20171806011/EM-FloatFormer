# Model B · 二相业务状态、连续公共相位与复高斯观测

取独立公平符号 $S_j=e^{i\Phi_j}\in\{-1,+1\}$，$\Theta$ 服从圆周的 Haar 均匀分布，$\Omega=0$。复高斯噪声的密度为 $e^{-|w|^2}/\pi$。令 $A_0=\sum_j\pi_j[1-(p_{g,j}+p_{b,j})/2]$。本文的 $G_b$ 是相对 $A_0$ 的**最终答对概率增量**，只计选对窗的概率时取 $\delta_j=1$。这个归一化与[冻结版本定理 1、2](https://github.com/20171806011/EM-FloatFormer/blob/42db9c0dd49ec06d8995f45fed3de3f0c7ce42b0/research/one_bit_evidence_routing/README.md)一致。

## 1. 全观测后验与有限共享位

令 $w_j=\pi_j\delta_j/2$，$t_j=\sqrt{\gamma_j}z_j$，$t_0=\sqrt{\gamma_0}z_0$。对每个符号向量 $s$ 定义

$$L_s(z)=I_0\!\left(2\left|t_0+\sum_j s_jt_j\right|\right),\qquad
\mu_j(z)=\frac{\sum_s s_j L_s(z)}{\sum_s L_s(z)}.$$

给定 $s,\theta$ 的高斯联合密度为 $C(z)\exp(2\operatorname{Re}(e^{-i\theta}(t_0+\sum_j s_jt_j)))$，其中 $C(z)=\pi^{-(m+1)}\exp[-\sum_{j=0}^m(|z_j|^2+\gamma_j)]$。圆周积分给出 $L_s$，故 $\mu_j=E[S_j\mid Z=z]$。下文期望的显式积分密度为 $2^{-m}C(z)\sum_s L_s(z)$。

任意 $K=2^b$ 表中，第 $r$ 行 $c_r\in\{-1,+1\}^m$ 列出题号揭晓后的动作。固定各行后，在每个 $z$ 保存加权后验分数最高的行号，即达到该表的最大期望。因此

$$G_\infty=\sum_jw_j E|\mu_j|,\qquad
G_b=\max_{c_1,\ldots,c_K\in\{\pm1\}^m}
E\,\max_{1\le r\le K}\sum_jw_j c_{rj}\mu_j.$$

$K=4$ 给出二比特精确解的有限变分式，每个候选表对应一个无须再优化编码器的高斯积分。两行的分界面由 $\sum_s[\sum_jw_j(c_{rj}-c_{hj})s_j]L_s(z)=0$ 给出。平局可按最小行号处理。有限表集合保证最大值取到。

单题等能量 $\gamma_0=\gamma_1=\gamma$ 时还有闭式对照。$I_0$ 在正半轴严格单调，MAP 选窗的符号为 $\operatorname{sign}\operatorname{Re}(\overline Z_0Z_1)$。给定正号并令 $\Theta=0$，$(Z_0+Z_1)/\sqrt2$ 与 $(Z_0-Z_1)/\sqrt2$ 分别为独立的 $\mathcal{CN}(\sqrt{2\gamma},1)$ 和 $\mathcal{CN}(0,1)$。前者记为 $V$，误判等价于后者的功率大于 $|V|^2$，其概率为 $E e^{-|V|^2}=e^{-\gamma}/2$。负号同理，故 $G_1=G_\infty=\delta_1(1-e^{-\gamma})/2$。

## 2. 一位最优性与硬多数反例

对任意确定符号向量 $u$，变换 $z_j\mapsto u_jz_j$ 保持 $Z$ 的边缘联合分布，并把 $\mu_j$ 变为 $u_j\mu_j$。该性质来自业务先验和噪声的翻号不变性。因此，用与观测独立的公平符号 $R_j$，向量 $\mu$ 与 $(R_j|\mu_j|)_j$ 同分布。幅度之间可以任意相关。

给定两行，两行相同的坐标贡献的期望为零。设两行相反的坐标组成 $D$。其余贡献的期望取最大后为 $E|\sum_{j\in D}w_j\mu_j|$，各行原有符号已由翻号不变性消去。条件于全部幅度后，每补入一坐标，$\tfrac12(|t+x|+|t-x|)=\max(|t|,|x|)\ge |t|$。于是

$$\boxed{G_1=E\left|\sum_jw_j\mu_j\right|,\qquad
B^*(z)=\operatorname{sign}\!\left(\sum_jw_j\mu_j(z)\right).}$$

两行可以取全正、全负。判别函数有一个公共的正分母，分子是上述 $I_0$ 的线性组合。它允许强证据推翻多项弱证据。

**后验耦合的严格例子。** 取 $m=2$，$z_0=0$，$t_1=t_2=t>0$。这时 $\mu_1=\mu_2=0$，而 $E[S_1 S_2\mid z]=(I_0(4t)-1)/(I_0(4t)+1)>0$。后验协方差依观测连续，因此在一个具有正概率的开邻域内仍为正。去旋后的观测幅度也存在可直接计算的耦合。若 $D_j=\overline{Z_0}Z_j$，则对 $i\ne j$，由于旋转后的独立噪声使各窗的幅度独立，

$$\operatorname{Cov}(|D_i|^2,|D_j|^2)=(1+2\gamma_0)(1+\gamma_i)(1+\gamma_j)>0.$$

**硬多数失效的开集。** 取三个等权业务窗、正信噪比，$t_0=u>0,t_1=t_2=\varepsilon>0,t_3=-v<0$。在 $\varepsilon=0$，前两项后验为零，第三项后验严格为负，因为 $I_0(2|u-v|)<I_0(2(u+v))$。连续性保证充分小的正 $\varepsilon$ 仍使后验和严格为负。此时去旋硬判决为 $(+,+,-)$。逐项后验硬判决也给出 $(+,+,-)$：在此实轴配置下，$\mu_j$ 分子的相位积分具有与 $t_j$ 相同的符号，这是将 $\cos\theta=x$ 与 $-x$ 配对后，正权下 $\sinh(2ux)\tanh(2t_jx)$ 的符号。全部符号与总分均为严格不等式，所以正概率开邻域内，硬多数与最优编码器给出相反动作。用一个十分强的负观测及两个微弱正观测，或用反号的强正与弱负观测，均能产生此现象。对同一硬符号模式 $(+,+,-)$，令 $t_1,t_2>0$ 固定且 $t_3$ 为充分小的负数，最优软和则为正。这两个开集也排除只依赖该硬符号模式的任意确定性平局规则或固定加权投票，针对上述全正/全负解码表。

对于任一上述硬符号向量 $H$，逐坐标翻号作用在其所有模式上传递，因而 $E[S_j\mid H]=\kappa H_j$，其中对称三题的 $\kappa$ 相同。对该简化观测再用一位定理，最佳硬符号策略的值为 $(\delta/6)E|\sum_j E[S_j\mid H]|$。而前述同一 $H$ 模式内，$\sum_j\mu_j$ 以正概率取两种严格相反的符号。绝对值的条件 Jensen 不等式在此模式上严格，因此任何仅观察 $H$ 的一位策略均有严格损失，包括允许重新选择两张动作表的情形。

## 3. 固定一位的精确大样本极限

设 $\pi_j=1/m,\gamma_j=\gamma>0,\delta_j=\delta>0,\gamma_0>0$。令

$$h(x)=\operatorname{erf}(\sqrt x),\qquad
v(x)=\frac1{\sqrt{4\pi x}}\int_{\mathbb R}\tanh^2(t)\exp[-(t-2x)^2/(4x)]\,dt.$$

则

$$\lim_m G_\infty=\frac\delta2 h(\gamma_0)h(\gamma),\qquad
\lim_m\sqrt m\,G_1=\frac\delta2 h(\gamma_0)\sqrt{\frac{2v(\gamma)}{\pi}},\qquad
\boxed{\lim_m\sqrt m\,\frac{G_1}{G_\infty}=\frac{\sqrt{2v(\gamma)/\pi}}{h(\gamma)}.}$$

**证明。** 将所有观测放在同一无限序列上。记 $\mathcal F_m=\sigma(Z_0,\ldots,Z_m)$，$A\in[0,\pi)$ 为 $\Theta$ 所在轴的可测代表元。条件于 $\Theta$，业务窗独立同分布且 $E[Z_j^2\mid\Theta]=\gamma e^{2i\Theta}$。强大数定律说明 $A$ 在 $\mathcal F_\infty$ 中可测。令 $D=e^{i(\Theta-A)}\in\{\pm1\}$ 为剩余公共极性。给定 $A$ 后，$D$ 和所有 $V_j=DS_j$ 为独立公平符号。旋转后的导频是观测 $D$ 的二元高斯通道，各业务窗是独立观测 $V_j$ 的同类通道。故

$$\mu_j^{(\infty)}=E[S_j\mid\mathcal F_\infty]=\lambda q_j,\quad
\lambda=\tanh(2\sqrt{\gamma_0}\operatorname{Re}(e^{-iA} Z_0)),\quad
q_j=\tanh(2\sqrt\gamma\operatorname{Re}(e^{-iA} Z_j)).$$

给定 $A$ 的旋转后通道分布与 $A$ 无关，因此 $\lambda$ 和各 $q_j$ 相互独立，$q_j$ 独立同分布且关于零对称。对于能量 $x$ 的这类通道，条件于符号为正，$\tanh$ 的输入服从 $N(2x,2x)$。后验均值的二次矩为 $v(x)$。最优符号判决的错误率为 $\tfrac12\operatorname{erfc}(\sqrt x)$，由 $E|E[S\mid Z]|=1-2P_e$ 得一阶绝对矩为 $h(x)$。

记 $d_{j,m}=\mu_j^{(m)}-\mu_j^{(\infty)}$。有界鞅收敛给出 $E|d_{1,m}|^2\to0$。对第 $j$ 项输入翻号保持无限观测分布、保留 $A$，只翻转 $d_{j,m}$ 的符号。因此 $E[d_{i,m}d_{j,m}]=0$ 对 $i\ne j$ 成立。可交换性给出

$$E\left|\frac1{\sqrt m}\sum_{j=1}^m d_{j,m}\right|^2=E|d_{1,m}|^2\longrightarrow0.$$

这个等式为一位收益所需的 $m^{-1/2}$ 精度提供控制。中心极限定理和由二次矩有界得到的一致可积性给出 $E|m^{-1/2}\sum_jq_j|\to\sqrt{2v(\gamma)/\pi}$。对全观测收益，$E|\mu_1^{(m)}|\to E|\lambda|E|q_1|$。代回有限维公式即得三条极限。

若 $\gamma=0$，业务窗没有符号信息。若 $\gamma_0=0$，共同翻转 $D$ 与全部 $S_j$ 保持观测分布。两种情况均有 $G_b=0$，比值 $0/0$ 无定义。若只设等概率和等信噪比，容许 $\delta_j$ 各异，前因子还取决于代价序列。令 $\|\delta\|_p$ 表示当前 $m$ 个代价的范数。当 $\max_j\delta_j/\|\delta\|_2\to0$，同一误差正交性与有界项的加权中心极限定理给出

$$\frac{G_1}{G_\infty}=(1+o(1))\frac{\|\delta\|_2}{\|\delta\|_1}\frac{\sqrt{2v(\gamma)/\pi}}{h(\gamma)}.$$

若少数题目占据全部方差，上述高斯近似需换成对应权重的符号和分布。有限维 Bessel 表达式仍然适用。

**对称二比特推论。** 在本节等代价假设下，还可直接得到二相比特业务的二比特前因子。记 $L_4=\frac{3}{2\sqrt\pi}(1+\frac2\pi\arcsin\frac13)$。则

$$\lim_m\sqrt m\,G_2=\frac\delta2 h(\gamma_0)\sqrt{v(\gamma)}\,\frac{2L_4}{\sqrt3}.$$

事实上对任一确定的符号行，在误差正交式中插入行系数仍有相同的二次矩。四行中最大误差绝对值的期望由 $2\sqrt{E|d_{1,m}|^2}$ 控制，这一估计对所有四行表一致。因此可把 $\mu_j^{(m)}$ 换为 $\lambda q_j$ 后求标准化极限。条件于 $\lambda$，$q$ 的共同翻号不变性使期望最大值得到因子 $|\lambda|$。四行关于 $q_j$ 的标准化分数沿协方差收敛子列趋于四维高斯，协方差等于符号行的归一化 Gram 矩阵。应用 [Model A 的四维高斯极值定理与三列轮换构造](MODEL_A.md)，全体相关矩阵的上界和符号行可达值均为 $2L_4/\sqrt3$。
