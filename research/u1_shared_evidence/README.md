# 连续相位参考下，共享缓存能为多少道题选对窗？

编码器先看一段带噪旧波形，保存 $b$ 位，题号稍后揭晓。无频偏且题目等权时，固定一位或两位的平均收益随题数按 $m^{-1/2}$ 衰减，前因子可精确求出。若每题分到固定的正缓存率，两种模型的最优平均收益都由一个一维方程决定。加入未知频偏后，同一道题能否从旧波形获得收益，取决于导频时刻，也取决于业务相位的先验。

## 模型和计分

导频观测为 $Z_0=\sqrt{\gamma_0}e^{i\Theta}+W_0$，业务窗为 $Z_j=\sqrt{\gamma_j}e^{i(\Theta+\tau_j\Omega+\Phi_j)}+W_j$。初始相位 $\Theta$ 在整个圆周上均匀分布。各窗噪声独立且服从 $\mathcal{CN}(0,1)$，每个实分量的方差为 $1/2$。频偏取零或独立均匀分布于 $[-\omega_{\max},\omega_{\max}]$。题号与旧观测、隐藏状态独立。

| 模型 | 局部状态与动作 | 收益 $G_b$ 的单位 |
| --- | --- | --- |
| A，连续对齐 | 各 $\Phi_j$ 独立圆周均匀，动作是一个角度 | $\mathbb E\cos(a-\Phi_J)$，零缓存值为零 |
| B，双窗补测 | 各 $S_j=e^{i\Phi_j}$ 为独立公平正负号，指定哪一窗可靠 | 相对最佳固定选择的误码率降幅。第 $j$ 题的降幅等于符号相关性乘 $\delta_j/2$，其中 $\delta_j=p_{b,j}-p_{g,j}$ |

$G_\infty$ 表示按**全部带噪旧观测**决策的收益。所有编码器在揭题前操作，允许存入的内容只有码字编号。两种模型都使用连续参考相位和复高斯噪声。

## 主要结果

**一位缓存该存什么？** 在 B 中，最优编码取 $\sum_j\pi_j\delta_j\,\mathbb E[S_j\mid Z]$ 的符号；在 A 中，最优编码取加权后验相量沿指定轴投影之和的符号。两者都可以用两行互为反向的动作表。带噪导频使去旋后的各坐标相关。同一组逐窗硬判符号可以对应两种严格相反的最优缓存值。四行动作表上的精确变分式给出有限 $m$ 的两位最优编码。证明及反例见 [Model A](MODEL_A.md) 和 [Model B](MODEL_B.md)。

**精确前因子。** 下表取 $\gamma_0=\gamma_j=1$（0 dB）、$\Omega=0$、$\pi_j=1/m$。表中 B 的绝对收益按选对窗概率相对 $1/2$ 的提升计；对共同误码差 $\delta$，乘以 $\delta$ 即为实际 BER 降幅，比值不受此换算影响。记 $R=|1+W|$、$h=I_1(2R)/I_0(2R)$、$\mu=\mathbb E[h]$、$\nu=\mathbb E[h^2]$、$v=\mathbb E\tanh^2(T)$，其中 $W\sim\mathcal{CN}(0,1)$、$T\sim N(2,2)$（方差为 2）。再记 $L_4=\frac{3}{2\sqrt\pi}(1+\frac{2}{\pi}\arcsin\frac13)$。

| 量 | 精确值（上述参数） | 数值 |
| --- | --- | ---: |
| A，任意 $m$ 的 $G_\infty$ | $\mu^2$ | 0.504486 |
| A，$\lim m(G_1)^2$ | $\mu^2\nu/\pi$ | 0.085574 |
| A，$\lim m(G_2)^2$ | $(2/3)\mu^2\nu L_4^2$ | 0.189910 |
| B，单题 $G_1=G_\infty$ | $(1-e^{-1})/2$ | 0.316060 |
| B，$\lim G_\infty$ | $\operatorname{erf}(1)^2/2$ | 0.355072 |
| B，$\lim\sqrt m\,G_1/G_\infty$ | $\sqrt{2v/\pi}/\operatorname{erf}(1)$ | 0.830280 |

**频偏与补充导频。** A 的单导频后验一阶矩恰好乘上 $\sin(\omega_{\max}\tau_j)/(\omega_{\max}\tau_j)$。非零整数倍 $\pi$ 才是其零点。B 的业务窗还携带二倍相位信息。例如 $\omega_{\max}\tau_1=\pi,\ \tau_2=2\tau_1$ 时，两窗的 sinc 都是零，第一题完全失明，第二题仍可借第一窗取证。固定首导频在零时刻，且允许自由放置第二个正能量导频时，只有存在失明题才需要第二枚；若首导频也可移动，任意给定的有限题表都可由一枚合适的导频覆盖。各题严格正收益、全频偏轨迹可辨识以及平均收益最大化是三个不同的设计目标。[失明判据与精确周跳损失](CFO.md) · [能量分配与时刻设计](RISK_AND_DESIGN.md)

**题数增长时的界。** 对有限题表，一位可同时使每个可辨识题取得严格正收益。让等权独立题数增长，即使把真实局部状态全部交给编码器，也有 $G_b^A\le\sqrt{b\ln2/m}$ 和 $G_b^B\le(\delta/2)\sqrt{2b\ln2/m}$。固定导频跨度或增加导频数都无法用固定 $b$ 保住恒定的逐题收益。当 $b/m\to\alpha\in(0,1)$ 时，正文给出匹配的逆定理与可达编码，在任意固定正业务、导频信噪比下闭合；B 的公共参考轴由业务观测估计，解码器只读缓存编号。[维数上界](RISK_AND_DESIGN.md) · [率失真包络](RATE_DISTORTION.md)

## 证明和复现

| 文件 | 可查内容 |
| --- | --- |
| [连续局部相位](MODEL_A.md) | Rice/Bessel 后验、导频引入的耦合差额、有限码本、对跖一位解与四元高斯极值 |
| [二相局部状态](MODEL_B.md) | 全观测 Bessel 似然、硬投票严格反例、参考轴恢复、一位和两位的极限 |
| [频偏与导频数](CFO.md) | 傅里叶模式的充要失明判据、有限题表的同时正收益、多分支周跳的精确风险底线 |
| [导频设计与风险](RISK_AND_DESIGN.md) | 有限能量的两世界风险下界、局部 Fisher 信息最优设计与混叠 |
| [线性缓存率](RATE_DISTORTION.md) | 两种后验源的一维指数倾斜公式、逆定理、可达性及不等误码代价 |

数值脚本、Lean 文件及实际核验范围分别见 [verify.py](verify.py)、[U1Routing.lean](U1Routing.lean) 和 [核验记录](VERIFICATION.md)。

## 与冻结基准的关系

1. 二相硬判模型已给出共享一位的最优动作表和导频缩放定理，其三题算例的无参考、带参考一位、带参考全观测答对率依次为 70%、76%、82%。本目录沿用其增益基线，把观测改成连续复高斯似然。[冻结说明与定理](https://github.com/20171806011/EM-FloatFormer/blob/42db9c0dd49ec06d8995f45fed3de3f0c7ce42b0/research/one_bit_evidence_routing/README.md) · [OneBit.lean](https://github.com/20171806011/EM-FloatFormer/blob/42db9c0dd49ec06d8995f45fed3de3f0c7ce42b0/research/one_bit_evidence_routing/OneBit.lean) · [CacheRouting.lean](https://github.com/20171806011/EM-FloatFormer/blob/42db9c0dd49ec06d8995f45fed3de3f0c7ce42b0/research/one_bit_evidence_routing/CacheRouting.lean)
2. 结果对应技术问题 2 的相位参考、问题 6 的先缓存后揭题、问题 8 的按旧信号选窗，以及数学问题 M5 的商空间与共享动作风险。真实接收机的噪声、业务先验、设备失配和宿主读出表现仍需用对应数据测量。[冻结开放问题](https://github.com/20171806011/EM-FloatFormer/blob/7c3cf9f47e5aba3cfc2d1ca979077a278547e663/docs/OPEN_QUESTIONS.md)
3. M5.2 已给出标量折叠初始通道中的周跳下界。本目录对多窗相位轨迹直接算出等价频偏分支的先验权重、目标相位差与可达到的无噪声收益，再把该值作为带噪缓存的上界。[冻结 M5.1、M5.2](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)
