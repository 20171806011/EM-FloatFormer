# FK：平移激活族与高斯算子最优混合

本节在**原双库模型**证明
$$
 \boxed{\displaystyle\limsup_n R_n\le-1.4963138306,\qquad R_n=n\Lambda\inf_M g_n-\ln n.}\tag{FK}
$$
采用 FC 的补位标签、FM 的跨组归一化优先级、FL1 的精确相位。下文的“最优”严格指给出的连续积分泛函，不是任意档案的最优性。改动是允许同一索引内的不同组各自有 $O(\sqrt n)$ 的激活总数和对数表规模平移。两者协调，可将权重归一化后的核无损地沿对角线平移；再选高斯混合，使每一点的分配约束与各平移核的首特征函数同时相容。

## 1. 平移组

沿 FC 记号，$p,q$ 是带 $\Delta$ 扰动的设计参数，$t=A/B$，$c=1-2b$，$f=2\theta$，$J=f/4,\ W_0=(1-f)w,\ V_0=fw$，$a_p=\ln((1-p)/p), b_q=\ln((1-q)/q)$。常数 $C,F_0,Y,P,N_-,D'_0$ 均与 FC 相同。给一个任意有限实数集 $\mathcal D$，每个 $d\in\mathcal D$ 可用一组独立内表，每侧用同一个正连续分配函数 $g_d(x)^2$，满足 $\sum_d g_d(x)^2=1$。只需在 $|x|\le R$ 使用这些函数；在外面可任选。本节下标 $d$ 表示平移，并非原模型由熵定义的 $d$。

第 $d$ 组用
$$
 \zeta_d=-(2-f)t d,\qquad
 h_d=\frac{1+(1-f)t}{c}\,d,\qquad
 m=\operatorname{round}\left(\frac{2n(p-q)}{1-2q}+2h_d\sqrt n\right),\quad l=n-m,
$$
$$
 I=nh(p)-m\ln2-lh(q),\qquad
 N_d=\left\lceil \sqrt n\,e^{I-b_q\zeta_d\sqrt n}\right\rceil.
$$
同 FC，每标签在两侧各均匀抽 $m$ 元激活集，给一个匹配与共用均匀优先级 $r$，全读时按幸存侧选中标签预测对面非激活残差为零，激活残差为所配幸存位的补位。每外索引只用一对零读平移中心，供所有组共用。$m/n\to f\in(0,1)$ 且 $I/n$ 趋于正数。记侧 $i$ 的字重为 $j_i$、非激活一数为 $w_i$，设 $x_i=(j_i-np)/\sqrt n$，两侧分别写 $x,y$；激活等值数为 $z$。令
$$
 \begin{aligned}
 \mu_i&=B(w_i-lq-\zeta_d\sqrt n)-A(j_i-np),\\
 K&=w_1+w_2+z-(2n-m)q-\zeta_d\sqrt n .
 \end{aligned}
$$
两侧选中同一标签时，真实规范化费用仍为 $s=BK-(\mu_1+\mu_2)/2$，两处 $\zeta$ 消去。记
$$
 H_d(x)=t x+\zeta_d,\quad U_d(x)=(1-t)x-\zeta_d-c h_d,\quad
 Y_d(x)=H_d(x)^2/W_0+U_d(x)^2/J-x^2/v .
$$
各侧在所有组及标签中选使下式最小者：
$$
 \mathfrak t_i=(\beta+r)e^{\mu_i}\frac{C e^{-Y_d(x_i)/2}}{g_d(x_i)^2},
 \qquad\beta=(e^B-1)^{-1}.
 \tag{FK1}
$$
只要自己的字、组和表即可计算。

**竞争。** 在有限 $x,y,\mu_i,K$ 窗上，非激活错数、激活一数和激活等值数的偏移除以 $\sqrt n$ 分别是
$$
 \frac{w_i-lq}{\sqrt n}=H_d(x_i)+o(1),\quad
 \frac{j_i-w_i-m/2}{\sqrt n}=U_d(x_i)+o(1),\quad
 \frac{z-mq}{\sqrt n}=-t(x+y)-\zeta_d+o(1).
$$
第二式用 $lq+m/2=np+(1-2q)h_d\sqrt n+O(1)$。故单侧固定 $\mu_i$ 的期望标签数为
$C e^{\mu_i+D'_0\Delta x_i-Y_d(x_i)/2}+o(1)$：由 FC 的换测度，指数部分正为
$$
 b_q(w_i-lq-\zeta_d\sqrt n)-a_p(j_i-np)
 =\mu_i+D'_0\Delta x_i+o(1).
$$
这里表规模中用的是 $b_q$ 而非 $B$，否则可能留下非零常数。更低 $\mu_i$ 的几何尾仍按 FC 的二项上界。因优先级区间比 $(1+\beta)/\beta=e^B$，由 FM1 的区间拼合，任一侧门槛 $z_0$ 下所有标签期望数至多 $z_0e^\omega+o(1)$，其中 $\omega=D'_0|\Delta|R$。有限组与紧窗上各 $g_d$ 有正下界，故估计一致。按其他标签独立，用两侧并集界，给当前候选及 $r$ 后，其两侧同时获胜概率至少 $\exp[-e^\omega(\mathfrak t_1+\mathfrak t_2)]+o(1)$。

**强度。** 令
$$
 Q_d(x,y)=\frac{H_d(x)^2+H_d(y)^2}{W_0}
 +\frac{(U_d(x)+U_d(y))^2}{2J(1-c)}
 +\frac{(U_d(x)-U_d(y))^2}{2J(1+c)}
 +\frac{(t(x+y)+\zeta_d)^2}{V_0}.
$$
按 FC3 的五个二项点质量，奇偶合法者的理想联合概率为
$n^{-5/2}(2F_0 e^{-Q_d/2}+o(1))$。真实概率相对理想概率乘因子
$\exp\{m\ln2+(2n-m)h(q)-2n\ln2+b_q(K+\zeta_d\sqrt n)\}$，恰与 $N_d$ 中平移项消去。每组价格初相可以不同，但 $\mu_i$ 沿同奇偶字重的相位步进除以 $B$ 仍为 $-2A/B$，而 $K$ 仍在整数平移格。用 FL1 的 $2726311482516887$ 个一组，价格相位误差 $e_0=10^{-15}$。沿用 FC4–5 两次积分，仅把各侧 $C e^{-Yx_i^2/2}$ 换成 $C e^{-Y_d(x_i)/2}/g_d(x_i)^2$。由于两个竞争门槛均为正，令
$\nu_i=\mu_i+\omega+e_0+\ln C-Y_d(x_i)/2-2\ln g_d(x_i)$
后，对数优先级区间长度 $B$ 仍精确铺满 $K$ 相位；剩余积分为 $\pi_{\rm circ}$ 乘两个归一因子倒数的几何平均及 $e^{s_0-e_0}$。各组获胜事件互斥，故在 FC4 结论中可将 $\Psi$ 换成
$$
 \sum_{d\in\mathcal D}g_d(x)g_d(y)\Psi_d(x,y),\qquad
 \Psi_d(x,y)=C_0 e^{-Q_d(x,y)/2+(Y_d(x)+Y_d(y))/4},\qquad
 C_0=\frac{\pi_{\rm circ}F_0}{C B^2}.
 \tag{FK2}
$$
此处仅先固定有限组与各截窗，取 $n\to\infty$，再放开内窗。没有对随 $n$ 增长的组数、平移或标准化窗使用局部估计。

## 2. 无损平移和最优高斯混合

置
$$
 G=\frac12(t^2/w+1/v),\quad
 L=P-Y/2-G,\quad N=N_- -Y/2-G,\quad D=\sqrt{LN}.
$$
有 $L>67,\ N>1,\ D>8.45>G>6$。令 $\varrho(x)=\sqrt{G/\pi_{\rm circ}}\exp(-Gx^2)$，定义
$$
 \mathcal K(x,y)=C_0\sqrt{\pi_{\rm circ}/G}\exp\{-L(x+y)^2/4-N(x-y)^2/4\}.
$$
则恰有
$$
 \Psi_d(x,y)=\sqrt{\varrho(x)\varrho(y)}\ \mathcal K(x-d,y-d). \tag{FK3}
$$
确实 $U_d(x)=(1-t)(x-d)$，且
$$
 \frac{H_d(x)^2+H_d(y)^2}{2W_0}
 +\frac{(t(x+y)+\zeta_d)^2}{V_0}
 -\frac{t^2(x^2+y^2)}{2w}
$$
在将 $(x,y)$ 换成 $(x'+d,y'+d)$ 后与 $d=0$ 时的 $(x',y')$ 表达式相同。直接代入 $H_d(x'+d)=tx'-(1-f)td$、$t(x+y)+\zeta_d=t(x'+y')+ftd$，交叉项与常数分别相消。$d=0$ 时对照 FC 直接得式。

首特征函数取 $\phi(x)=(D/\pi_{\rm circ})^{1/4}e^{-Dx^2/2}$，则 $\int\phi^2=1$，完成平方得
$$
 \int\mathcal K(x,y)\phi(y)\,dy=M\phi(x),\qquad
 M=C_0\sqrt{\frac{\pi_{\rm circ}}{G}}\sqrt{\frac{2\pi_{\rm circ}}{(L+N)/2+D}} .
$$
因为 $\mathcal K$ 非负、对称，积分时用
$2u(x)u(y)\le u(x)^2\phi(y)/\phi(x)+u(y)^2\phi(x)/\phi(y)$
即得任意 $u\in L^2$ 的二次型上界 $M\|u\|_2^2$，平移后同理。因此 FK2 的全空间积分至多 $M$，将 $u_d=g_d\sqrt\varrho$ 逐项代入即可。

反向，设 $\mu$ 为零均值、方差 $1/(2G)-1/(2D)>0$ 的高斯概率，则
$\int\phi(x-d)^2\,\mu(dd)=\varrho(x)$，可直接完成平方验证。取有限对称概率 $\mu_j$ 逼近之，例如把 $[-j,j]$ 截为对称的宽度 $1/j$ 小段，在中点放该段质量，尾部移至两端点。用其支撑作 $\mathcal D$，并令
$$
 g_d(x)=\frac{\sqrt{\mu_j(\{d\})}\,\phi(x-d)}
 {\sqrt{\sum_{d'}\mu_j(\{d'\})\phi(x-d')^2}} .
$$
这是允许的正连续分配，且 $g_d(x)=g_{-d}(-x)$。在每个 $x$ 上分母平方趋于 $\varrho(x)$，在每个 $x,y$ 上 FK2 的和趋于
$$
 \int \phi(x-d)\mathcal K(x-d,y-d)\phi(y-d)\,\mu(dd)
$$
（对 $d$ 的被积式连续有界）。由非负性和 Fatou，先固定 $j$ 扩大 $R$，再令 $j\to\infty$，强度积分下极限至少为上式全空间积分 $M$。这就给出 FK2 泛函的精确上确界；实际编码只需任意逼近的有限组。

## 3. 平衡和常数

对称构造下，FK2 的整体密度关于 $(x,y)\mapsto(-x,-y)$ 对称。由第 1 节的三个计数偏移，$(w_1+w_2+2z-2nq)/\sqrt n=-t(x+y)+o(1)$，故 FC §4 的端点差公式及分箱削薄照用。保底份额可取 $2^{-48}$：FU §1.3 第 $u$ 层用 $2^{n-u-49}$ 个索引，把常数 28 改为 100，$100-\Lambda/2$ 仍足以支付 48 次折半。按 FC 先对固定有限组、固定 $R$ 取 $n$ 的上极限、阈值网格和 $\Delta$ 的极限，再取上节的 $R,j$ 极限，得到
$$
 \limsup_n R_n\le -\ln((1-2^{-48})M)-\gamma_{\rm E}+2e_0<-1.4963138306.
$$
这里保底事件和共用随机带只负责可实现性及二端点平衡，不用于改动 $M$。

**复核。** repro/check_finite_kernel.py 对 $M\in(2.50702844610,2.50702844611)$、高斯权重方差及最终常数作向外有理计算。欧拉常数以 $2^{20}$ 项调和数向下取整并扣弦积分余量；另验平移恒等式、鉴别式、双计数费用和端点抵消。所沿用 FC、FM、FL 各有相应证书。该结果只给上界，没有判定原最优余项的聚点个数。
