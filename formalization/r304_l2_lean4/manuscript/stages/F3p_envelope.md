# KO：先取极限再逐相位择优，格点振荡仍不能消除

## KO1. 下包络的量词

考虑 KL 的成对设计的任意子族 $\mathcal C$，唯一的丰富性假设是 $\sup_{\mathcal C}\mathcal A=M$。例如可用全部成对设计、任意固定副字长的全部设计，或仅用零副字、$\Delta=0$、对称平移和对称份额的 FK 设计。此处“设计”始终是固定有限组的参数；可以取无限多个这样的设计作比较。KX4、FK §2 保证上面的例子满足假设。

* 若 $A/B$ 无理，先对每个设计取 KX5 的极限、再取下确界，结果是常数 $-\ln M-\gamma_{\rm E}$。
* 若 $A/B=P/Q$ 有理，沿用 KL 的 $h=B/(2Q)$ 和 $\xi_n$。对每个设计取 KL4 的周期极限函数 $F$。定义
$$
   \mathcal F(\xi)=\inf_{\mathcal C}F(\xi).
$$
则 $\mathcal F$ 为连续 $2h$ 周期函数且满足
$$
 \max\mathcal F-\min\mathcal F>
   \tfrac32\sqrt h \exp(-\pi^2/h) >0. \tag{KO1}
$$
这里 $\pi=\pi_{\rm circ}$。这比对每一个固定设计分别判非恒定强：允许参数随相位选择，仍压不平。仅证明**指定族的极限函数下包络**，不是允许参数任意依赖 $n$ 后的下极限，更不是原模型最优余项的下界。

下证第二条。把 FL1 中的分子分母记为 $P_*,Q_*$，则
$$
 0<h<10^{-15}.
$$
若 $(2Q_*-P_*)B-2Q_*A$ 非零，其模至少 $B/Q=2h$；若为零，$(P_*,Q_*)=1$ 蕴含 $Q\ge Q_*$。两种情况都由 FL1 得证。记
$$
 r=\exp(-\pi^2/(2h)),\qquad \tau=\tanh(h/2)\le h/2 .
$$
由指数级数的第七次项即有 $0<r<h^6$。以下保留指数小项的相对尺度，不能从 $10^{-15}$ 级的粗定位得出 KO1。

## KO2. 奇偶强度的 Fourier 展开

记 $\nu_k=\pi k/h$，$s_k=\operatorname{sech}(\pi^2 k/(2h))\le2r^k$（$k\ge1$）。KL2 中
$$
 W_b(z)=1+2\sum_{k\ge1}(-1)^{kb}s_k\cos(\nu_k z).
$$
为核实此式，先对 $t\ge0$ 积分 $e^{itz}/\cosh z$ 于顶点 $\pm T,\pm T+i\pi$ 的正向矩形。矩形内仅 $i\pi/2$ 一个简单极点；挖去小圆后，实虚部满足 Cauchy–Riemann 方程，按平面分部积分，外圈积分等于绕小圆正向积分，其极限是 $2\pi e^{-\pi t/2}$。两竖边当 $T\to\infty$ 时消失，水平贡献为 $(1+e^{-\pi t})\int_{\mathbb R}e^{itx}/\cosh x\,dx$，故变换为 $\pi/\cosh(\pi t/2)$。负频用对称性。把 $W_b$ 一周期展开成实轴积分即得系数。所得级数绝对一致收敛，与原连续函数相同：差的全部系数为零，按角变量同 $(1/N)|\sum_{j=0}^{N-1}e^{ijx}|^2$ 作归一化卷积即为零，又因该核非负、均值一、零点邻域外一致趋零，卷积一致逼近原差函数。下文同样使用这个唯一性论证。

置 $I=\mathcal A>0$，$R_\alpha,T_\alpha,X,Y',H$ 同 KL2。记
$$
 J_k=M E\sum_\alpha R_\alpha T_\alpha
 \cos\!\left[\nu_k\left(\tfrac H2(X^2-Y'^2)-\ln(R_\alpha/T_\alpha)\right)\right].
$$
显然 $|J_k|\le I$。分别按正偶、正奇的 $k$ 对 $2s_kJ_k/I$ 求和，记为 $E_0,O_0$。则
$$
 \begin{aligned}
 c_b&=hI(1+E_0+(-1)^b O_0),\\
 D_b&=D_*(1+E_0+(-1)^b W),\qquad
 D_*=\frac{hI}{1-e^{-h}},\qquad W=\tau O_0 .
 \end{aligned}
$$
直接有 $|E_0|\le5r^2,\ |O_0|\le5r,\ |W|\le 5hr/2$。

## KO3. 共模与交替模

令 $F_I^0$ 为 KL4 中把两个 $D_b$ 都改为 $D_*$ 后的函数，不要求有设计正好达到它。写 $u_j=D_*e^{hj-\xi}$。对 $\alpha\ge1/2$，有
$$
 \tfrac12\le -\partial_{\ln I}F_I^0=h\sum_j u_j e^{-u_j}\le 2,\quad
 h\sum_j u_j e^{-\alpha u_j}\le3,\quad
 h\sum_j u_j^2 e^{-\alpha u_j}\le8. \tag{KO3a}
$$
确实对数坐标上的全轴矩形和与积分之差至多网宽乘总变差；各函数先升后降，变差为最大值的两倍，积分依次为 $1,1/\alpha,1/\alpha^2$。逐项求导有 KL4 同样的尾控制。对交替和，有更强估计
$$
 \left|h\sum_j(-1)^j u_j e^{-\alpha u_j}\right|\le 40r/\sqrt h . \tag{KO3b}
$$
其 $2h$ 周期 Fourier 系数在偶频为零，奇频为
$\alpha^{-1}\Gamma(1+i\nu_k)(\alpha D_*)^{-i\nu_k}$，计算同 KL4。对 $t\ge1$，
$$
 \sqrt{2e t}\,e^{-\pi t/2}
 \ \le\ |\Gamma(1+it)|\ \le\ 4\sqrt t\, e^{-\pi t/2}. \tag{KO3c}
$$
从 KL4 的乘积可直接验证：$f(x)=\ln(1+t^2/x^2)$ 严格递减且凸，分部积分给 $\int_0^\infty f=\pi t$。中点、梯形比较给
$$
 \int_1^\infty f+f(1)/2
 \ \le\ \sum_{j\ge1}f(j)\ \le\ \int_{1/2}^\infty f .
$$
用 $f(x)=2\ln(t/x)+\ln(1+x^2/t^2)$，左端至少 $\pi t-\ln t-2-1/(3t^2)$，右端至多 $\pi t-\ln(2t)-1$，即得 KO3c。故交替和的绝对 Fourier 和至多 $16\sqrt{\pi/h}\sum_{k\ge1}k r^k$，得 KO3b。

在 KL4 先加共模 $E_0$，再对交替模 $W$ 作一次展开、用二阶导界余项。因 $1+E_0-|W|>1/2$，由 KO3a、KO3b 得
$$
 |F-F_I^0|
 \le 3|E_0|+40 r|W|/\sqrt h+4W^2
 \le150r^2 . \tag{KO3d}
$$
若 $\epsilon=1-I/M>500r^2$，则 $F_I^0-F_M^0\ge\tfrac12\ln(M/I)\ge\epsilon/2$，已大到足以保证 $F>F_M^0$。只剩 $\epsilon\le500r^2$ 的情形。

## KO4. 平方差迫使低次相位刚性

由 KX4 和 KL2，
$$
 E\sum_\alpha (R_\alpha(X)-T_\alpha(Y'))^2=2\epsilon .
$$
两高斯变量的相关系数
$\rho=-(\sqrt L-\sqrt N)/(\sqrt L+\sqrt N)$
满足 $|\rho|<.8$。构造平稳高斯链 $X_0,\ldots,X_8$，单步 $X_{j+1}=\rho X_j+\sqrt{1-\rho^2}\,Z_j$，其中 $X_0,Z_j$ 独立同分布，各具密度 $\phi^2$。每步联合律即 KL2 所用者。$(X_0,X_8)$ 的相关系数为 $a_8=\rho^8$。相对于独立边缘的密度比 $p$ 满足
$$
 E_{\rm ind}(p-1)^2=\frac{a_8^2}{1-a_8^2}<\tfrac14.
$$
确实标准化后再旋转到和差坐标，方差变为 $1\pm a_8$；方差 $s\in(0,2)$ 对标准正态的密度比二阶矩按高斯积分为 $1/\sqrt{s(2-s)}$。因此任一中心化函数在两端的协方差按 Cauchy 不等式至多其方差的一半。链上交替使用 $R_\alpha,T_\alpha$，两端均为 $R_\alpha$，用八项平方和界得
$$
 \sum_\alpha\operatorname{Var}(R_\alpha)
 \le E\sum_\alpha(R_\alpha(X_0)-R_\alpha(X_8))^2
 \le 8\cdot 8\cdot2\epsilon=128\epsilon .
$$
对 $T_\alpha$ 也成立。于是用横线表平均，
$$
 E\sum_\alpha|R_\alpha T_\alpha-\bar R_\alpha\bar T_\alpha|
 \le2\sqrt{128\epsilon},\qquad
 0\le \sum_\alpha\bar R_\alpha\bar T_\alpha\le1.
$$
此外 $\sqrt{RT}|\ln(R/T)|\le |R-T|$，由 $|\sinh t|\ge|t|$ 即知。因此在 $J_k/M$ 中擦去对数相位的损失至多 $\nu_k\sqrt{2\epsilon}$。再把乘积换成均值乘积，剩下的纯相位均值为
$$
 E\cos\!\left(\nu_k H(X^2-Y'^2)/2\right)
 =\left[1+\frac{\nu_k^2H^2}{(L+D)(N+D)}\right]^{-1/2}
 \le 30h/k. \tag{KO4a}
$$
因为 $(X+Y')/\sqrt2,(X-Y')/\sqrt2$ 独立，方差依次为 $1/(L+D),1/(N+D)$，两者之积即 $(X^2-Y'^2)/2$。固定其中一个，对另一个取正态特征函数（积分分部解一阶微分方程），再作高斯积分即得。数值用 $H>.35$ 和 FK 的参数界。

因此在 $k=1,2$，
$$
 \frac{|J_k|}I\le
 \frac{30h/k+2\sqrt{128\epsilon}+\nu_k\sqrt{2\epsilon}}{1-\epsilon}
 \le40h .
$$
其余模仍用平凡界，由 $r<h^6$，
$$
 |E_0|\le 200h r^2,\quad |O_0|\le200h r,\quad |W|\le100h^2 r,\quad
 |F-F_I^0|\le1000h r^2<.001\sqrt h\,r^2 . \tag{KO4b}
$$
最后一式代回 KO3d 即得。这一步估计对副字长、平移数、份额、预测表以及 $\Delta$ 一律没有附加常数。

## KO5. 第二谐波仍在

每个 $F$ 的导数由 KL4、KO3a 一致有界（用 $1/2< D_b/D_* <2$ 即可）。KO3d 给下界，丰富性假设给有限上界，因而下包络仍为 Lipschitz 函数。远离 $M$ 的设计已由 KO3d 排除在 $F_M^0$ 以下；靠近 $M$ 的用 KO4b，且可取 $I\to M$，由 KO3a，
$$
 \|\mathcal F-F_M^0\|_\infty\le .001\sqrt h\,r^2 .
$$
但在 $\nu_2=2\pi/h$ 处，$F_M^0$ 本身的 Fourier 系数的模由 KL4 导数式和 KO3c 至少为
$$
 \frac{h}{2\pi}\left|\Gamma(1+2\pi i/h)\right|
 \ \ge\ \sqrt{e/\pi}\sqrt h\,r^2
 \ > .8\sqrt h\,r^2 .
$$
任一非零频率的系数模至多极差的一半（先减去最大最小的中点）。故得 KO1。按 KL4 的相位稠密性，$\mathcal F(\xi_n)$ 有整个非退化闭区间作为聚点集。本节既未判定 $A/B$ 的有理性，也未交换原模型的优化和极限次序。

**核验。** repro/check_f3p_envelope.py 复用 FL1 的有理根证书，向外包围相关系数、链端密度比、$H$ 及 KO4a 的常数；逐项用有理上界验算 KO2–KO5 的所有小量吸收和第二谐波的相对尺度。不会实际计算或把 $r$ 舍入为零。
