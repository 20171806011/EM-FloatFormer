# 条带标签的后验均值与外层高斯导数

固定一个切点区间 $I=[s_i,s_i+h]$、一个残差量化中心 $Q$ 和一个活动标签。记 $d_i=F'(s_i)$、$c_i=F(s_i)-d_i s_i$、$R(s)=F(s)-d_i s-c_i$、$e=z-d_i v-Q$。对 $X=v-ts$，
$$
 T_t=Q-tc_i+d_i X-tR(s)+e.
$$
对称残差分箱保证对给定的 $s,v$ 和活动标签有 $\mathbb E[e\mid s,v,M]=0$。先验密度经活动标签的分箱权重抵消，活动部分的 $(s,v)$ 密度正比于
$$
 h^{-1}\mathbf 1_I(s)\mathbf 1_J(v)
       [1+\gamma b(s)\cos(v/\sigma+\varphi)] .
$$
这里 $b$ 来自符号序列，$0<\gamma<1$ 固定，相位或符号可由标签确定。截断到内部观测区间 $J$ 的后验才是实际贝叶斯读出。先移去 $v\in J$，求一个所有 $y$ 都有定义的参考函数。这一步只比较后验分子与分母，并没有引入新的概率先验。[有限支撑和边界误差](BOUNDARY.md)

## 后验比值

把 $s$ 上的均匀平均写成 $\langle f\rangle=h^{-1}\int_I f(s)\,ds$。令
$$
 A_t=\langle b(s)e^{its/\sigma}\rangle,\quad
 B_t=\langle(R(s)-\bar R)b(s)e^{its/\sigma}\rangle,\qquad
 \bar R=\langle R\rangle .
$$
设 $\tau=e^{-1/2}$，$H(y)=\gamma\tau e^{i(y/\sigma+\varphi)}A_t$，$J_1(y)=\gamma\tau e^{i(y/\sigma+\varphi)}B_t$。固定 $X=x$ 后 $v=x+ts$。将 $s$ 积掉，再用方差 $\sigma^2$ 的高斯密度对 $x$ 积分，参考分母为 $1+\Re H(y)$。因为
$\mathbb E[e^{iG}]=\tau$、$\mathbb E[G e^{iG}]=i\tau$，条件 $X$ 均值为 $y-\sigma\Im H/(1+\Re H)$，条件曲率均值为 $\bar R+\Re J_1/(1+\Re H)$。这些式子给出参考贝叶斯函数
$$
 g_\infty(y)=\ell(y)+
 \frac{-d_i\sigma\Im H(y)-t\Re J_1(y)}{1+\Re H(y)},\qquad
 \ell(y)=Q-tc_i+d_i y-t\bar R.                              \tag{B1}
$$
这是先验与真实高斯似然的比值，因此分母中的同频调制也进入估计。[高斯分子、分母及一阶矩](GaussianCarrier.lean)

## 曲率项与非线性余项

设 $n$ 为 $I$ 内等宽微格数，$a=n^{-1/2}$。互补多项式的前缀界给出一致于 $t$ 和区间右端 $x$ 的估计
$$
 \sup_{x\in I}\left|h^{-1}\int_{s_i}^{x} b(s)e^{its/\sigma}\,ds\right|\le C a.
$$
完整微格贡献都是同一个单格因子乘离散前缀和，最后一个未填满的微格至多额外贡献 $1/n$。直接得到 $|A_t|\le C a$。$0\le R\le h^2$ 且 $0\le R'(s)\le 2h$。对上述原函数与 $R-\bar R$ 做一次分部积分，即得 $|B_t|\le C h^2 a$。这比只对曲率项取绝对值得到的估计多一个 $a$，对导数尤其重要。[有限微格前缀界](Complementary.lean)

因此 $|H|\le Ca$，$|J_1|\le C h^2a$。取 $r$ 足够小使 $|H|\le1/2$。由 (B1) 和 $d_i\le3$，
$$
 g_\infty(y)=\ell(y)-d_i\sigma\Im H(y)+E(y),\qquad
 \|E\|_\infty\le C(\sigma a^2+h^2a).                         \tag{B2}
$$
例如余项的分子正是 $d_i\sigma\Im H\Re H-t\Re J_1$；所有分辨率、活动标签、$y$ 与 $t$ 共用此上界。

记 $(P_\sigma f)(\mu)=\mathbb E[f(\mu+\sigma G)]$。对任意有界可测 $f$ 和正的 $\sigma$，有
$$
 (P_\sigma f)'(\mu)=\sigma^{-1}\mathbb E[Gf(\mu+\sigma G)],\qquad
 \|(P_\sigma f)'\|_\infty\le \|f\|_\infty/\sigma.
$$
在真实高斯测度上，证明可将标准化平移 $u$ 的积分重写为以 $e^{uG-u^2/2}$ 加权的积分。在 $|u|<1$ 时，权重导数的绝对值至多 $e^{2G}+e^{-2G}$；用高斯 MGF 支配后在 $u=0$ 求导。再以 $2|G|\le1+G^2$ 控制绝对一阶矩。[分式余项、实际高斯平移及导数界](BayesHarmonic.lean)

对线性项平滑保持原值，对单频项再乘 $\tau$，对 (B2) 余项用上述导数界。于是对整个实线上的参考函数
$$
 \begin{aligned}
 P_\sigma g_\infty(\mu)
   &=\ell(\mu)-d_i\sigma\gamma e^{-1}\Im(e^{i(\mu/\sigma+\varphi)}A_t)
           +O(\sigma a^2+h^2a),\\
 (P_\sigma g_\infty)'(\mu)
   &=d_i-d_i\gamma e^{-1}\Re(e^{i(\mu/\sigma+\varphi)}A_t)
           +O(a^2+h^2a/\sigma).
 \end{aligned}                                                  \tag{B3}
$$
在 $h\asymp r^{4/7}$、$n\asymp h/\sigma$、$\Delta\asymp r^{8/7}$ 时，$h^2/\sigma=O(r^{1/7})$，$a\asymp r^{3/14}$。导数余项为 $o(a)$，平滑读出与线性部分之差至多 $C\sigma a=o(\Delta)$。对所选真实状态，$|e|=O(\Delta)$ 且 $|t(R-\bar R)|\le h^2$。结合固定内区上真实后验与参考函数的误差，得到所有查询上的偏差界 $O(\Delta)$ 和增益导数展开 (B3)。[PosteriorExpansion.lean](PosteriorExpansion.lean) 的 `ratio_derivative` 将 (B1) 的分式直接接到真实外层高斯导数和误差界；其中复振幅已包括第一次高斯衰减。两种 $V$ 先验均用上述平坦活动密度。[实际贝叶斯边界比较](BOUNDARY.md)
