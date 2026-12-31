# M3 / M4　有限字长下界：同距链的有权后继数

以下是独立证明，记号与 BQ16 的 F1、Y4–Y25 相容。新加入的是按同链**未来点的相对边际密度**计数的序统计量；它给出显式常数，不需要假定共同标志已可解码。全篇使用自然对数。

## 1. 可核查的界与量词

取 $h(x)=-x\ln x-(1-x)\ln(1-x)$，
$h(d)=\ln 2/2,\ a=b+d,\ h(a)+h(b)=\ln2$，取 $0<b<d<a<1/2$。置
$$
 A=\ln((1-a)/a),\quad B=\ln((1-b)/b),\quad\Lambda=A+B,\quad
 c=1-2b,\quad \theta=d/c,\quad w=b(1-b),\quad v=a(1-a).
$$
两式左侧在各自小根所在的区间严格递增。脚本 FP1 用 $2\operatorname{atanh}((x-1)/(x+1))$ 级数及几何尾项验证根包围。后文各小数不等式均是向外取整的有理不等式。令 $R_n=n\Lambda\inf_M g_n-\ln n$。则
$$
 R_n\ge-30\quad(n\ge1),\qquad R_n\ge-18\quad(\ln n\ge54),\qquad
 \liminf_{n\to\infty}R_n\ge-5.42. \tag{FP}
$$
无任何读法限制。这不是余项收敛的断言。

## 2. 总费用与混合次序

给所有独立随机带，下界可沿用未给带时的判决。每个策略在固定带后是确定映射，因字长有限可将带按映射合并。$W$ 包含带及实际封存索引。两侧各异或零读预测，称 $U,V$，全读预测为 $I=I(W,V),J=J(W,U)$。给 $W$ 后字对均匀于非空集合；再给 $V$ 后 $U$ 均匀于一条非空纤维。写 $\pi=\operatorname{Ber}(a)^{\otimes n}$，$Q_y$ 为以 $y$ 为中心的独立 $b$ 翻转分布。给 $W$ 的两项边际 KL 记 $K_X$（$X=U,V$），给 $W,V$ 的 $U$ 到 $Q_I$ 的 KL 记 $k_U$，反向 $k_V$，均按真实背景平均；$\sigma=k_U+k_V,\ L=K_U+K_V+\sigma$。后文 $K$ 表边际，$k$ 表条件。两次链式展开联合熵，交叉熵对错数是仿射函数，即
$$
 L+2[H(U,V|W)-n\ln2]=2n[A(D_0-a)+B(D_n-b)]\le2n\Lambda g_n.\tag{FP1}
$$
给种子后索引熵至多 $n\ln2$，方括号非负；$\sigma>0$，因为均匀纤维不等于全支撑非均匀乘积。因此 $g_n>0$。若 $n\Lambda g_n>2\ln n$ 则下界平凡，以下可设 $L\le4\ln n$。

### 2.1 真实后验

先处理 $\ln n\ge54$。任选一个给 $W$ 的次序，每个方向可各用自己的次序：
$$
 D_i=(W,I_{<i},U_{>i}),\quad r=P(I_i=1|D_i),\quad u=P(U_i=1|D_i),\quad
 \bar x=P(U_i=1|D_i,J),\quad x=P(U_i=1|W,J,U_{>i}),
$$
$$
 z=P(I_i=1|D_i,J),\quad Z=P(I_i=1|W,U,I_{<i}),\quad
 q_r=b+cr,\quad S=\min(r,1-r).
$$
各局部量依赖 $i$ 和方向。$D(p\Vert q)$ 在参数位置表示 Bernoulli KL。先只在一个方向求和。因 $J$ 为 $U$ 的函数，参照仅依赖中心，$I(U;V|W,J)\le k_V$，交换方向也成立。
$$
 \begin{split}
 \sum_i E D(P_{U_i|D_i,I_i}\Vert\operatorname{Ber}(b+cI_i))&\le k_U,\\
 \sum_i I(I_i;J|D_i,U_i)&\le k_U,\\
 \sum_i I(I_i;U|D_i,J)&\le k_V,\qquad \sum_i E(x-\bar x)^2\le k_V/2. \tag{FP2a}
 \end{split}
$$
第一式先增加全 $V$ 再用逆序链规则。第二式用逐次把 $U_i$ 换成 $I_i$ 的恒等式
$$
 \sum_i H(I_i|D_i,U_i)=H(I|W)-H(U|W)+\sum_i H(U_i|D_i,I_i)
 \le H(I|W,U)+k_U .
$$
末个不等式用相同交叉熵相减；左边再给 $J$ 后下界为给全 $U$ 的链熵。第三式将 $U_{>i}$ 移至互信息右边再求和；最后一式逆序展开 $I(U;I|W,J)$ 并用 $D(p\Vert q)\ge2(p-q)^2$（从关于 $p$ 的二阶导数得）。

理想反向参数为 $\eta_r(1)=(1-b)r/q_r,\ \eta_r(0)=br/(1-q_r)$。记 $H_s^2(p,q)$ 为两概率向量开方后的欧氏距离平方；由 $-\ln t\ge1-t$，它不超过 KL；由 Cauchy 它上界 $(p-q)^2$。给 $D_i,I_i$ 的第一项交换链序，再给 $J$，故 $T_i=P(I_i=1|D_i,U_i,J)$ 到 $\eta_r(U_i)$ 的 KL 和至多 $2k_U$。$T_i$ 到 $z$，及 $Z$ 到 $T_i$ 的 KL 和分别至多 $k_V$。三角不等式给 $z$、$Z$ 到 $\eta_r(U_i)$ 的 $H_s^2$ 和各至多 $4\sigma$。理想两后验参数之差 $cr(1-r)/(q_r(1-q_r))\ge2cS$；$r\le1/2$ 时两者均至多 $16S$，另一半对补概率同算，故开方向量距离平方至少 $S/25$。给 $D_i,J$ 取这向量的条件方差得每方向 $\sum E S\bar x(1-\bar x)\le100\sigma$。实际上下文可直接用**两向合计** $100\sigma$：合计上界先是 $2(2\sigma+\sigma)=6\sigma$（非 $4\sigma$）；改用最优加权三角系数得到 $(\sqrt2+1)^2\sigma$。更直接地加强开方距离：在 $r\le1/2$，$\eta_r(0)\le2br\le r$，且 $\eta_r(1)\le16r$，分母 $(\sqrt{\eta_r(0)}+\sqrt{\eta_r(1)})^2\le25r$，所以距离平方至少 $4c^2S/25> S/10$。因此两向合计甚至至多 $60\sigma$；为方便取 $100\sigma$。$Z$ 的 $H_s^2$ 和按**一方向**用 $4\sigma$。

### 2.2 定量分类，不取弱极限

置 $l=\ln(2en/\sigma)$，此节无下标的求和遍及两方向。以 $D_i$ 为背景，设 $t=E[\bar x(1-\bar x)|D_i]$，
$\Delta=h(u)-h(r)-E[h(\bar x)|D_i]$。第一、二项相消到 $H(U|W)-H(I|W)$；最后一项的和是 $H(U|W)-H(J|W)$ 减去 $\sum_i I(U_i;I_{<i}|W,J,U_{>i})$。故 $0\le\sum E\Delta\le\sigma$，且 $\sum E(u-q_r)^2\le\sigma/2$。

在内部 $S>s_0=1/2048$，有
$$
 h(u)-h(r)\ge\tfrac14(r-1/2)^2-340(u-q_r)^2 .
$$
确实 $h(q_r)-h(r)\ge2(1-c^2)(r-1/2)^2$，由 $-h''\ge4$ 积分得；$|h'(q_r)|\le16|r-1/2|$，$D(u\Vert q_r)\le (u-q_r)^2/w$。在 $h(u)=h(q_r)+h'(q_r)(u-q_r)-D(u\Vert q_r)$ 中用 $16xy\le x^2/5+320y^2$。内部 $\sum E\bar x(1-\bar x)\le204800\sigma$，用 $\min(\bar x,1-\bar x)\le2\bar x(1-\bar x)$，故内部 $\sum E h(\bar x)\le409600\sigma l$。一般地，若至多 $2n$ 个随机项在 $[0,1]$ 内且均值和 $\le C\sigma$、$C\ge1$，用 $h(y)\le y\ln(e/y)$ 及凹性（$C\sigma>2n$ 时用平凡界）即有熵和 $\le C\sigma l$。

在外部 $S\le s_0$，
$\Delta\ge2\operatorname{Var}(\bar x|D_i)-h(S)$。对 $t\ge w/4$ 或 $|u-q_r|> w/4$ 的点，$\sum ES\le(400/w+8/w^2)\sigma<10000\sigma$。其余外部点的方差 $u(1-u)-t\ge w/2>h(s_0)$，故 $\Delta$ 至少为该方差。吸收负项得
$$
 \sum_{\rm int} E(r-1/2)^2/4+\sum_{\rm ext}E\operatorname{Var}(\bar x|D_i)\le430000\sigma l .
$$
这里限制表示在期望内乘相应指示。故 $\sum_{\rm ext} ES\le20000\sigma l$、$\sum_{\rm ext} E(x-q_r)^2\le900000\sigma l$。

按 $x$ 在 $0,b,1-b,1$ 中取最近者，$0,1$ 归为激活 $*$，其余为固定中心 $0,1$。内部对照 $*$，外部对照最近的端点中心。外部分类错误需 $|x-q_r|\ge.03$；内部若错则 $|x-U_i|\ge.03$，且内部 $\sum E(x-U_i)^2\le409601\sigma$（插入 $\bar x$，条件于 $D_i,J$）。故两向预期误分类合计 $\le 2\cdot10^9\sigma l$。此分类只看 $W,U$。以固定中心值或激活参数 $b+cU_i$ 为 $\widetilde z_i$，每方向有
$$
 \sum_i E(Z_i-\widetilde z_i)^2\le10^{10}\sigma l,\qquad
 \sum_i E[|Z_i-\widetilde z_i|;\widetilde z_i\in\{0,1\}]\le10^{10}\sigma l. \tag{FP2b}
$$
内部用 $\eta_r$ 关于 $r$ 的导数不超过 $16$、$\eta_{1/2}(U_i)=b+cU_i$；外部近零时 $Z_i\le2\eta_r(U_i)+2H_s^2(Z_i,\eta_r(U_i))$，近一用补概率。最后把误分类逐点按一计。这里不向支撑外的硬零计算 KL。

### 2.3 合格点与坏集

回到一方向，写 $X=U,Y=I$。理想表为 $Y\sim\operatorname{Ber}(\theta)$ 再作 $b$ 翻转得到 $X$。记 $n_{xy}$ 为实际四格个数，$n_0$ 为 $X$ 零位总数。给 $W,X$ 时标出全部 $X_i=0,\widetilde z_i>0$ 的位置 $\mathcal M$。合格要求：四格频率逐个偏离理想表不超过 $\delta=.0001$，$|\mathcal M|\le.18 n_0$，且至少 $.96n_{01}$ 个 $01$ 位已标出。
$$
 p_{\rm bad}\le10^{18}(1+K_X+\sigma l)/n,\qquad p_{\rm bad}\ln n<2.5\quad(\ln n\ge54,\ L\le4\ln n). \tag{FP2c}
$$
为核实，令 $T=|X|-na,\ R_y=\sum_{i:Y_i=y}(X_i-b-cy)$。各自按给 $W$ 或再给 $V$ 的链展开，先减去逐位条件均值，再加回其偏移。前者为鞅差和，后者用 Cauchy 和 Pinsker，故二阶矩分别不超过 $2n(1+K_X)$、$2n(1+\sigma)$。由 $c(|Y|-n\theta)=T-R_0-R_1$ 得中心数偏差二阶矩 $\le24n(1+K_X+\sigma)$，各格偏差二阶矩 $\le100n(1+K_X+\sigma)$。四格合格而标多时，$\sum_{X_i=0}\widetilde z_i-n_{01}>.001 n$，该差二阶矩至多 $2n+2n\cdot10^{10}\sigma l$，在给 $W,X$ 后用 $I_i-Z_i$ 的鞅正交及 (FP2b)。漏标超限时至少 $.0003 n$ 个 $01$ 位预测为硬零，预期数由 (FP2b) 控制。并集界即得。最后 $K_X+\sigma l\le4\ln n(2+\ln n)+1/e$，$x^j e^{-x}$ 在 $x\ge54,\ j=1,2,3$ 单调递减。

## 3. 有权后继：避免把边际 KL 再计一次

写 $\lambda(X)=\ln(P_{X|W}/\pi)$，$\ell(X)=\ln(P_{X|W,V}/Q_Y)$。固定 $W,V$ 和距离 $r=d_H(X,Y)$，$\ell=\ell_r$ 在真支撑内为常数，$\ell_{r+1}-\ell_r=B$（空层也按同一仿射式填值）。分别在中心零位、中心一位取独立均匀排列；令前者的前 $j$ 位与后者的前 $|Y|-r+j$ 位为一，其余为零，$j$ 遍历合法整数。这条链在每个 $j$ 给出相应计数类的均匀字。从 $j$ 到 $j+g$，条件于当前字，恰从 $00,01$ 两格各均匀抽 $g$ 位翻成一。由真点出发作链时，取在当前 $j$ 给定该点的排列条件律；与先作无条件链再对每个合格真点乘 $Q_Y(\text{计数类})e^{\ell_r}$ 完全等价，因为每格的真点权为 $Q_Y(\text{计数类})e^{\ell_r}/|\text{计数类}|$。这不是把后继的真实联合分布当作乘积。

只称合格的真点为命中。令 $c_*=1/2$，仅在命中处令 $t_j=\max(c_*,\lambda(X^j))$。在一条链上对每个命中定义
$$
 R_j=\sum_{i>j:\ \text{命中}}\min\{1,e^{t_j-t_i}\} .
$$
真起点不命中时约定 $R=0$。**下面只对本段的 $R_j$ 使用此记号，与余项 $R_n$ 无关。**

### 3.1 期望有界

给 $W,X=x$，设 $M(x)=\max(1,e^{c_*-\lambda(x)})$。在同一距离层，若把某固定零位集翻到 $x'$，两端同属真纤维，则因条件均匀，起点、终点给 $W,V$ 后的质量相同。对所有允许的 $V$ 求和，起点联合质量不超过 $P(x'|W)$。故在**固定这一位集后**，乘 $e^{t(x)-t(x')}$ 再除 $P(x|W)$ 的比值至多
$$
 M(x)\,\pi(x')/\pi(x)=M(x)e^{-2Ag}.
$$
起点抽取概率的分母 $\binom{n_{00}}g\binom{n_{01}}g$ 可能依赖 $V$，只按合格点的最小分母使用。若两端合格，$g\le2\delta n$。除概率 $e^{-.007g}$ 外，$01$ 格所抽的 $g$ 位至少 $.90g$ 个标出；全部 $2g$ 零位集中有至少 $.90g$ 个标出的比例至多 $\exp[-4(.27)^2g]$。两式用无放回 Chernoff：对成功个数 $S$ 展开 $E(1+t)^S,t\ge0$，每阶阶乘矩不超过同参数有放回的矩，取对数最小值即二项 KL 上尾；下尾改数失败，再用 Pinsker。坏抽样直接用权至多一。对其余位集，
$$
 e^{-2Ag}\frac{\binom{n_0}{2g}}{\binom{n_{00}}g\binom{n_{01}}g}
 \le(2g+1)
 \left[\frac{a^2(1+2\delta/(1-a))^2}
 {4((1-\theta)(1-b)-3\delta)(\theta b-3\delta)}\right]^g .
$$
用 $(s-g)^g/g!\le\binom sg$ 与 $\binom{2g}g\ge4^g/(2g+1)$ 即得。方括号对数减 $4(.27)^2$ 小于 $-.1$。因 $E M\le1+e^{c_*}<3$，对所有 $g\ge1$ 求和得
$$
 E R\le\sum_{g\ge1}\{e^{-.007g}+3(2g+1)e^{-.1g}\}<800 . \tag{FP3a}
$$

### 3.2 任意一条链的计数

设 $\rho>0$。若链上命中满足 $t_j-c_*+\rho R_j\le x$，则 $x\ge0$，这些命中的个数不超过
$$
 F_\rho(x)=1+x+(x+x^2/2)/\rho . \tag{FP3b}
$$
只看此子集，把 $t_j-c_*$ 记作 $u_j$。固定 $0\le b_0\le x$，取 $u_j\ge b_0$ 中次序最早者，则
$$
 M(b_0)=\sum_{u_j\ge b_0}e^{b_0-u_j}\le1+(x-b_0)/\rho;
$$
因为除首个外，各项都不超过其在首个的 $R_j$ 中的权，集合为空时也成立。每个点对 $M(0)+\int_0^x M(b_0)\,db_0$ 贡献一，结论得证。这里没有按 $\lambda$ 分箱，也没有对同一距离层的 $j$ 数额外付费。

### 3.3 尾界与全部长度

记
$$
 S_\rho=\sup_{0\le x<B}\sum_{m\ge0} e^{-x-mB}F_\rho(x+mB).
$$
对于给定 $W,V$ 的链，若 $Q_Y$ 下含合格点的任一计数类质量至多 $C_Q/n$，则
$$
 P\{\mathrm{命中},\ \ell+t+\rho R\le\ln n-s\}
 \le C_Q S_\rho e^{-s-c_*}. \tag{FP3c}
$$
事实上固定 $r$ 取 $x=\ln n-s-c_*-\ell_r$，仅 $x\ge0$ 可行。用 (FP3b) 乘 $e^{\ell_r} C_Q/n$，再沿公差 $B$ 的距离层求和即得。上式已对真起点所附的随机排列平均。

对 $N$ 个独立 $\operatorname{Ber}(p)$，最大点质量至多 $\sqrt{\pi_{\rm circ}/(8Np(1-p))}$，其中 $\pi_{\rm circ}$ 是圆周率。展开特征函数在 $[-\pi_{\rm circ},\pi_{\rm circ}]$ 上积分只留下指定次数，绝对值至多 $\exp(-2Np(1-p)\sin^2(t/2))$，再用 $\sin(|t|/2)\ge |t|/\pi_{\rm circ}$ 及高斯积分（平方后极坐标积分）即可。计数类为独立两项二项的乘积，合格时两类长度分别大于 $.125n,.874n$，故取 $C_Q=24$。取 $\rho=1/800$，用 $\sup_{x\ge0}xe^{-x/2}=2/e$、$\sup x^2e^{-x/2}=16/e^2$ 得 $S_\rho<10000$。

对 $s\ge0$ 以 (FP3c) 与一的较小者积分。$\mathbb E (t-\lambda)\le e^{c_*-1}$，因为 $(c_*-z)_+e^z\le e^{c_*-1}$ 且 $E e^{-\lambda}\le1$。坏点用 $p_{\rm bad}\ln n+E(-\ell)_+\le2.5+1/e$，故
$$
 E[\ln n-\ell-\lambda]\le
 1+\ln(24\cdot10000)-c_*+\rho\cdot800+e^{c_*-1}+2.5+1/e<18 .
$$
对 $\ln n<54$，直接按完整距离层计数，每层 $Q_Y$ 质量不超过 $3/\sqrt n$，因此
$P\{\ell\le\tfrac12\ln n-s\}\le 3e^{-s}/(1-e^{-B})$。积分并用 $E\lambda\ge0$ 给出 $E[\ln n-\ell-\lambda]\le27+1+\ln(3/(1-e^{-B}))<30$。用 (FP1) 在两方向相加即得 (FP) 的两条有限长度界。

## 4. 渐近常数

在 $L\le4\ln n$ 下，把合格容差 $\delta$ 逐渐缩小到零、$.18$ 降到 $\alpha=\theta/(1-a)$、$.96$ 升到一，足够慢使得 $p_{\rm bad}\ln n=o(1)$。这是合法的统一对角选择：对每组固定阈值，只要先把四格容差取得足够小，(FP2c) 中的常数可依赖阈值，仍统一于全部满足 $L\le4\ln n$ 的档案。取可数列及对应的长度门槛。较严合格点仍满足 (FP3a) 的可求和上包络。坏点的负部贡献为 $o(1)$，例如对质量 $p$ 的事件用条件 Jensen 得 $E[-\ell;E]\le p\ln(1/p)$，应用于其与 $\{\ell<0\}$ 的交。

固定正整数 $g$。从 $01$ 位抽出的 $g$ 位以概率 $1-o(1)$ 全被标出。其余成功选择中至少 $g$ 个标志，固定抽取数下超几何概率以相应二项尾加 $o(1)$ 为上界（按无放回采样的重复概率界）。固定 $W,X$ 时第 $g$ 个后继的期望权不超过
$$
 \min\{1,M(x)(f_g+o(1))\}+o(1),\qquad
 f_g=\frac{\sum_{j=g}^{2g}\binom{2g}j\alpha^j(1-\alpha)^{2g-j}}
              {\binom{2g}g[p_1(1-p_1)]^g},\qquad p_1=\theta(1-b)/a .
$$
因 $e^{-2A}(1-a)^2/[((1-\theta)(1-b))(\theta b)]=1/[p_1(1-p_1)]$，该式正是上一节计数比例保留精确阶乘的极限。先固定 $g$ 求有限和，以 $E M<3$ 吸收相对误差，再用 (FP3a) 的几何尾。因此
$$
 E R\le E\sum_{g\ge1}\min(1,M f_g)+o(1).
$$
最后的 $o(1)$ 表上极限意义。由分子相邻比，
$$
 f_g\le \frac{1-\alpha}{1-2\alpha}
 \left[\frac{\alpha(1-\alpha)}{p_1(1-p_1)}\right]^g,\quad
 \sum_{g\ge1} f_g<1.67,\qquad \sum_{g\ge3}f_g<.62 .
$$
脚本 FP4 直接算至 $g=14$，余项用上式。取 $\rho=1/4$。在 $M=1$ 处，裁剪与后继费的上界为 $1.67\rho$；在 $M>1$ 处，上界为 $\ln M+\rho(2+.62M)$。用 $\sup_{y\ge1}(\ln y+\rho(2-1.67))/y=e^{-1+\rho(2-1.67)}$ 及 $E[M;M>1]\le e^{c_*}$，
$$
 E[t-\lambda+\rho R]\le1.67\rho+e^{c_*}(e^{-1+\rho(2-1.67)}+.62\rho)+o(1).
$$

本处及上构造只需以下初等局部估计：对 $N$ 个独立 Bernoulli，参数均在固定紧子区间 $(0,1)$，和为 $Z$，均值 $m$、方差 $V$，一致于整数 $k$，
$$
 \sqrt V\,P(Z=k)=(2\pi_{\rm circ})^{-1/2}\exp[-(k-m)^2/(2V)]+o(1).
$$
证：对中心化和的特征函数作上节的有限 Fourier 反演，令 $t=x/\sqrt V$。在每个有界 $x$ 上对各因子对数作二阶展开得 $-x^2/2+O(N|x|^3/V^{3/2})$，全积分由 $\exp(-2x^2/\pi_{\rm circ}^2)$ 控制。截尾再取极限得积分核 $L^1$ 误差 $o(1)$，相位模一，故统一于 $k$。高斯 Fourier 积分对频率求导再分部积分即满足 $f'(t)=-tf(t)$，零点由高斯积分给定。

因此 $C_Q$ 可取 $(2\pi_{\rm circ} w\sqrt{\theta(1-\theta)})^{-1}+o(1)<8.21$。对 $S_\rho$，记 $q=e^{-B},z=q/(1-q),u=Bz,r=B^2z(1+2z)$，则所求和为
$$
 \frac{e^{-x}}{1-q}\left[1+u+(u+r/2)/\rho
 +(1+(1+u)/\rho)x+x^2/(2\rho)\right].
$$
导数仅一个正零点，在 $(.782,.783)$，$S_{1/4}<4.37$。代回 (FP3c)，积分得
$$
 \limsup E[\ln n-\ell-\lambda]\le
 1+\ln(8.21\cdot4.37)-.5+1.67/4+e^{1/2}(e^{-1+.33/4}+.62/4)<5.42 .
$$
这对两方向同时成立，代回 (FP1) 即证。这里积分仅求一个上界；保留公差 $B$ 所得的周期包络并非真实最优余项振荡的证据。
