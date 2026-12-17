# 协议、回归化与整圆有限界

## 1. 固定协议

取旧记录 $H=(e(\alpha),e(\beta))$，$e(v)=(\cos v,\sin v)$，$\alpha=m\phi,\ \beta=n\phi$，识别相差 $2\pi$ 的角。对整圈输入，原始两个绕数若有公因子，先把该倍数并入 $\phi$，得到完全相同的记录集合。下文用互素正整数 $m,n$；由 Bézout 等式，$H$ 能唯一确定 $\phi\bmod 2\pi$，没有额外的相位供编码器使用。只取部分相位时，也按实际可见的记录集合计。

时序是

1. 读完 $H$，固定确定性旧码 $i=F(H)$，至多 $M$ 种取值。旧实数全部丢弃。
2. 给出任意 $q\in\mathbb R/(2\pi\mathbb Z)$。旧码和 $q$ 共同决定标量预测 $p$ 及一个动作 $t$（依任务可省其一）。每个任务各自求最优，但同一任务的所有题目共用一套代码；不存在每题重编一次旧码。
3. 仅 J 真的要解码。取得一份 $X_t$，用 $g_{i,q}(X_t)$ 报告，当场结束。$p,t$ 可以重算，不夹带旧记录。没有随机带、未计价的老收据、额外校准或第二次实验。此处不计只读程序、阈值、当拍运算的精度与临时内存。可把解码器取成关于收据的 Borel 函数。所有显式方案均可按可测规则打破边界平局。

这是关于一次询问的最坏历史、最坏问题保证，**不是**多轮联合噪声验证。题目可以针对具体历史挑选；上界同时适用全部题目。新创新与噪声在固定历史和问题之后产生。没有假设历史先验。完整旧记录参照遵守相同的一次测量与时序。固定的无测与有测基准分别为 $V$ 和 $V-1$。

令 $\mu=\cos(\alpha-q),\ d=t-q-\beta$。在 [README](README.md) 的高斯模型中，$V=2$，$\operatorname{Var}X_t=2$，$\operatorname{Cov}(Y_q,X_t)=\sqrt2\cos d$。对 $S=X_t/\sqrt2$，$Y_q-\mu-\cos d\,S$ 是与 $X_t$ 独立的中心高斯变量，因为二者联合高斯且不相关。因此

$$\mathbb E(Y_q\mid X_t)=\mu+\cos d\,S,\qquad
\mathbb E\operatorname{Var}(Y_q\mid X_t)=V-\cos^2d.$$

给定创新与动作，$X_t$ 对整个实线都有正密度；条件在每个旧记录、动作下也有同一边缘分布。即使校准全部已知，目标的条件方差也至少是 1。

<a id="compact"></a>
### 紧致创新版本

若要求包括未来物理状态在内也紧致，改取 $Z$ 在单位圆上均匀，传感器仍为 $X_t=U+\xi$，其中 $U=e(t-\beta)\cdot Z$，独立 $\xi\sim N(0,1)$。设 $H_0(X)=\mathbb E[U\mid X]$，$\kappa^2=\mathbb E[H_0(X)^2]$。$U$ 的先验与方向无关，$H_0$ 是同一个静态函数（高斯密度加权的圆周积分之比，分母严格正）。由 $\mathbb E[H_0(X)X]=\mathbb E[UX]=1/2$ 得 $\kappa>0$；每个有限读数下圆周各段的后验密度都正，故 $\kappa^2<\mathbb E[U^2]=1/2$。在传感器轴上反射，正交分量的后验均值为零。令

$$Y_q=\mu+\frac{e(q)\cdot Z}{\kappa},\qquad
S=\frac{H_0(X_t)}{\kappa},\qquad V=\frac{1}{2\kappa^2}>1.$$

则上一式仍成立：第一式由反射，第二式由全方差公式。这里只说平均后验方差，不说它逐读数恒定。物理状态和动作紧致；实数噪声及收据当然仍无界。后文只用这两个等式、共同的收据分布和 $\mathbb E S=0,\mathbb E S^2=1$。

## 2. 零额外信息的降维

只预测的 P 代价是 $(\mu-p)^2$。只看点名质量的 W 代价是选定 $t$ 后完整旧记录参照的剩余超额 $\sin^2 d$。可在旧码中直接规定该方向的统一风险上限；不要求恢复精确的旧相位。称

$$C=(\mu-p)^2+\sin^2d$$

为联合证书代价。等价地，评估方固定报告的截距 $p$ 和动作 $t$，只为评分补上回归斜率 $\cos d$。它不是让控制器额外访问旧数据。若只考 P 与 W 分别不超额 $\varepsilon$，C 不超过 $\varepsilon$ 充分但未必必要。

J 必须真正使用指定的 $t$ 和收据，除事前预测合格外，用同一个旧名实现有测基准上方 $\varepsilon$ 内的表现。任意风险有限的解码器 $g$ 平方可积。由于 $X$ 的分布不依赖旧状态和动作，

$$p_0=\mathbb E g,\qquad k=\mathbb E[gS]$$

只依赖旧名和问题。对所有同名历史，解码器读后超额正好等于

$$
(\mu-p_0)^2+(k-\cos d)^2+\sin^2 d
+\mathbb E[(g-p_0-kS)^2].
$$

这是条件方差分解再对 $1,S$ 正交投影。换成 $p=p_0$ 与 $g=p+kS$ 不增加任何读后风险，且 P、W、C 都不超过此读后超额；即使原先还单独报过一个事前预测，也可这样重新设计。因此求 J 最优时等价于求

$$J=(\mu-p)^2+(k-\cos d)^2+\sin^2d.$$

判据是各自超额，不再把同一项重复计价。特别地，**角度相差 $\pi$ 的测量在 W、C 中等价，在 J 中必须同时把斜率换号**。点名正确而没记住方向的一头，实测后可能仍不知如何用。

## 3. 两项单独成本

记 $M_T(\varepsilon)$ 为最坏超额至多 $\varepsilon$ 所需的最小名字数。以下整圆且 $0<\varepsilon\le1/4$，写 $a=\arcsin\sqrt\varepsilon\le\pi/6$。

P 中，同名两点的 $\alpha$ 差取最短代表 $2x$。可以共同选择一个 $q$，使两个均值正好是 $\pm\sin x$。于是 $|\sin x|\le\sqrt\varepsilon$。同名任两点的相位距离不大于 $2a$。在周长 $L$ 的圆上，任意直径 $d<L/3$ 的子集都能放入长 $d$ 的弧：以其中一点为原点把其余点提升到 $[-d,d]$，任两提升不可能相差至少 $L-d$，故提升的上、下确界差不超过 $d$。这不要求编码单元连通或可测。对 P 取 $L=2\pi,d=2a$，覆盖整个圆的长度下界给出最少 $\lceil\pi/a\rceil$ 名。上界按同样大小等分，用每段中心角 $\alpha_c$ 和预测 $\cos a\cos(\alpha_c-q)$。对 $|v|\le r\le\pi/2$，

$$\|e(v)-\cos r\,e(0)\|^2=1+\cos^2r-2\cos r\cos v\le\sin^2r,$$

故投影到任意题目都合格。即使实际半宽小于 $a$，取 $a$ 也足够。

W 中只看任一固定 $q$，同名 $\beta\bmod\pi$ 必须在以 $t-q$ 为中心、半宽 $a$ 的一条弧内。按直线角等分也够，故

$$M_P=\lceil\pi/a\rceil,\qquad M_W=\lceil\pi/(2a)\rceil.$$

再看同一个 $\alpha$ 的全部历史，所有题目未补测时的完整联合分布都相同，所有动作的单读边缘分布也相同。由于 $m,n$ 互素，$\beta$ 有 $m$ 种等角有向取值；按 $\pi$ 折叠后有 $m/\gcd(m,2)$ 条等距直线。若各条线间距大于 $2a$，每条必须单独处理。这个阻碍不是从目标边缘分布估计不准确产生的。

<a id="circle"></a>
## 4. 整圆联合定理

C 取 $w=2$，J 取 $w=1$，相应的必要校准角周期为 $2\pi/w$。设

$$g=\gcd(m,wn)=\gcd(m,w),\quad A=m/g,\quad B=wn/g,\quad N=\max(m,n).$$

在 $(0,a/N)$ 中有唯一 $b$ 满足

$$\sin^2(mb)+\sin^2(nb)=\varepsilon.$$

确实，该和在 $[0,a/N]$ 严格递增，端点值 0 和严格大于 $\varepsilon$。定义

$$\begin{aligned}
D&=\{(x,y): |x|,|y|\le a,\ \sin^2x+\sin^2y\le\varepsilon\},\\
K&=1+\left\lfloor \frac{\max_{(x,y)\in D}|B x-Aw y|}{\pi}\right\rfloor,\qquad
a'=\arcsin\sqrt{\varepsilon/2}.
\end{aligned}$$

对相应的 $T=C,J$，成立

$$\boxed{\quad
\max\left(M_P,M_W,\left\lceil\frac{\pi}{g b K}\right\rceil\right)
\ \le M_T \le\
\min\left(\left\lceil\frac{\pi}{g b}\right\rceil,
\left\lceil\frac{\pi}{a'}\right\rceil\left\lceil\frac{\pi}{w a'}\right\rceil\right).
\quad}$$

$K$ 精确计算的是**同一个名字局部可容纳的不同整数片数**，不代表这些片能同时取最大长度、无缝覆盖整圆。当 $K=1$ 时两个界相合；足够条件是 $w(m+n)a<g\pi$。

### 4.1 每名的提升与成对约束

P 给 $\alpha$ 一条宽 $2a$ 的弧。C 用 W 结论把 $\beta$ 按 $\pi$ 周期放在宽 $2a$ 的弧。J 在任意固定参考题下，$(k-\cos d)^2+\sin^2d=1+k^2-2k\cos d\le\varepsilon<1$，故 $k\ne0$，所有 $\cos d$ 同号；连同 $\sin^2d\le\varepsilon$，$\beta$ 按 $2\pi$ 周期也放在宽 $2a$ 的一条弧。每名各自选定这些提升。

设同名两点的提升角差为 $2x,2y$，则 $(x,y)\in D$。为证，选使两个均值等于 $\pm\sin x$ 的同一个题。相对 $\beta$ 中点，两个角误差可写作 $d\pm y$（必要时换 $y$ 的正负，C 可去掉整数个 $\pi$）。平均两点的标量损失为 $\sin^2x+p^2$。C 的平均角代价是

$$\sin^2y+\sin^2d\cos(2y)\ge\sin^2 y,$$

因为 $|y|\le a\le\pi/6$。J 的平均角代价是

$$\sin^2 y+(k-\cos d\cos y)^2+\sin^2d\cos^2y\ge\sin^2y.$$

最大损失至少是平均损失，得证。反过来，只有这一对时，取相位弦中点的标量预测、校准中点的动作，J 的斜率取 $\cos y$，恰能达到 $\sin^2 x+\sin^2y$，对所有题同时有效。成对可行不能直接代替整组可行，见[八点反例](EIGHT.md)。

### 4.2 每个名字能包含多少片

令 $z=g\phi/(2\pi)$；做必要界时，仅取 $z\in[0,1)$ 已足够。以每名选定的提升写

$$\alpha'=2\pi(Az-k),\qquad \beta'=\frac{2\pi}{w}(Bz-j),\qquad
s=Aj-Bk,\quad k,j,s\in\mathbb Z.$$

本节 $k$ 是提升整数而非回归斜率。任意两点有

$$B x-Aw y=\pi\,\Delta s.$$

故同名的整数 $s$ 至多有 $K$ 种。换一条共同提升弧不影响该结论：两点差值在各自半周期内唯一确定。这里的片是不同的平行提升线，不是任意编码单元的拓扑连通分支数。

这个局部上限确能达到。若 $K=1$ 显然。否则令 $h=K-1$，取使 $B x-A w y=\pi h$ 的 $(x,y)\in D$；从最大点变号后径向缩小即可。对 $i=0,\dots,h$，要让半提升角等于 $(ix/h,iy/h)$。取整数 $r,t$ 满足 $rA+tB=1$，置

$$z_i=\frac{i}{h}\frac{rx+twy}{\pi},\qquad k_i=-ti,\qquad j_i=ri.$$

代入得所需等式和 $s_i=i$。$z_i$ 减去整数可由相应地减去 $A,B$ 的整数倍补偿。各点在两坐标的总展开均短于各自周期；若归一化相位相同，两个提升差都只能是零，与 $s_i$ 不同矛盾。现在绕 $(x,y)$ 的中心取半宽 $|x|,|y|$，预测 $\cos x\cos(x-q)$，动作 $q+y$，J 斜率 $\cos y$。两条弦的估计保证全部 $K$ 点共用一个名字，剩余整圆可另用有限网格覆盖。

### 4.3 同一片的长度与全局界

若两点同片，则 $A\,\Delta j=B\,\Delta k$。互素性给出整数 $h$ 使 $\Delta k=Ah,\ \Delta j=Bh$。因此
$x=m\pi(\Delta z-h)/g,\ y=n\pi(\Delta z-h)/g$。由 $D$ 与严格单调性，$|\Delta z-h|\le gb/\pi$。这个直径不超过 $a/\pi\le1/6$。按 $s\bmod K$ 把每个旧名再分成至多 $K$ 组；每组在单位圆上都能装进长 $gb/\pi$ 的弧。总覆盖长度至少为 1，即得下界。即使原分组不可测，对各组用弧覆盖或外测度也成立。

上界之一：将 $\phi$ 按 $2\pi/g$ 折叠后等分成 $\lceil\pi/(gb)\rceil$ 段。C 中丢掉的圈数仅改变整倍 $2\pi$ 的预测角与整倍 $\pi$ 的校准角；J 中 $g=1$。段中心 $\phi_c$，取

$$p=\cos(mb)\cos(m\phi_c-q),\quad t=q+n\phi_c,\quad
k=\cos(nb)\quad\text{（仅 J）}.$$

由两条弦的估计，各项总和不超过 $\varepsilon$。另一上界独立量化 $\alpha$ 和 $\beta$，各半宽至多 $a'$，周期为 $2\pi$、$2\pi/w$，同样构造，误差各半。两者取小即可。

### 4.4 两种尺度

用 $2v/\pi\le\sin v\le v$（$0\le v\le\pi/2$）得

$$\frac{\sqrt\varepsilon}{\sqrt2 N}\le b\le\frac{\pi\sqrt\varepsilon}{2N},
\qquad K\le1+\frac{wN\sqrt\varepsilon}{g}.$$

所以 $M_T$ 至少是 $2N/[\sqrt\varepsilon(g+wN\sqrt\varepsilon)]$，由 $g,w\le2$，至少是 $\tfrac12\min(N/\sqrt\varepsilon,1/\varepsilon)$。两个上界分别不超过 $5N/\sqrt\varepsilon$、$25/\varepsilon$，得到统一的阶。固定位数相应为

$$\tfrac12\log_2(1/\varepsilon)+\log_2\min(N,1/\sqrt\varepsilon)+O(1).$$

固定绕数令误差趋零，则最终 $K=1$ 且 $b\sim\sqrt{\varepsilon}/\sqrt{m^2+n^2}$；因此 J 与 C 的最优名字数之比趋于 $\gcd(m,2)$。这不是对取整后的位数比作同样断言。

## 5. 一位的通用转化

此节适用于任意旧相位子集。给定 C 方案，误差 $0\le\varepsilon\le1/4$。选一固定参考题，在编码时为每段历史加一个旧位，记该题下 $\cos d$ 的符号。改后的每名含有的校准角在有向圆上的距离至多 $2a\le\pi/3$。任意另一题下，若同名内两点的 $\cos d$ 异号，因为 $\sin^2d\le\varepsilon$，角距离至少为 $\pi-2a>2a$，矛盾。故每个细名、每道题都有一致符号，可用该细名的静态代表算出；这不是暗藏每次输入的相位。符号可随题变化，不要求把参考题符号直接照抄。

所有 $|\cos d|$ 在 $[\sqrt{1-\varepsilon},1]$ 内。保留原来的 $p,t$，斜率取相应符号乘区间中点，得到

$$M_J\!\left(\varepsilon+\frac{(1-\sqrt{1-\varepsilon})^2}{4}\right)
\le 2M_C(\varepsilon).$$

反例说明，在不增加超额的前提下，右边的倍数 2 不能直接照用。
