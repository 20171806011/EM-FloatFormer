# 固定有限后缀需要多少记忆

这里的记忆单位是接口能保留的不同名字数。固定长存储需要的位数为其以 2 为底的对数向上取整。费用是每条路径都要满足的约束。目标是 [CLASSIFICATION.md](CLASSIFICATION.md) 的额外风险上限 $e\ge0$。

旧记录 $1,\ldots,n$ 等概率，写入时可读。真实费用严格递增，读写不另收费。后续可以按提交的记录索取任意非负费用，只要旧系统守住给定上限，新系统也必须守住同一上限。由 [CarryOrdered.lean](CarryOrdered.lean) 的 `spend_test`，这等价于每条正概率写入和读出路径只允许输出不低于输入等级的记录。取费用等于等级足以代表所有严格递增的费用。读写器都可随机化，必须共同服务同一计划允许的所有标记选择和叶评分。后缀可以按提交的记录选择分支，起点处可选的计划族相同。

记 $M_T(n,e)$ 为满足上述要求的最少名字数。它是转移证书所需的宽度。任务和评分受更多限制时，这个数仍给出可实施上界。下界针对完整的标记检验类。

## 一个不随记录数增长的加法误差

从后缀有效概率对读取 $\kappa,\lambda,\rho,w$，见 [CLASSIFICATION.md](CLASSIFICATION.md)。定义

$$
G=
\begin{cases}
n & \kappa=0,\\
\min\{n,1+\lfloor ne/\kappa\rfloor\} & \kappa>0,
\end{cases}
\qquad
Y=1+ne-\kappa(G-1)+\kappa G^2/n .
$$

对 $0\le u<1$ 和 $X,Y>0$，令 $K_u(X,Y)$ 是首个满足 $u^j X\le Y$ 的非负整数 $j$，包括 $0^0=1$ 的约定。定义

$$
H=n/G+K_\lambda(G,Y)+K_\rho(G,Y).
$$

取任意非负整数 $s_u$ 满足 $12u^{s_u}\le w(1-u)^2$，令 $C=s_\lambda+s_\rho$。$C$ 只取决于固定后缀。存在显式给出的确定性写入器和随机读取器，使用 $k$ 个名字，对所有 $n\ge1$ 和 $e\ge0$ 同时有

$$
\boxed{H-C-5\ \le\ M_T(n,e)\ \le\ k\ \le\ H+C+3.}
$$

换言之，构造和真最优之间最多差 $2C+8$ 个名字。常数没有优化。若某比率很接近 1 或相关格质量极小，常数会很大。固定一个后缀后，记录规模和误差水平都不影响该常数。随 $n$ 改变后缀时应保留显式常数。

直接对应 [CarryUniform.lean](CarryUniform.lean) 的 `finite_plan_memory`。它同时给出一套满足 `Protected` 的实际读写器，以及对所有随机写入与读取器成立的反向界。Lean 用存在的 $w$ 构造 $C$，并由 [CarryPrediction.lean](CarryPrediction.lean) 的 `lower_prediction` 和 `upper_prediction` 对任何满足 `Weight` 的指定 $w$ 证明同样的式子。

## 从三个约束到第一处失败

先求满足 $D\le t,\ L_\lambda\le d,\ R_\rho\le d$ 所需的宽度。在 $i<n$ 处，能同时达到的最低输出累计概率为

$$
\max\{0,\ i/n-t,\ \lambda i/n-d,\ 1-(1-i/n+d)/\rho\}.
$$

若 $\rho=0$ 省去末项，第 $n$ 处强制为 1。证明见 [ORDERED.md](ORDERED.md)。最后一次保留等级 $h$ 后，沿用旧名字直至第一次失败。设 $a_0=0$，$a_j=h$，则

$$
a_{j+1}=\min\left\{n,\ 1+\lfloor h+nt\rfloor,\
  1+\lfloor (h+nd)/\lambda\rfloor,\
  1+\lfloor n-\rho(n-h)+nd\rfloor\right\}.
$$

若 $\lambda=0$ 省去第三项。每项都严格大于 $h$，直到到达 $n$。当上界正好取整时，等号尚可覆盖该等级，故要加一。终点 $n$ 不能遗漏。

选出的等级同时给出区间击中集和两两不交的强制区间。对前者，处于两个相邻阈值之间的活跃等级，前一阈值可覆盖它。若前一个是 0，经过的等级都不活跃。对后者，新选等级的区间只能使用比前一个阈值更大的点，并且不能超过自身。故步数恰为三个约束的最小宽度。写入时取不小于输入的首个阈值。用累计下界的相邻差作输出行，按顺序分配概率质量，再按名字合并、归一化，得到随机读取表。

[CarryWalk.lean](CarryWalk.lean) 的 `walk_exists` 用首个失败处证明存在性。[CarryCuts.lean](CarryCuts.lean) 的 `wait_rank`、`walk_width` 用等价的不取整写法给出精确充要条件。只有总变差限制时，步长是 $1+\lfloor nt\rfloor$，末步可截断，最少名字数为 $\lceil n/(1+\lfloor nt\rfloor)\rceil$，见 [CarryGap.lean](CarryGap.lean) 的 `tv_width`。

## 上界构造

选择

$$
g=G-\left\lfloor\frac{G^2}{2n}\right\rfloor,\qquad
t=\frac{g-1}{n},\qquad
d=\frac{e-\kappa t}{2}.
$$

在这些参数下运行上面的递推得到 $k$。两条非负预算之和满足 $\kappa t+2d=e$，所以必然足够。写 $D_0=nd$。因为 $G\le n$，$G/2\le g\le G$，并有

$$
n/g\le n/G+1,\qquad Y\le6(1+D_0).
$$

第一式把差写成 $n(G-g)/(gG)$ 即得。对第二式令 $R=ne-\kappa(G-1)\ge0$。利用 $G^2/n<2(G-g+1)$、$\kappa\le1$ 以及 $2D_0=R+\kappa(G-g)$ 即得。见 [CarrySplit.lean](CarrySplit.lean)。

**逐步计数。** 若 $i,j$ 满足

$$
2\lambda^i g\le(1-\lambda)(1+D_0),\qquad
\rho^j g\le(1-\rho)(1+D_0),
$$

则 $k\le n/g+i+j+2$。首步后 $h\ge1$。用 $x=h,\ y=n-h$，维护两条不等式

$$
\lambda^i g\le(1-\lambda)(x+D_0),\qquad
\min\{(1-\rho)y,g\}\rho^j\le(1-\rho)(1+D_0).
$$

两条初值都成立。每个非末步写 $x',y'$ 为新值，步长至多 $g$。

1. 走满 $g$ 时，$y/g$ 减一。两项不变量因单调性仍成立。
2. 若因左端提前停止，$\lambda x'>x+D_0$。若 $i=0$，由 $x'\le x+g$ 得 $(1-\lambda)(x+D_0)<g$，与不变量冲突。故 $i>0$。把它减一，左不变量由 $\lambda x'>x+D_0$ 推得。$\lambda=0$ 时本分支不会出现。
3. 若因右端提前停止，$y'+D_0<\rho y$。此时 $(1-\rho)y<g$，右不变量中取到第一项。若 $j=0$ 则 $y\le1+D_0$，推出 $y'<1$，与非末步冲突。把 $j$ 减一并利用 $y'\le \rho y$，新右不变量成立。

因此每个非末步都让 $y/g+i+j$ 至少减一。首尾各多算一步即可。见 [CarrySteps.lean](CarrySteps.lean) 和 [CarryPace.lean](CarryPace.lean) 的 `pace_upper`。最后取 $i=K_\lambda(G,Y)+s_\lambda,\ j=K_\rho(G,Y)+s_\rho$。由 $w\le1$，$12u^{s_u}\le1-u$。结合 $g\le G$ 和 $Y\le6(1+D_0)$ 得到两条初始约束，代入即为 $k\le H+C+3$。

## 下界适用于任意随机读写器

取任一使用 $m$ 个名字的可行表，令 $t=D,\ d=L_\lambda+R_\rho$。有 $\kappa t+w d\le e$。在这些预算下取最短递推，长度记为 $k'\le m$。下文只分析这个递推。定义实数

$$
g=\min(G,1+nt),\qquad z=n/g-n/G,\qquad D_0=nd .
$$

现在的 $g$ 只用来界定步长。每步至多为 $1+nt$。若 $G<n$，则 $\kappa>0$ 且 $ne<\kappa G$，故每个**整数**步长都不超过 $G$。若 $G=n$ 则显然。于是每步至多为 $g$，且 $z\ge0$。

**第一步，比较可用余量。** 有

$$
w(1+D_0)\le1+ne-\kappa(g-1),\qquad
G w(1+D_0)\le gY(1+z).
$$

第一式用 $w\le1$ 和 $g-1\le nt$。记 $L=1+ne-\kappa(G-1)$，第二式由

$$
gY(1+z)-G(1+ne-\kappa(g-1))
=L\,[g(1+z)-G]+\kappa gG^2/n\ge0
$$

得到，因 $g(1+z)-G=(G-g)(n-G)/G$。这一步保留了取整形成的余量。见 [CarryLattice.lean](CarryLattice.lean)。

**第二步，两端的必需步数与中间距离相加。** 令 $i$ 为从零起首次达到 $a_i\ge g/2$ 的步数。令 $j$ 为从末端反向首次达到 $n-a_{k'-j}\ge g/2$ 的步数。这两个数都至少为 1。前一对端点 $a_{i-1}$ 和 $a_{k'-j+1}$ 之间的距离大于 $n-g$，所以

$$
n/g+i+j\le k'+3 .
$$

由每一步之前的最后一个尚可经过的等级，

$$
\lambda a_{h+1}\le a_h+D_0+1,\qquad
\rho(n-a_h)\le n-a_{h+1}+D_0+1 .
$$

前式从左向右、后式从右向左累积，得到

$$
\lambda^i(1-\lambda)a_i\le(1-\lambda^i)(1+D_0),\qquad
\rho^j(1-\rho)(n-a_{k'-j})\le(1-\rho^j)(1+D_0).
$$

因此两侧统一满足 $u^h(1-u)g/2\le1+D_0$，其中 $(u,h)$ 取 $(\lambda,i)$ 或 $(\rho,j)$。见 [CarryGrowth.lean](CarryGrowth.lean) 和 [CarryMiddle.lean](CarryMiddle.lean) 的 `middle_count`。

**第三步，支付因缩小间隔而获得的好处。** 令 $m_0=\lceil z/2\rceil$。上一式和第一步合成

$$
u^h G w(1-u)\le2(1+z)Y.
$$

直接归纳 $u^m(1+(1-u)m)\le1$。相邻两项之差为 $u^m(m+1)(1-u)^2$，方向为前项减后项。故 $u^{m_0}(1-u)(1+z)\le2$。再用偏移量条件 $12u^{s_u}\le w(1-u)^2$，得到

$$
2(1+z)u^{m_0+s_u}\le w(1-u),\qquad K_u(G,Y)\le h+m_0+s_u.
$$

两端相加并代入第二步，由 $2m_0\le z+2$ 得

$$
H\le n/G+i+j+z+2+C\le k'+C+5\le m+C+5.
$$

见 [CarryShift.lean](CarryShift.lean) 的 `pay_endpoint` 和 [CarryMiddle.lean](CarryMiddle.lean) 的 `lattice_count`。证毕。

## 如何读出增长率

以下推论是对上面有限不等式的纸面化简。对固定 $0<u<1$，$K_u(G,Y)$ 是 $\max(0,\log(G/Y)/\log(1/u))$ 的上取整。$u=0$ 的贡献至多 1。令

$$
B_T=\sum_{\substack{u\text{ 取两侧比率}\\0<u<1}}\frac1{\log(1/u)} ,
$$

两侧比率相等时计两次。对数均取自然底。

* **无等概率质量。** 若 $\kappa=0$，$G=n,\ Y=1+ne$。对 $0\le e\le1$，

$$
M_T(n,e)=B_T\log\bigl(\min(n,1/e)\bigr)+O_T(1).
$$

约定 $1/0=+\infty$。因为 $n/(1+ne)$ 位于 $\min(n,1/e)$ 的一半与全值之间。此时 $\lambda>0$，所以总有一个正的对数项。

* **有等概率质量。** 若 $\kappa>0$，对所有 $e\ge0$，

$$
\boxed{M_T(n,e)=\frac nG+B_T\log\min\{G,n/G\}+O_T(1).}
$$

若 $G<n$，有 $0\le ne-\kappa(G-1)<\kappa$，所以 $Y$ 在固定倍数内等于 $1+G^2/n$，而 $G/(1+G^2/n)$ 在 $\min(G,n/G)$ 的一半与全值之间。若 $G=n$，$Y\ge\kappa n$，所有修正项都有固定上界。等号中 $n/G$ 可以换成其上取整。$e=0$ 时恰需 $n$ 个名字。若 $e\to0,\ ne\to\infty$，有 $eM_T(n,e)\to\kappa$。若 $\kappa=1$，只剩总变差限制，精确值是 $\lceil n/G\rceil$。

当 $G$ 接近 $\sqrt n$ 且 $0<\kappa<1$，修正项约为 $(B_T/2)\log n$，不会被常数吸收。只看总变差的必要条件在这个区域会漏掉无界多的名字。

## 计算代价

[suffix.py](suffix.py) 的 `predict` 计算 $H$、偏移、显式分配和阈值。`blocks` 将连续走满 $g$ 的步合并成一段。对起点 $h$，走满步的必要充分条件为 $h+g\le n$，$\lambda(h+g-1)\le h+D_0$ 且 $(1-\rho)(n-h)\ge g-1-D_0$。左端条件随 $h$ 增大只会放松，右端给出最后一个起点。因此至多一段连续满步，其余由两端的幂次和一个末步界定。`shrink` 用倍增和二分查找精确幂次。有理数幂的分子、分母位数可随指数线性增长。`install` 会展开写入和读出概率表，显式输出可占 $O(nk)$ 空间。极大 $n$ 只输出分段表示，不声称物化全部概率表。

另有 `bracket` 使用较简单的宽度界。必要条件给出总变差和两端限制的各自下界。上界可单用总变差，或合并两套阈值。两套都要包含最高等级，所以合并后至多用两套名字数之和减一。由 [PATH.md](PATH.md) 同一套阈值可选同时最优的读者。见 [CarryMerge.lean](CarryMerge.lean) 和 [CarryPrice.lean](CarryPrice.lean)。这个较简单的方法用于独立检查，不参与 $H$ 的证明。
