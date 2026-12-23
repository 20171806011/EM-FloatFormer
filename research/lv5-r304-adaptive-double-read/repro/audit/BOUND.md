# 任意交叠下界的独立证书

所有对数在本节均为自然对数。$H$ 用纳特计。只用 Python 标准库，运行 `python3 -B check_bound.py`。参数搜索不参与证明。

## 1. 不对称的变分问题

令 $U$ 有 $n$ 位，$V$ 有 $m$ 位。$F_i(V)$ 为深度至多 2 的树，$G(U)$ 暂时完全不受限。给定它们及任意联合分布，取 $A,B>0$，$\rho=1-A-B>0$，$\lambda,p,r>0$。这里 $p,r$ 是线性代价，和配分函数里的底数含义不同。记

$$
J=(1-A)\ln(1+e^{-p/(1-A)})+(1-B)\ln(1+e^{-r/(1-B)}),
$$

$$
C=\lambda|U\oplus F(V)|+p|V|+r|V\oplus G(U)|+mJ,\qquad
L=\mathbb EC-H(U,V)+\rho H(U)-\rho H(V).
$$

定义 $c$ 为第 3 节逐类检验的八个局部下界的最小值。我们证明 $L\ge n c$，无论 $m$ 及共享地址的入度如何。

给定 $n$ 和任一有限上限 $m_0$，在 $0\le m\le m_0$、全部上述读法和分布上取 $L$ 的全局最小值。有限多紧集保证存在。固定相应的 $m,F,G,\pi$。下文只需研究一个最小点，且只在 $\pi$ 的支撑上作变分。对所有正质量的 $(u,v)$，改变两个原子的质量可知

$$
 C(u,v)+\ln\pi(u,v)-\rho\ln\pi_U(u)+\rho\ln\pi_V(v)=L.
\tag{1}
$$

导数的常数项相消，再对 $\pi$ 取平均即得右端的值。

## 2. 逐个输入赋值的幂不等式

任取 $V$ 的非空坐标集 $S$ 和赋值 $y$，记 $s_u=\Pr_\pi(V_S=y\mid U=u)$，$s=\Pr_\pi(V_S=y)$，$Z=V_{S^c}$。结论为

$$
\mathbb E_{\pi_U}\left[
 e^{p|y|+r|y\oplus G_S(U)|+J|S|}\,s_U^{1+\rho}
\right]\le1. \tag{2}
$$

当 $s=0$ 结论直接成立。否则写 $\mu=\pi_{U,Z\mid V_S=y}$，并令
$D_y(u)=p|y|+r|y\oplus G_S(u)|+J|S|$。
固定 $V_S=y$ 后删除这些位及对应的反向输出，$F$ 代入常数后仍合法。用任意只按 $u$ 对 $\mu$ 重加权得到的分布 $\nu$，新问题的值为 $L'$。由于最小化允许减少 $m$，有 $L'\ge L$。将 (1) 代入定义直接得

$$
 L'-L=D(\nu\Vert\mu)-\rho D(\nu_U\Vert\mu_U)+\rho D(\nu_Z\Vert\mu_Z)
 -\mathbb E_\nu[D_y(U)+\ln s+\rho\ln s_U].
$$

这里用到 $\mu_U(u)=\pi_U(u)s_u/s$ 和 $\mu_Z(z)=\pi_V(y,z)/s$。重加权保留 $Z\mid U$，所以 $D(\nu_Z\Vert\mu_Z)\le D(\nu_U\Vert\mu_U)=D(\nu\Vert\mu)$。令 $\nu$ 正比于 $\mu$ 乘 $\exp(D_y(U))s\,s_U^\rho$，上式右端至多是该归一化因子的负对数，故归一化因子至多为 1。这正是 (2)。对数无需在零质量原子上计算。

**关键量词** (2) 对同一最小点上每个 $S,y$ 同时成立。后面把这些不等式用于很多个输出，每次都是独立使用一条上界，没有给每条树分摊一个可能重复计算的全局散度。

## 3. 标量根的有限证书

展开熵得到

$$
L=\mathbb E C-AH(U)-BH(U\mid V)-(1-A)H(V)-(1-B)H(V\mid U).
$$

其中所有只涉及 $V$ 的代价和最后两项之和非负。两部分分别是相对于以零和 $G(U)$ 为中心、翻转赔率为 $e^{-p/(1-A)}$ 和 $e^{-r/(1-B)}$ 的乘积分布的加权 KL。用熵次可加性后，只须逐个根 $X=U_i$ 控制

$$
K_i=\lambda\Pr[X\ne f(Y)]-AH(X)-BH(X\mid Y),\qquad
Y=V_N,\quad f=F_i,\quad |N|=k\le3 .
$$

$H(X\mid V)\le H(X\mid Y)$ 保证方向正确。常数函数直接给出 $K_i\ge-(A+B)\ln(1+e^{-\lambda/(A+B)})$。下文取 $k\ge1$。记 $y$ 为 $Y$ 的二进制取值，最低位为第一个地址。任选逐行二元分布 $T_y$，令

$$
 v_{xy}=\lambda[x\ne f(y)]+B\ln T_y(x),\qquad
 K_i\ge -AH(X)+\mathbb E v_{XY}.
$$

对每个非空 $S\subseteq N$ 及赋值 $w$ 选 $h_{Sw}\ge0$，当 $S=N$ 时取正。给定整个 $U=u$，令 $x=u_i,\ g=G_N(u),\ z_y=\Pr(Y=y\mid u)$，以及
$z_{Sw}=\sum_{y:y_S=w}z_y$，
$M_{Sw}=h_{Sw}\exp(p|w|+r|w\oplus g_S|+J|S|)$。
由 (2) 有

$$
K_i\ge -AH(X)-\sum_{S,w}h_{Sw}+
 \mathbb E_U\left[\sum_y z_y v_{xy}+\sum_{S,w}M_{Sw}z_{Sw}^{1+\rho}\right]. \tag{3}
$$

给出括号内对每个 $x,g$ 的统一下界。对真子集，取任意 $a_{xgSw}\ge0$，用
$z^{1+\rho}\ge(1+\rho)a^\rho z-\rho a^{1+\rho}$。
令
$b_y=v_{xy}+(1+\rho)\sum_{\varnothing\ne S\subsetneq N}M_{S,y_S}a_{xgS,y_S}^\rho$。
再用 $\sum z_y=1$，引入任意实数 $\eta_{xg}$。对每个 $z_y\ge0$ 单独取下确界，得到括号内的下界

$$
L_{xg}=\eta_{xg}-\rho\!\!\sum_{\varnothing\ne S\subsetneq N,w} M_{Sw}a_{xgSw}^{1+\rho}
-\frac{\rho}{1+\rho}\sum_y d_y
 \left(\frac{d_y}{(1+\rho)M_{Ny}}\right)^{1/\rho},
\quad d_y=(\eta_{xg}-b_y)_+ .
$$

最后把 $g$ 任意放宽，按二元熵的变分公式得到

$$
K_i\ge c_f=-A\ln\sum_{x=0}^1\exp\left(-\frac{\min_g L_{xg}}{A}\right)
-\sum_{S,w}h_{Sw}. \tag{4}
$$

地址可置换，输出可整体取反并交换 $x$ 的两个取值。脚本直接验证八个代表的变换覆盖全部 62 个三输入深度二函数。验证器枚举所有 $x,g$，与 $g$ 是怎样从外部坐标算出来的无关。故 $L\ge \sum_i K_i\ge n\min_f c_f$。上限 $m_0$ 任意，可用于所有有限尺寸。

## 4. 变回合法双向档案

两侧等长，固定档案和独立种子，重置无读取预测中心。交换两侧再用一次上述结论，这一步需要两个方向各自合法。相加时 $\rho$ 项相消。平均后用 $H(U,V\mid W)\ge n\ln2$，得到

$$
p D_0+(\lambda+r)D_2\ge\ln2+c-J,\qquad
\Gamma_2\ge\frac{\ln2+c-J-pd}{p+\lambda+r}.
$$

其中 $d=h_2^{-1}(1/2)$。`sub.json` 给出的核验结果为

$$
 c\in[-0.018398936648236,-0.018398936648235],\quad
 \frac{\ln2+c-J-pd}{p+\lambda+r}\in[0.063125653661796,0.063125653661804].
$$

这个区间包住一个下界表达式，不能当作 $\Gamma_2$ 的双侧区间。下界对每个块长都成立。

## 5. 参数格式与取整审计

`sub.json` 中全局数组顺序为 $A,B,0,\lambda,p,r$ 和一个忽略的搜索目标。每个非恒定类置 $D=2^k$，证书向量依次为 $D$ 个 $s_y=B\log(T_y(1)/T_y(0))$，$D$ 个 $h_{Ny}$，$2D$ 个 $\eta_{xg}$（$x$ 为外层），两个忽略的优化辅助量，以及真子集的 $h_{Sw}$。子集按掩码递增排列，赋值用嵌在原位置的位掩码。数组 rr 为每个 $x,g$ 及真子集赋值的切点 $a$。所有小数按精确有理数读取。即使搜索器未收敛，这份证书也只依赖代入 (4) 的算术和上面的推导。

`iv.py` 采用 $10^{42}$ 定点网格及任意长度整数向外取整。对数二进制缩放到 $[1,2]$，用 $2\operatorname{atanh}z$ 的级数至 $z^{119}$，$z\le1/3$。指数缩小至 $[0,1/2]$ 用 44 次多项式再平方，负号时取倒数。余项均有整数断言。非整数次幂由对数和指数计算，零端点独立处理。
