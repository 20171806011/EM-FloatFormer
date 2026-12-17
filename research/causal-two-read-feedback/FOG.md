# 从一个符号到一整个方向：固定双读的分数能少掉多少信息？

这是对恢复源中向量模型的导读。该模型与 [THREE](THREE.md) 的平面双标量模型不同。以下费用为
$E=8192(R-R_*)$，**不是**另外一篇的 $2048(R-R_*)$。符号 $M,K,L$ 既指三个有限名字集，也指它们的大小。

## 1. 概率核与真正的分叉

历史 $w$ 决定单位向量 $T\in\mathbb R^d$ 的一个有限分布，均值 $x$。抽出 $T$ 后两次测量共用它；控制器和完整历史参照都看不到抽样值。另外取独立公平符号 $U,S,H$，以及独立均匀的指标 $I\in\{0,\dots,N-1\}$，其中 $N=1+2d^2$。第一探头取平面单位向量，记其第一分量为 $\alpha$。第二探头为 $b=(c,v)$，$c^2+\|v\|^2=1$，可以依赖第一收据 $z$，但只能经 $K$ 中的一个名字做到这一点。

令 $e_0$ 为特定坐标向量。定义
$$
D(t,v)=\big(\langle t,v\rangle,((t_i v_j-t_jv_i)/2)_{i,j,\pm}\big).
$$
后半部把每个有序坐标对重复两次。因此 $\|D(t,v)\|^2=\|t\|^2\|v\|^2$。收据核如下：
$$
p(z\mid U,H)=\tfrac12[1+z\alpha(8U+32H)/64],\qquad
p(y\mid T,I,S,H,b)=\tfrac12[1+yS(4c\,e_0+6H D(T,v))_I/64].
$$
概率分别落在 $[3/16,13/16]$ 与 $[27/64,37/64]$。两次收据之后才等概率揭题：问 $U$ 还是 $NS e_I$，用相应的平方误差。表内报告放大 64 倍；每次只交付一道题的答案。核、范数和损失入口见 [TwoWedge.lean](TwoWedge.lean)，混合见 [TwoMixtures.lean](TwoMixtures.lean)。

固定 $z$ 后代入实际分支的 $b$，有
$$
p(z,y)=\tfrac14,\qquad 64\,\mathbb E[U\mid z,y]=8z\alpha,\quad
64\,\mathbb E[NS e_I\mid z,y]=y(4c e_0+3z\alpha D(x,v)).
$$
完整历史最优风险为
$$
R_*=(1+N^2)/2-(80+9\|x\|^2)/8192.
$$
令 $\alpha=1$，$\rho=\sqrt{16+9\|x\|^2}$。见到 $z$ 后才取 $b_z=(4,3zx)/\rho$，按 $(8z,y\rho e_0)$ 报告，恰达参照。若对两个 $z$ 固定同一 $b$，最小额外费用恰为 $9\|x\|^2$。只要 $x\ne0$，即使事后保留所有收据，提前固定第二个方向仍严格吃亏。对应入口：`fog_reference`、`fog_static_floor`、`fog_static_reached`。

## 2. 同分不等于可共用同一行

对任意固定探头对，连两道题分别优化的分数也只依赖 $\|x\|$，不依赖方向：
$$
1-64\alpha^2/4096,\qquad
N^2-(16c^2+9\alpha^2\|x\|^2\|v\|^2)/4096.
$$
第一、第二单独实验也不揭露这个取向。这不是说两次实验与真值的**联合律**相同；固定探头下的混合矩 $64\mathbb E[ZY\,NS e_I]=3\alpha D(x,v)$ 正能分辨它们。

对任意反馈行 $A$，可提取只依赖该行的向量 $p(A)$，满足 $E_x(A)\ge9\|x-p(A)\|^2$。反过来，以任意 $p$ 代替第一节最优表中的 $x$，费用恰为 $9\|x-p\|^2$。两个世界共享一行而均无额外损失，当且仅当其均值向量相同。见 `fog_row`、`fog_center`、`fog_common`。在固定行内没有额外的 $K,L$ 紧约束时，两个均值 $x,x'$ 共用一行的最小最大费用就是 $9\|x-x'\|^2/4$：三角不等式给下界，中点构造取等。这一句是对所列定理的书面推论。

**可推翻的检查。** $p=(3/5,4/5)$、$q=(4/5,-3/5)$ 为两个垂直单位向量。各自的最优反馈行费用都是 0，最佳固定探头费用都是 9。把 $p$ 的最优行错用到 $q$，费用为 18；若必须共用一行，最优费用为 $9/2$。另取相同均值的不同混合，检验同一行在两者上给出相同损失。原始潜变量枚举见 [wedge.py](wedge.py) 与 [附加记录](records/extended.json)。有限复算没有代替“对所有方向”的证明。

对单位球上的无混合取向，离线若只允许查询一个标量内积，甚至下一项查询可依赖先前结果，少于 $d$ 个标量查询仍存在一对取向给出相同审核记录，任意共用的行至少在一边付 9。取标准基对应的 $d$ 个混合坐标则足够。见 [TwoIdentification.lean](TwoIdentification.lean) 的 `sphere_query_lower`、`exact_coordinates`。这是对**离线核审核**的信息限制，不是说在线系统可以额外做 $d$ 次物理测量。

## 3. 名字不够时：单行结论不能逐行拼接

一张表必须在所有历史和两种收据上共享。特别是，同一个 $j\in K$ 只有一个第二探头和一个从 $y$ 到末名的映射。第一轮选什么、先前历史是什么，均不能另传给它。令 $Q(w)=16+9\|x(w)\|^2$。在各阶段名字集非空、相应容量均有限时，有以下条件。

| 容量区间 | 最小费用或等价刻画 |
|---|---|
| $L=1$ | $\sup_w(64+Q(w))$ |
| $K=1,\ L\ge2$ | $\sup_w(48+Q(w))$ |
| $K\ge2,\ L=2$ | $\sup_w Q(w)$ |
| $K\ge2,\ L=3$ | 一侧保留分支、另一侧合并的几何条件 `public_three_last`；对偶 `public_three_prices` |
| $K\ge2,\ L\ge4$ | 同一写入器和合法标签接线下，等价球条件 `public_all_balls`；等价对偶 `public_all_prices` |

前三行来自 [TwoSmallBudgets.lean](TwoSmallBudgets.lean)，后两行见 [TwoThreeOutputs.lean](TwoThreeOutputs.lean) 与 [TwoLivePairs.lean](TwoLivePairs.lean)。球条件的每个分支含中心偏差、幅度偏差与末名共享引起的扩散三项；不能扔掉后两项再宣称实现。`fog_budgets` 只在 $E\le1/4$ 时成立，后续的 `public_all_balls` 则在表中容量条件下移除了这一低风险限制。

对于有限字母和有限非空容量，设 $V$ 为全词最优额外风险。`exact_finite_test` 给出
$$
E<V \quad\Longleftrightarrow\quad
\exists n\ \text{在长度不超过 } n+\mathbf1_{\rm online}(M-1)
\text{ 的词上，连 } E+2^{-n}\text{ 也不可行。}
$$
见 [TwoAttainment.lean](TwoAttainment.lean)；$E\ge0$ 时另有 [TwoFinitePrices.lean](TwoFinitePrices.lean) 中的 `audit_refutation`。这不是对任意实数黑箱、任意输入都保证在已知时限内判决的算法；严格低于最优才承诺有某个有限反证窗口。

[下一页](STREAM.md)说明上述取向固定、强度连续变化时，为什么仍会出现难以估计的在线成本。
