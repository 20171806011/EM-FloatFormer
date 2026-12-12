# 什么样的后缀会放大接口误差

设已经选好一套合法读写器，输出的联合标记分布为 $p$，旧标记分布为 $q$，记 $A=(p,q)$。在同一套读写器之后，任务方可以按获准使用的标记选择有限后缀。这里研究 [PROFILES.md](PROFILES.md) 的最坏损失增量包络。双方使用同一选择规则和同一叶评分。写入器和读取器先固定，不能等看完选择结果再变。

对计划 $T$ 写 $V=V_T$。**额外风险**定义为

$$
\Delta_T(A)=\sum_i V(p_i,q_i)-V(1,1).
$$

第一项是联合包络，第二项是仅后缀的包络。若给定系统满足 [MODEL.md](MODEL.md) 的支撑、可见性、共同实施和逐路径预算条件，且 $\Delta_T(A)\le e$，则最坏后悔的转移上界是 $V(1,1)+e$。$e$ 只衡量接口多占了多少余量。两个包络可能各自在不同的任务取到。不能把 $e$ 单独当成每个固定任务的损失差，也不能直接从这里推出任一特定世界的最优值下界。

## 一份有效概率对

每个有限、满足支撑条件的计划都有一对有限分布 $B=(P,Q)$，其中 $P\ll Q$，使

$$
V(u,v)=\sum_j(uP_j-vQ_j)_+,\qquad u\ge0,\ v\ge0.
$$

因此同时对**所有**前接概率对 $A$ 有

$$
\Delta_T(A)=\operatorname{TV}(p\otimes P,q\otimes Q)-\operatorname{TV}(P,Q).
$$

这里的乘积是数值表示。真实计划可以有条件分支。它的资源、所走分支、合法菜单仍要保留在原计划和账本中。一般没有权调用一个能输出 $j$ 的新装置。

**第一步，形成有限条直线。** 叶值是两条直线的最大值。分叉取并集。对调用，在每个结果下各取一条后续直线，按两行概率分别加权求和。所得有限族的上包络恰好是递推。直线写作 $a u-b v$，有 $a,b\in[0,1]$，$a>0$ 推出 $b>0$。零线和 $(a,b)=(1,1)$ 均在族内。这给出存在性，直接展开会很大。

**第二步，恢复两行概率。** 从零线出发，当前下标为 $i$。在斜率 $a_j>a_i$ 中选交点 $(b_j-b_i)/(a_j-a_i)$ 最小的一条，随后只保留比新斜率更大的候选。所有保留线在交点都不高于选中线，故它们的截距绝对值也严格大于新的 $b_j$。交点非减，斜率严格增大。两条相邻有效线之差的正部恰好补上上包络的增量。所求概率格即 $(\Delta a,\Delta b)$。末斜率为 1，末截距绝对值至多 1。余下质量补到一个左边为零的右行格。等交点可以合并。对 $v=0$ 由末斜率直接成立。

**局部计算。** [suffix.py](suffix.py) 的 `compress` 从叶向根走。叶取两行都为 1 的单点。一次调用对当前格和子节点有效格作乘积，按 $Q/P$ 合并。一次分叉对已有的有效线作上包络。这样只需对子节点的有效表示做局部运算。节点的输入格或候选线总数为 $s$ 时，排序和一次扫描耗 $O(s\log(2+s))$ 次有理运算。总格数最坏可随深度指数增长。若只查询少数 $V(u,v)$，可直接用 [profiles.py](profiles.py) 的 `gate`，不必生成全图。两者都假定计划有限无环，票价和剩余额度由合法菜单决定。

[CarryLines.lean](CarryLines.lean) 的 `plan_lines`、[CarryCross.lean](CarryCross.lean) 的 `peel_lines` 及 [CarryCollapse.lean](CarryCollapse.lean) 的 `plan_equivalent`、`one_experiment` 证明了上述表示。曲线的有限分布表示有经典先例，见 [PRIOR.md](PRIOR.md)。

## 三个非负部分

记 $D=\operatorname{TV}(p,q)$，定义

$$
L_s=\sum_i(sq_i-p_i)_+,\quad R_s=\sum_i(sp_i-q_i)_+,\quad
\kappa=\sum_{j:P_j=Q_j}P_j .
$$

$\kappa$ 是 $V(u,1)$ 在 $u=1$ 的右斜率减左斜率。有效格的划分可以变，斜率跳跃不变。记最近的两侧比率为

$$
\lambda=\max\bigl(\{Q_j/P_j:Q_j<P_j\}\cup\{0\}\bigr),\qquad
\rho=\max\bigl(\{P_j/Q_j:P_j<Q_j\}\cup\{0\}\bigr).
$$

二者严格小于 1。若 $\kappa<1$ 且 $P\ll Q$，则 $\lambda>0$。$\rho$ 可为 0，例如 $P$ 只在一个格上有质量，且该格的 $Q$ 小于 1。按 $P_j$ 和 $Q_j$ 的相对大小分组，有恒等式

$$
\boxed{\displaystyle
\Delta_T(A)=
\kappa D+
\sum_{Q_j<P_j} P_j L_{Q_j/P_j}+
\sum_{P_j<Q_j} Q_j R_{P_j/Q_j}.}
$$

对第一类非相等格，减掉后缀原有的 $P_j-Q_j$，再用正部减负部等于原数，剩余正是 $P_j L_{Q_j/P_j}$。另一类直接提取 $Q_j$。相等格给出 $P_jD$。同一比率的权重可以相加。

令 $w$ 为两个最近比率的系数和中较小者。左侧用 $P_j$ 加总，右侧用 $Q_j$ 加总，无该类时取 1。它满足 $0<w\le1$。由单调性和每侧权重和至多 1，

$$
\kappa D+w(L_\lambda+R_\rho)
\ \le\ \Delta_T(A)\
\le\ \min\{D,\ \kappa D+L_\lambda+R_\rho\}.
$$

第一项上界 $D$ 由 $p_iP_j-q_iQ_j=P_j(p_i-q_i)+q_i(P_j-Q_j)$ 及正部次可加直接得到。[CarryPremium.lean](CarryPremium.lean) 的 `premium_split`、[CarryRadii.lean](CarryRadii.lean) 的 `premium_sides`、`premium_upper`、`premium_tv` 和 `zero_premium` 分别证明恒等式、两端估计和零值判据。Lean 中 `premium_sides` 只需一个与 $A$ 无关的正权重。上面的显式取法来自合并同一比率的非负项。

## 充要条件和紧性

* $\kappa>0$ 时，$\Delta_T(A)=0$ 当且仅当 $p=q$。严格递增的费用、无预算松弛、旧行满支撑时，维持这样的输出要为每条记录留不同名字。排序后，路径上只能向费用更高处移动。相同分布迫使所有移动都留在原地。一个被两条记录共用的名字无法做到这一点。
* $\kappa=0$ 时，$\Delta_T(A)=0$ 当且仅当每个 $i$ 都有 $\lambda q_i\le p_i$ 且 $\rho p_i\le q_i$。第二个约束在 $\rho=0$ 时消失。这正是 $V(u,1)$ 包含 1 的线性段允许的变化范围。
* 下界 $\kappa D$ 的系数不能增加。令 $q=(1/2,1/2)$，把低费用记录以概率 $2s$ 重写为高费用记录，高费用记录不动。取 $0\le s\le \min(1-\lambda,1-\rho)/2$。两侧缺口为零，$D=s$，额外风险恰好 $\kappa s$。整张表都通过路径检验。见 [CarryBands.lean](CarryBands.lean) 的 `price_attained` 和 `price_closed`。

## 直接接到记忆问题

因为 $L_\lambda=\phi_A(\lambda)-(1-\lambda)$ 且 $R_\rho=\rho\phi_A(1/\rho)$ 对 $\rho>0$ 成立，下面三项均是 [ORDERED.md](ORDERED.md) 处理的价格约束。

$$
D\le t,\qquad L_\lambda\le d,\qquad R_\rho\le d.
$$

在 $\kappa t+2d\le e$ 时这给出充分条件。反向，对于任一满足 $\Delta_T(A)\le e$ 的策略，都能取 $t=D$ 和 $d=L_\lambda+R_\rho$，有 $\kappa t+w d\le e$。两侧无需真实共享预算，$d$ 只是统一上界。这两条不等式给出 [UNIFORM.md](UNIFORM.md) 的统一常数误差定理。若要求一般有序源的精确值，用 [PATH.md](PATH.md) 的路径算法。如果后缀恰为整数赔率的对称族，还可以用 [INTEGERS.md](INTEGERS.md) 的整数算法。
