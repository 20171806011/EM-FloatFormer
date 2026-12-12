# 整数赔率时，从三列数直接求精确最小宽度

沿用 [UNIFORM.md](UNIFORM.md) 的均匀等级、严格费用、共同读写及无预算松弛。令 $b\ge2$ 为整数，$\tau\in\{0,1\}$。取如下有效后缀，$\tau=0$ 时删掉双零格。

$$
P=(b,\tau,1)/(b+1+\tau),\qquad Q=(1,\tau,b)/(b+1+\tau).
$$

$b=2,\tau=0$ 对应固定标准后缀。$b=3,\tau=1$ 对应 [SWITCH.md](SWITCH.md) 中按记录选择的双色后缀。记 $D=\operatorname{TV}(p,q)$，

$$
L=\sum_i(q_i-bp_i)_+,\qquad R=\sum_i(p_i-bq_i)_+ .
$$

由 [CLASSIFICATION.md](CLASSIFICATION.md) 的分解，额外风险为 $(\tau D+L+R)/(b+1+\tau)$。$\tau$ 只是两个有效实验族的索引。

## 整数判据

给定 $e\ge0$，记 $F=\lfloor n(b+1+\tau)e\rfloor$。**最多使用 $m$ 个名字的充要条件**是存在非负整数 $T,U,V$ 满足 $\tau T+U+V\le F$，且以下三列合并后，最小的 $m$ 项之和至少为 $n$。重数照算。

| 列 | 取值 |
|---|---|
| 低端 | $A,Ab,Ab^2,\ldots$，其中 $A=1+U$ |
| 中段 | $g,g,g,\ldots$，其中 $g=1+T$ |
| 高端 | $C,Cb,Cb^2,\ldots$，其中 $C=b+V$ |

这里 $C$ 表示整数起始项，与一般后缀定理里的误差常数相互独立。

### 先把任意实数策略转换成整数限制

给出一张表时，取 $T=\lfloor nD\rfloor,\ U=\lfloor nL\rfloor,\ V=\lfloor nR\rfloor$。这必然满足整数总预算。设价格上限为 $D\le x,\ L\le y,\ R\le z$。等价于对 $\phi$ 在 $1,1/b,b$ 三点分别给出 $x,1-1/b+y/b,z$ 三个上界。若前一阈值为 $h$，在 $i<n$ 处继续使用该阈值的条件为

$$
i\le h+nx,\qquad i\le bh+ny,\qquad n-h\le b(n-i)+nz.
$$

所有与预算相比较的等级差均为整数，因此分别把 $nx,ny,nz$ 向下取整，条件完全不变。这是对最低累计概率的约束取整。无需把实际读写概率离散化。若直接给定整数 $T,U,V$，反向取上限 $T/n,U/n,V/n$ 即可。按 [ORDERED.md](ORDERED.md) 的构造，贪心的第一处失败序列就是最小名字的阈值表。

$$
h_0=0,\qquad
h_{j+1}=\min\left\{n,\ bh_j+A,\ h_j+g,\
\left\lfloor\frac{(b-1)n+h_j+C}{b}\right\rfloor\right\}.
$$

达到 $n$ 即停止。特别注意高端的 $C=b+V$，由判定 $h_{j+1}-1$ 时的 $b$ 倍差得到。参见 [CarryIntegers.lean](CarryIntegers.lean) 的 `price_rank`、`price_width` 和 [CarryExactCost.lean](CarryExactCost.lean) 的 `integer_budget`。后者允许总变差取任意非负实权重。`integer_standard` 和 `integer_switch` 给出两种实际风险的归约。

### 再证明三列最小项和

令 $f_i=1+b+\dots+b^{i-1}$，$f_0=0$。记 $J_A(x)=bx+A$，则 $J_A^i(x)=b^ix+A f_i$。从已达等级 $x$ 开始，定义条件

$$
\mathcal F(x,m)\quad\Longleftrightarrow\quad
n\le J_A^i(x)+p g+C f_j
\quad\text{对所有 }i+p+j=m,\ i,p,j\ge0.
$$

**必要性。** 若用 $m$ 步可到 $n$，前 $i$ 步的终点不超过 $J_A^i(x)$。中间 $p$ 步至多走 $pg$。从终点反向看，若 $y$ 在 $h$ 的下一步，则 $n-h\le b(n-y)+C$，所以末 $j$ 步至多走 $Cf_j$。提前到达时可以用零增量补足，或利用 $\mathcal F$ 对步数的单调性。

**充分性。** 若 $\mathcal F(x,m+1)$ 成立，下一步为 $y<n$，则 $\mathcal F(y,m)$ 成立。分三种原因。

1. 若 $y=bx+A$，直接用 $i+1,p,j$ 的不等式。
2. 若 $y=x+g$，使用 $i,p+1,j$ 及 $J_A^i(y)-J_A^i(x)\ge g$。
3. 若高端截断，则 $n-x>b(n-y-1)+C$。假设 $J_A^i(y)+pg+Cf_j<n$。令 $Z=J_A^i(x)-x+pg\ge0$。由 $J_A^i(y)-y\ge J_A^i(x)-x$ 和整性，$n-y-1\ge Z+Cf_j$。于是 $n-x>bZ+Cf_{j+1}\ge Z+Cf_{j+1}$，与原来的 $i,p,j+1$ 条件矛盾。

若 $m$ 次后仍未到达，得到 $\mathcal F(y,0)$，即 $n\le y<n$，不可能。证明见 [CarryStretch.lean](CarryStretch.lean) 的 `after_first`、[CarryInteger.lean](CarryInteger.lean) 的 `reaches_width`。

在 $x=0$，右侧的所有分割值就是三列各取一个前缀、总共取 $m$ 项的和。每一列非减，最小和即全体最小的 $m$ 项之和。还有一个短下界证书。若 $Ab^{i-1}\le t\le Ab^i$ 且 $Cb^{j-1}\le t\le Cb^j$，$t\le g$，下标为零时省略左侧不等式，则所有分割值都至少为

$$
A f_i+C f_j+(m-i-j)t .
$$

这是因为两列的前缀和分别在 $i,j$ 处都支持斜率 $t$，中段的每一项也不低于 $t$。合并时取已选项中最后的价格，或取最小未选项，可以令证书取等。见 [CarryTangent.lean](CarryTangent.lean) 的 `tangent`、`reach_price`、`merge_terms`、`sorted_capacity`。

## 怎样分配总预算

固定侧边总量 $S=U+V$，则 $A+C=b+1+S$。可以取

$$
A=\min\{1+S,\lfloor(b+1+S)/2\rfloor\},\qquad C=b+1+S-A.
$$

证明如下。对固定中段项数 $p$ 和无序的一对侧边项数 $i,j$，较小的分割值总是将较大的 $f$ 配给较小的起始项。因此，保持总量不变，把两端中较小者提高，最小值不会减小。受 $A\ge1,C\ge b$ 约束，上式使较小者最大。

当 $\tau=0$，取 $S=F$，中段取 $g=n$，凡涉及中段的分割自动足够。当 $\tau=1$，取 $g=F-S+1$，再选 $0\le S\le F$。不浪费预算总可以达到同样或更大的覆盖数。见 [CarryBalance.lean](CarryBalance.lean) 的 `left_free`、`charge_all`。

**固定宽度时的双重二分。** 先限定 $S$ 的奇偶性。此时 $A$ 是两条仿射函数的逐点最小值。记 $f_i\ge f_j$，相应较小分割值为

$$
(f_i-f_j)A + f_j(b+1+S)+p(F-S+1).
$$

这是关于 $S$ 的凹函数。对所有无序分割再取最小，仍是凹函数。所以每组内只需比较相邻两项做二分，再取两组较大者。见 [CarrySavings.lean](CarrySavings.lean) 的 `integer_concavity`。分组很重要。$b=2,F=6,m=1$ 时，按 $S=0,\ldots,6$ 的覆盖数为 $1,2,2,3,3,2,1$。不分组就在首次平台上转向左边，可能错过 3。

最后对 $m\in[1,n]$ 二分，因覆盖数随 $m$ 非减。每次求分割，只需从两条几何列中依次取小于 $g$ 的最小项，达到 $m$ 项或两端都不再小于 $g$ 后，剩下的项全由 $g$ 支付。[integers.py](integers.py) 的 `solve` 因此对 $\tau=1$ 使用

$$
O\bigl(\log(2+n)\log(2+F)(1+\log_b(2+F))\bigr)
$$

次整数运算，$\tau=0$ 时只需 $O(\log(2+n)(1+\log_b(2+n)))$ 次。这里不把大整数运算视为恒定的位复杂度。$b$ 很大时需另计其位数。`compile_runs` 把连续满步合并，输出阈值的分段形式。`realize` 会物化实际表，适合较小规模。上述算法的正确性使用已证明的整数判据、均分、相邻中点凹性和单调性。Python 循环与运行时间分析属于书面证明和复测范围。

## 一个可逐式检查的大规模结果

取 $n=10^{16}$，$e=10^{-6}$。下列最优宽度从允许任意实数概率的共同随机实现开始。两条结论都由 [CarryExample.lean](CarryExample.lean) 中的 `large_memory` 直接证明，无需创建长度为 $n$ 的数组。

| 后缀 | $F$ | 最少名字数 | $g$ | $A$ | $C$ |
|---|---:|---:|---:|---:|---:|
| 固定标准二元 | 30000000000 | 37 | 10000000000000000 | 15000000001 | 15000000002 |
| 双色按公开记录切换 | 50000000000 | 200024 | 49999435509 | 282248 | 282248 |

**固定。** 36 个名字时，两端各取 18 项，任意分配的覆盖数至多为 $262143(F+3)=7864290000786429<n$。37 个名字时取表中分配，令 $i=19,j=18,t=3932160000262144$。两侧斜率检验都成立，覆盖下界 $11796450001048573$ 已经足够。

**切换。** $m=200023$ 时令 $H=F+5$，有 $A+C\le H-g$。两端各取 11 项或各取 12 项，得到两条上界

$$
88573(H-g)+200001g,\qquad 265720(H-g)+199999g .
$$

斜率一正一负。其逐点最小值在交点处也只有

$$
\frac{1771487714827148771465}{177149}
=10^{16}-\frac{2285172851228535}{177149}<10^{16}.
$$

$m=200024$ 时按表分配，取 $i=j=12,t=g$。斜率检验成立，覆盖下界为 $10000037099677120$。构造共有 25 段，中间连续 200000 步走满 $g$。在 [records/suffix.json](records/suffix.json) 的 `enormous` 中，每段 $[h,s,c]$ 表示 $h+s,h+2s,\ldots,h+cs$。核验只需检查每段的两端和整数等式。这里规模指概率模型的等级数，未实际申请同等规模的内存。
