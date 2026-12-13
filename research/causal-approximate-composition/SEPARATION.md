# 单次总变差与一次固定续接的记忆分离

以下都是 [ORDERED.md](ORDERED.md) 的模型。记录按 $1,\ldots,n$ 编号，$q_i=1/n,\ c_i=i,\ b=0$。每条正边都须满足旧秩不高于替代秩。记 $A=(p,q)$。第二个实验固定为

$$
B=((1/3,2/3),(2/3,1/3)).
$$

它独立产生一个额外标记，仅供最终联合评分。写者和读者都看不到这次抽样。后缀可用 [REALIZATION.md](REALIZATION.md) 的有限装置给出，点对点算式只需要两行分布。上界与下界都针对最坏标记评分。

## 为什么恰好一个后缀就能测出整条曲线

$\phi_B(0)=1,\ \phi_B(1/2)=1/2,\ \phi_B(2)=0$，这就是全部折点和零。$\phi_B(1)=1/3$。固定后缀的联合增量为

$$
J(p)=\frac{2\phi_A(1/2)+\phi_A(2)}3 .
$$

任意概率对都有 $\phi_A(1/2)\ge1/2,\ \phi_A(2)\ge0$。故 $J(p)\le1/3$ 当且仅当这两个天然下界同时取等，当且仅当 $A\preceq B$，又等价于每个 $p_i/q_i$ 位于 $[1/2,2]$。这里没有放宽目标来让第二次调用另花一份误差。

## 三个名字与 $2k$ 个名字

取 $a=2^k-1,\ n=3a,\ k\ge2$。

**只要求 $\operatorname{TV}(p,q)\le1/3$。** 对 $i<n$，$nL_i=(i-a)_+$。活动区间为 $[i-a,i]$，$a<i<n$，最后还有 $\{n\}$。秩 $a+1,2a+2,n$ 击中全部区间。这三秩各自对应的区间又两两不交，故最小值恰为三。该步对任意整数 $a\ge3$ 都成立。

**要求 $J(p)\le1/3$。** 现在 $nL_i=\max(i/2,2i-n)$，全体前缀都活动。一个秩 $x$ 能击中第 $i$ 个区间恰当

$$
 x\le i,\qquad i\le2x,\qquad 2i\le n+x.
$$

构造左右各 $k$ 个点

$$
\ell_j=2^j-1,\qquad r_j=n+2-2^j,\qquad 1\le j\le k .
$$

左边 $\ell_j\le a$，覆盖的前缀编号恰为 $[\ell_j,2\ell_j]$。因为 $\ell_{j+1}=2\ell_j+1$，它们接起来覆盖 $1$ 到 $2a$。右边 $r_j\ge2a+1$，覆盖 $[r_j,\lfloor(n+r_j)/2\rfloor]$。从 $j=k$ 递减到 $1$，这些区间依次覆盖 $2a+1$ 到 $n$。

下界取前缀编号本身等于这 $2k$ 个点。左边要求的秩区间为 $[\lceil\ell_j/2\rceil,\ell_j]$，两两不交。右边要求 $[2r_j-n,r_j]$，也两两不交，因为 $2r_j-n=r_{j+1}+2$。左右之间有 $\ell_k=a<2r_k-n=a+2$。所以任意随机编码也要至少 $2k$ 个名字。

| $n$ | 单次上限 $1/3$ | 固定续接上限 $1/3$ | 三名字下的最小 $J$，仍限单次 $1/3$ |
|---:|---:|---:|---:|
| 9 | 3 | 4 | $11/27$ |
| 21 | 3 | 6 | $31/63$ |
| 45 | 3 | 8 | $71/135$ |
| 93 | 3 | 10 | $151/279$ |

对应 [CarryFixedBox](CarryFixedBox.lean)、[CarryDyadic](CarryDyadic.lean)、[CarryScalar](CarryScalar.lean)、[CarrySeparate](CarrySeparate.lean) 和 [CarrySuffix](CarrySuffix.lean) 的 `standard_floor`、`teeth_cover`、`teeth_separated`、`three_names`、`memory_separation`、`one_suffix` 和 `post_separation`。

## 只有三个名字时的最优增量

令 $n=3a$，任意整数 $a\ge3$。坚持 $\phi_A(1)\le1/3$。三个名字下有精确解

$$
\min J(p)=\frac59-\frac4{3n}.
$$

**下界。** 记 $U=n(2\phi_A(1/2)-1)\ge0,\ V=n\phi_A(2)\ge0$。只要证明 $U+V\ge2a-4$，将其代入 $J=1/3+(U+V)/(3n)$ 即可。反设 $U+V<2a-4$，令 $i=\lfloor U\rfloor+1,\ j=i+a+1$，有 $1\le i<j<n$。由后段检验得

$$
nP_i\ge(i-U)/2>0,\qquad
nP_j\ge j-a>i,\qquad
nP_{n-1}\ge n-2-V>j .
$$

最后一个严格不等式用 $j\le U+a+2$。另有 $nP_n=n$。由最大输入秩的必要性，四个互不相交的集合 $(0,i],(i,j],(j,n-1],(n-1,n]$ 都需要一个名字的最大输入秩落在其中，矛盾。

**构造。** 取 $d=(a-2)/n$，三项上限设为

$$
\phi(1/2)\le 1/2+d/2,\qquad \phi(1)\le1/3,\qquad \phi(2)\le d .
$$

按前缀下界构造，对 $i<n$ 有
$nL_i=\max(0,(i-a+2)/2,i-a,2i-n-a+2)$。$i\le a-2$ 时为零，$a-1\le i<2a$ 时至多 $a-1$，$2a\le i<n$ 时至多 $2a$。所以 $a-1,2a,n$ 击中全部所需区间。用前述共同读写构造即可。若需手算，依次写出 $2n p^*_i$ 是 $a-2$ 个零、四个一、$2a-4$ 个二、一个四、一个 $2a$。代入 $J$ 得到下界。参见 [CarryLower](CarryLower.lean) 的 `low_price` 和 [CarryUpper](CarryUpper.lean) 的 `three_price`。

于是保持单次指标时，三个名字在小至九条记录的例子上就已无法维持续接要求。随着 $k$ 增长，所需名字数增加到 $2k$，固定长度位数是 $\lceil\log_2(2k)\rceil$。在三个名字下，超过 $1/3$ 的部分趋近 $2/9$。
