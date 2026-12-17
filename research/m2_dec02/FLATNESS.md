# 任意动作分布在多数尺度上的局部常密度近似

设取中心的分布为概率测度 $\mu$，要检查的分布为有限正测度 $\omega$，都支撑在 $[0,1]$，允许有原子。给定常数 $B_\mu,B_\omega>0$、误差 $u>0$ 和整数 $k\ge1$。取任一嵌套的平移二进网格，层 $j\ge0$ 的区间长 $2^{-j}$，一律左闭右开。记 $d_\xi(Q)=\xi(Q)/|Q|$，$P\prec_k Q$ 表示 $Q$ 在下面第 $k$ 层的所有后代。定义

$$
V_k(Q;\omega)=\frac1{|Q|}\sum_{P\prec_k Q}|P|
   (d_\omega(P)-d_\omega(Q))^2 .
$$

称 $Q$ 在本估计中为坏区间，当且仅当 $d_\mu(Q)\le B_\mu$、$d_\omega(Q)\le B_\omega$ 同时成立，且 $V_k(Q;\omega)>u^2$。高密度区间在应用中另用碰撞不等式排除。对 $\alpha\sim\mu$，令 $Q_j(\alpha)$ 为该层包含中心的唯一区间。对任意整数 $J\ge1$ 均有

$$
\mathbb E_{\alpha\sim\mu}\#\{0\le j<J:Q_j(\alpha)\text{ 坏}\}
\le \frac{2 k\,2^k B_\omega B_\mu}{u^2}\,\omega(\mathbb R).
\tag{F1}
$$

常数与 $J$、原子数、原子位置和两测度的相互绝对连续性无关。在配对应用中可以先固定源状态及消息，再让均匀查询诱导 $\alpha\sim\mu_m$，取 $\omega=\mu_m$ 或归一化风险测度 $\omega=\nu_x$。后一种对源求平均后只需控制 $\mathbb E\|\nu_x\|$。

## 有限尺度能量

取 $L=2^k B_\omega$，使用凸函数

$$
\Phi_L(t)=\begin{cases}t^2,&t\le L,\\ 2Lt-L^2,&t>L.\end{cases}
$$

对 $t\ge0$ 有 $0\le\Phi_L(t)\le2Lt$。令 $E_j=\sum_{Q\text{ 在层 }j}|Q|\Phi_L(d_\omega(Q))$。有限支撑范围保证每层只有有限个正质量区间，且 $E_j\le2L\|\omega\|$。由加权均值恒等式 $\sum_{P\prec_k Q}|P|d_\omega(P)=|Q|d_\omega(Q)$ 及凸性，每个区间对 $E_{j+k}-E_j$ 的贡献非负。若 $d_\omega(Q)\le B_\omega$，则其每个后代均有 $d_\omega(P)\le 2^k d_\omega(Q)\le L$，这个贡献恰等于 $|Q| V_k(Q;\omega)$。因此每个坏区间满足

$$
 u^2\mu(Q)\le B_\mu |Q| V_k(Q;\omega).
$$

把它们按层求和，再用

$$
\sum_{j=0}^{J-1}(E_{j+k}-E_j)
=\sum_{i=0}^{k-1}(E_{J+i}-E_i)\le 2kL\|\omega\|
$$

即得 (F1)。从第 $J$ 层开始的尾部计数也可通过相同的平移下标证明。

## 区间质量近似，包括原子端点

若 $d=d_\omega(Q)\le B_\omega$ 且 $V_k(Q;\omega)\le u^2$，对任何 $k$ 层后代的并集 $U$，Cauchy–Schwarz 给出

$$
\left|\omega(U)-d\,\mathrm{len}(U)\right|\le
\bigg(\sum_{P\subset U}|P|\bigg)^{1/2}
\bigg(\sum_{P\prec_k Q}|P|(d_\omega(P)-d)^2\bigg)^{1/2}
\le |Q| u .
$$

等价地，可以逐项使用 $2u e\le u^2+e^2$ 并对 $e$ 取两个符号。对任意区间 $I\subseteq Q$，用完全包含于 $I$ 的后代之并作内包围，用与 $I$ 相交的后代之并作外包围。两端最多涉及两个额外的网格小区间，因此

$$
\left|\omega(I)-d\,\mathrm{len}(I)\right|\le |Q|(u+2^{1-k}B_\omega).
\tag{F2}
$$

内外包围对闭、开、半开和单点区间都成立。测度的边界原子由包围本身处理。误差中乘 $B_\omega$ 的是两种包围的 *长度* 差，无需假设每个后代的质量都接近其长度乘 $d$。

## 给定任意中心与连续半径时选网格

在实线上分别将标准二进网格平移 $0,1/3,2/3$。每个网格独立嵌套。对 $0<R\le1/8$，取满足 $4R< h\le 8R$ 的二进长度 $h=2^{-j}$（在端点用上方长度）。三组边界在任一长 $h$ 的周期上以 $h/3$ 为间隔排列。长 $2R<h/2$ 的闭区间 $[\alpha-R,\alpha+R]$ 至多碰到两组边界，故至少一个网格在该闭区间内没有边界。它在层 $j$ 含 $\alpha$ 的半开区间 $Q$ 满足

$$
[\alpha-R,\alpha+R]\subset Q\subseteq[\alpha-8R,\alpha+8R].
$$

因此，若碰撞估计已经给出扩大球上的质量上界
$\mu([\alpha-8R,\alpha+8R])\le C_\mu R$、
$\omega([\alpha-8R,\alpha+8R])\le C_\omega R$，则 $Q$ 的两个密度都受固定常数控制。对三网格分别使用 (F1)，坏层数期望上界至多为其右侧的三倍。当该层对这三个网格均未标坏且密度界适用时，可以在上述 $Q$ 上使用 (F2)。同一层号对应一段至多二倍的半径范围。配对时两状态选同一网格和 $Q$，因为网格选择仅依赖中心与半径。

## 与 Lean 的对应

[FlatEnergy.lean](FlatEnergy.lean) 在 Lean 4 核验了以下有限求和步骤。

| 书面步骤 | 核验证明 |
| --- | --- |
| $\Phi_L$ 的线性上界、全局支撑直线 | `energy_cap`、`support` |
| 后代贡献非负，在密度上界内恰为方差 | `quadratic_defect`、`expand_children`、`jensen_children`、`variance_increment` |
| 内外网格并的加权误差与夹逼 | `weighted_young`、`interval_bracket` |
| 单区间收取坏质量，以及跨层相消与总量界 | `charge`、`telescope`、`count_bound` |
| 从每个后代的长度、密度和父区间均值出发，在有限层级上推出标记质量总界 | `partition_count` |

Lean 定理在有限权重数组上陈述。三平移网格的相位及归一化区间覆盖另由 [Geometry.lean](Geometry.lean) 核验。由测度生成这些数组、条件期望与概率筛选依据本页及全局证明的书面推导。
