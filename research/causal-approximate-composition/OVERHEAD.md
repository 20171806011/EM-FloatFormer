# 从一个指定后缀走到所有上下文，需要多记多少

先给出任意有限参照的最优容差与最优记忆搜索。再对二元对称参照证明两条紧界。**一般正分布至多翻倍，均匀分布和整数赔率只需多一个名字。** 两个界都允许重新设计全部读写表，都有无穷多个精确取等例。名字数指可区分状态数。存成固定长度二进制时，$m$ 个名字占 $\lceil\log_2 m\rceil$ 位。

## 共同假设和两个目标

采用 [ORDERED.md](ORDERED.md) 的模型。一个已知输入分布 $q_i>0$，完整记录可读，$n$ 个等级，标量费用 $c_1\le\cdots\le c_n$ 非负。无额外权限限制和编解码开销。所有正概率的读写边 $i\to j$ 要求 $c_i\le c_j+s$，宽限 $s\ge0$，因此守住任意基于替代记录的非负后续收费。允许实数概率的随机写者和共同随机读者，输出分布 $p=qFG$。

* $m_{\rm all}(d,B)$ 是使 [MARGINS.md](MARGINS.md) 的单模式 $d_*((p,q),B)\le d$ 的最少名字数。$d\ge0$。可等价地要求接任意独立二元支撑后缀时的最坏增量不超过参照接同一后缀时的最坏增量加 $d$。
* 对 [MODES.md](MODES.md) 的二元参照 $B_c$，$0<c<1$，$m_{\rm fixed}(d,B_c)$ 只检查接指定后缀 $B_c$。基线是参照接同一后缀给出的 $\operatorname{TV}(B_c)$。故它的要求是 $(X+Y)/(1+c)\le d$。若要扩展到所有上下文，还要 $X,Y$ 分别不超过 $d$。

这里 $c$ 是参照中的比值，$c_i$ 是物理费用。两个目标固定相同的绝对加性容差。$d=0$ 时二元参照的两个目标相同。若改为只看接口单次总变差，记忆差距可以大得多，见 [SEPARATION.md](SEPARATION.md)。

## 任意有限参照的精确求法

写 $Q_i=\sum_{j\le i} q_j$，$Q_0=0$，$Z$ 为参照的折点及零，$K=|Z|$。将 $w=\beta$ 固定以后，在 $z\in Z$ 的高度上限为
$H_z(w)=\phi_B(z)+d-w+wz$。据 [ORDERED.md](ORDERED.md)，令

$$
L_n=1,\qquad
L_i=\max(\{0\}\cup\{1-z(1-Q_i)-H_z(w):z\in Z\})\quad(1\le i<n).
$$

每个 $L_i>0$ 给一个区间 $\{j: Q_j\ge L_i,\ c_j\le c_i+s\}$。取最小右端点、删掉被击中的区间，反复直到结束。点数同时是最小名字数与最大两两不交区间数。用命中点重新编码，按分位数耦合对输出行分组即可得实际读者。

**有限分摊定理。** 只需用下列 $O(1+n^2 K)$ 个候选分摊中落在 $[0,d]$ 的那些数，各自做一次上面的最小区间击中计算，取所需名字数的最小值。

$$
\{0\}\ \cup\
\bigcup_{y\in Z,\ y>1}
\left\{\frac{t-\phi_B(y)-d}{y-1}:t\in
\{0,1-y\}\cup\{1-y(1-Q_i)-Q_j:1\le i\le n,\ 0\le j\le n\}\right\}.
$$

**证明。** 任意 $m$ 名可行随机写者的每个已用名字有一个最大输入秩。记其集合为 $S$，$n\in S$。对旧输出来说累计概率 $P_i\le U_i$，其中

$$
U_i=\max(\{0\}\cup\{Q_h:h\in S,\ c_h\le c_i+s\}),\qquad U_0=0.
$$

由 [PATH.md](PATH.md)，改成第一个不小于输入秩的阈值写者，可用同一套读者同时使所有价格都达到

$$
\Phi_S(z)=\max_{0\le i\le n}(1-U_i-z(1-Q_i)).
$$

这不会增大原统计开销。每个 $U_i$ 都是某个 $Q_j$，故在 $y>1$ 的高度来自上式的有限表。此时 [MARGINS.md](MARGINS.md) 的最小合格 $\beta$ 是零或一个高侧下界，必在列出的集合中。反过来，每个通过检查的候选都给出一套真实读写器。于是最小名字数也精确，且下界同时适用于随机写者。

参见 [CarrySweep](CarrySweep.lean) 的 `exact_ticks`、`slope_axis`、`ordered_sweep` 与 `sweep_packing`。不需要生成所有阈值集合。每个候选要计算 $nK$ 个左右的标量并做区间搜索。包括脚本中额外的逐区间证书核对，一次容差检查可用 $O((1+n^2K)(nK+n^2))$ 次有理运算，加上最初的参照折点值计算。实际读者矩阵仅对获胜分摊生成。

### 给定名字数时的最小误差

设输入皆为有理数。取 $L$ 为所有 $q_i,z,\phi_B(z)$ 的分母的最小公倍数，$z\in Z$。上式中所有高度差的分母都整除 $L^2$。设

$$
D=L^2\operatorname{lcm}\bigl(\{1\}\cup
\{Ly:y\in Z,\ y>1\}\cup\{L(y-x):x,y\in Z,\ x<1<y\}\bigr).
$$

定理一的低侧、高侧和交叉值都落在 $D^{-1}\mathbb Z$ 上，后两者分别只需再除以 $Ly,L(y-x)$。每个阈值集合有一个同时最优的输出，故任意给定宽度下的全局最优值也在该格上。一个名字总能只输出末格，且增量差至多一。在整数 $[0,D]$ 上二分即可返回准确分数和可行表。$\log(2D)=O((1+K^2)\log(2L))$，无需逐格扫描。该分母和复杂度论证是纸笔推导。

[margin.py](margin.py) 的 `sweep` 与 `optimum` 实现这两种问法。[audit_margin.py](audit_margin.py) 对小规模逐阈值集生成 $\Phi_S$，用二维可行域的交点算最小误差，不使用分摊搜索和二分。

## 定理三　对称二元参照的一般紧界

对任意上述 $q,c_i,s$ 和任意 $0<c<1,d\ge0$，有

$$
m_{\rm fixed}(d,B_c)\le m_{\rm all}(d,B_c)\le 2m_{\rm fixed}(d,B_c).
$$

**证明。** 左式由测试集包含得到。取任意通过固定测试的 $m$ 名读写器。保留上述阈值集合 $S$。$U_i<1$ 的不同值最多 $m$ 个，因为至多有 $m-1$ 个非末阈值，另加零。对每个这样的值 $U$，增加最早使 $Q_j>U+d$ 的秩 $j$，若不存在则略过。设新容量为 $V_i$。必有 $V_i\ge U_i$，并且

$$
Q_i>U_i+d\quad\Longrightarrow\quad V_i\ge U_i+d.
$$

确实，新阈值 $j\le i$，由费用单调和宽限非负可用。取新阈值下的同时最优输出，两个数由 $\Phi$ 直接读出

$$
X'=\max_i(cQ_i-V_i),\qquad
Y'=\max_i(c(1-V_i)-(1-Q_i)).
$$

这里包括 $i=0,n$。由于增加阈值，$X'\le X,Y'\le Y$，原来的总和上界 $(1+c)d$ 仍在。若 $Q_i\le U_i+d$，两个括号内的数都至多 $Q_i-U_i\le d$。若 $Q_i>U_i+d$，第一项不超过旧 $X-d$，第二项不超过旧 $Y-cd$。这是因为旧前缀的事件检验和旧后段的事件检验分别给出两个旧下界，而容量至少增加了 $d$。两项分别至多 $cd,d$。故 $X',Y'\le d$，定理得证。每一步费用条件均保持不变。

见 [CarryDouble](CarryDouble.lean) 的 `cap_levels`、`double_capacity`、`shorten_ends`、`double_suffices`。其中 `M ⊕ M` 装两组名字，新写者确定性。

### 每个正整数倍数都能精确翻倍

取 $k\ge1,n=2k$，$S_0=2^n-1$，$q_i=2^{i-1}/S_0$，严格费用 $c_i=i$，$s=0,c=1/2,d=1/(3S_0)$。则

$$
m_{\rm fixed}=k,\qquad m_{\rm all}=2k .
$$

若缺少秩 $i$ 这个阈值，则 $P_i\le Q_{i-1}$，于是
$X\ge Q_i/2-Q_{i-1}=1/(2S_0)>d$。
所有上下文都合格时必须保留每个秩，恒等表可取等。

只需通过固定后缀时，把 $(2j-1,2j)$ 写成同一名字。若 $j<k$，读者分别以 $1/3,2/3$ 的概率给出 $2j,2j+1$。最后一组总是给出 $n$。从不把高费记录读成低费记录。输出有 $p_1=0$，$p_i=q_i/2$ 对 $2\le i<n$ 成立，剩余给末格，得到 $X=1/(2S_0),Y=0$。固定后缀的额外开销恰为 $d$。定理三反向给出 $k$ 的必要性。

[CarryGeometric](CarryGeometric.lean) 的 `geometric_half` 与 `geometric_need` 给出每个阈值的必要性。[CarryTightDouble](CarryTightDouble.lean) 的 `geometric_half_width` 和 `double_is_sharp` 用偶阈值存在性证明并合成两侧下界。上述具体读出概率另由有理数程序逐项核对。这里的 $d$ 随 $n$ 指数下降。

## 定理四　均匀等级、严格费用与整数赔率

再要求 $q_i=1/n$，费用严格递增且 $s=0$，$c=1/b$，其中 $b\ge2$ 为整数。仍对任意 $d\ge0$。记

$$
F=\lfloor n(b+1)d\rfloor,\qquad W=\lfloor nbd\rfloor.
$$

有

$$
m_{\rm fixed}\le m_{\rm all}\le m_{\rm fixed}+1.
$$

若 $F\ge b$ 或 $F\le W$，两者相等。故可能发生额外开销的情形只在 $1\le F<b,\ W=F-1$，这只是必要条件。

**证明。** 写 $L=bX,R=bY$。固定目标要求 $L+R\le(b+1)d$，所有上下文还要求 $L,R\le bd$。据 [INTEGERS.md](INTEGERS.md)，给定 $m$ 可行当且仅当有非负整数 $U,V$，满足 $U+V\le F$，并在所有上下文的情形再需 $U,V\le W$，使得

$$
n\le A f_i+C f_j\quad\text{对所有 }i+j=m,\qquad
A=1+U,\quad C=b+V,\quad f_i=\frac{b^i-1}{b-1}.
$$

这是两列几何数中最小 $m$ 项之和至少 $n$。原三列公式的中段每项可置为 $n$，含这种项的分割已自动满足。整数约束来自对各前缀的必要条件取整，并同时构造读者，未要求读写概率为整数倍。

为求最优分配，固定总量 $S=U+V$ 时，交换 $i,j$ 取较小的结果等于
$\min(A,C)\max(f_i,f_j)+\max(A,C)\min(f_i,f_j)$。于是越平衡越好。增加任一侧预算都不会降低容量。固定后缀取 $S=F$，
$A=\min(1+S,\lfloor(b+1+S)/2\rfloor)$。所有上下文取

$$
S=\min(F,2W),\quad A=\min(1+S,1+W,\lfloor(b+1+S)/2\rfloor),\quad C=b+1+S-A .
$$

这是允许的最平衡分配。三个候选都至少为 $1+S-W$，故 $V\le W$。并且能选到 $A\le C$，因为较大的初始项是 $b$。最小 $m$ 可用二分求出。每次比较只需合并两列，遇到不小于 $n$ 的下一项时剩余部分可截为 $n$，所以 [margin.py](margin.py) 中的 `symmetric_width` 只需 $O(\log^2(2n))$ 次整数运算和若干次分数取整，位长另计。输出的是阈值块，展开全矩阵仍需相应的空间。

考察固定后缀最平衡的 $A,C$。总有 $V=C-b\le U=A-1$。若 $F\ge b+1$，则

$$
U\le (b-1+F)/2\le bF/(b+1)\le nbd.
$$

若 $F=b$，直接有 $U=b-1\le W$。若 $F\le W$，显然两个侧限都满足。因此只有 $F<b$ 时可能失效，且此时 $U=F,V=0$，$W\ge\lfloor bF/(b+1)\rfloor\ge F-1$。一旦失效，恰有 $U=W+1$。把 $U$ 降一，得到 $A'=A-1\ge1$。对新的任意 $i+j=m+1$，若 $i>0$，则

$$
A'f_i=A'+bA'f_{i-1}\ge A f_{i-1}
$$

因为 $bA'\ge A$。右侧用原分割 $(i-1,j)$ 即可。若 $i=0$，高侧项本身已足够。所以至多加一个名字。

**锐例。** 任意 $k\ge1$ 取 $n=4(2^k-1)$，$b=2,d=1/(3n)$。此时 $F=1,W=0$。固定目标有 $A=C=2$，两列最小 $2k$ 项之和恰为 $4(2^k-1)=n$，少一项就不够。全部上下文只能用 $A=1,C=2$，在 $i=j=k$ 处仅有 $3(2^k-1)<n$。故恰为 $2k$ 和 $2k+1$。

见 [CarryPairCost](CarryPairCost.lean) 的 `symmetric_gap`、`symmetric_margin`，[CarrySide](CarrySide.lean) 的 `fixed_budget`、`context_budget`，[CarryExtra](CarryExtra.lean) 的 `cap_exception`、`one_left`、`one_extra`，[CarrySurcharge](CarrySurcharge.lean) 的 `no_surcharge` 和 `extra_is_sharp`。`context_budget` 得到整数可行条件，`side_budget` 再将带双侧限的存在式化为上述平衡分配。两核的实际最优后悔版本见 [MATCHING.md](MATCHING.md)。
