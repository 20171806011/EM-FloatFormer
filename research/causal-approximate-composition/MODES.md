# 为什么各个隐藏输入都合格仍会低估误差

[定理一](MARGINS.md) 要求所有模式共用一次分摊。本节将两种容易混淆的承诺分开。**读写器在两种情形中都要事先固定，两边也必须使用同一套选择规则。** 区别仅在任务方能否先取得一个公开结果，再根据结果选取输入分布。结果不会传给读者。

## 二元参照的两个数

取 $0<c<1$ 和

$$
B_c=\left(\frac{(1,c)}{1+c},\frac{(c,1)}{1+c}\right).
$$

对 $A=(p,q)$ 写

$$
X(A)=\sum_j(cq_j-p_j)_+=\phi_A(c)-(1-c),\qquad
Y(A)=\sum_j(cp_j-q_j)_+=c\phi_A(1/c).
$$

$B_c$ 的非零折点恰好是 $c,1/c$，它自己的 $X,Y$ 都为零。对一个实际输入，接上指定的独立实验 $B_c$ 后，超过原有参照的部分为

$$
\operatorname{TV}(p\otimes P^B,q\otimes Q^B)-\operatorname{TV}(B_c)
=\frac{X(A)+Y(A)}{1+c}.
$$

用 $A=B_c$ 可见 $\operatorname{TV}(B_c\otimes B_c)=\operatorname{TV}(B_c)=(1-c)/(1+c)$。这里对概率对取乘积时分别乘左、右行。于是上式恰是固定该后缀时的包络差。

对一组模式 $A_e$，令 $X_*=\max_e X(A_e)$、$Y_*=\max_e Y(A_e)$。定理一中共用分摊的判据成为 $X_*\le\alpha+c\beta$ 且 $Y_*\le c\alpha+\beta$，故任意上下文所需的最小误差是

$$
d_{\rm joint}=\max\left(X_*,Y_*,(X_*+Y_*)/(1+c)\right).
$$

若输入在前缀抽样之前已经选定，则

$$
d_{\rm sep}=\max_e\max\left(X(A_e),Y(A_e),(X(A_e)+Y(A_e))/(1+c)\right).
$$

上述化简也可直接解不等式。声称容差 $d$ 时，先取 $\beta=\max(0,(Y_*-cd)/(1-c))$，$\alpha=d-\beta$。代入即可得到三个上界。

对**任意参照**都有 $d_{\rm sep}\le d_{\rm joint}\le2d_{\rm sep}$。第一式由常值模式选择，第二式取共同的 $\alpha=\beta=d_{\rm sep}$，它们分别不低于每个模式独立可取的两个非负数。以下证明常数 2 即使允许重新优化共同读者也无法减小。

## 最优共同读者仍会接近两倍

取 $n\ge4$，$u=1/n$，$c=2u$，$\mu$ 是 $n$ 条记录上的均匀分布。隐藏模式是一个类型和一个位置 $j$，共 $2n$ 种。其旧记录分布为

$$
L_j=(\mu+\delta_j)/2,\qquad H_j=(1+u)\mu-u\delta_j.
$$

$L_j$ 在 $j$ 处有 $(1+u)/2$，其余为 $u/2$。$H_j$ 在 $j$ 处有 $u^2$，其余为 $u(1+u)$。全部严格正。允许写者看完整记录，但只有一个可写名字。允许任意随机读者，费用全零。新读者分布为一行 $p$，不依赖隐藏模式。旧行给出 $q\in\{L_j,H_j\}$。在比较层，任务方可按此前前缀结果选择 $q$。首格或末格所指的具体标签不会变成通信。

**结论。** 在两种要求下各自重新优化全部一名读写器，仍有

$$
\min_p d_{\rm sep}=u^2,\qquad
\min_p d_{\rm joint}=\frac{2u^2}{1+2u},\qquad
\frac{\min_p d_{\rm joint}}{\min_p d_{\rm sep}}=\frac{2n}{n+2}.
$$

例如 $n=8$ 时，分别需要 $1/64$ 和 $1/40$。比值趋向 2，绝对差趋向零。

**下界。** 对任意 $p$，存在 $p_i\le u$ 和 $p_j\ge u$。模式 $L_i$ 的第 $i$ 格给出 $X\ge 2u(1+u)/2-u=u^2$。模式 $H_j$ 的第 $j$ 格给出 $Y\ge 2u^2-u^2=u^2$。分别使用上面两条公式。取二元前缀 $B_c$，第一格选择 $L_i$，第二格选择 $H_j$，只接 `stop` 即能见证联合下界。

**上界。** 取 $p=\mu$。逐格用 $u\le1/4$ 检查，所有 $L_i$ 恰有 $(X,Y)=(u^2,0)$，所有 $H_j$ 恰有 $(0,u^2)$。两个目标同时达到下界。这里无需给写者任何额外权限。

形式化见 [CarryHidden](CarryHidden.lean) 的 `receipt_pos`、`forced_ends`、`equal_ends` 以及 [CarryReader](CarryReader.lean) 的 `one_transmission`、`reader_optima` 和 `optimized_ratio`。[check_margin.py](check_margin.py) 用统一读者的线性系统核对 $n=4,\ldots,8$，在最优容差验证可行，在低 $10^{-18}$ 时给出不可行证书。[audit_margin.py](audit_margin.py) 不导入生产程序，重新生成约束并逐行核对证书。

## 固定三记录装置中的两本账和开端点

保持一个名字，写者只能看见一个常量，读者固定，$0<c\le1/2$。两种模式的旧行及同一个新行为

$$
q_L=(1/2,1/4,1/4),\quad
q_H=(c/4,c/4,1-c/2),\quad
p=(c/4,1/2,1/2-c/4).
$$

各格正且费用为零。直接代数给出两种模式的 $(X,Y)$ 分别为 $(c/4,0)$ 和 $(0,c/4)$。因而

$$
d_{\rm sep}=c/4,\qquad d_{\rm joint}=c/(2(1+c)).
$$

取前缀 $B_c$ 并按次序选择 $L,H$，后面直接评分。两种模式分开记账分别可以取 $(a,b)=(c/4,0),(0,c/4)$。新侧的第一格和旧侧的第二格都以 $1/(1+c)$ 的概率出现。两本账相加正好是 $c/(2(1+c))$，并由这个测试取等。这里只证明包络比较处取等，不要求某个受限物理任务也能取得相同差值。

再令 $c=1/4$，只保留 $H$ 模式。最小可用容差是 $1/16$，但**任何有限支撑上下文给出的差都严格小于 $1/16$**，即便允许每个前缀结果之后各有一棵自适应计划。

证明如下。全局分摊 $(0,1/16)$ 成立。若 $u\ge v>0$，有严格式
$D_A(u,v)<D_{B_c}(u,v)+v/16$。事实上 $z=v/u\in(0,1]$ 时，$\phi_A(z)$ 在 $z\le1/2$ 为 $1-z$，在其余区间为 $(9-2z)/16$，两段都不超过 $\phi_{B_c}(z)=\max(1-z,(4-z)/5)$。任意有限支撑前缀必有某个格子 $U_i\ge V_i>0$，否则左行总质量严格小于右行。该格之后的计划用 [有效概率对](CLASSIFICATION.md) 表示，仍必有一个格子满足同样的不等式。把这两格的权重逐侧相乘便得到严格的一项，其余项用弱式。求和后严格不等式保留。另一方面，[MARGINS.md](MARGINS.md) 的高侧二元反证能击破每个小于 $1/16$ 的容差。故不能把这里的上确界写成某个最大值。

[CarryMirror](CarryMirror.lean) 的 `twice_modes`、`mirror_tests`、`binary_joint_witness` 以及 [CarryPairCost](CarryPairCost.lean) 的 `mirror_margin`、`mirror_premium` 给出这些计算的通式。[CarryQuiet](CarryQuiet.lean) 的 `quiet_hard`、`two_modes`、`two_is_sharp` 和 [CarryOpen](CarryOpen.lean) 的 `lone_cost`、`margin_unattained` 给出完整的装置及开端点证明。
