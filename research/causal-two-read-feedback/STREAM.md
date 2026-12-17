# 两轮取证：在线名字数的奇偶律

**问题。** 读间只准留 $K$ 个名字。已经知道离线最优额外风险，要在每次历史更新时用同一张有限表逼近它，何时只需有限个旧名字，何时必须越记越多？以下为恢复证明的导读，费用沿用[向量模型](FOG.md)的 $E=8192(R-R_*)$。三个容量 $M,K,L$ 计**名字数**，不是位数。

## 1. 一族能逐项检查的连续世界

固定整数 $n\ge2$，令 $K=n+1,\ L\ge2(n+1)$。输入字母有两种都能出现的数字 $b\in\{0,1\}$，可另带无关信息。真实坐标从 $x=0$ 起按 $x\leftarrow(x+b)/2$ 更新；这是严格收缩，全部有限词给出稠密轨迹。坐标属于世界模型，不是控制器可保存的额外寄存器。控制器只能逐字更新旧名 $m$，选第一探头，看到 $z$ 后写成唯一中间名 $j$，据 $j$ 选第二探头，看到 $y$ 后写成唯一末名，最后才揭题。

置
$$
p=n-1,\quad \rho=n\bmod 2,\quad D=n^2+\rho,\quad
h_i=\frac{in+\rho(i\bmod2)}{D}\quad(0\le i\le n).
$$
在 $u\in[0,1]^p$ 上考虑多项式族
$$
\begin{aligned}
P_i(x)&=\prod_{\substack{0\le j\le n\\j\ne i}}[D(x-h_j)],\qquad
B=(n-1)(2D)^n,\\
\mu&=1/(32B^2),\qquad \nu=\min\{\mu/64,\ n/(100D)\},\\
f_u(x)&=x+\mu\sum_{i=1}^{n-1}u_i P_i(x),\qquad \lambda(x)=\tfrac12+\tfrac14 f_u(x).
\end{aligned}
$$
$h_i$ 是最优分割在归一化信号轴的位置，不是变形后的历史坐标。$f_u$ 固定两端，且
$|f_u(x)-f_u(x')-(x-x')|\le |x-x'|/32$。世界在两次测量前抽取同一个潜在方向 $T=\pm a$，其中 $a$ 是固定单位向量，概率为 $(1\pm\lambda(x))/2$，均在 $[1/8,7/8]$ 内。之后两个收据的噪声、两个待揭问题、参照系统与[向量模型](FOG.md)相同。最佳提前固定第二探头的额外费用为 $9\lambda(x)^2\ge9/4$。所以逼近下述边界不是靠提前拼成一个静态双读动作。

入口：[TwoAnalyticFamily.lean](TwoAnalyticFamily.lean) 的 `perturbed_analytic`、`warped_error`、`perturbed_dial`；[TwoDisplacedThirds.lean](TwoDisplacedThirds.lean) 的 `light_noise`、`lit_mean`。下标 $1,\dots,p$ 对应程序的 `Fin (n-1)` 加一。

## 2. 紧读间预算的额外风险下限

当读前允许看完整历史后**一次编码**，若 $M\ge n$，在给定的 $K,L$ 下最优费用为
$$
E_{\rm floor}=\frac{9}{32D}.
$$
这是正数。它来自 `rail_terminal_min` 和 `all_rail_lower`：信号幅度跨度为 $1/4$，$M\ge n$ 时 `jointCap` 为 $\sqrt{2D}$。即使 $M$ 再增大也不能抹除读间瓶颈。前者是离线协议，不是说只用 $n$ 个名字就能**在线**达到此下限。参见 [TwoJointCenters.lean](TwoJointCenters.lean)、[TwoAxisPairs.lean](TwoAxisPairs.lean)、[TwoMiddleContacts.lean](TwoMiddleContacts.lean)。

给每一档 $k\ge0$ 留一点余量：
$$
E_k=\frac9{64}\left(\frac2D+\frac{\nu^2\,4^{-k}}{16nD}\right).
$$
记 $M_k(u)$ 为在**所有有限历史**上都满足 $E\le E_k$ 的最小在线读前名字数，允许针对 $u,k$ 编译控制器，不许针对历史另换表。定义
$$
a_n=\begin{cases}n/2&n\text{ 偶},\\1&n\text{ 奇},\end{cases}
\qquad b_n=2(n-1)-a_n.
$$

**结论 A（几乎处处）。** 对勒贝格几乎每个 $u\in[0,1]^{n-1}$，
$$
\lim_{k\to\infty} M_k(u)/k=b_n.
$$
同一 $u$ 沿着所有精度档位取极限，不是每档另挑一个困难实例。对所有 $u$ 一致有 $M_k(u)\le b_n k+O_n(1)$；另存在一个固定 $u$ 对全部 $k$ 均有 $M_k(u)>b_n k-O_n(\log(k+2))$，几乎每个 $u$ 也都最终有该下界。参见 `fixed_bound`、`uniform_names`、`typical_limit`、`streaming_ae`。

| $n$ | 中间名 $K$ | 最少允许的末名（本结论的假设） | $a_n$ | $b_n$ |
|---:|---:|---:|---:|---:|
| 2 | 3 | 6 | 1 | 1 |
| 3 | 4 | 8 | 1 | 3 |
| 4 | 5 | 10 | 2 | 4 |
| 5 | 6 | 12 | 1 | 7 |
| 6 | 7 | 14 | 3 | 7 |

这里各行的目标随 $n$ 而变，不能用表格声称在同一风险目标下加预算会变差。作为**书面换算**，令 $\Delta_k=E_k-E_{\rm floor}$，则几乎处处
$$
\log_2 M_k(u)=\log_2\log_2(1/\Delta_k)+\log_2(b_n/2)+o(1).
$$
固定长度的实际位宽再取上整，不能把取整误差吞进 $o(1)$。这也不是让相对完整历史的总误差趋零。

## 3. 为何不是把每道缝的距离单独相加？

`ordered_memory` 将任意有限在线写入器化为区间切点：内部切点 $c$ 须连同 $2c\bmod 1$ 的后继一起保留，直到回到已有点或 0。预算按**合并后的轨道并集**大小加一计。一个候选同时选择 $0=z_0<z_1<\dots<z_n=1$，内部切点必须与这张更新表兼容。记
$$
e_i=2(f_u(z_i)-h_i).
$$
接近最优时，可允许的位移组成一条有方向的窄带：

* $n$ 偶：$|e_i|\le\delta$，偶下标还须 $|e_i|\le\delta^2$，奇下标须 $e_{i+2}-e_i\le\delta^2$（仅对合法下标）。有 $n/2$ 个一阶可动位置，但它们受排序限制。
* $n$ 奇：存在**同一个** $|A|\le\delta$，使 $|e_i+(-1)^i t_i A/n|\le\delta^2$，其中偶 $i$ 时 $t_i=i$，奇 $i$ 时 $t_i=n-i$。全部切点合计只有一个一阶参数。

例如 $n=3$ 要求 $|e_1+e_2|\le2\delta^2$ 以及 $|e_i|\le2\delta/3+\delta^2$。取 $0<t<1/4,\delta=2t$，$(t,-t)$ 通过，$(t,t)$ 不通过，两者逐坐标绝对值完全相同。`direction_gap` 反驳的是**仅靠独立绝对偏差判定联合窄带**；它本身不是一对已达精确风险阈值的控制器。

`schedule_needed`：若 $0\le\delta\le n/(25D)$ 且控制器能达到 $9(2/D+\delta^2/(16nD))/64$，必存在这样的联合切点与合法轨道预算。`schedule_suff`：反之，若 $0\le\delta\le1$ 通过联合条件，就能编译达到 $9(2/D+11\delta^2)/64$ 的表。两边的常数**不同**，这里匹配的是次数和最终斜率。见 [TwoOrderedCuts.lean](TwoOrderedCuts.lean)、[TwoSeamTangent.lean](TwoSeamTangent.lean)、[TwoJointThresholds.lean](TwoJointThresholds.lean)。

**上界。** [TwoStreamUpper.lean](TwoStreamUpper.lean) 中 `cut_synthesis` 对一阶自由位置用 $k+O_n(1)$ 位深的二进制切点，其余用 $2k+O_n(1)$。偶数情形先预留有次序的偏移，奇数情形从第一道缝读出共同位移，再补偿其余缝。取有限后继闭包，合并轨道只会省名。总数至多
$a_n k+2(n-1-a_n)k+O_n(1)$。把档位加一个仅依赖 $n$ 的常数即可支付上述常数差，见 [TwoUniformRates.lean](TwoUniformRates.lean)。

**下界。** 反过来，$m$ 个名字可以产生的 $p$ 道缝联合轨道编码不超过 $(m+1)^{2p}2^m$，一阶位移的离散代码至多 $(2\cdot2^k+1)^{a_n}$。每个联合代码只覆盖参数空间中边长 $4^{-k}$ 的一个盒子。若
$$
(m+1)^{2p}2^m(2\cdot2^k+1)^{a_n}(k+1)(k+2)\le 4^{kp},
$$
这档过于便宜的参数集体积至多 $1/[(k+1)(k+2)]$。对同一档只需覆盖能通过此不等式的最大 $m$，无需把所有 $m$ 再加一次。尾和趋零，故几乎处处只能有有限次例外。另一个紧致性论证给出对所有档位都困难的一个参数。证明入口：[TwoTraceEntropy.lean](TwoTraceEntropy.lean)、[TwoAnalyticFamily.lean](TwoAnalyticFamily.lean)、[TwoTypicalLower.lean](TwoTypicalLower.lean)、[TwoTypicalRates.lean](TwoTypicalRates.lean)。

## 4. 不给表格暗藏无限精度的校准量

**结论 B（有限校准的最坏情形）。** 固定 $d_0$ 使 $2^{-d_0}\le\nu^2/(8192nD)$，令 $\ell=2k+d_0$。静态编译只看各个 $\lfloor 2^\ell u_i\rfloor$，探头等级也只能取整数 $0,\dots,2^\ell$。一个选择器 $Q$ 必须对所有参数、所有词有效，同一校准包只能选同一张表。令 $\widehat M_k$ 是这种制度下的最小公共读前容量（末名采用 $K\times\{-,+\}$），仍有
$$
\lim_{k\to\infty}\widehat M_k/k=b_n.
$$

具体地，令 $t$ 为等级除以 $2^\ell$，中间名 $j$ 带符号 $s_j\in\{-1,+1\}$。与中心 $8t/(9-t^2)$ 对应的命令和报告幅度是
$$
b_j=\left(\frac{9-t^2}{9+t^2},\frac{s_j6t}{9+t^2}a\right),\qquad
A_j=4\frac{9+t^2}{9-t^2}.
$$
不需要另存历史坐标；末名保留 $(j,y)$ 即可。证明为更紧的 $k+1$ 档构造表，再用余量吸收校准和命令取整误差。见 [TwoIntegerCommands.lean](TwoIntegerCommands.lean) 的 `integer_command`、`packedPrice`、`tune_paid` 与 [TwoDigitalMinimax.lean](TwoDigitalMinimax.lean) 的 `uniform_deploy`、`pack_required`、`packed_limit`。

这里的“有限”指校准包、等级与三个运行时状态的容量；字母表有限时转移表也有限。$Q$ 的存在证明可使用选择原则，不声称其搜索开销低，也未将整个编译器、预存表、时延或固定方向 $a$ 的物理表示计入 $M$。这不是一台对未知 $u$ 完全无校准的通用接收机。

## 5. 反例检查：不可以删掉“几乎处处”

取 $u=0$，于是 $f_u(x)=x$。理想切点为有理数 $h_i$，倍增后继闭包有限，故存在与 $k$ 无关的有限写入器。以 $n=3$ 为例，$h_1=2/5,h_2=3/5$，补上 $1/5,4/5$ 即闭合。在 $K=4,L=8$ 下，达到理想费用 $9/320$ 的在线读前容量最小是 5，离线则为 3。

这里可直接应用 [TwoAlignedCuts.lean](TwoAlignedCuts.lean) 的 `stage_balance`、`shadow_rational`。在上述 $K,L$ 下，准确达到下限所需的判据是：将内部 $h_i$ 拉回历史坐标 $f_u^{-1}(h_i)$，对每点枚举第 $0$ 至第 $m$ 次倍增模一，剔除 0，合并计数后再加一，所得 `orbitBill` 不大于 $m$。存在某个有限的 $m$ 当且仅当这些拉回点全部有理。对 $u=0$ 用整数剩余类独立重算这一判据，逐个排除比见证更小的正容量，$n=2,\ldots,10$ 的**精确实命令下限**对应的最小在线读前容量依次为 $2,5,4,13,6,21,8,41,10$。这是已形式化一般判据的有限算术代入；不声称同一组数在有余量的数字问题上也最小。

[独立有理复算](joint_recheck.py)对 $n=2,\dots,10$、$k=3$ 分别建在线写入表，验证每个旧名可达，逐一核对 220 条转移、220 个闭端点，并取每个理想区间的一个端点从潜变量核直接求和（54 次，使用 `wedge.run`）。九次翻转第二探头方向的阴性对照全部越过限额。数字命令最坏费用不低于理想费用且不超过 $E_k$。见 [records/joint.json](records/joint.json)。以上有限计算与有理轨道解释不是几乎处处极限的数值证明。
