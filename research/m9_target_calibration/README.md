# M9 · 目标设备失真范围可估吗？需要再测哪些频点？

**在给定相邻频点幅值变化上限的离散模型中，未知失真预算可以由目标设备的参考读数夹住，两个端点都有相容设备达到。** 对峰值预算，读数允许误差 $e$ 时，固定设计在最坏读数下的歧义宽度恰为 $2e+\rho$，其中 $\rho$ 是离最近参考频点最远的格点距离。对进入安全迁移锥所用的二范数，可以直接计算平方能量的精确端点。五频点例中，只需再测中点便能决定是否进入锥，另四个点中的任何一个都办不到。

## 起点与已有证据

2026-12-02 从原仓库执行 `git fetch --no-tags origin '+refs/heads/*:refs/remotes/origin/*'`，另用 `git ls-remote --heads origin` 比对。开始时有 79 个分支头，`research/dec02-m9-math` 尚未出现。交付分支以远端 main `26174d029899674a6e0844bcbc3f8ab0b060073e` 为父提交。在独立分支的确切版本阅读下列证据。

| 已有材料 | 与本题的关系 |
|---|---|
| [固定 U5 理论 §3](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md) · [验证代码](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/verify.py#L1179) | 固定 SHA 也是该分支头。继承 3b 的已知预算判据与 3d 的列空间盲区。检验的误报控制以给定预算为前提。两方向代码模拟失真并给 `B_mis` 赋 0.42、0.45，未从陌生目标机反推出这两个值。 |
| [总索引](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) · [Stage 8 数学](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md) | 索引记录七参数指定导频模型和 CTTC→Pluto 指定方向的 GLS 收益 +0.00429。该读数未给第二个目标设备的失真预算。 |
| [观测到算子，330c452](https://github.com/20171806011/EM-FloatFormer/blob/330c452f9d0c7e4f237b981796f853c7df2bf5af/research/observation_to_operator/README.md) · [Stage 10，a2f665f](https://github.com/20171806011/EM-FloatFormer/blob/a2f665f2eed0fc1735e5d210b6b3b1c7583613f8/research/stage10/README.md) | 两个分支头均晚于 U5 固定提交。前者已有独立频点的导频全覆盖判别与有界噪声最优预测误差，单次 Wi-Fi 录制中更新单点后逐点命中上升、整组排序下降。后者在该版本建立数据合约。本轮研究目标参考测量怎样确定**失真幅值预算**。 |
| [AGY2，e5f63b5](https://github.com/20171806011/EM-FloatFormer/blob/e5f63b5de7bc89be6b58672ea5d52919f3617019/research/calibration_and_attribution/README.md) | 已有关于跨会话平均收益及独立会话数量的统计界。这里的确定性量词是同一已测目标设备的所有相容幅值剖面。 |

点值的上下锥延拓有经典来源。本轮的新增内容是它在 M9 噪声校准记录上的可达预算、保留旧频点时的最少补测数、任务阈值与不可区分设备见证。 [McShane (1934)](https://doi.org/10.1090/S0002-9904-1934-05978-0)

## 两类原有观测各留下什么歧义

在 U5 的 $y=O\theta+\delta+\epsilon$ 中，$P_\perp O=0$。把 $\delta$ 的列空间分量移入合适的 $\theta$ 后，旧读数可以完全相同。下例额外固定完整源设备记录。取 $O=v=1,\ R>0$ 为整数，无噪，$y_\text{目标}=R$。两个世界的 $(\theta,\delta_\text{目标})$ 分别取 $(R,0)$、$(0,R)$。在每个世界选源设备失真为同一给定源记录减去该世界的共同信号，所有源读数逐项相同。目标读数都允许零残差的有界信号拟合。使用真实目标幅值作球半径时，$B<R$ 却一真一假。固定 $R$ 后，单次被动读数仍给粗界 $B\le |y|+R$。若连目标读数也没有，固定 $\theta=0$ 和全部源读数仍容许任意目标常值失真。[Limits.lean](Limits.lean)

新增观测采用目标机上的民用台架参考。例如，在固定增益、频带、幅度和工作状态下，通过有线标准源和已知衰减路径输入已知信号，减去理想响应，记录残差幅值。观测单位是**一个频点的一次标量幅值读数**。一次扫频或一次多音采集可能同时提供多个此类读数。模型假设参考残差与将要认证的反馈行共享同一稳定剖面。一个另外的未知通道、未知参考增益或换挡后的读数，不能直接满足这个假设。

## 一份记录能确定的范围

$X$ 是有限非空频点集，$s_i\in X$ 是非空测量序列，可以重复。剖面 $d:X\to\mathbb N$ 表示目标失真幅值，以格为单位。距离 $D:X\times X\to\mathbb N$ 对称、满足三角不等式、自距为零。误差界 $e$ 和下文的宽度 $W$ 均为非负整数。给定 $|d(x)-d(z)|\le D(x,z)$ 及 $|y_i-d(s_i)|\le e$，读数 $y_i$ 为非负整数。普通频率网格是 $X=\{0,\ldots,H\}$、$D(x,z)=|x-z|$。一格的距离和幅值，以及“相邻最多变化一格”，必须由目标工况给定。以下论证没有从稀疏读数拟合这个上限。对有符号或复数残差，$d$ 可表示其模，精确结论只涉及幅值模型。

一份记录与模型相容，当且仅当对所有 $i,j$ 有
$$
 |y_i-y_j|\le 2e+D(s_i,s_j).
$$
两次在同点的读数差超过 $2e$ 就足以驳回假设。对相容记录定义
$$
 \ell(x)=\max_i [y_i-e-D(x,s_i)]_+,\qquad
 u(x)=\min_i [y_i+e+D(x,s_i)] .
$$
三角不等式使两个包络都满足变化率约束。每个相容世界都满足 $\ell\le d\le u$。在每个样本位置用该点自己的锥，再用相容性的成对不等式，得到上下包络本身也满足所有读数。故任意坐标单调的整数预算 $F$ 均有**精确可达端点** $F(\ell),F(u)$。离散平方能量的中间值可以缺失。[Fiber.lean](Fiber.lean)

可保存原始 $(s_i,y_i)$ 与点位、误差单位、工况标识，后续才选要问的频点或预算。计算 $\ell(x),u(x)$ 的两个取极值索引直接定位原参考记录。同一状态下再测 $x$，新幅值读数的精确最小、最大可能值分别为 $[\ell(x)-e]_+$、$u(x)+e$。这个预测只涉及新的参考读数。未知载荷的原始复波形及相位解释尚无相应读出定理。[Readout.lean](Readout.lean)

## 把可达端点接回已知预算安全锥

取反馈模型所用的行地址 $x_1,\ldots,x_m$，按出现次数计入 $Q(d)=\sum_j d(x_j)^2$。当行残差幅值确为这些 $d(x_j)$ 时，U5 的二范数平方等于 $Q$。$Q(u)$ 是包含这份记录所许可残差向量的**最小原点中心球的平方半径**，由一个相容目标同时达到每一行的上界。因而无需把峰值乘以 $\sqrt m$ 来估算二范数。

继承 U5 3b-I 的 $R>0,\ v\ne0$ 等假设，令 $\tau=R^2\|Ov\|_2^2/\|v\|_2^2$。已知预算球上的严格最坏绝对风险收益要求 $B^2<\tau$。所得判定如下。

| 记录给出的判定 | 条件 |
|---|---|
| 最小原点中心包含球满足严格收益判据；所有相容设备按实际幅值定半径也通过 | $Q(u)<\tau$ |
| 所有相容设备按实际幅值定半径都无法通过该严格判据 | $\tau\le Q(\ell)$ |
| 同一记录兼容相反的判定，两个包络就是见证 | $Q(\ell)<\tau\le Q(u)$ |

U5 3b-II 若采用其信号先验等原假设，比较量换成 $\|O P_0v\|_2>L_{\rm new}B^2$，仍可代入 $Q(u)$。这些是对**旧球判据与旧风险定义**的认证。3b-I 比较反馈和零反馈在同一个球上分别取到的最大风险。对单个设备、单个包的实际误差降幅，以及直接利用剖面结构重做的全局最优估计器，本结果都没有给出保证。参考读数用于选球和权重时，给定参考记录后，后续反馈噪声须保持 U5 的矩条件。3b-II 还须保持信号的条件零均值、条件协方差 $P_0$ 及其与后续噪声的独立性。例如，固定目标剖面，独立于物理信号和后续反馈噪声采集台架参考，并保留上游信号与噪声假设。有理平方阈值 $p/q,\ q>0$ 的新端点比较已在 Lean 中交叉相乘核验；实数矩阵风险优化沿用上游书面结论。[Readout.lean](Readout.lean) · [U5 定理 3b–3c](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md)

## 为峰值预算达到指定精度，最少再测多少点

这里的精度 $W$ 是所有相容峰值 $B_\infty=\max_x d(x)$ 的**最大值减最小值**。对固定设计 $S$，记 $\rho=\max_x\min_i D(x,s_i)$。取高剖面的峰点，用其最近探针依次经过“一次空间偏差、两次读数误差、另一世界的峰值”，得到两峰值相差至多 $\rho+2e$。反过来，所有读数都取 $e$ 时，$d_0=0$ 和 $d_1(x)=2e+\min_i D(x,s_i)$ 同时相容，峰值恰差 $2e+\rho$。这是对所有可能转录的最坏宽度；收到具体读数后应使用前述上下包络。[Envelope.lean](Envelope.lean)

在整数频带已有首尾参考点，排序后的相邻间隔为 $g_1,\ldots,g_m$。间隔内各格点到较近端点的距离，其最大值为 $\lfloor g_i/2\rfloor$。若 $W<2e$，即使每点反复测量也无法作出这种确定性保证。若 $W\ge2e$，令 $r=W-2e$。要求对这些旧位置和新位置上的所有可能读数都保证宽度 $W$。保留全部旧点并固定新位置，最少新增数为
$$
 \boxed{\displaystyle k_{\min}=\sum_i\left\lfloor\frac{(g_i-1)_+}{2r+1}\right\rfloor .}
$$
每段切成 $j+1$ 个间隔需要 $g_i\le(j+1)(2r+1)$。从左端开始每隔 $2r+1$ 放一个点，末段取余，即可实现下界。零间隔贡献零。只有两个端点时，至多新增 $k$ 点可行当且仅当 $H\le(k+1)(2r+1)$。在只有两个已有端点的情形，即便每次看完读数再选择下一个点，并允许早停，所有读数恒为 $e$ 的路径上仍可构造以上两个世界；端点各覆盖最多 $r+1$ 个格点，额外点各覆盖最多 $2r+1$ 个，给出同一下界。[Grid.lean](Grid.lean) · [Bridge.lean](Bridge.lean) · [Refinement.lean](Refinement.lean) · [Adaptive.lean](Adaptive.lean)

例如，在 $0,\ldots,12$ 已测 $0,1,2,12$，$e=1$，希望 $W=3$。旧长间隔 10 必须切成至多 3 格的小段，故还要 **3 个点**。取 $5,8,11$ 即可。旧设计最坏宽度为 7，至多加两个点的最优宽度为 4。这个数是测量设计须对所有转录达标时的峰值预算成本。若已经给定某一组旧读数，或只关心某个二范数阈值，补测数可以更小。

### 一个迁移决策只需要哪个点

五个频点 $0,\ldots,4$，无噪，两端测得零。令 $O=I_5,\ R=2,\ v\ne0$，各频点各算一行，旧绝对风险锥恰要求 $Q<4$。端点相同的相容设备有 9 个。$Q$ 可取 $\{0,1,2,3,6\}$。

| 新的中点读数 $d(2)$ | 相容 $Q$ 值 | 旧球判定 |
|---:|---|---|
| 0 | 0、1、2 | 锥内 |
| 1 | 1、2、3 | 锥内 |
| 2 | 6 | 锥外 |

$(0,1,1,1,0)$ 与 $(0,1,2,1,0)$ 在中点以外的**所有**地址都相同，平方能量分别为 3 和 6。故零条新增读数无法决定。对于上述参考动作菜单，中点既是充分的一次观测，也是唯一能对所有相容设备一次消除歧义的地址。[GateExample.lean](GateExample.lean) · [穷举分组及其计数](verification.json)

## 确定性保证在哪些条件下消失

**变化率上限缺失。** 即使确知每台设备各有一个有限 Lipschitz 常数，允许常数因设备而异，也能在任一漏测点放任意高的整数尖峰，并保持所有已测读数为零。该尖峰的高度本身就是其合法 Lipschitz 常数。对精确目标参考读数，存在一个对整个设备类都有效、依赖读数的有限峰值上界，当且仅当每个在带格点均已测量；充分性取实测最大值。即使源设备已被完整扫描，源、目标缺乏耦合时也不能替代所缺的目标参考。[Limits.lean](Limits.lean)

**误差只有概率保证。** 固定设计和满足变化率约束的真实目标剖面。在 $N>0$ 个等概率结果中，若第 $i$ 条参考读数超出误差 $e$ 的结果数至多 $c_i$，则区间漏覆盖概率至多 $\min(1,\sum_i c_i/N)$。所有读数同时合格时，真实剖面一定相容，任何在看到同一记录后选定的坐标单调预算都在该区间内。坏事件的并集计数给出上式，允许探针误差相关。边缘尾概率要有外部依据。此处核验到有限等概率计数模型，未估计真实设备尾概率、连续噪声分布或基于历史数据选择探针后的条件噪声律。[Statistical.lean](Statistical.lean)

对陌生民用录制，仍须检验哪组有线参考能与实际反馈行共享尺度、变化率及稳定时间。幅值不足以识别有符号相位响应、原始载荷或未建模状态切换。本文没有硬件实测，结论覆盖上述有限网格与测量协议；它不能单凭同设备收益推出换机安全。

## 复现与 Lean 覆盖

本目录只需官方 Lean 4.36.0 和 Python 3.10+ 标准库。从仓库根目录运行以下命令。脚本从空的临时构建目录依次编译、打印公理、按模块重放内核，然后独立重算并比较归档 JSON。

~~~sh
cd research/m9_target_calibration
python3 check.py
~~~

若使用官方解包版，将其 `bin` 加入 `PATH`。本次 10 个模块共 72 条命名定理及引理全部通过，公理输出只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。本次运行的 Lean 提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。Linux x86_64 发行包 SHA-256 为 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`。逐文件编译命令、版本、完整 `#print axioms` 原始输出和 `leanchecker` 重放记录见归档。[check.py](check.py) · [LEAN_CHECK.txt](LEAN_CHECK.txt) · [官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

| 结论或所需步骤 | Lean 覆盖入口 |
|---|---|
| 有限非空极值、最近距离的 Lipschitz 性、峰值尖锐界 | [Envelope](Envelope.lean) · `extremal_pair`、`width_iff` |
| 记录相容 iff，两个合法极值剖面及单调预算 | [Fiber](Fiber.lean) · `fiber_consistency_iff`、`fiber_endpoints_fit`、`fiber_threshold`、`squaredBudget_monotone` |
| 原始参考地址、下一次读数、平方能量严格阈 | [Readout](Readout.lean) · `envelope_evidence`、`next_bounds`、`energy_gate` |
| 整数频带覆盖及具体实例与预算模型的连接 | [Grid](Grid.lean) · `covers_iff_gaps`；[Bridge](Bridge.lean) · `grid_radius_eq`、`design_width_iff` |
| 保留旧点的代价下界、达到下界、完整宽度条件 | [Refinement](Refinement.lean) · `Refines.retains`、`refinement_cost_lower`、`refinement_cost_attained`、`refinement_width_iff` |
| 按实际读数分支、相同路径、自适应策略的完整充要条件 | [Adaptive](Adaptive.lean) · `replay`、`adaptive_radius_le`、`adaptive_capacity`、`adaptive_width_iff` |
| 唯一的单频点消歧与两设备能量 | [GateExample](GateExample.lean) · `energy_gate_iff`、`indistinguishable_off_middle`、`unique_single_probe` |
| 源记录、列空间混淆、有限粗界、无共同变化率时必须测全 | [Limits](Limits.lean) · `passive_pair`、`passive_gate_impossible`、`passive_upper`、`source_only_any_amplitude`、`unknown_rate_iff_census` |
| 有限结果统计覆盖，可事后选单调任务 | [Statistical](Statistical.lean) · `miss_implies_bad`、`coverage_count` |

独立枚举使用整数递推生成每份转录的全部相容剖面。首点读数和变化率给出有限搜索界，无需猜测峰值截断。对 $H=0,\ldots,4,\ e\in\{0,1\}$、读数取 $0,1,2,3$ 的 25,000 份转录，12,878 份相容，逐份累计遍历 292,160 个相容世界。另遍历 16,383 个频点设计和 9,841 对保留原频点的设计，检验预算宽度及最少补测数。上述次数是数学实例枚举。[verify.py](verify.py) · [verification.json](verification.json)

形式化范围外的部分包括连续频率/幅度推广、台架到真实设备的模型适用性验证，以及 U5 的实数矩阵、噪声矩和风险优化重证。各判据的报告始终以这些假设是否满足为前提。
