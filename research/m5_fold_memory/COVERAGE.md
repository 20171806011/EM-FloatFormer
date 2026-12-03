# Lean 覆盖与复现边界

以下名称可在对应文件中直接查找。完整命令和未删节的公理输出随报告存档。内核检查在 GitHub Actions 的 Ubuntu 24.04 上执行，独立 Python 枚举不参与 Lean 证明。[构建记录](evidence/build.txt) · [公理输出](evidence/kernel.txt) · [复现入口](reproduce.sh)

| 报告中的主张 | 已检查的 Lean 声明 | 量词或表示边界 |
|---|---|---|
| 指定各动作消息数后的零噪声充要条件，以及可用的编码、解码 | `finiteHall`、`exactCode_iff_capacity`、`copies_length`、`multiplicity_criterion`、`folded_iff_exact`，[Hall.lean](Hall.lean) | 对所有历史子集检查。有限列表无重复，隐藏余量可取任意有元素的类型。解码得到完整状态。 |
| 单个标量读数的半开薄片实现 | `pack_injective`、`unpack_pack`、`scalar_iff_exact`、`scalar_iff_capacity`，[Scalar.lean](Scalar.lean) | 使用 mathlib 的实数，余量范围 $[0,1)$。可解码 $(e,t)$。 |
| 任意指派后的最小标签负载 | `palette_valid`、`loads_necessary`、`integer_action_load_iff`、`nat_action_load_iff`、`zero_load_iff`，[Loads.lean](Loads.lean) | 量词遍历起点 $j$ 及其历史的行内序号。对所有历史到动作的有限指派求最小，是在这些精确充要条件上直接优化。Python 独立实现此最小化。 |
| 两点噪声下，相邻与重合的统计代价 | `adjacent_lower`、`adjacent_threshold`、`coincident_errors`、`coordinate_lower`、`coordinate_midpoint`，[Boundary.lean](Boundary.lean) | $2h\le N$。使用有限总和、整数平方及任意正公共分母来避免浮点近似。 |
| 固定连续均匀源的局部常数及可达到性 | `guarded_sample_bound`、`threshold_density`、`midpoint_density`，[Scalar.lean](Scalar.lean)。`shifted_uniform`、`branch_source`、`coordinate_source`、`threshold_risk`、`branch_risk_lower`、`midpoint_risk`、`coordinate_risk_lower`，[Uniform.lean](Uniform.lean) | 在单位区间均匀源中，分别检查等先验相邻分支的判错概率、已知分支的坐标 MSE。使用 mathlib 恒等函数的 Stieltjes 测度。完整菜单的全局风险充要条件在网格模型中核验。 |
| 整个网格协议的三档风险，含显式解码器 | `zero_iff_gap`、`failed_exact_lower`、`failed_gap_lower`、`interior_floor`、`robust_upper`、`noiseless_code_linear_upper`、`header_correct`，[GridRisk.lean](GridRisk.lean) | 每张薄片均匀位置和两等概率符号的风险。完整协议的坐标输出为网格刻度。期望用原始计数表示，除以 $2N^3$ 得报告中的风险。$\Theta$ 记号汇总这些有限尺度不等式。 |
| 事后给定问题，可选的多个后读。对所有 $0<2h<N$ 的真实风险预算阈值 | `risk_iff_gap`、`menu_threshold`，[Threshold.lean](Threshold.lean) | 编码器先于 $q$。同一 $(m,q)$ 的动作固定。下界量化任意该噪声半径下的解码器。 |
| 单问题额外一位、任意 $Q$ 最多 $2Q$ 倍消息 | `parity_refinement`、`simultaneous_refinement`、`refine_encoder`，[Refinement.lean](Refinement.lean) | 对既有编码器的每个单元构造跨查询共享的子标签，给出可执行贪心选色规则。有限表上的逆查可由搜索实现。 |
| $Q$ 个查询时 $2Q$ 下界取到 | `three_shared_iff`、`four_shared_iff`、`path_exact`、`path_single_two`、`path_single_no_one`、`path_all_edges`、`path_shared_iff`，[LateQueries.lean](LateQueries.lean)。`path_risk_threshold`，[Threshold.lean](Threshold.lean) | 对任意正整数 $Q$ 和标签数，直接证明实际协议满足风险上界的充要条件。各个问题指定一次读数。 |
| 三行、方阵和十字的消息最小值，及简单表最小规模证据 | `corner_*`、`square_*`、`cross_*`、`four_rows_obstruction`、`pad`，[Examples.lean](Examples.lean) | 构造、不可行性和四行中两个三重纤维的交叠由内核检查。更小简单表也可补到四行。枚举旁证独立存档。 |
| 带噪初读、整单元动作表、坏动作导致符号混淆 | `collision_of_no_cover`、`uniform_iff_cover`、`accurate_iff_cover`，[FoldCover.lean](FoldCover.lean) | 上界的共同解码器和初读位置识别是显式假设。下界允许编码器使用整个初读，选择可识别的测试幅度。 |
| 连续平方折叠、线性或立方后读的完整精确 minimax | `fin_centers_separated`、`first_sheet`、`covered_upper`、`feasible_diameter`、`universal_upper`、`below_cover_lower`、`universal_lower`、`fast_at_radius_iff`、`exact_minimax`、`zero_noise_exact`、`triangle_minimax`，[Cubic.lean](Cubic.lean) | mathlib 实数，$s=d^3,0\le d<1$。断言含同一个可达最优协议和对所有任意实值解码器的下界。无需离散化或渐近极限公理。 |

### 独立数值核对

[check.py](check.py) 用子集分割和动作指派负载这两种算法，比较全部 511 张非空 $3\times3$ 简单子表。379 张从精确到二阶多需一位，132 张的位数相同。对至多五行的双列相等关系作规范枚举，前四个规模没有出现十字表的省位现象。程序用分数直接重算五个网格尺度的后验，并对 $Q=1,\ldots,8$ 检查路径边覆盖，其中 $Q\le5$ 另做分割最优值核对。三位置连续例子另在包含 $\pm s,\pm s^{1/3}$ 的两个有理网格上，枚举可同时解释同一后读的状态对。以上计数是可复现的穷举结果。任意规模的主要上下界另有表中所列证明。[实际输出](evidence/checks.json)

相邻双薄片的未知分支坐标 MSE 现在有全参数证明。独立程序对所有 $1≤N≤32$、$0≤2h≤N$ 的参数检查有理数后验，使用分段求积检查斜率与跳跃均可变化的标量目标，并以数值积分交叉核对高斯边界概率和三阶系数。[独立程序](check.py)

### 高斯与连续目标的证明范围

| 结论 | Lean 入口 | 证明的范围 |
|---|---|---|
| 任意网格的相邻坐标 MSE | [AdjacentGrid.lean](AdjacentGrid.lean) 中的 `exact_coordinate_mse` | 直接从全部等权源事件求和，对任意实估计器给出下界并构造达到的估计器。 |
| 连续均匀源的任意斜率与跳跃、隐藏标签的代价 | [ContinuousTarget.lean](ContinuousTarget.lean) 中的 `source_risk`、`affine_risk`、`continuous_risk`、`revealed_risk` | 两点噪声的源积分、最优估计器及闭式。连续目标在三阶产生差异。 |
| 高斯接触边界的精确检验概率 | [GaussianFold.lean](GaussianFold.lean) 中的 `crossing_exact`、`crossing_bounds`、`adjacent_bayes_lower`、`adjacent_bayes_attained`；[GaussianTable.lean](GaussianTable.lean) 中的 `gap_upper`、`interior_lower` | 后者给出正间隔尾界和已知薄片的截断高斯二阶矩下界。 |
| 整数表的非渐近风险界 | [TableConverse.lean](TableConverse.lean)、[TableProtocol.lean](TableProtocol.lean) | 重合、接触的检验下界取决于任意实际编码和决策；守卫解码器的期望代价由尾事件概率控制。有限先验、查询求和及三档最优风险的推导见[高斯风险证明](GAUSSIAN_RATES.md)。 |
| 平方初读，线性或立方后读 | [GaussianFold.lean](GaussianFold.lean)、[GaussianProtocol.lean](GaussianProtocol.lean)、[GaussianCenter.lean](GaussianCenter.lean) | 有限查询未覆盖时的积分下界、均匀源下立方反解的上界、覆盖充足时的含噪标签解码，以及无标签反例。完整的中心与问题加权、固定表的快慢策略比较见[高斯风险证明](GAUSSIAN_RATES.md)。 |
| 高斯连续折痕标量 | [GaussianKink.lean](GaussianKink.lean)；[Gaussian target](GAUSSIAN_TARGET.md) | 有限窗口高斯似然与损失、后验方差分解及半线极限。文中给出极限常数的化简、严格正性和端点贡献。 |
| 初读泄露的符号信息 | [ModuloExact.lean](ModuloExact.lean) 中的 `sign_law_eq_iff`、`midpoint_optimal`、`midpoint_exact` | 已知半径、等概率符号。单点两侧导数绝对值的比较有两个方向的多项式反例。 |
| 双读回卷 | [ModuloExact.lean](ModuloExact.lean)、[WrapUniform.lean](WrapUniform.lean)、[WrapCodes.lean](WrapCodes.lean) | 端点 minimax、单位噪声长区间最优风险极限、原始均匀先验模型的分块下界和两种读取顺序的编码构造。周期掩码的高斯卷积、可数级数及与最优风险系数相等的完整数学论证见[双读回卷证明](MODULO_BAYES.md)。 |

未知录制信号的几何间隔校准需要额外的观测证据。这里的表、折叠函数、噪声方差与先验均是给定的模型量。
