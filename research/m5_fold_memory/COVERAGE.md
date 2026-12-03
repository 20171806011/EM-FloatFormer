# Lean 覆盖与复现边界

以下名称可在对应文件中直接查找。完整命令和未删节的公理输出随报告存档。内核检查在 GitHub Actions 的 Ubuntu 24.04（Lean 4.36.0 + Mathlib `v4.36.0` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）上执行：全部 33 个本地模块通过 `-DwarningAsError=true` 编译、`leanchecker -v` 独立重放以及 447 条定理的 `#print axioms` 公理审计（仅依赖 `{propext, Classical.choice, Quot.sound}`），独立 Python 枚举不参与 Lean 证明。[云端全绿审计 Run 47009537799](https://github.com/20171806011/EM-FloatFormer/actions/runs/47009537799) · [构建记录](evidence/build.txt) · [公理输出](evidence/kernel.txt) · [复现入口](reproduce.sh)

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
| 连续均匀源的任意斜率与跳跃、隐藏标签的代价 | [ContinuousTarget.lean](ContinuousTarget.lean) 中的 `source_risk`、`affine_risk`、`continuous_risk`、`revealed_risk`、`adjacent_coordinate_risk` | 两点噪声的源积分、最优估计器及闭式。连续目标在三阶产生差异。 |
| 高斯接触边界的精确检验概率与已知薄片下界 | [GaussianFold.lean](GaussianFold.lean) 中的 `crossing_exact`、`crossing_bounds`、`adjacent_bayes_lower`、`adjacent_bayes_attained`；[GaussianTable.lean](GaussianTable.lean) 中的 `pair_threshold`、`pair_converse`、`gap_upper`、`gap_exact`、`interior_lower` | 精确边界交叉积分、正间隔尾界与已知薄片的截断高斯二阶矩下界。 |
| 整数表的非渐近全菜单逆界、源似然与全局上界 | [TableConverse.lean](TableConverse.lean)（`error_le_full`、`full_coordinate_floor`、`collision`、`touching`、`failed_guard`、`failed_injection`、`prior_floor`、`budget_converse`、`full_budget_converse`）；[TableSource.lean](TableSource.lean)（`normal_pdf`、`source_likelihood`）；[TableProtocol.lean](TableProtocol.lean)（`guarded_expected`、`exact_expected`）；[TableGaussianUpper.lean](TableGaussianUpper.lean)（`exit_mass`、`endpoint_saving`、`endpoint_mass_pos`、`endpoint_saving_integrated`、`crossing_mass`、`soft_upper`）；[TableGlobal.lean](TableGlobal.lean)（`guarded_upper`、`menu_upper`） | 覆盖全部 3 档风险阈值：重合与接触的全菜单贝叶斯逆界、源坐标 Tonelli 似然等价、软尾/守卫解码器的全局上界，以及已知单位薄片上裁剪相对原始方差的 $\Omega(\sigma^3)$ 积分增益。详细推导见[高斯风险证明](GAUSSIAN_RATES.md)。 |
| 平方初读，线性或立方后读（含中心标记与单消息慢相） | [GaussianFold.lean](GaussianFold.lean)（`uncovered_menu_lower`、`gaussian_cubic_upper`）；[GaussianProtocol.lean](GaussianProtocol.lean)（`untagged_centers_lower`、`adaptive_pair_floor`）；[GaussianCenter.lean](GaussianCenter.lean)（`header_correct`、`covered_gaussian_upper`、`header_tail_exact`、`covered_full_uniform`、`full_uniform_lower`、`measurable_protocol_lower`、`uncovered_full_uniform`）；[GaussianSlow.lean](GaussianSlow.lean)（`post_header_correct`、`decode_measurable`、`loss_max`、`loss_on_guard`、`ideal_half`、`noise_integral`、`one_message_upper`） | 覆盖充分时的 $\Theta(\sigma^2)$ 含噪标签上界与任意可测协议下界、覆盖不足时的 $\Theta(\sigma)$ 均匀先验下界与单消息立方反解全局上界，以及无中心标记时的反例。 |
| 高斯连续折痕标量与三阶系数极限 | [GaussianKink.lean](GaussianKink.lean)（`gaussian_bayes_optimal`、`finite_gaussian_excess`、`risk_from_source`）；[GaussianKinkLimit.lean](GaussianKinkLimit.lean)（`envelope_integrable`、`gain_envelope`、`coefficient_limit`、`coefficient_positive`、`cubic_comparison`） | 有限窗口高斯似然与后验方差分解、一致可积控制函数、控制收敛极限系数、非零斜率下的严格正性与三阶差值比较。解析化简见[高斯折痕证明](GAUSSIAN_TARGET.md)。 |
| 初读泄露的符号信息与三档渐近状态 | [ModuloExact.lean](ModuloExact.lean) 中的 `sign_law_eq_iff`、`symmetric_cache`、`mixed_sign_laws_iff`、`midpoint_optimal`、`midpoint_exact`、`unequal_slopes_equal_means`、`equal_slopes_unequal_means`；[SignRegime.lean](SignRegime.lean) 中的 `tail_continuous`、`tail_atTop`、`tail_zero`、`finite_sign_regime`、`collapsing_sign_regime`、`diverging_sign_regime` | 已知半径等概率符号的精确 MAP 阈值与误差、未知半径高斯卷积单射性、两个多项式导数反例，以及信噪比趋于有限值、零或无穷时的三档渐近极限。 |
| 双读回卷匹配极限与周期策略界 | [ModuloExact.lean](ModuloExact.lean)（`wrap_minimax_lower`、`wrap_minimax_upper`、`correction_optimal`、`block_constant_variational`、`block_limit`、`both_order_cut_converse`）；[WrapUniform.lean](WrapUniform.lean)（`original_wrap_converse`、`original_asymptotic_converse`）；[WrapCodes.lean](WrapCodes.lean)（`small_last_interior`、`half_last_interior`、`both_transfer_bound`）；[WrapTails.lean](WrapTails.lean)（`clipPenalty_limit`、`guardMoment_ne_top`、`noisePenalty_limit`）；[WrapTransfer.lean](WrapTransfer.lean)（`integrated_transfer`、`optimal_transfer`、`fixed_transfer_limit`、`original_asymptotic_upper`、`original_wrap_limit`）；[WrapPeriodic.lean](WrapPeriodic.lean)（`phase_periodic`、`phase_inside`、`translate_periodic`、`repeated_period_risk`、`block_le_periodic`） | 端点 minimax（$1/4$）、无回卷 Fekete 变分极限、原均匀先验两种读取顺序的匹配上下界（`original_wrap_limit`）、四项转移尾罚项收敛以及整数周期可测策略对 `blockConstant` 的上界。周期掩码卷积与显式数值夹逼见[双读回卷证明](MODULO_BAYES.md)。 |

未知录制信号的几何间隔校准需要额外的观测证据。这里的表、折叠函数、噪声方差与先验均是给定的模型量。
