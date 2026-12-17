# 命题、依赖与实际核验

使用官方 Linux x86-64 版 Lean 4.19.0（提交 `6caaee842e94`）。从空 `LEAN_PATH` 目录逐个调用 `lean -DwarningAsError=true -o`，先把五份冻结源码重新编成 `.olean`，再编译 18 个新增证明模块并执行 `Run.lean`。全部 226 个新 `theorem`（含私有辅助引理）都打印了公理依赖；还归档了依赖模块原有的 75 项输出。公理并集仅有 `propext`、`Classical.choice`、`Quot.sound`。构建脚本核对源声明、公理清单、实际编译模块与归档输出。数值验证使用 Python 3.12.14 标准库。[入口与精确编译命令](reproduce.sh) · [完整未删节输出](evidence/kernel.txt) · [运行环境](evidence/environment.txt)

## Lean 覆盖

| 模型中的问题 | 检查的声明与作用 | 范围或前提 |
|---|---|---|
| 给定编码何时失败、消息全局最优 | `cell_fails_iff`、`minimal_cell_support`、`selected_safe`、`minimum_iff_chromatic`。[Obstructions.lean](Obstructions.lean) | 两动作，可多于两题。完整行表构造逐标签逐题的动作。抽象坏对可有自环；2 至 4 个不同端点的表述使用整数表的无自环性。 |
| 一位缓存到十套二元子句 | `valid_iff_cnf`、`feasible_iff_ten_cnf`、`opposite_paths_refute`。[OneBit.lean](OneBit.lean) | 两题、两动作。允许两标签选同一计划。 |
| 判定与返回编码 | `sat_iff_no_opposite_scc`、`ten_iff_noncontradictory`、`reach_iff`、`oneBitTest_iff`、`solve_sound`、`solve_complete`。[SCC.lean](SCC.lean) | 对实际整数表，返回 `some` 即合法，存在任何一位协议必返回 `some`。Lean 用显式数据表计算可达关系。 |
| 原有限网格损失 | `zero_iff_safe`、`achieves_iff_safe`、`least_risk_iff_chromatic`、`binary_risk_iff_ten_scc`、`positive_budget_iff_certificate`。[RiskBridge.lean](RiskBridge.lean) | 原函数 `risk` 逐行逐题取界。无噪 \(N>0\) 或正噪 \(0<2h<N\)，确定性协议，同一单元共用动作。 |
| 单元最小反例和原风险最优值 | `whole_cell_iff`、`passes_all_triples`、`truncation_exact_up_to_four`、`no_quartic_in_span_four`；`two_risk_lower`、`three_risk_upper`、`zero_noise_risk`、`five_budget_iff`。[Examples.lean](Examples.lean) · [ExampleRisk.lean](ExampleRisk.lean) | 固定表，全体 32 个子集。行数下界量化至多四行的任意可行单元族。跨度结论针对平移到 \(\{0,\ldots,4\}\) 的单射列。 |
| 单题两消息、双题四消息且所有状态对可分 | `product_upper`、`both_actions_essential`、`no_three_together`、`doubled_compatibility`；`zero_four`、`noisy_four`、`three_constant_floor`。[Product.lean](Product.lean) · [ProductRisk.lean](ProductRisk.lean) | 16 行构造允许起点重复。相同的两题共用一个标签。 |
| 团分解的任意预算判据 | `same_signature_iff`、`key_forces_closed`、`four_plan_hall`、`scalar_budget_iff`、`zones_exact`、`zones_fixed`、`zone_closed`。[Structure.lean](Structure.lean) | 每个计划的双题冲突并图都是团的不交并，完整行表无重复。Hall 证明复用既有 `multiplicity_criterion`。 |
| 有界块与两个任意预算判据的原风险 | `multiplicities_iff`、`trim_to_block_size`、`local_iff_assignments`、`block_search_bound`；`budget_iff_four_capacity`、`budget_iff_component_counts`、`budget_trim`。[Blocks.lean](Blocks.lean) · [StructuredRisk.lean](StructuredRisk.lean) | 共用同一组四个计数。块大小上界来自块内编号单射。\(2h<N\)，含 \(h=0\)。 |
| 三色归约 | `chain_iff_constant`；`first_close_iff`、`second_close_iff` 及整数坐标界；`threeColor_iff_risk`、`at_least_three`。[HardColors.lean](HardColors.lean) · [HardGeometry.lean](HardGeometry.lean) · [Hardness.lean](Hardness.lean) | 显式边表、无自环。无附加行的风险入口使用非空行类型。 |
| 四色归约以及 4、5 消息精确二分 | `edge_cone_iff`、`cone_loopless`；通用 `RowC` 的整数几何；`fourColor_iff_least_four`、`five_always`、`not_fourColor_iff_least_five`、`threeColor_exact_bit_gap`。[FourColors.lean](FourColors.lean) · [FourGeometry.lean](FourGeometry.lean) · [FourHardness.lean](FourHardness.lean) | 最后一个 iff 的输入为无自环图，锥图的表有一行可作默认值。\(N=3,h=1\)。图加全邻顶点也有显式端点表。 |
| 两个候选的实际必要性 | `preserves_budget`、`forces_both_wide`、`incomparable`、`graph_iff_decorated_risk`、`four_graph_iff_decorated_risk`。[HardMenus.lean](HardMenus.lean) | 给三消息和四消息实例分别加 8 和 10 行。对成功协议，两个守卫区分别有实际使用的标签指定 \(00\)、\(11\)。 |

## 可执行独立核验

| 入口 | 验证内容与观察值 |
|---|---|
| [Run.lean](Run.lean) | 五行表间隔 1 返回真与具体编码，间隔 2 返回假，编码提取也返回空。[实际输出](evidence/lean-run.txt) |
| [one_bit.py](one_bit.py) | 5,292 个用例与独立的整单元二分搜索一致，其中 2,395 个可行、2,897 个不可行。重新检查正例编码及反例的实际蕴含边；附五行实例所有十份否证路径。[输出](evidence/one-bit.json) |
| [check.py](check.py) | 拒绝五行表全部 512 个二消息协议；至多四行的禁集枚举及 14,400 对单射列的跨度核对与证明一致。[输出](evidence/examples.json) |
| [direct_risk.py](direct_risk.py) | 独立从原始两个噪声原子与损失枚举译码决策。取 \(N=7,h=0,2\)，共检查 248 个单元、问题、动作组合。每份可行译码器都逐行重放。原风险最少消息分别为 1、3。[输出](evidence/direct-risk.json) |
| [cluster_solver.py](cluster_solver.py) | 三行上的 625 种有序分拆表，各取两个间隔，共 1,250 例。518 个适用例的最优匹配和独立子集分割吻合，732 个不适用例返回实际三点路径。四区实例验证至每区 16 行。[输出](evidence/cluster.json) |
| [block_solver.py](block_solver.py) | 3,061 个用例与独立的整表分割最优值一致，包括分别用一消息、合并后需两消息的块。[输出](evidence/blocks.json) |
| [hardness_check.py](hardness_check.py) | 穷尽至多五顶点的 1,100 张有标号简单图，对三色和四色分别验证原图与实际整数表。三色 1,033 真 / 67 假，四色 1,099 真 / 1 假。核验守卫菜单、编码双向转换、巨型孤立顶点编号的压缩，以及 \(K_4,K_5\) 两负例的下一档可行构造。[输出](evidence/hardness.json) |

## 证明边界

图着色到**数值表与原风险协议**的充要关系、构造和大小界均有 Lean 证明。图三着色的 NP 完全性引用经典定理。把这些结果表述为 NP 完全时使用的通用复杂性理论、输入位长记账、SCC 与最大匹配算法的渐近运行时间未在 Lean 中形式化。Python 源码由上表的差分与证书检查支持；形式化的可执行一位判定器则同时有 `solve_sound` 与 `solve_complete`。[图三着色复杂度来源](https://www.sciencedirect.com/science/article/pii/0304397576900591)

本轮未对非结构化表在 \(g=1\) 的三、四消息判定给出复杂度分类。正噪声复杂性结论使用 \(g=2\)，含严格的起点相邻冲突。其他噪声分布的风险结论仍由相应冻结模型中的假设限定。
