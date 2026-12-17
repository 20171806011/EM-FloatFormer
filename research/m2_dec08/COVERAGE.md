# M2 临界等号的证明覆盖与复现

Lean 4.36.0，mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。精确的域、参数、假设、被积函数和量词以各 Lean 定理的类型为准。四份只导入 Std 的文件在类型类给出的有序环或整数、自然数上工作；文中将相应不等式专门化到实数。其余文件直接使用 mathlib 的实数或测度。单条消息、固定源状态的定理与整个连续先验上的协议定理有不同的量词。

| 对应的书面步骤 | 内核重放的声明与范围 | 书面证明承担的部分 |
| --- | --- | --- |
| [端点分箱与计数](REFINEMENT.md) | [BinCode](BinCode.lean) 中 `exact_recovery`、`recover_sensor` 从真实取整及整除余数解码；`level_bracket`、`residual_error`、`octave_budget`、`residual_word_bound`、`joint_size` 处理真实几何格、误差与字母数 | 将所有指定查询的字段组成一份预查询消息；跨查询保持动作、所增位数的渐近和稠密表的对角量词 |
| 缓存加强后的损失与偏差 | [Lift](Lift.lean) 中 `wrong_moments`、`mean_near_success`、`variance_bound`、`forced_bias`、`conditional_loss`、`integrated_loss` 等，逐项处理有限分箱上正确与错误恢复的权重、噪声矩、符号调整与常数 | 源和种子下的协议选择、与未知最优缓存比较、贝叶斯读出的条件期望构造和高斯得分界的应用 |
| [不可数查询集](PERFECT.md) | [Perfect](Perfect.lean) 中 `digit_step`、`block_bounds`、`block_concat`、`prefix_radius`、`separated`、`prefix_count`、`prefix_fourth` 等在实数/有限类型上处理前缀和、尾界、分离、覆盖数算术 | 级数极限、紧性和完美性、固定零测集、查询重定向、在同一事件上对全部查询的贝叶斯推广 |
| [全查询四相位](SINE.md) | [Sine](Sine.lean) 的 `phase_risk`、`negative_phase`、`favorable_gain`、`bulk_bias`、`strip_slack` 给出精确四相位平方风险恒等式、负相位及增益亏损、容许偏差与风险余量 | 连续源的分条带量化、相位作为消息的一部分、按源与相位取平均、可选的读出截断 |
| [两端点、单端点 TV 下界](VARIATION.md) | [Variation](Variation.lean) 的 `finite_cauchy`、`dyadic_transfer`、`two_budget`、`one_budget` 及有限等比前缀和、幂相消，覆盖分层求和及两种预算消元 | 各向异性连续切片、曲率次水平集、概率到分层参数、选择截断层数、TV 定义和归一化指数换算。切片及曲率工具引用前序证明 |
| [固定动作的多点反例](MULTIPOINT.md) | [MultiscaleCantor](MultiscaleCantor.lean) 的定基数位串注入、确切中心数、前缀间隔、盒扰动和剩余风险。[Binary](Binary.lean) 的 `posterior_reflect`、`folded_risks`、`certified_bit_risk`、`likelihood_transport` 等核验二元后验和、有限加权风险和扰动代数。[CantorFamily](CantorFamily.lean) 的 `code_injective`、`half_span`、`shrink_risk`、`tail_margin`、`exact_curve_transfer` 等覆盖一般基数、截断与曲线回代 | 可测的完整多层解码规则、概率重叠及尾部积分、基数随目标幂的选择、支撑内三维盒的先验质量、补全原条带协议 |
| [折返动作与主格筛选](MULTIPOINT.md) | [CantorFamily](CantorFamily.lean) 中 `grid_tent`、`folded_query_error`、`folded_screen` 处理三角窗口网格、反演放缩和筛选代数 | 固定 $A<1$ 后选择区间、管的先验质量、逐格装箱数及全源缓存上界的拼接 |

### 连续测度、正质量及两题配对

下列模块将前表的若干计算从有限代数接至实际连续概率/体积。两表合计 20 个模块、142 个有独立公理输出的命题。

| 对应结论 | 在 Lean 中实际检查 | 剩余书面步骤 |
| --- | --- | --- |
| 分箱后的高斯残差与误码率 | [ShiftRisk](ShiftRisk.lean) 的 `rounded_sensor_risk` 直接用有界可测读出、真实取整和真实高斯积分推出平移风险因子 2；[BinTail](BinTail.lean) 由实际高斯 MGF 给出两侧尾概率、余数错误概率及错误损失积分 | 将所有查询的余数和几何量化字编成同一条消息 |
| 测量噪声与源的风险预算 | [LiftMeasure](LiftMeasure.lean) 在实际概率测度上按正确与错误事件积分，并在源与测量噪声的乘积测度上由 Fubini 得 $6\eta^2r^2+H^2\delta$；[BayesCut](BayesCut.lean) 的 `source_integral`、`violates_bound` 从归一化偏差、增益的二阶矩和大小预算，在原源概率律上推出对候选界的严格反例 | 后验均值及高斯得分公式的应用；最优协议的选择与分辨率极限 |
| 正弦平滑、折返协议与管质量 | [SineGaussian](SineGaussian.lean) 对真实高斯特征函数、标准化正弦的积分与一阶导数重放；[GaussianTube](GaussianTube.lean) 对真实 $F(s)=s+e^s$、一次真实传感器输入、任意管内状态及任意查询，证明高斯损失可积及所需严格风险上界；[TubeMass](TubeMass.lean) 在三维 Lebesgue 乘积测度上给出开、闭横截面管体积，在 withDensity 先验下给出双侧质量界 | 两种具体先验在内部管上的密度界、该消息与整个条带协议的拼接、固定高导数区间选择 |
| [任意协议的正质量装箱](PACKING.md) | [PackingVolume](PackingVolume.lean) 在实际三维 Lebesgue 测度上证明传感器剪切保持体积、单块体积与任意保留集合的有限覆盖上界；[PackingRisk](PackingRisk.lean) 与 [PackingBudget](PackingBudget.lean) 在任意有限测度上将小偏差截面及实际偏差平方积分转为立方质量界，含零质量/零风险情形 | 各冻结种子下有正先验质量的小格选择、密度和 Jensen 的应用、主格标签求和及多尺度推论 |
| [条带在任意删减后的精确装箱幂](POSITIVE.md) | [StripMass](StripMass.lean) 的 `cover_from_packing`、`sheared_slab`、`grid_bad_mass` 等，核验覆盖、剪切块的三重积分、有限加权题库的源测度界、三角筛选及两主格直径 | 原编码器的总格数、指数换算及高导数区间的选择 |
| [配对有不同折返点的消息](MASS.md) | [Mass](Mass.lean) 的 `local_pair`、`all_messages`、`fold_cost` 等核验横向直径、局部预算消元、逐标签不同耦合的积分与边缘预算、折返测试的 Lebesgue 积分及恒等动作的所有尺度代价 | 局部两读数联合密度、二维截面的面积、种子混合、与原管和全源的组合 |

### 如何重放

[replay.sh](replay.sh) 从 [固定依赖清单](lake-manifest.json) 确认 mathlib 的真实 Git SHA，对每个源文件执行下列编译和内核检查。脚本将本目录生成的所有 olean 放在临时目录，只重放本轮声明，不重编整个 mathlib；`#print axioms` 的完整结果在 [LEAN_CHECK.txt](LEAN_CHECK.txt)。

~~~sh
lean -DwarningAsError=true -o "$out/$mod.olean" "$file"
leanchecker -v "$mod"
~~~

在配置好 [lean-toolchain](lean-toolchain) 的干净检出中执行下列命令。若已有清单中精确提交的独立 mathlib 工作树及其已构建依赖，可以跳过下载并运行 `M2_MATHLIB_DIR=/absolute/path/to/mathlib4 ./replay.sh`。本轮使用该形式的本地工具链实际运行，并使用干净检出的默认入口重复核验。

~~~sh
cd research/m2_dec08
lake exe cache get
./replay.sh
python3 -B multipoint_check.py
~~~

[multipoint_check.py](multipoint_check.py) 用 Python 标准库和固定起点中的向外舍入高斯重叠证书，复算纯二元风险上界及多基数的有理常数。不等式证书采用整数与 Fraction；脚本末尾的 88 个有限状态与尺度的中点积分只用于独立诊断。[实际输出](MULTIPOINT_CHECK.txt)

原协议的最优消息数、整个单读协议空间、连续源编码的联合可测性、完整的缓存上下界并没有被写成一个端到端的 Lean 命题。
