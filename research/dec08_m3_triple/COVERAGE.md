# Lean 核验范围

`check.py` 在新的临时目录逐个编译所有模块和它们的本地依赖，然后将每个生成的 `.olean` 交给独立的 `leanchecker --verbose` 重放。编译开启 `-DwarningAsError=true`，脚本把每个公开定理与实际 `#print axioms` 按名称一一核对，允许出现的名字只有 `propext`、`Classical.choice`、`Quot.sound`。使用官方 Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。本次重放 15 个新模块的 91 个公开定理，以及一个继承模块的 12 个公开定理。新证明只依赖 Lean、Std 和本次检出的研究源码。编译命令、输出和重放命令均已归档。[运行脚本](check.py) · [完整转录](LEAN_CHECK.txt)

| 证明步骤 | 内核中实际检查的命题及其输入 |
| --- | --- |
| 三数位与近、远两种判决 | `projections` 推出三个传感器和目标投影。`at_zero`、`at_near`、`at_far` 在数位范围、中心差和误差假设下推出应保留的整数。代数使用带序交换环，可以实例化成实数。[Hierarchical.lean](lean/Hierarchical.lean) |
| 完整消息的坐标还原 | 从带符号商余分解推出局部坐标与中心的等式，核验物理读数、锚点、未知整周数和三个舍入误差组成的观测恒等式，以及目标误差和字段乘积的代数。[DirectCover.lean](lean/DirectCover.lean) |
| 八字段字母表 | `signed_ranges` 以实际 floor 的两侧刻画和尺度界推出三个带符号商的范围。`ofFields` 构造八字段有限盒，`pack_inj` 证明打包单射。`word_alphabet` 给出 $1671168000 A_u A_z K\lceil\delta/f\rceil^2$ 的基数上界，其中锚点的两个数量及余数跨度由书面几何给出。[WordBounds.lean](lean/WordBounds.lean) |
| 真实单读最近点算法 | `on_actual_circle` 枚举所有合法三元组，对一个落在半周期内的读数执行具有固定平局规则的最近点选择。给定守卫和任一整数绕圈数，它返回正确的查询投影。沿用冻结分支的最近点和圆周恢复定理，在本次运行中重新编译、重放。[ActualRead.lean](lean/ActualRead.lean) · [继承模块](../dec02_m3_math/lean/TripleRead.lean) |
| 上界常数、风险和首项 | `scales`、`physical_guard`、`far_nuisance` 及 `guard_sizes` 核验具体尺度、近查询的细间隔和远查询的粗间隔。`mse_of_guard` 的输入包括守卫外概率与截断损失上界。`twelfth_power` 从 $Nr^2K\le C$、floor 下侧及 $B^2=rL$ 等式推出 $N^{12}\varepsilon^{11}\le(3072C)^{12}L^2$。[HierarchyScales.lean](lean/HierarchyScales.lean) |
| 最密子图及立方下界所需计数 | `densest_subgraph` 在实际布尔矩阵上选取非空最大密度子图，并证明其最小度、边数和保留物理坐标的性质。`matrix_offset` 直接由实际四边形和不同整数标签给出对全部有序对同时生效的分块偏移。[Densest.lean](lean/Densest.lean) · [MatrixOffset.lean](lean/MatrixOffset.lean) |
| 代表邻居、各块顶点与立方势 | 在给出的有限数组上核验平均选取代表、偏移跨界的准确次数、单一归属的顶点预算、正密度子块的存在。`cubic_loss` 从 $D^2(D-D')\le H$ 推出立方差界，`telescope` 和 `halving_horizon` 分别处理累计损失和正整数边数的半减上限。将代表选择、删边及其损失组装成对任意实际矩阵的整条立方下降定理，是 [LOWER.md](LOWER.md) 的书面步骤。[NearLossless.lean](lean/NearLossless.lean) · [Cubic.lean](lean/Cubic.lean) |
| 独立的固定损失选块下界 | 在实际矩阵上计数两种方向的长楔，选出两侧邻居足够多的边，在物理窗口中选块，再删去孤立顶点。`step_arithmetic` 验证选块半径的取整和单格边界。`graph_density_moment` 只输入非空布尔矩阵、坐标单射、$E\le B$、矩形与方窗界，即证明对所有整数 $k$ 有 $\lceil E/A\rceil^{3k}\le32768^k2304^{3k^2} B^{k+1}$。抽取子图及其全部递归输入均由定理内部构造。`physical_band_choice` 从实际高度图列表选取最大密度，`band_memory_moment` 从 $n^5\le L N\sum E$ 和 $\sum A\le Pn$ 推出相应的消息数幂界。[LongWedges.lean](lean/LongWedges.lean) · [WindowTiles.lean](lean/WindowTiles.lean) · [Thresholds.lean](lean/Thresholds.lean) · [GraphMoment.lean](lean/GraphMoment.lean) |
| 消息下界的指数换算 | `memory_moment` 从有限的质量及密度不等式推出消息数的整幂不等式。`rational_lower` 从统一的下降和质量条件推出对每个 $p/q<11/12$ 的下界，允许每个精度使用不同的图类型。[Iteration.lean](lean/Iteration.lean) |
| 双侧位数 | 在 $\varepsilon=2^{-12q}$，`matched_window` 接受同一个 $N$ 的三次下界和十二次上界，推出带整数取整的双侧最少位数。$\operatorname{bits}(N)$ 由 $N\le2^b$ 的最小 $b$ 刻画。[MatchedBits.lean](lean/MatchedBits.lean) |

## 连续步骤及依赖的边界

- [UPPER.md](UPPER.md) 给出实数 floor 的全域编码、两个锚点索引的范围、$F^{-1}$ 在物理区间的选择、Taylor 余项、正态尾概率 $2r^4$、可测性和从这些事实到每个查询条件风险的连续模型组装。代码在精确代数条件下证明解码、计数和风险传递；这些实分析和概率输入属于书面证明。Python 从物理读取入口直接执行有限示例。
- [PHYSICAL.md](PHYSICAL.md) 复述逐源、种子和消息的高斯比较、剪切体积、两阶段直径界、四角混合差、窗口内边数和各高度带的顶点预算。12 月 3 日分支已有实际高斯似然平移、物理四角和窗口、剪切质量等 Mathlib 定理及其独立运行记录。本分支引用其数学事实，未重新构建其 27 模块工程。把本轮的密度界代入所有可测协议并对源、种子和消息总计，是书面证明。[旧高斯比较](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/lean/GaussianMidpoint.lean) · [旧物理窗口](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/lean/GaussianWindow.lean) · [旧四角几何](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/lean/GaussianRectangle.lean) · [旧运行转录](https://github.com/20171806011/EM-FloatFormer/blob/00d2287c4f4e0af1a6ce6aece892037d4771010c/research/dec02_m3_math/LEAN_CHECK.txt)
- 所有实数 $r\downarrow0$ 上，从有限精度的幂和对数夹逼得到通常的实数极限，也是书面步骤。尚无一个以完整连续随机协议的 $N_*$ 为对象、结论为该实数极限的单一 Lean 定理。
