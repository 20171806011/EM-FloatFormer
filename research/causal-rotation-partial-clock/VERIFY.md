# 复跑、版本与形式化边界

## 1　实际入口

进入本目录。已配置的云电脑会自动找到同级 `m2-tools` 的 Lean 和 Mathlib。

```bash
bash replay.sh
```

普通入口先执行 `sha256sum -c SHA256SUMS`。它在本目录中新建随机临时子目录，隔离用户 Python 路径，运行四个 Python 程序。从源文件按依赖顺序构建所有模块，使用 `lean --trust=0 -j2 -DwarningAsError=true`，再对每个刚生成的模块运行 `leanchecker --verbose`，最后逐字节比较六份确定性记录。还核对总文件的传递导入完整覆盖所有本地模块，各定理都列有公理报告。脚本结束时只清除自己创建的临时产物。随包没有本项目的预编译对象。

完整复跑再把全部传递导入放进一次空内核环境回放。

```bash
bash replay.sh --fresh
```

这个模式在上面的逐模块检查后运行 `leanchecker --fresh --verbose AllResults`，并对照第七份记录 [FRESH.txt](FRESH.txt)。它花费更多时间和内存。仅在有意重建记录时运行 `bash replay.sh --record`，这会覆盖本目录中的记录和 SHA-256 清单。常规复核不需要这一步。

在别的 Linux 目录中，使用相同版本且已构建所需依赖的环境。下面两个路径都指向绝对路径，`LEAN_BIN` 指向含有 `lean` 和 `leanchecker` 的目录。

```bash
export LEAN_BIN=/absolute/path/to/lean-4.36.0-linux/bin
export MATHLIB_ROOT=/absolute/path/to/mathlib4
unset LEAN_PATH
bash replay.sh --fresh
```

若已有包含所有所需依赖的**绝对** `LEAN_PATH`，保留它即可。`env.sh` 仅在它为空时从 Mathlib 的 `.lake/build/lib/lean` 与各依赖的构建目录组合路径。复跑不下载软件，也没有切换 Git 分支的步骤。四个固定依赖的 SHA-256 还内置于脚本，重新生成记录时同样检查。需要 Bash、GNU coreutils 和 Python 3 标准库。

### 环境和记录

* Lean 4.36.0，Linux x86-64，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。本地 Mathlib 源码归档的目录标识为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。依赖使用该工作区现有构建。Python 3.12.16。
* [LEAN.txt](LEAN.txt) 保存 413 条不同声明的公理报告。412 条对应定理，另有一个包含路径拼接证明的结构构造 `PhaseCost.Paths.fromWords`。四份原样依赖贡献 85 条，其余 328 条来自本目录其他源文件。所有报告的公理并集恰为 `propext`、`Classical.choice`、`Quot.sound`。有限穷举使用 `decide +kernel`。没有自加公理、占位证明或原生决策捷径。
* [CHECKER.txt](CHECKER.txt) 记录 Lean 版本与 31 个模块各自的回放退出码。逐模块检查在该模块的导入环境中重放本模块常量。[FRESH.txt](FRESH.txt) 记录对总导入及其全部依赖的空环境重放。两种检查都使用 Lean 内核，没有用另一种语言实现的独立证明检查器。
* [CHECK.json](CHECK.json) 保存记录分母、角度、预算、逐写模拟和闭端点检查。[FINITE.json](FINITE.json) 是前缀树判定，[ORACLE.json](ORACLE.json) 是完整表判定和额外交叉验证，[STRUCTURAL.json](STRUCTURAL.json) 检查标签流、两状态仿射表示、按位并行原始表计数和大记录四词例。`CHECK.json` 中 `records.large` 的 `p` 是连分数候选分子，记作公式中的 $a$，与时钟周期无关。不同程序的比较全部使用整数或有理数。
* [SHA256SUMS](SHA256SUMS) 覆盖所有源文件、说明和记录，便于核对传输及重跑一致性。

## 2　从冻结定义到结论

[AllResults.lean](AllResults.lean) 的 `PhaseCost.Rotation.certified` 只以正的严格记录分母和正的周期为条件。它返回公开、自主、逐写相位三个精确最小宽度，对任意容量给出可行性等价，包括终止才知相位的负对照，同时给出统一界和按总物理名称一次取整的位数界。完整参数约定如下。

* `Input` 是带证明的闭区间实数。无限序列仅用来统一表示任意有限词的延长。`run` 在第 `i+1` 笔使用 `x i` 和 `(i+1)%p`，终止时直接取策略。正周期 1 表示自主接口，内部哨兵 0 利用 Lean 的自然数取模约定表示完整日期公开。
* `plant` 从零开始，每笔左乘实部 $3/5$、虚部 $4/5$ 的复数再加实输入。目标为 `plant x T / T`。实模型中的布尔真值表示横坐标。五词整数代码用假值表示横坐标，`Promise.lean` 显式取反。`noise` 是 $1/\sqrt T$，允许误差是其三次方。`OptionalPolicy` 在看到问题后可以不读或选一个坐标，噪声条件是非严格不等式。
* `UnionCap` 使用一个有限集覆盖 $0$ 到 $T$ 的所有可达名。`PeakCap` 使用各层的有限集。`phase_iff`、`union_iff`、`peak_iff` 和 `skip_iff` 分别验证相位重命名、有限载体、公开逐层计费和跳读。任何两个词在相同物理名、相同标签和相同输入下共用一行。
* `StrictRecord` 比较 $\arg(3+4i)/\pi$ 各倍数与最近整数的距离。`strict_iff` 接到角度证明，`unbounded` 证明同一旋转上记录无界，`integer_iff` 与 `example_records` 给出整数认证及 $q=1,3,7$ 的直接内核检验。

| 证明段 | 源文件与定位 |
|---|---|
| 可见标签、商更新、有限时域模拟 | [Period](Period.lean) 的 `advance_ok`、`run_compile`、`terminal_only`、`exact_converter`，[Rates](Rates.lean) 的 `counted_product` 和 `uniform` |
| 物理计费与跳读 | [Charges](Charges.lean)、[Decision](Decision.lean)、[Costs](Costs.lean) 的 `optional_cost`、`public_cost`、`terminal_cost`、`installed_bits` |
| 实数旋转、记录与探头 | [Angles](Angles.lean)、[RecordWidths](RecordWidths.lean)、[Certificates](Certificates.lean)、[Experiment](Experiment.lean) 的 `real_dynamics`、`one_frame`、`jump` |
| 物理路径的分离族与容量 | [Capacity](Capacity.lean) 的 `capacity`，[PhysicalLower](PhysicalLower.lean) 的 `local_cover`、`cloud_pair`、`potential`、`mass`、`local_laws` |
| 抽象连接与计数 | [Network](Network.lean) 的 `fromWords`、`extract`，[Geometry](Geometry.lean) 的 `two_rotations`、`edge_injection`，[JoinPaths](JoinPaths.lean) 的 `link`、`pair_lengths` |
| 预算、增长、七段闭合 | [Growth](Growth.lean) 的 `reach_threshold`、`seven_hops`，[Closure](Closure.lean) 的 `grow_dates`、`early`、`autonomous_lower`，[PhysicalLower](PhysicalLower.lean) 的 `physical_lower` |
| 公开模累加、最小宽度和总界 | [PeriodicRotation](PeriodicRotation.lean) 的 `actual_register`、`register_correct`、`is_optimal`、`main`、`high_period`，[RecordWidths](RecordWidths.lean) 的 `on_records` |
| 一般时序 | [Signal](Signal.lean) 的 `exact_date_cost`、`generator`、`necessary`、`union_fit`、`rotation_signal` |
| 小例与反例 | [Two](Two.lean)、[Lag](Lag.lean)、[LagRecords](LagRecords.lean)、[Affine](Affine.lean)、[Five](Five.lean)、[Obstruction](Obstruction.lean)、[Promise](Promise.lean)、[Exhaustive](Exhaustive.lean) |

正式证明只在 $2(t+\ell)<T$ 的短路径上调用多日期容量。书面证明对较一般的合法日期与跨度也陈述了这一估计。在形式化中，先用有限分离子集的最大基数取得真实覆盖，随后以实际标签和所选代表构造细类。势函数先数偶数长度的标签总量，后续可将它放宽到所有小于 $4n$ 的长度。这些写法上的调整没有给机器增加可见日期或读数。

## 3　来源、重合与独立贡献

冻结原文为 [第四轮总表](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/README.md) 和 [MODEL](https://github.com/20171806011/EM-FloatFormer/blob/a0344247eee08634210e6edacb76aae55e3b0156/research/causal-rotation-round4/MODEL.md)，两个 Git blob 分别为 `df9111452c1c8f47f1f73fc795de8eb7a0e99bdc` 与 `abaa7b6557f4fd9dfc64d2b65f960de9f4ad9d3e`。总表给出的当时进度是自主下界 $\Omega(T^5/(\log T)^4)$。仅用该条下界和周期模拟，仍会差四次对数。

以下四份 Lean 源文件从同一仓库固定提交取回。已把云端原文和本地文本逐一比较，结果完全相同，并以 `git hash-object` 复核 Git blob。SHA-256 另见清单。

| 固定文件 | Git blob | 公理报告数 |
|---|---|---:|
| [RotatingLower.lean](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/RotatingLower.lean) | `c8aab1c82fb99425db52c6c085782631ad0be80a` | 49 |
| [ClockMass.lean](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/ClockMass.lean) | `310002e19710c8828803014f62bfcf997673d94d` | 8 |
| [Annuli.lean](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/Annuli.lean) | `6c99d6a5dce4910f59697d8a987fb1bde0f58d43` | 7 |
| [JointStream.lean](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/JointStream.lean) | `a770c2f75fd93445095e3b8a24715f5485d3f91c` | 21 |

* [第四轮 A](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/README.md) 的短块质量和多日期容量、[第四轮 C](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/README.md) 的薄圆环界、[第三轮逐写模累加](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md) 是重要已有输入。公开构造调整了步长和模数，重新核对了两坐标、单笔输入以及闭端点。
* 另核对了 [B 的自主上界与受限子类](https://github.com/20171806011/EM-FloatFormer/blob/a2ce623070ac5b0777268abb78773645774849c9/research/causal-rotation-round4-upper/README.md)、[bootstrap](https://github.com/20171806011/EM-FloatFormer/blob/192591b1a5896fb069dfd8263995b546fa48cd86/research/causal-rotation-round4-bootstrap/README.md)、[记录间隔](https://github.com/20171806011/EM-FloatFormer/blob/a1629bad8543d8394e5b279805086f44d5ae937c/research/causal-rotation-round4-records/README.md)、[A2 放大](https://github.com/20171806011/EM-FloatFormer/blob/9ceef3a47ac7e6b8bf2b4c59f0a77f133d2406e5/research/causal-rotation-round4-amplification/README.md) 和[勘误](https://github.com/20171806011/EM-FloatFormer/blob/bd26047a0a69e6476c36169711a0911bfd827959/research/causal-rotation-round4-errata/README.md)。A2 已明确写出与 bootstrap 合用能推出固定序列上的常数倍阶。等总时长的有序包对障碍与该文重合。没有把这种已有思路或自主幂次闭合作为优先权主张。本目录从真实路径独立得出 $2^{96}$ 的常数，用两种等待长度迫使无损乘法，按截顶递推增长日期，末段直接并用四段乘积与两次有序点对界。没有把外部在研结论写成假设。
* 核对范围还包括仓库中名称涉及 rotation、clock、phase、causal 的相关分支及 [labelled lifting](https://github.com/20171806011/EM-FloatFormer/blob/57610a26d04eceb02ede23976440285c6e2d71e1/research/causal-labelled-lifting/README.md)、[另一种后选模型](https://github.com/20171806011/EM-FloatFormer/blob/c0c9d23830a58e463d1682c5cd892688d5a44cb1/research/causal-sufficiency-clock-geometry/README.md)。在核对的版本中未找到这里的逐写 $t\bmod p$ 统一宽度定理、两时序成本或四词同公因子反例。该范围不等同于全库、所有未发布工作或文献的优先权检索。

## 4　形式化边界与复查限制

1. 连续模型的状态数和安装位数不等式、最小宽度的存在、逐写标签时序、迟给相位、跳读、三组小记录、两笔输入族和五词例的带读精确状态数都进入 Lean。书面中的大 $O$、$\Theta$、有界位数充要条件、参数按幂次缩放等，按已检查的有限不等式作通常解释。没有另行把序列滤子和渐近记号编码进 Lean。
2. 六笔 **64 词** 积集的完整枚举、五词例禁读时的前三个周期、各表数、百万级记录筛查和试验日志由 Python 检验。两笔输入的禁读版本由显式忽略收据的实现与带读下界直接推出。有限词表只需为每个指定前缀取一种无限尾部，因为加载器和真实旋转只执行 $T$ 步。这些外部计算都不充当主定理前提。
3. 主定理的构造是精确实数与只读程序表免费时的数学模型。Lean 编译和回放验证证明项，未测试真实传感器、能耗、有限浮点实现、未知终止时刻或随机控制器。尚未给出连续全集任意 $T,p$ 的精确最小整数，也未证明其在非整除周期间是否单调。不同输入限制上的比值不能直接迁移。
4. 固定版本审查和实验均在独立目录内完成。复跑使用工作区已有 CPU 和本地工具链。没有构建全量 Mathlib 发布包，没有更改主分支、推送或向外发布。
